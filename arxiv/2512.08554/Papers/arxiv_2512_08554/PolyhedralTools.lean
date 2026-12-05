module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Dupont-Bouillard, "Extended
   formulations for induced tree and path polytopes of chordal graphs", arXiv:2512.08554,
   https://arxiv.org/abs/2512.08554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08554.Defs

import CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polyhedral Tools for Hilbert Bases, IDP, Binary Polytopes, and Facet Counts

This module provides self-contained polyhedral combinatorics lemmas over `ℝ` and `ℤ` supporting
the formalization of `arXiv:2512.08554`, building on `Mathlib` convex geometry and
`CslibFrontier.Foundations.LinearAlgebra.Matrix.{BasicSolution,LinearProgramming}`.

## Main results

- `mem_conicHull_int_nonneg_kernel`, `isHilbertBasisOf_nonneg_rationalCone`: every nonnegative
  rational polyhedral cone `{x ≥ 0 | A *ᵥ x ≤ 0}` is generated over `ℝ≥0` by its integer points;
  hence an integer generating set over `ℕ` forms a Hilbert basis of the real cone.
- `conicHull_inter_hyperplane_eq_convexHull`: slicing a conic hull by `{x | L x = 1}` where
  `L = 1` on all generators yields `convexHull ℝ S`.
- `hasIDP_convexHull_of_hilbertBasis`, `hasIDP_cone`: Hilbert-basis-to-IDP bridge.
- `isBinaryPolytope_convexHull_of_binary`, `not_isBinaryPolytope_of_ray`: binary polytope
  and unboundedness characterizations.
- `hasAffIndepCard_le_of_surjective_eq`, `card_inequalities_ge_of_distinct_facets`: affine
  dimension bounds and facet-count lower bounds on inequality descriptions.
-/

public section

namespace Papers.arxiv_2512_08554

open Finset Matrix
open scoped Pointwise

/-! ### Conic Hull Basics -/

theorem zero_mem_conicHull {ι : Type*} (S : Set (ι → ℝ)) : (0 : ι → ℝ) ∈ conicHull S :=
  mem_conicHull_iff.mpr ⟨∅, by simp, fun _ ↦ 0, by simp, by simp⟩

theorem subset_conicHull {ι : Type*} (S : Set (ι → ℝ)) : S ⊆ conicHull S := by
  classical
  intro v hv
  exact mem_conicHull_iff.mpr ⟨{v}, by simpa using hv, fun _ ↦ 1, by simp, by simp⟩

theorem conicHull_add_mem {ι : Type*} {S : Set (ι → ℝ)} {x y : ι → ℝ}
    (hx : x ∈ conicHull S) (hy : y ∈ conicHull S) : x + y ∈ conicHull S := by
  classical
  obtain ⟨s₁, hs₁, c₁, hc₁, rfl⟩ := mem_conicHull_iff.mp hx
  obtain ⟨s₂, hs₂, c₂, hc₂, rfl⟩ := mem_conicHull_iff.mp hy
  rw [mem_conicHull_iff]
  refine ⟨s₁ ∪ s₂, by simp [Set.union_subset_iff, hs₁, hs₂],
    fun v ↦ (if v ∈ s₁ then c₁ v else 0) + (if v ∈ s₂ then c₂ v else 0), ?_, ?_⟩
  · intro v _
    apply add_nonneg
    · split_ifs with hv
      · exact hc₁ v hv
      · rfl
    · split_ifs with hv
      · exact hc₂ v hv
      · rfl
  · simp_rw [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
      ← Finset.sum_filter]
    congr 1
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext v; simp
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext v; simp

theorem conicHull_smul_mem {ι : Type*} {S : Set (ι → ℝ)} {a : ℝ} (ha : 0 ≤ a) {x : ι → ℝ}
    (hx : x ∈ conicHull S) : a • x ∈ conicHull S := by
  obtain ⟨s, hs, c, hc, rfl⟩ := mem_conicHull_iff.mp hx
  rw [mem_conicHull_iff]
  refine ⟨s, hs, fun v ↦ a * c v, fun v hv ↦ mul_nonneg ha (hc v hv), ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ by rw [mul_smul]

theorem conicHull_sum_mem {ι α : Type*} {S : Set (ι → ℝ)} (t : Finset α) (f : α → (ι → ℝ))
    (hf : ∀ a ∈ t, f a ∈ conicHull S) : ∑ a ∈ t, f a ∈ conicHull S := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero_mem_conicHull S
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact conicHull_add_mem (hf a (Finset.mem_insert_self a t))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

theorem conicHull_subset_of_closed {ι : Type*} {S C : Set (ι → ℝ)} (hSC : S ⊆ C)
    (h0 : (0 : ι → ℝ) ∈ C) (hadd : ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C)
    (hsmul : ∀ a : ℝ, 0 ≤ a → ∀ x ∈ C, a • x ∈ C) : conicHull S ⊆ C := by
  intro x hx
  obtain ⟨s, hs, c, hc, rfl⟩ := mem_conicHull_iff.mp hx
  classical
  clear hx
  revert hs hc
  induction s using Finset.induction_on with
  | empty => intros; simpa using h0
  | insert v s hv ih =>
    intro hs hc
    rw [Finset.sum_insert hv]
    have hvC : v ∈ C := hSC (hs (by simp))
    have hcv : 0 ≤ c v := hc v (by simp)
    have hrest : ∑ w ∈ s, c w • w ∈ C :=
      ih (fun w hw ↦ hs (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hw)))
        (fun w hw ↦ hc w (Finset.mem_insert_of_mem hw))
    exact hadd _ (hsmul (c v) hcv v hvC) _ hrest

theorem intToReal_mem_conicHull_of_isIntConeComb {ι : Type*} {S : Set (ι → ℤ)} {z : ι → ℤ}
    (h : IsIntConeComb S z) : intToReal z ∈ conicHull (intToReal '' S) := by
  classical
  obtain ⟨s, hs, lam, rfl⟩ := isIntConeComb_iff.mp h
  rw [intToReal_sum]
  refine conicHull_sum_mem s _ fun v hv ↦ ?_
  rw [intToReal_smul]
  exact conicHull_smul_mem (Nat.cast_nonneg _)
    (subset_conicHull _ ⟨v, hs hv, rfl⟩)

/-! ### Rational Cone Generation by Integer Points -/

/-- Every nonnegative real kernel vector of an integer matrix lies in the conic hull of its
nonnegative integer kernel vectors. -/
theorem mem_conicHull_int_nonneg_kernel {m N : Type*} [Finite m] [Fintype N]
    (M : Matrix m N ℤ) {z : N → ℝ} (hz : 0 ≤ z) (hMz : M.map (Int.cast : ℤ → ℝ) *ᵥ z = 0) :
    z ∈ conicHull (intToReal '' {p : N → ℤ | 0 ≤ p ∧ M *ᵥ p = 0}) := by
  classical
  have : Fintype m := Fintype.ofFinite m
  suffices ∀ (k : ℕ) (z : N → ℝ),
      #{j : N | z j ≠ 0} ≤ k → 0 ≤ z →
      M.map (Int.cast : ℤ → ℝ) *ᵥ z = 0 →
      z ∈ conicHull (intToReal '' {p : N → ℤ | 0 ≤ p ∧ M *ᵥ p = 0}) from
    this #{j : N | z j ≠ 0} z le_rfl hz hMz
  intro k
  induction k with
  | zero =>
    intro z hcard _ _
    have hz : z = 0 := by
      funext j
      by_contra hj
      have hpos : 0 < #{j : N | z j ≠ 0} :=
        Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
      omega
    rw [hz]
    exact zero_mem_conicHull _
  | succ k ih =>
    intro z hcard hz hMz
    by_cases hz0 : z = 0
    · rw [hz0]; exact zero_mem_conicHull _
    obtain ⟨j₀, hj₀ne⟩ := Function.ne_iff.mp hz0
    have hj₀pos : 0 < z j₀ := lt_of_le_of_ne (hz j₀) (Ne.symm hj₀ne)
    by_cases huniq : ∀ w : N → ℝ, (∀ j, z j = 0 → w j = 0) →
        M.map (Int.cast : ℤ → ℝ) *ᵥ w = 0 → w j₀ = 0 → w = 0
    · -- 1-dimensional ray: solve restricted integer system using BasicSolution
      let S : Type _ := {j : N // z j ≠ 0}
      let j₀S : S := ⟨j₀, hj₀ne⟩
      let M' : Matrix (m ⊕ Unit) S ℤ := Matrix.of fun r j ↦
        match r with
        | .inl i => M i j.1
        | .inr _ => if j.1 = j₀ then 1 else 0
      let b' : m ⊕ Unit → ℤ := Sum.elim 0 fun _ ↦ 1
      let B : ℕ := (Finset.univ.sup fun p : m × N ↦ (M p.1 p.2).natAbs) + 1
      have hB1 : (1 : ℤ) ≤ (B : ℤ) := by omega
      have hB0 : (0 : ℤ) ≤ (B : ℤ) := by omega
      have hM' : ∀ r j, |M' r j| ≤ (B : ℤ) := by
        intro r j
        cases r with
        | inl i =>
          have hle : (M i j.1).natAbs ≤
              Finset.univ.sup fun p : m × N ↦ (M p.1 p.2).natAbs :=
            Finset.le_sup (f := fun p : m × N ↦ (M p.1 p.2).natAbs)
              (Finset.mem_univ (i, j.1))
          have h1 : |M i j.1| = ((M i j.1).natAbs : ℤ) := Int.abs_eq_natAbs _
          simp only [M', Matrix.of_apply, h1]
          omega
        | inr _ =>
          simp only [M', Matrix.of_apply]
          by_cases h : j.1 = j₀
          · simpa [h] using hB1
          · simp [h]
      have hb' : ∀ r, |b' r| ≤ (B : ℤ) := by
        intro r
        cases r with
        | inl i => simp [b']
        | inr _ => simpa [b'] using hB1
      let zS : S → ℝ := fun j ↦ (z j₀)⁻¹ * z j.1
      have hzS_nonneg : 0 ≤ zS := fun j ↦ mul_nonneg (inv_nonneg.mpr hj₀pos.le) (hz j.1)
      have hM'zS : M'.map (Int.cast : ℤ → ℝ) *ᵥ zS = fun r ↦ (b' r : ℝ) := by
        funext r
        cases r with
        | inl i =>
          have hi : (M.map (Int.cast : ℤ → ℝ) *ᵥ z) i = 0 := congrFun hMz i
          simp only [M', b', Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
            Sum.elim_inl, Pi.zero_apply, Int.cast_zero, zS]
          have hsum : ∑ j : S, (M i j.1 : ℝ) * ((z j₀)⁻¹ * z j.1) =
              (z j₀)⁻¹ * ∑ j : N, (M i j : ℝ) * z j := by
            rw [Finset.mul_sum]
            have h1 : ∑ j : S, (M i j.1 : ℝ) * ((z j₀)⁻¹ * z j.1) =
                ∑ j ∈ Finset.univ.filter (fun j : N ↦ z j ≠ 0),
                  (z j₀)⁻¹ * ((M i j : ℝ) * z j) := by
              refine Finset.sum_bij (fun j _ ↦ j.1) ?_ ?_ ?_ ?_
              · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
              · intro a _ b _ h; exact Subtype.ext h
              · intro j hj
                exact ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩
              · intro j _; ring
            rw [h1]
            refine Finset.sum_subset (Finset.filter_subset _ _) ?_
            intro j _ hjf
            have hzj : z j = 0 := by simpa using hjf
            simp [hzj]
          rw [hsum]
          have : ∑ j : N, (M i j : ℝ) * z j = 0 := hi
          rw [this, mul_zero]
        | inr _ =>
          simp only [M', b', Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
            Sum.elim_inr, Int.cast_one, zS]
          have hsingle : ∀ j : S,
              ((if j.1 = j₀ then (1 : ℤ) else 0 : ℤ) : ℝ) * ((z j₀)⁻¹ * z j.1) =
                if j = j₀S then 1 else 0 := by
            intro j
            by_cases hj : j = j₀S
            · subst hj
              simp [j₀S, inv_mul_cancel₀ hj₀ne]
            · have hne : j.1 ≠ j₀ := fun h ↦ hj (Subtype.ext h)
              simp [hj, hne]
          simp_rw [hsingle]
          simp
      obtain ⟨d, pS, hdpos, hpS_nonneg, hMpS, -, -⟩ :=
        Matrix.exists_int_nonneg_mulVec_eq hM' hb' hzS_nonneg hM'zS
      let p : N → ℤ := fun j ↦ if h : z j ≠ 0 then pS ⟨j, h⟩ else 0
      have hp_nonneg : 0 ≤ p := by
        intro j
        simp only [p]
        split_ifs with hj
        · exact hpS_nonneg ⟨j, hj⟩
        · rfl
      have hp_supp : ∀ j, z j = 0 → p j = 0 := by
        intro j hj
        simp [p, hj]
      have hp_ker : M *ᵥ p = 0 := by
        funext i
        have hi := congrFun hMpS (.inl i)
        simp only [M', b', Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inl,
          Pi.smul_apply, Pi.zero_apply, smul_zero] at hi
        change ∑ j : N, M i j * p j = 0
        have h1 : ∑ j : S, M i j.1 * pS j =
            ∑ j ∈ Finset.univ.filter (fun j : N ↦ z j ≠ 0), M i j * p j := by
          refine Finset.sum_bij (fun j _ ↦ j.1) ?_ ?_ ?_ ?_
          · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
          · intro a _ b _ h; exact Subtype.ext h
          · intro j hj
            exact ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩
          · intro j _
            simp only [p]
            split_ifs with h'
            · rfl
            · exact absurd j.2 h'
        have h2 : ∑ j ∈ Finset.univ.filter (fun j : N ↦ z j ≠ 0), M i j * p j =
            ∑ j : N, M i j * p j := by
          refine Finset.sum_subset (Finset.filter_subset _ _) ?_
          intro j _ hjf
          have hzj : z j = 0 := by simpa using hjf
          simp [hp_supp j hzj]
        linarith
      have hp_j0 : p j₀ = d := by
        have h1 := congrFun hMpS (.inr ())
        simp only [M', b', Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inr,
          Pi.smul_apply, smul_eq_mul, mul_one] at h1
        have hsum : ∑ j : S, (if j.1 = j₀ then (1 : ℤ) else 0) * pS j = pS j₀S := by
          have hsingle : ∀ j : S,
              (if j.1 = j₀ then (1 : ℤ) else 0) * pS j = if j = j₀S then pS j else 0 := by
            intro j
            by_cases hj : j = j₀S
            · subst hj; simp [j₀S]
            · have hne : j.1 ≠ j₀ := fun h ↦ hj (Subtype.ext h)
              simp [hj, hne]
          simp_rw [hsingle]
          simp
        rw [hsum] at h1
        simp only [p]
        split_ifs with h'
        · exact h1
        · exact absurd hj₀ne h'
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
      have hz_eq : z = (z j₀ / (d : ℝ)) • intToReal p := by
        let w : N → ℝ := z - (z j₀ / (d : ℝ)) • intToReal p
        have hw0 : w = 0 := by
          apply huniq w
          · intro j hzj
            simp [w, hzj, hp_supp j hzj]
          · have hMpR : M.map (Int.cast : ℤ → ℝ) *ᵥ intToReal p = 0 := by
              funext i
              have := congrFun hp_ker i
              have hcast : ((∑ j : N, M i j * p j : ℤ) : ℝ) = 0 := by
                exact_mod_cast this
              simpa [Matrix.mulVec, dotProduct, intToReal_apply] using hcast
            simp [w, Matrix.mulVec_sub, Matrix.mulVec_smul, hMz, hMpR]
          · simp [w, hp_j0, div_mul_cancel₀ _ hdR]
        exact sub_eq_zero.mp hw0
      rw [hz_eq]
      exact conicHull_smul_mem (div_nonneg hj₀pos.le (by exact_mod_cast hdpos.le))
        (subset_conicHull _ ⟨p, ⟨hp_nonneg, hp_ker⟩, rfl⟩)
    · -- Kernel restricted to supp(z) has dimension ≥ 2: split into smaller supports
      push Not at huniq
      obtain ⟨w₀, hw₀s, hw₀M, hw₀j₀, hw₀ne⟩ := huniq
      obtain ⟨j₁, hj₁ne⟩ := Function.ne_iff.mp hw₀ne
      obtain ⟨w, hws, hwM, hwj₀, j_pos, hwpos⟩ :
          ∃ w : N → ℝ, (∀ j, z j = 0 → w j = 0) ∧ M.map (Int.cast : ℤ → ℝ) *ᵥ w = 0 ∧
            w j₀ = 0 ∧ ∃ j, 0 < w j := by
        rcases lt_or_gt_of_ne hj₁ne with h | h
        · exact ⟨-w₀, fun j hj ↦ by simp [hw₀s j hj], by simp [Matrix.mulVec_neg, hw₀M],
            by simp [hw₀j₀], j₁, neg_pos.mpr h⟩
        · exact ⟨w₀, hw₀s, hw₀M, hw₀j₀, j₁, h⟩
      have hpos_ne : ({j : N | 0 < w j} : Finset N).Nonempty := ⟨j_pos, by simp [hwpos]⟩
      obtain ⟨j₁, hj₁mem, hj₁min⟩ :=
        Finset.exists_min_image ({j : N | 0 < w j} : Finset N) (fun j ↦ z j / w j) hpos_ne
      have hwj₁ : 0 < w j₁ := by simpa using hj₁mem
      have hzj₁_ne : z j₁ ≠ 0 := fun h ↦ hwj₁.ne' (hws j₁ h)
      have hzj₁_pos : 0 < z j₁ := lt_of_le_of_ne (hz j₁) (Ne.symm hzj₁_ne)
      set t₁ : ℝ := z j₁ / w j₁
      have ht₁_pos : 0 < t₁ := div_pos hzj₁_pos hwj₁
      set z₁ : N → ℝ := z - t₁ • w
      have hz₁_nonneg : 0 ≤ z₁ := by
        intro j
        simp only [z₁, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_nonneg]
        rcases le_or_gt (w j) 0 with h | h
        · exact (mul_nonpos_of_nonneg_of_nonpos ht₁_pos.le h).trans (hz j)
        · exact (le_div_iff₀ h).mp (hj₁min j (by simp [h]))
      have hz₁M : M.map (Int.cast : ℤ → ℝ) *ᵥ z₁ = 0 := by
        simp [z₁, Matrix.mulVec_sub, Matrix.mulVec_smul, hMz, hwM]
      have hz₁_lt : #{j : N | z₁ j ≠ 0} < #{j : N | z j ≠ 0} := by
        refine Finset.card_lt_card ?_
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun j hj ↦ ?_, fun heq ↦ ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          intro hzj
          exact hj (by simp [z₁, hzj, hws j hzj])
        · have hmem : j₁ ∈ ({j : N | z j ≠ 0} : Finset N) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzj₁_ne⟩
          rw [← heq] at hmem
          have hzero : z₁ j₁ = 0 := by
            simp [z₁, t₁, div_mul_cancel₀ _ hwj₁.ne']
          exact (Finset.mem_filter.mp hmem).2 hzero
      have hz₁_mem : z₁ ∈ conicHull (intToReal '' {p : N → ℤ | 0 ≤ p ∧ M *ᵥ p = 0}) :=
        ih z₁ (by omega) hz₁_nonneg hz₁M
      by_cases hw_nonneg : ∀ j, 0 ≤ w j
      · have hw_lt : #{j : N | w j ≠ 0} < #{j : N | z j ≠ 0} := by
          refine Finset.card_lt_card ?_
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun j hj ↦ ?_, fun heq ↦ ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            intro hzj; exact hj (hws j hzj)
          · have hmem : j₀ ∈ ({j : N | z j ≠ 0} : Finset N) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀ne⟩
            rw [← heq] at hmem
            exact (Finset.mem_filter.mp hmem).2 hwj₀
        have hw_mem : w ∈ conicHull (intToReal '' {p : N → ℤ | 0 ≤ p ∧ M *ᵥ p = 0}) :=
          ih w (by omega) hw_nonneg hwM
        have hz_eq : z = z₁ + t₁ • w := by simp [z₁]
        rw [hz_eq]
        exact conicHull_add_mem hz₁_mem (conicHull_smul_mem ht₁_pos.le hw_mem)
      · push Not at hw_nonneg
        obtain ⟨j_neg, hwneg⟩ := hw_nonneg
        have hneg_ne : ({j : N | w j < 0} : Finset N).Nonempty := ⟨j_neg, by simp [hwneg]⟩
        obtain ⟨j₂, hj₂mem, hj₂min⟩ :=
          Finset.exists_min_image ({j : N | w j < 0} : Finset N) (fun j ↦ z j / (-w j)) hneg_ne
        have hwj₂ : w j₂ < 0 := by simpa using hj₂mem
        have hzj₂_ne : z j₂ ≠ 0 := fun h ↦ hwj₂.ne (hws j₂ h)
        have hzj₂_pos : 0 < z j₂ := lt_of_le_of_ne (hz j₂) (Ne.symm hzj₂_ne)
        set t₂ : ℝ := z j₂ / (-w j₂)
        have ht₂_pos : 0 < t₂ := div_pos hzj₂_pos (neg_pos.mpr hwj₂)
        set z₂ : N → ℝ := z + t₂ • w
        have hz₂_nonneg : 0 ≤ z₂ := by
          intro j
          simp only [z₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          rcases le_or_gt 0 (w j) with h | h
          · exact add_nonneg (hz j) (mul_nonneg ht₂_pos.le h)
          · have hle : t₂ ≤ z j / (-w j) := hj₂min j (by simp [h])
            have hmul : t₂ * (-w j) ≤ z j := (le_div_iff₀ (neg_pos.mpr h)).mp hle
            linarith
        have hz₂M : M.map (Int.cast : ℤ → ℝ) *ᵥ z₂ = 0 := by
          simp [z₂, Matrix.mulVec_add, Matrix.mulVec_smul, hMz, hwM]
        have hz₂_lt : #{j : N | z₂ j ≠ 0} < #{j : N | z j ≠ 0} := by
          refine Finset.card_lt_card ?_
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun j hj ↦ ?_, fun heq ↦ ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            intro hzj
            exact hj (by simp [z₂, hzj, hws j hzj])
          · have hmem : j₂ ∈ ({j : N | z j ≠ 0} : Finset N) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzj₂_ne⟩
            rw [← heq] at hmem
            have hzero : z₂ j₂ = 0 := by
              simp only [z₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, t₂]
              have hneg_ne : -w j₂ ≠ 0 := (neg_pos.mpr hwj₂).ne'
              have : z j₂ / (-w j₂) * w j₂ = -z j₂ := by
                rw [div_mul_eq_mul_div, div_eq_iff hneg_ne]
                ring
              linarith
            exact (Finset.mem_filter.mp hmem).2 hzero
        have hz₂_mem : z₂ ∈ conicHull (intToReal '' {p : N → ℤ | 0 ≤ p ∧ M *ᵥ p = 0}) :=
          ih z₂ (by omega) hz₂_nonneg hz₂M
        have ht12_pos : 0 < t₁ + t₂ := add_pos ht₁_pos ht₂_pos
        have hz_eq : z = (t₂ / (t₁ + t₂)) • z₁ + (t₁ / (t₁ + t₂)) • z₂ := by
          funext j
          simp only [z₁, z₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          have h1 : t₂ / (t₁ + t₂) * (z j - t₁ * w j) + t₁ / (t₁ + t₂) * (z j + t₂ * w j) =
              (t₂ * (z j - t₁ * w j) + t₁ * (z j + t₂ * w j)) / (t₁ + t₂) := by ring
          rw [h1, eq_div_iff ht12_pos.ne']
          ring
        rw [hz_eq]
        exact conicHull_add_mem
          (conicHull_smul_mem (div_nonneg ht₂_pos.le ht12_pos.le) hz₁_mem)
          (conicHull_smul_mem (div_nonneg ht₁_pos.le ht12_pos.le) hz₂_mem)

/-- If `C = {x ≥ 0 | A *ᵥ x ≤ 0}` is a nonnegative rational polyhedral cone defined by an
integer matrix `A`, and `S ⊆ C ∩ ℤ^n` generates every integer point of `C` over `ℕ`, then
`S` forms a Hilbert basis of `C` over `ℝ` (including `conicHull (intToReal '' S) = C`). -/
theorem isHilbertBasisOf_nonneg_rationalCone {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℤ) (S : Set (n → ℤ))
    (hSC : intToReal '' S ⊆ {x : n → ℝ | 0 ≤ x ∧ A.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ 0})
    (hInt : ∀ z : n → ℤ, 0 ≤ z → A *ᵥ z ≤ 0 → IsIntConeComb S z) :
    IsHilbertBasisOf S {x : n → ℝ | 0 ≤ x ∧ A.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ 0} := by
  classical
  have : Fintype m := Fintype.ofFinite m
  set C : Set (n → ℝ) := {x | 0 ≤ x ∧ A.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ 0}
  have hC0 : (0 : n → ℝ) ∈ C := ⟨le_rfl, by simp⟩
  have hCadd : ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C := by
    rintro x ⟨hx0, hAx⟩ y ⟨hy0, hAy⟩
    exact ⟨add_nonneg hx0 hy0, by rw [Matrix.mulVec_add]; exact add_nonpos hAx hAy⟩
  have hCsmul : ∀ a : ℝ, 0 ≤ a → ∀ x ∈ C, a • x ∈ C := by
    rintro a ha x ⟨hx0, hAx⟩
    refine ⟨smul_nonneg ha hx0, ?_⟩
    rw [Matrix.mulVec_smul]
    intro i
    exact mul_nonpos_of_nonneg_of_nonpos ha (hAx i)
  rw [isHilbertBasisOf_iff]
  refine ⟨hSC, Set.Subset.antisymm (conicHull_subset_of_closed hSC hC0 hCadd hCsmul) ?_, ?_⟩
  · rintro x ⟨hx0, hAx⟩
    let M : Matrix m (n ⊕ m) ℤ := Matrix.fromCols A 1
    let z : n ⊕ m → ℝ := Sum.elim x (-(A.map (Int.cast : ℤ → ℝ) *ᵥ x))
    have hz0 : 0 ≤ z := by
      rintro (j | i)
      · exact hx0 j
      · exact neg_nonneg.mpr (hAx i)
    have hMz : M.map (Int.cast : ℤ → ℝ) *ᵥ z = 0 := by
      funext i
      have h1 : M.map (Int.cast : ℤ → ℝ) = Matrix.fromCols (A.map (Int.cast : ℤ → ℝ)) 1 := by
        ext r c
        cases c <;> simp [M, Matrix.one_apply]
      rw [h1]
      simp [z, Matrix.fromCols_mulVec]
    obtain ⟨t, ht, c, hc, hxeq⟩ := mem_conicHull_iff.mp (mem_conicHull_int_nonneg_kernel M hz0 hMz)
    have hx_sum : x = ∑ v ∈ t, c v • (fun j ↦ v (.inl j)) := by
      funext j
      have hj := congrFun hxeq (.inl j)
      simpa [z, Finset.sum_apply] using hj
    rw [hx_sum]
    refine conicHull_sum_mem t _ fun v hv ↦ ?_
    refine conicHull_smul_mem (hc v hv) ?_
    obtain ⟨p, ⟨hp0, hMp⟩, rfl⟩ := ht hv
    let p_x : n → ℤ := fun j ↦ p (.inl j)
    have hpx0 : 0 ≤ p_x := fun j ↦ hp0 (.inl j)
    have hApx : A *ᵥ p_x ≤ 0 := by
      intro i
      have hi := congrFun hMp i
      have hsplit : (M *ᵥ p) i = (A *ᵥ p_x) i + p (.inr i) := by
        have hcomp : p ∘ Sum.inl = p_x := rfl
        rw [← hcomp]
        simp [M, Matrix.fromCols_mulVec, Matrix.one_mulVec]
      have hpi : 0 ≤ p (.inr i) := hp0 (.inr i)
      linarith
    have hmem := intToReal_mem_conicHull_of_isIntConeComb (hInt p_x hpx0 hApx)
    exact hmem
  · intro z hzC
    have hz0 : 0 ≤ z := fun j ↦ by
      have hj : (0 : ℝ) ≤ (z j : ℝ) := hzC.1 j
      exact_mod_cast hj
    have hAz : A *ᵥ z ≤ 0 := by
      intro i
      have hi : (A.map (Int.cast : ℤ → ℝ) *ᵥ intToReal z) i ≤ 0 := hzC.2 i
      have hcast : ((A *ᵥ z) i : ℝ) = (A.map (Int.cast : ℤ → ℝ) *ᵥ intToReal z) i := by
        simp [Matrix.mulVec, dotProduct, intToReal_apply]
      have hle : ((A *ᵥ z) i : ℝ) ≤ 0 := hcast ▸ hi
      exact_mod_cast hle
    exact hInt z hz0 hAz

/-! ### Hyperplane Slice, Convex Hull, Binary Polytopes, and IDP -/

/-- If a linear functional `L` evaluates to `1` on every element of `S`, then
`conicHull S ∩ {x | L x = 1} = convexHull ℝ S`. -/
theorem conicHull_inter_hyperplane_eq_convexHull {ι : Type*} (S : Set (ι → ℝ))
    (L : (ι → ℝ) →ₗ[ℝ] ℝ) (hL : ∀ v ∈ S, L v = 1) :
    {x ∈ conicHull S | L x = 1} = convexHull ℝ S := by
  classical
  ext x
  constructor
  · rintro ⟨hx, hxL⟩
    obtain ⟨s, hs, c, hc, rfl⟩ := mem_conicHull_iff.mp hx
    have hsum : ∑ v ∈ s, c v = 1 := by
      rw [map_sum] at hxL
      have h1 : ∑ v ∈ s, L (c v • v) = ∑ v ∈ s, c v := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        rw [map_smul, smul_eq_mul, hL v (hs hv), mul_one]
      linarith
    have hcm : s.centerMass c id = ∑ v ∈ s, c v • v := by
      simp [Finset.centerMass, hsum]
    rw [← hcm]
    exact s.centerMass_mem_convexHull hc (by linarith) fun v hv ↦ hs hv
  · intro hx
    rw [_root_.convexHull_eq] at hx
    obtain ⟨ι', t, w, z, hw0, hw1, hz, rfl⟩ := hx
    simp only [Finset.centerMass, hw1, inv_one, one_smul]
    refine ⟨?_, ?_⟩
    · refine conicHull_sum_mem t (fun i ↦ w i • z i) fun i hi ↦ ?_
      exact conicHull_smul_mem (hw0 i hi) (subset_conicHull S (hz i hi))
    · rw [map_sum]
      calc ∑ i ∈ t, L (w i • z i)
          = ∑ i ∈ t, w i := Finset.sum_congr rfl fun i hi ↦ by
              rw [map_smul, smul_eq_mul, hL _ (hz i hi), mul_one]
        _ = 1 := hw1

/-- Every point of the convex hull of a set of binary vectors lies in `[0, 1]^ι`,
and its extreme points are precisely `S`. -/
theorem extremePoints_convexHull_binary {ι : Type*} {S : Set (ι → ℝ)}
    (hbin : ∀ v ∈ S, IsBinaryVec v) :
    (convexHull ℝ S).extremePoints ℝ = S := by
  ext x
  constructor
  · intro hx
    exact extremePoints_convexHull_subset hx
  · intro hxS
    rw [mem_extremePoints_iff_left]
    refine ⟨subset_convexHull ℝ S hxS, ?_⟩
    intro a ha b hb hxab
    have hbox : ∀ y ∈ convexHull ℝ S, ∀ i, 0 ≤ y i ∧ y i ≤ 1 := by
      intro y hy i
      rw [_root_.convexHull_eq] at hy
      obtain ⟨ι', t, w, z, hw0, hw1, hz, rfl⟩ := hy
      have hcm : (t.centerMass w z) i = ∑ j ∈ t, w j * z j i := by
        simp [Finset.centerMass, hw1]
      rw [hcm]
      constructor
      · refine Finset.sum_nonneg fun j hj ↦ mul_nonneg (hw0 j hj) ?_
        rcases (isBinaryVec_iff.mp (hbin (z j) (hz j hj))) i with h0 | h1 <;> linarith
      · calc ∑ j ∈ t, w j * z j i
            ≤ ∑ j ∈ t, w j * 1 := Finset.sum_le_sum fun j hj ↦
              mul_le_mul_of_nonneg_left
                (by rcases (isBinaryVec_iff.mp (hbin (z j) (hz j hj))) i with h0 | h1 <;> linarith)
                (hw0 j hj)
          _ = 1 := by simp [hw1]
    obtain ⟨u, v, hu, hv, huv, hcomb⟩ := hxab
    funext i
    have hai := hbox a ha i
    have hbi := hbox b hb i
    have hci : u * a i + v * b i = x i := by
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hcomb i
    rcases (isBinaryVec_iff.mp (hbin x hxS)) i with h0 | h1 <;> nlinarith

theorem isBinaryPolytope_convexHull_of_binary {ι : Type*} [Finite ι] {S : Set (ι → ℝ)}
    (hbin : ∀ v ∈ S, IsBinaryVec v) :
    IsBinaryPolytope (convexHull ℝ S) := by
  have := Fintype.ofFinite ι
  rw [isBinaryPolytope_iff]
  refine ⟨?_, ?_⟩
  · rw [Metric.isBounded_iff_subset_closedBall (0 : ι → ℝ)]
    refine ⟨1, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_pi_le_iff (by norm_num)]
    intro i
    rw [_root_.convexHull_eq] at hx
    obtain ⟨ι', t, w, z, hw0, hw1, hz, rfl⟩ := hx
    have hcm : (t.centerMass w z) i = ∑ j ∈ t, w j * z j i := by
      simp [Finset.centerMass, hw1]
    rw [Pi.zero_apply, Real.dist_eq, sub_zero, hcm]
    have h0 : 0 ≤ ∑ j ∈ t, w j * z j i := Finset.sum_nonneg fun j hj ↦
      mul_nonneg (hw0 j hj)
        (by rcases (isBinaryVec_iff.mp (hbin _ (hz j hj))) i with h | h <;> linarith)
    have h1 : ∑ j ∈ t, w j * z j i ≤ 1 := by
      calc ∑ j ∈ t, w j * z j i
          ≤ ∑ j ∈ t, w j * 1 := Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_left
              (by rcases (isBinaryVec_iff.mp (hbin _ (hz j hj))) i with h | h <;> linarith)
              (hw0 j hj)
        _ = 1 := by simp [hw1]
    rw [abs_of_nonneg h0]
    exact h1
  · intro x hx
    rw [extremePoints_convexHull_binary hbin] at hx
    exact hbin x hx

/-- A set containing an unbounded ray `{x₀ + t • r | t ≥ 0}` with `r ≠ 0` is not a
binary polytope. -/
theorem not_isBinaryPolytope_of_ray {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    {x₀ r : ι → ℝ} (hr : r ≠ 0) (hray : ∀ t : ℝ, 0 ≤ t → x₀ + t • r ∈ P) :
    ¬ IsBinaryPolytope P := by
  have := Fintype.ofFinite ι
  intro hbin
  obtain ⟨hbdd, _⟩ := isBinaryPolytope_iff.mp hbin
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ι → ℝ)).mp hbdd
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hr
  have hri : 0 < |r i| := abs_pos.mpr hi
  let t : ℝ := (|x₀ i| + max R 0 + 1) / |r i|
  have ht : 0 ≤ t := div_nonneg (by positivity) hri.le
  have hmem := hR (hray t ht)
  rw [Metric.mem_closedBall] at hmem
  have hi_le : |(x₀ + t • r) i| ≤ R := by
    have hdist : dist ((x₀ + t • r) i) (0 : ℝ) ≤ R :=
      (dist_le_pi_dist (x₀ + t • r) 0 i).trans hmem
    simpa [Real.dist_eq] using hdist
  have htri : t * |r i| - |x₀ i| ≤ |x₀ i + t * r i| := by
    have := abs_sub_abs_le_abs_sub (t * r i) (-x₀ i)
    rw [sub_neg_eq_add, abs_neg, abs_mul, abs_of_nonneg ht, add_comm] at this
    exact this
  have hcancel : t * |r i| = |x₀ i| + max R 0 + 1 := div_mul_cancel₀ _ hri.ne'
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi_le
  have hmax : R ≤ max R 0 := le_max_left R 0
  linarith

private theorem exists_fin_sum_of_finset_nsmul {ι : Type*} (S : Set (ι → ℤ)) :
    ∀ (s : Finset (ι → ℤ)), (s : Set (ι → ℤ)) ⊆ S →
      ∀ (lam : (ι → ℤ) → ℕ),
        ∃ f : Fin (∑ v ∈ s, lam v) → (ι → ℤ),
          (∀ i, f i ∈ S) ∧ ∑ v ∈ s, (lam v : ℤ) • v = ∑ i, f i := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ lam
    refine ⟨fun i ↦ (Fin.cast (by simp) i).elim0, fun i ↦ (Fin.cast (by simp) i).elim0, ?_⟩
    rw [Finset.sum_empty]
    have : IsEmpty (Fin (∑ v ∈ (∅ : Finset (ι → ℤ)), lam v)) := by
      simp only [Finset.sum_empty]
      infer_instance
    exact (Fintype.sum_empty _).symm
  | insert v s hv ih =>
    intro hs lam
    obtain ⟨f₀, hf₀S, hf₀sum⟩ :=
      ih (fun w hw ↦ hs (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hw))) lam
    let n₁ := lam v
    let n₂ := ∑ w ∈ s, lam w
    have hcard : ∑ w ∈ insert v s, lam w = n₁ + n₂ := Finset.sum_insert hv
    let e : Fin (∑ w ∈ insert v s, lam w) ≃ Fin n₁ ⊕ Fin n₂ :=
      (finCongr hcard).trans finSumFinEquiv.symm
    let f : Fin (∑ w ∈ insert v s, lam w) → (ι → ℤ) :=
      fun i ↦ Sum.elim (fun _ ↦ v) f₀ (e i)
    refine ⟨f, ?_, ?_⟩
    · intro i
      dsimp only [f]
      cases h : e i with
      | inl _ => exact hs (Finset.mem_coe.mpr (Finset.mem_insert_self v s))
      | inr j => exact hf₀S j
    · rw [Finset.sum_insert hv, hf₀sum]
      have hre : ∑ i : Fin (∑ w ∈ insert v s, lam w), f i =
          ∑ x : Fin n₁ ⊕ Fin n₂, Sum.elim (fun _ ↦ v) f₀ x :=
        Fintype.sum_equiv e f (Sum.elim (fun _ ↦ v) f₀) fun _ ↦ rfl
      rw [hre, Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      funext j
      simp [n₁, n₂]

/-- If `S ⊆ ℤ^ι` is a Hilbert basis of `C` and `L = 1` on `S`, then `conv(S)` has IDP. -/
theorem hasIDP_convexHull_of_hilbertBasis {ι : Type*} {S : Set (ι → ℤ)} {C : Set (ι → ℝ)}
    (hHB : IsHilbertBasisOf S C) (L : (ι → ℝ) →ₗ[ℝ] ℝ) (hL : ∀ v ∈ S, L (intToReal v) = 1) :
    HasIDP (convexHull ℝ (intToReal '' S)) := by
  classical
  rw [hasIDP_iff]
  intro k z hz
  obtain ⟨p, hp, hzp⟩ := hz
  obtain ⟨_, hC, hInt⟩ := isHilbertBasisOf_iff.mp hHB
  have hslice := conicHull_inter_hyperplane_eq_convexHull (intToReal '' S) L
    (by rintro _ ⟨v, hv, rfl⟩; exact hL v hv)
  rw [← hslice] at hp
  have hp_cone : p ∈ C := hC ▸ hp.1
  have hpL : L p = 1 := hp.2
  have hzC : intToReal z ∈ C := by
    rw [← hzp, ← hC]
    exact conicHull_smul_mem (Nat.cast_nonneg k) (hC.symm ▸ hp_cone)
  obtain ⟨s, hs, lam, hzsum⟩ := isIntConeComb_iff.mp (hInt z hzC)
  have hsum_lam : ∑ v ∈ s, lam v = k := by
    have hLz : L (intToReal z) = (k : ℝ) := by
      rw [← hzp, map_smul, smul_eq_mul, hpL, mul_one]
    have hLz2 : L (intToReal z) = ((∑ v ∈ s, lam v : ℕ) : ℝ) := by
      rw [hzsum, intToReal_sum, map_sum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [intToReal_smul, map_smul, smul_eq_mul, hL v (hs hv), mul_one]
      norm_cast
    exact_mod_cast hLz2.symm.trans hLz
  obtain ⟨f, hfS, hfsum⟩ := exists_fin_sum_of_finset_nsmul S s hs lam
  refine ⟨fun i ↦ f (i.cast hsum_lam.symm), ?_, ?_⟩
  · intro i
    exact subset_convexHull ℝ _ ⟨_, hfS _, rfl⟩
  · rw [hzsum, hfsum]
    exact Fintype.sum_equiv (finCongr hsum_lam) f (fun i ↦ f (i.cast hsum_lam.symm))
      fun _ ↦ by simp

/-- Every convex cone containing `0` has the integer decomposition property (IDP). -/
theorem hasIDP_cone {ι : Type*} {C : Set (ι → ℝ)} (h0 : (0 : ι → ℝ) ∈ C)
    (hsmul : ∀ a : ℝ, 0 ≤ a → ∀ x ∈ C, a • x ∈ C) : HasIDP C := by
  rw [hasIDP_iff]
  intro k z hz
  obtain ⟨p, hp, hzp⟩ := hz
  cases k with
  | zero =>
    have hz0 : z = 0 := intToReal_injective (by simpa using hzp.symm)
    exact ⟨Fin.elim0, fun i ↦ i.elim0, by simp [hz0]⟩
  | succ k =>
    have hzC : intToReal z ∈ C := by
      rw [← hzp]
      exact hsmul _ (Nat.cast_nonneg _) p hp
    refine ⟨fun i ↦ if i.val = 0 then z else 0, ?_, ?_⟩
    · intro i
      by_cases hi : i.val = 0
      · simp [hi, hzC]
      · simp [hi, h0]
    · rw [Fin.sum_univ_succ]
      simp

/-! ### Affine Dimension and Facet Lower Bound -/

theorem affineIndependent_of_linearIndependent {ι κ : Type*} {f : κ → (ι → ℝ)}
    (h : LinearIndependent ℝ f) : AffineIndependent ℝ f := by
  rw [affineIndependent_iff]
  intro s w hw hsum
  exact linearIndependent_iff'.mp h s w (by simpa [Finset.weightedVSubOfPoint_apply] using hsum)

theorem hasAffIndepCard_zero {ι : Type*} (S : Set (ι → ℝ)) : HasAffIndepCard S 0 :=
  hasAffIndepCard_iff.mpr
    ⟨Fin.elim0, fun i ↦ i.elim0, affineIndependent_of_subsingleton ℝ Fin.elim0⟩

theorem hasAffIndepCard_le_card_add_one {ι : Type*} [Fintype ι] {S : Set (ι → ℝ)} {k : ℕ}
    (h : HasAffIndepCard S k) : k ≤ Fintype.card ι + 1 := by
  obtain ⟨f, _, hf⟩ := hasAffIndepCard_iff.mp h
  cases k with
  | zero => omega
  | succ m =>
    have hli := (affineIndependent_iff_linearIndependent_vsub ℝ f (0 : Fin (m + 1))).mp hf
    let e : Fin m ↪ {i : Fin (m + 1) // i ≠ 0} :=
      ⟨fun j ↦ ⟨j.succ, Fin.succ_ne_zero j⟩, fun a b hab ↦
        Fin.succ_injective _ (congrArg Subtype.val hab)⟩
    have hcomp : LinearIndependent ℝ (fun j : Fin m ↦ f j.succ - f 0) :=
      hli.comp e e.injective
    have hcard := hcomp.fintype_card_le_finrank
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Module.finrank_self, smul_eq_mul, mul_one, Fintype.card_fin] at hcard
    omega

theorem bddAbove_hasAffIndepCard {ι : Type*} [Finite ι] (S : Set (ι → ℝ)) :
    BddAbove {k : ℕ | HasAffIndepCard S k} := by
  have : Fintype ι := Fintype.ofFinite ι
  exact ⟨Fintype.card ι + 1, fun _ hk ↦ hasAffIndepCard_le_card_add_one hk⟩

theorem affineDim_le_of_forall {ι : Type*} {S : Set (ι → ℝ)} {m : ℕ}
    (h : ∀ k, HasAffIndepCard S k → k ≤ m) : affineDim S ≤ (m : ℤ) - 1 := by
  rw [affineDim_eq]
  have hle : sSup {k : ℕ | HasAffIndepCard S k} ≤ m :=
    csSup_le ⟨0, hasAffIndepCard_zero S⟩ h
  omega

theorem le_affineDim_of_hasAffIndepCard {ι : Type*} [Finite ι] {S : Set (ι → ℝ)} {k : ℕ}
    (h : HasAffIndepCard S k) : (k : ℤ) - 1 ≤ affineDim S := by
  rw [affineDim_eq]
  have hle : k ≤ sSup {k : ℕ | HasAffIndepCard S k} :=
    le_csSup (bddAbove_hasAffIndepCard S) h
  omega

theorem exists_hasAffIndepCard_eq_sSup {ι : Type*} [Finite ι] (S : Set (ι → ℝ)) :
    HasAffIndepCard S (sSup {k : ℕ | HasAffIndepCard S k}) :=
  Nat.sSup_mem ⟨0, hasAffIndepCard_zero S⟩ (bddAbove_hasAffIndepCard S)

/-- If `S ⊆ {x | Φ x = c}` for a surjective linear map `Φ : (ι → ℝ) →ₗ[ℝ] (Fin r → ℝ)`,
then every affinely independent subset of `S` has cardinality at most `|ι| + 1 - r`. -/
theorem hasAffIndepCard_le_of_surjective_eq {ι : Type*} [Fintype ι] {r : ℕ}
    (Φ : (ι → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (hsurj : Function.Surjective Φ) (c : Fin r → ℝ)
    {S : Set (ι → ℝ)} (hS : ∀ x ∈ S, Φ x = c) {k : ℕ} (hk : HasAffIndepCard S k) :
    k + r ≤ Fintype.card ι + 1 := by
  obtain ⟨f, hfS, hf⟩ := hasAffIndepCard_iff.mp hk
  cases k with
  | zero =>
    have hfr := LinearMap.finrank_range_add_finrank_ker Φ
    have hrange : Module.finrank ℝ (LinearMap.range Φ) = r := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]
    have hdom : Module.finrank ℝ (ι → ℝ) = Fintype.card ι := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
        Module.finrank_self, smul_eq_mul, mul_one]
    omega
  | succ m =>
    have hli := (affineIndependent_iff_linearIndependent_vsub ℝ f (0 : Fin (m + 1))).mp hf
    have hmem_ker : ∀ j : Fin m, f j.succ - f 0 ∈ LinearMap.ker Φ := by
      intro j
      rw [LinearMap.mem_ker, map_sub, hS _ (hfS _), hS _ (hfS _), sub_self]
    let g : Fin m → LinearMap.ker Φ := fun j ↦ ⟨f j.succ - f 0, hmem_ker j⟩
    have hg_li : LinearIndependent ℝ g := by
      let e : Fin m ↪ {i : Fin (m + 1) // i ≠ 0} :=
        ⟨fun j ↦ ⟨j.succ, Fin.succ_ne_zero j⟩, fun a b hab ↦
          Fin.succ_injective _ (congrArg Subtype.val hab)⟩
      have hcomp : LinearIndependent ℝ (fun j : Fin m ↦ f j.succ - f 0) :=
        hli.comp e e.injective
      exact LinearIndependent.of_comp (LinearMap.ker Φ).subtype hcomp
    have hm_le : m ≤ Module.finrank ℝ (LinearMap.ker Φ) := by
      simpa [Fintype.card_fin] using hg_li.fintype_card_le_finrank
    have hfr := LinearMap.finrank_range_add_finrank_ker Φ
    have hrange : Module.finrank ℝ (LinearMap.range Φ) = r := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]
    have hdom : Module.finrank ℝ (ι → ℝ) = Fintype.card ι := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
        Module.finrank_self, smul_eq_mul, mul_one]
    omega

/-- Appending a point strictly outside a hyperplane `{x | a ⬝ᵥ x = α}` to an affinely
independent family inside `{x | a ⬝ᵥ x = α}` preserves affine independence. -/
theorem affineIndependent_snoc_of_dotProduct_lt {ι : Type*} [Fintype ι] {k : ℕ}
    {f : Fin k → (ι → ℝ)} (hf : AffineIndependent ℝ f) {a : ι → ℝ} {α : ℝ}
    (hfa : ∀ i, a ⬝ᵥ f i = α) {y : ι → ℝ} (hy : a ⬝ᵥ y < α) :
    AffineIndependent ℝ (Fin.snoc (α := fun _ ↦ ι → ℝ) f y) := by
  let g : Fin (k + 1) → (ι → ℝ) := Fin.snoc (α := fun _ ↦ ι → ℝ) f y
  change AffineIndependent ℝ g
  rw [affineIndependent_iff]
  intro s w hw hsum
  have hsum' : ∑ i ∈ s, w i • g i = 0 := by
    simpa [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero,
      Finset.weightedVSubOfPoint_apply] using hsum
  have hdot : a ⬝ᵥ (∑ i ∈ s, w i • g i) = 0 := by
    rw [hsum', dotProduct_zero]
  have hsum_expand : a ⬝ᵥ (∑ i ∈ s, w i • g i) =
      (∑ i ∈ s, w i) * α + (if Fin.last k ∈ s then w (Fin.last k) * (a ⬝ᵥ y - α) else 0) := by
    rw [dotProduct_sum]
    have hterm : ∀ i : Fin (k + 1),
        a ⬝ᵥ (w i • g i) =
          w i * α + if i = Fin.last k then w i * (a ⬝ᵥ y - α) else 0 := by
      intro i
      rw [dotProduct_smul, smul_eq_mul]
      refine Fin.lastCases ?_ ?_ i
      · simp only [g, Fin.snoc_last, ite_true]; ring
      · intro j
        simp only [g, Fin.snoc_castSucc, (Fin.castSucc_lt_last j).ne, ite_false, add_zero, hfa j]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq']
  rw [hsum_expand, hw, zero_mul, zero_add] at hdot
  have hw_last : Fin.last k ∈ s → w (Fin.last k) = 0 := by
    intro hmem
    simp only [hmem, ite_true] at hdot
    rcases mul_eq_zero.mp hdot with h0 | h0
    · exact h0
    · linarith
  let s' : Finset (Fin k) := Finset.univ.filter fun j ↦ j.castSucc ∈ s
  let w' : Fin k → ℝ := fun j ↦ w j.castSucc
  have hs'_sum : ∑ j ∈ s', w' j = 0 := by
    have hsplit : ∑ i ∈ s, w i = (∑ j ∈ s', w' j) +
        if Fin.last k ∈ s then w (Fin.last k) else 0 := by
      classical
      rw [← Finset.sum_filter_add_sum_filter_not s (fun i : Fin (k + 1) ↦ i ≠ Fin.last k)]
      congr 1
      · symm
        refine Finset.sum_bij (fun j _ ↦ j.castSucc) ?_ ?_ ?_ ?_
        · intro j hj
          exact Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hj).2, (Fin.castSucc_lt_last j).ne⟩
        · intro a _ b _ h; exact Fin.castSucc_injective k h
        · intro i hi
          obtain ⟨his, hine⟩ := Finset.mem_filter.mp hi
          refine ⟨i.castPred hine, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · simpa using his
          · simp
        · intro j _; rfl
      · by_cases hmem : Fin.last k ∈ s
        · have hfilt : s.filter (fun i : Fin (k + 1) ↦ ¬ i ≠ Fin.last k) = {Fin.last k} := by
            ext i
            simp only [Finset.mem_filter, not_not, Finset.mem_singleton]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hmem, h⟩⟩
          rw [hfilt, Finset.sum_singleton]
          simp [hmem]
        · have hfilt : s.filter (fun i : Fin (k + 1) ↦ ¬ i ≠ Fin.last k) = ∅ := by
            ext i
            simp only [Finset.mem_filter, not_not, Finset.notMem_empty, iff_false, not_and]
            intro his heq; exact hmem (heq ▸ his)
          rw [hfilt, Finset.sum_empty]
          simp [hmem]
    split_ifs at hsplit with hmem
    · rw [hw_last hmem, add_zero] at hsplit; linarith
    · rw [add_zero] at hsplit; linarith
  have hs'_vsum : ∑ j ∈ s', w' j • f j = 0 := by
    have hsplit : ∑ i ∈ s, w i • g i = (∑ j ∈ s', w' j • f j) +
        if Fin.last k ∈ s then w (Fin.last k) • y else 0 := by
      classical
      rw [← Finset.sum_filter_add_sum_filter_not s (fun i : Fin (k + 1) ↦ i ≠ Fin.last k)]
      congr 1
      · symm
        refine Finset.sum_bij (fun j _ ↦ j.castSucc) ?_ ?_ ?_ ?_
        · intro j hj
          exact Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hj).2, (Fin.castSucc_lt_last j).ne⟩
        · intro a _ b _ h; exact Fin.castSucc_injective k h
        · intro i hi
          obtain ⟨his, hine⟩ := Finset.mem_filter.mp hi
          refine ⟨i.castPred hine, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · simpa using his
          · simp
        · intro j _; simp [w', g]
      · by_cases hmem : Fin.last k ∈ s
        · have hfilt : s.filter (fun i : Fin (k + 1) ↦ ¬ i ≠ Fin.last k) = {Fin.last k} := by
            ext i
            simp only [Finset.mem_filter, not_not, Finset.mem_singleton]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hmem, h⟩⟩
          rw [hfilt, Finset.sum_singleton]
          simp [hmem, g]
        · have hfilt : s.filter (fun i : Fin (k + 1) ↦ ¬ i ≠ Fin.last k) = ∅ := by
            ext i
            simp only [Finset.mem_filter, not_not, Finset.notMem_empty, iff_false, not_and]
            intro his heq; exact hmem (heq ▸ his)
          rw [hfilt, Finset.sum_empty]
          simp [hmem]
    split_ifs at hsplit with hmem
    · rw [hw_last hmem, zero_smul, add_zero] at hsplit; exact hsplit.symm.trans hsum'
    · rw [add_zero] at hsplit; exact hsplit.symm.trans hsum'
  have hw'_zero := (affineIndependent_iff.mp hf) s' w' hs'_sum hs'_vsum
  intro i hi
  refine Fin.lastCases ?_ ?_ i hi
  · exact hw_last
  · intro j hj
    exact hw'_zero j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)

/-- Every linear inequality-and-equality system `{x | A *ᵥ x ≤ b ∧ E *ᵥ x = d}` describing a
polyhedron `P` has at least as many inequality rows as `P` has pairwise distinct nonempty
facets. -/
theorem card_inequalities_ge_of_distinct_facets {ι μ τ : Type*} [Fintype ι] [Fintype μ]
    [Finite τ] {A : Matrix μ ι ℝ} {b : μ → ℝ} {E : Matrix τ ι ℝ} {d : τ → ℝ}
    {P : Set (ι → ℝ)} (hP : P = {x | A *ᵥ x ≤ b ∧ E *ᵥ x = d})
    {m : ℕ} {a : Fin m → (ι → ℝ)} {α : Fin m → ℝ}
    (hfacet : ∀ j, IsFacetDefining P (a j) (α j))
    (hne : ∀ j, (P ∩ {x | a j ⬝ᵥ x = α j}).Nonempty)
    (hdist : Pairwise fun j k ↦ P ∩ {x | a j ⬝ᵥ x = α j} ≠ P ∩ {x | a k ⬝ᵥ x = α k}) :
    m ≤ Fintype.card μ := by
  classical
  have : Fintype τ := Fintype.ofFinite τ
  let A' : Matrix (μ ⊕ (τ ⊕ τ)) ι ℝ := Matrix.fromRows A (Matrix.fromRows E (-E))
  let b' : μ ⊕ (τ ⊕ τ) → ℝ := Sum.elim b (Sum.elim d (-d))
  have hP_iff : ∀ x, x ∈ P ↔ A' *ᵥ x ≤ b' := by
    intro x
    rw [hP, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hAx, hEx⟩ (i | k | k)
      · exact hAx i
      · simp [A', b', Matrix.fromRows_mulVec, hEx]
      · simp [A', b', Matrix.fromRows_mulVec, Matrix.neg_mulVec, hEx]
    · intro hx
      refine ⟨fun i ↦ hx (.inl i), funext fun k ↦ le_antisymm ?_ ?_⟩
      · simpa [A', b', Matrix.fromRows_mulVec] using hx (.inr (.inl k))
      · have hneg := hx (.inr (.inr k))
        simp only [A', b', Matrix.fromRows_mulVec, Matrix.neg_mulVec, Sum.elim_inr,
          Pi.neg_apply, neg_le_neg_iff] at hneg
        exact hneg
  have hex : ∀ j : Fin m, ∃ i : μ, P ∩ {x | a j ⬝ᵥ x = α j} = P ∩ {x | (A *ᵥ x) i = b i} := by
    intro j
    obtain ⟨hval_j, hdim_j⟩ := isFacetDefining_iff.mp (hfacet j)
    obtain ⟨_, hle_j⟩ := isValidInequality_iff.mp hval_j
    obtain ⟨x₀, hx₀P, hx₀eq⟩ := hne j
    have hPne : ∃ x, A' *ᵥ x ≤ b' := ⟨x₀, (hP_iff x₀).mp hx₀P⟩
    have hvalid : ∀ x, A' *ᵥ x ≤ b' → a j ⬝ᵥ x ≤ α j := fun x hx ↦
      hle_j x ((hP_iff x).mpr hx)
    obtain ⟨u, hu0, huA, hub⟩ := Matrix.exists_dual_le_of_forall_le A' b' (a j) (α j) hPne hvalid
    have hub_eq : u ⬝ᵥ b' = α j := by
      have hge : α j ≤ u ⬝ᵥ b' := by
        rw [← hx₀eq, ← huA, ← dotProduct_mulVec]
        exact dotProduct_le_dotProduct_of_nonneg_left ((hP_iff x₀).mp hx₀P) hu0
      exact le_antisymm hub hge
    have hslack : ∀ x ∈ P,
        α j - a j ⬝ᵥ x = ∑ i : μ, u (.inl i) * (b i - (A *ᵥ x) i) := by
      intro x hxP
      have hEx : E *ᵥ x = d := (hP ▸ hxP).2
      have h1 : α j - a j ⬝ᵥ x = u ⬝ᵥ (b' - A' *ᵥ x) := by
        rw [dotProduct_sub, hub_eq, ← huA, ← dotProduct_mulVec]
      rw [h1, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
      have h2 : ∑ k : τ, u (.inr (.inl k)) * (b' - A' *ᵥ x) (.inr (.inl k)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          simp [A', b', Matrix.fromRows_mulVec, hEx]
      have h3 : ∑ k : τ, u (.inr (.inr k)) * (b' - A' *ᵥ x) (.inr (.inr k)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          simp [A', b', Matrix.fromRows_mulVec, Matrix.neg_mulVec, hEx]
      rw [h2, h3, add_zero, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [A', b', Matrix.fromRows_mulVec]
    have hex_i : ∃ i : μ, 0 < u (.inl i) ∧ ∃ z ∈ P, (A *ᵥ z) i < b i := by
      by_contra hno
      push Not at hno
      have hall : ∀ x ∈ P, a j ⬝ᵥ x = α j := by
        intro x hxP
        have hsum0 : ∑ i : μ, u (.inl i) * (b i - (A *ᵥ x) i) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rcases eq_or_lt_of_le (hu0 (.inl i)) with hui | hui
          · simp [← hui]
          · have hge : b i ≤ (A *ᵥ x) i := hno i hui x hxP
            have hle : (A *ᵥ x) i ≤ b i := (hP ▸ hxP).1 i
            have heq : b i = (A *ᵥ x) i := le_antisymm hge hle
            simp [heq]
        linarith [hslack x hxP]
      have hF_eq : P ∩ {x | a j ⬝ᵥ x = α j} = P :=
        Set.inter_eq_left.mpr fun x hxP ↦ hall x hxP
      rw [hF_eq] at hdim_j
      omega
    obtain ⟨i, hui, z, hzP, hzi⟩ := hex_i
    refine ⟨i, Set.Subset.antisymm ?_ ?_⟩
    · rintro x ⟨hxP, hxeq⟩
      refine ⟨hxP, ?_⟩
      have hxeq' : a j ⬝ᵥ x = α j := hxeq
      have hsum0 : ∑ k : μ, u (.inl k) * (b k - (A *ᵥ x) k) = 0 := by
        linarith [hslack x hxP]
      have hnonneg : ∀ k ∈ (Finset.univ : Finset μ),
          0 ≤ u (.inl k) * (b k - (A *ᵥ x) k) := fun k _ ↦
        mul_nonneg (hu0 (.inl k)) (sub_nonneg.mpr ((hP ▸ hxP).1 k))
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 i (Finset.mem_univ i)
      rcases mul_eq_zero.mp hterm0 with h0 | h0
      · linarith
      · exact (sub_eq_zero.mp h0).symm
    · rintro y ⟨hyP, hyi⟩
      refine ⟨hyP, ?_⟩
      by_contra hyne
      have hylt : a j ⬝ᵥ y < α j := lt_of_le_of_ne (hle_j y hyP) hyne
      set F := P ∩ {x | a j ⬝ᵥ x = α j}
      set df : ℕ := sSup {k : ℕ | HasAffIndepCard F k}
      obtain ⟨f, hfF, hf_ind⟩ := hasAffIndepCard_iff.mp (exists_hasAffIndepCard_eq_sSup F)
      let f1 : Fin (df + 1) → (ι → ℝ) := Fin.snoc (α := fun _ ↦ ι → ℝ) f y
      have hf_ind1 : AffineIndependent ℝ f1 :=
        affineIndependent_snoc_of_dotProduct_lt hf_ind (fun t ↦ (hfF t).2) hylt
      have hf_on_i : ∀ t : Fin (df + 1), A i ⬝ᵥ f1 t = b i := by
        intro t
        refine Fin.lastCases ?_ ?_ t
        · simpa [f1, Matrix.mulVec] using hyi
        · intro s
          have hsF := hfF s
          have hs_eq : a j ⬝ᵥ f s = α j := hsF.2
          have hsum0 : ∑ k : μ, u (.inl k) * (b k - (A *ᵥ f s) k) = 0 := by
            linarith [hslack (f s) hsF.1]
          have hnonneg : ∀ k ∈ (Finset.univ : Finset μ),
              0 ≤ u (.inl k) * (b k - (A *ᵥ f s) k) := fun k _ ↦
            mul_nonneg (hu0 (.inl k)) (sub_nonneg.mpr ((hP ▸ hsF.1).1 k))
          have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 i (Finset.mem_univ i)
          rcases mul_eq_zero.mp hterm0 with h0 | h0
          · linarith
          · have : (A *ᵥ f s) i = b i := by linarith
            simpa [f1, Matrix.mulVec] using this
      let f2 : Fin (df + 2) → (ι → ℝ) := Fin.snoc (α := fun _ ↦ ι → ℝ) f1 z
      have hf_ind2 : AffineIndependent ℝ f2 :=
        affineIndependent_snoc_of_dotProduct_lt hf_ind1 hf_on_i (by simpa [Matrix.mulVec] using hzi)
      have hP_card : HasAffIndepCard P (df + 2) :=
        hasAffIndepCard_iff.mpr ⟨f2, fun t ↦
          Fin.lastCases (by simpa [f2] using hzP)
            (fun s ↦ Fin.lastCases (by simpa [f2, f1] using hyP)
              (fun r ↦ by simpa [f2, f1] using (hfF r).1) s) t, hf_ind2⟩
      have hge := le_affineDim_of_hasAffIndepCard hP_card
      have hFdim : affineDim F = (df : ℤ) - 1 := affineDim_eq F
      omega
  choose g hg using hex
  have hg_inj : Function.Injective g := by
    intro j₁ j₂ h
    by_contra hne'
    exact hdist hne' ((hg j₁).trans (h ▸ (hg j₂).symm))
  simpa [Fintype.card_fin] using Fintype.card_le_of_injective g hg_inj

end Papers.arxiv_2512_08554
