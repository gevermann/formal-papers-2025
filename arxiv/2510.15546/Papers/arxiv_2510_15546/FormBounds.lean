module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa Ennaceur, Amel Jadlaoui, "Hodge
   Laplacians on Weighted Simplicial Complexes: Forms, Closures, and Bounded Realizations",
   arXiv:2510.15546, https://arxiv.org/abs/2510.15546. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marwa Ennaceur and Amel Jadlaoui, "Hodge Laplacians on Weighted Simplicial Complexes: Forms,
Closures, and Bounded Realizations", arXiv:2510.15546, https://arxiv.org/abs/2510.15546.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2510_15546/README.md.
-/

public import Papers.arxiv_2510_15546.Normalization
public import Papers.arxiv_2510_15546.Schur

import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Analysis.CStarAlgebra.SelfAdjointSpectrumInterval

/-!
# Schur-Type Form Bounds, Bounded Realizations, Horak–Jost and Degree-0 Bounds

Formalizes the Schur-type form bounds, bounded self-adjoint realizations without local finiteness,
global bounded operator decomposition, Horak–Jost normalized up-Laplacian bound, and degree-`0`
normalized graph Laplacian consequences of Section 4.3 (`sec:normalization`) of Ennaceur and
Jadlaoui (`arXiv:2510.15546`).

## Main declarations

* `Papers.arxiv_2510_15546`: `normDownBlockForm_le`, `normUpBlockForm_le`,
  `normHodgeBlockForm_le`, `normDownBoundedOp`, `normUpBoundedOp`, `normHodgeBoundedOp`,
  `normHodgeBoundedOp_eq_add`, `opNorm_normHodgeBoundedOp_le`,
  `spectrum_real_normHodgeBoundedOp_subset_Icc`, `unweightedToCochain_normHodgeBoundedOp`,
  `normDownBlockOpF_eq_toPMap_top`, `normUpBlockOpF_eq_toPMap_top`,
  `normHodgeBlockOpF_eq_toPMap_top`, `closure_normHodgeBlockPMap_eq`,
  `isEssentiallySelfAdjoint_normHodgeBlockPMap`, `weightedDownBoundedOp`, `weightedUpBoundedOp`,
  `weightedHodgeBoundedOp`, `weightedHodgeBoundedOp_eq_add`, `opNorm_weightedHodgeBoundedOp_eq`,
  `opNorm_weightedHodgeBoundedOp_le`, `spectrum_weightedHodgeBoundedOp_eq`,
  `weightedHodgeBlockOpF_eq_toPMap_top`, `weightedHodgeBlockOpF_eq_add_of_bounded`,
  `upDeg_le_of_rawUpDeg_le_one`, `opNorm_normUpBoundedOp_le_of_rawUpDeg_le_one`,
  `rawUpDegreeAt_zero_eq_normalizedDegree`, `upDeg_zero_eq_two_mul_sup_normalizedDegree`,
  `opNorm_normHodgeBoundedOp_zero_le`, `normalizedDegree_eq_one_of_m₀_eq_tsum`,
  `upDeg_zero_le_two_of_normalizedDegree_le_one`, `upDeg_zero_eq_two_of_normalizedDegree_eq_one`,
  `spectrum_real_normHodgeBoundedOp_zero_subset_Icc_two`,
  `spectrum_real_normHodgeBoundedOp_zero_subset_Icc_two_of_m₀_eq_tsum`.

## Source correspondence

Corresponds to `0712_v26.tex`:
* `\label{lem:form-bounds}`, `\label{eq:form-bounds}`: `normDownBlockForm_le`,
  `normUpBlockForm_le`, `normHodgeBlockForm_le`, `normDownBoundedOp`, `normUpBoundedOp`,
  `normHodgeBoundedOp`, `opNorm_normHodgeBoundedOp_le`, `unweightedToCochain_normHodgeBoundedOp`,
  `normHodgeBlockOpF_eq_toPMap_top`, `isEssentiallySelfAdjoint_normHodgeBlockPMap`,
  `weightedDownBoundedOp`, `weightedUpBoundedOp`, `weightedHodgeBoundedOp`,
  `opNorm_weightedHodgeBoundedOp_eq`, `spectrum_weightedHodgeBoundedOp_eq`.
* `\label{rem:4-7-forms}` (bounded regime): `weightedDownBlockOpF_eq_toPMap_top`,
  `weightedUpBlockOpF_eq_toPMap_top`, `weightedHodgeBlockOpF_eq_toPMap_top`,
  `weightedHodgeBlockOpF_eq_add_of_bounded`.
* Horak–Jost normalization bound (`D_k^{\uparrow,\mathrm{HJ}} \le 1`):
  `upDeg_le_of_rawUpDeg_le_one`, `hasBoundedRawUpDeg_and_upDeg_le_of_rawUpDegreeAt_le_one`,
  `opNorm_normUpBoundedOp_le_of_rawUpDeg_le_one`,
  `spectrum_real_normUpBoundedOp_subset_Icc_of_le_one`.
* Degree-`0` normalized graph Laplacian consequences:
  `rawUpDegreeAt_zero_eq_normalizedDegree`, `upDeg_zero_eq_two_mul_sup_normalizedDegree`,
  `opNorm_normHodgeBoundedOp_zero_le`, `normalizedDegree_eq_one_of_m₀_eq_tsum`,
  `upDeg_zero_le_two_of_normalizedDegree_le_one`, `upDeg_zero_eq_two_of_normalizedDegree_eq_one`,
  `spectrum_real_normHodgeBoundedOp_zero_subset_Icc_two`,
  `spectrum_real_normHodgeBoundedOp_zero_subset_Icc_two_of_m₀_eq_tsum`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal

namespace Papers.arxiv_2510_15546

/-! ### 1. Schur-type form bounds and bounded realizations without local finiteness -/

section FormBoundsAndBoundedOps

variable {V : Type*} {n : ℕ}

/-- Down-Laplacian Schur-type form bound
`\langle \mathbb{L}_k^- u, u \rangle \le D_k^\downarrow \|u\|^2` on
`compactUnweightedSkewCore`. -/
theorem normDownBlockForm_le (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hbdd : HasBoundedRawDownDeg S k)
    (u : compactUnweightedSkewCore S k hk) :
    (normDownBlockForm S k hk u u).re ≤
      downDeg S k * ‖(u : skewL2Subspace S.graph.toSimpleGraph k)‖ ^ 2 := by
  cases k with
  | zero =>
    rw [normDownBlockForm_zero, Complex.zero_re, downDeg_zero, zero_mul]
  | succ k' =>
    rw [normDownBlockForm_succ_self S k' hk u]
    set v := unweightedToWeightedEquiv S (k' + 1) hk u.1
    have hv_norm : ‖v‖ = ‖(u : skewL2Subspace S.graph.toSimpleGraph (k' + 1))‖ :=
      (unweightedToWeightedEquiv S (k' + 1) hk).norm_map u.1
    have hlt : k' < n := Nat.lt_of_succ_le hk
    have hv_supp : (Function.support v.toCochain).Finite :=
      mem_compactSkewCore_iff.mp (mem_compactUnweightedSkewCore_iff_weighted.mp u.2)
    have hpt : ∀ x : OrderedClique S.graph.toSimpleGraph k',
        S.weightOnClique x * ‖codifferential S k' v.toCochain x‖ ^ 2 ≤
          rawDownDeg S (k' + 1) *
            ∑' z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x },
              S.weightOnClique (x.insertAt 0 z.1 z.2) *
                ‖v.toCochain (x.insertAt 0 z.1 z.2)‖ ^ 2 := by
      intro x
      have hwx_pos : 0 < S.weightOnClique x := S.weightOnClique_pos (Nat.le_of_lt hlt) x
      have hinj : Function.Injective
          (fun z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x } ↦
            x.insertAt 0 z.1 z.2) :=
        fun _ _ h ↦ Subtype.ext (by simpa using congr_arg (fun y ↦ y.1 0) h)
      let s : Finset { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x } :=
        (hv_supp.preimage hinj.injOn).toFinset
      have hs_zero : ∀ z, z ∉ s → v.toCochain (x.insertAt 0 z.1 z.2) = 0 := fun z hz ↦ by
        by_contra hne
        exact hz ((hv_supp.preimage hinj.injOn).mem_toFinset.mpr hne)
      have hcod_eq : codifferential S k' v.toCochain x = ((S.weightOnClique x)⁻¹ : ℂ) *
          ∑ z ∈ s, (S.weightOnClique (x.insertAt 0 z.1 z.2) : ℂ) *
            v.toCochain (x.insertAt 0 z.1 z.2) := by
        rw [codifferential_def, tsum_eq_sum (s := s) fun z hz ↦ by simp [hs_zero z hz]]
      have htsum_sq : (∑' z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x },
            S.weightOnClique (x.insertAt 0 z.1 z.2) *
              ‖v.toCochain (x.insertAt 0 z.1 z.2)‖ ^ 2) =
          ∑ z ∈ s, S.weightOnClique (x.insertAt 0 z.1 z.2) *
            ‖v.toCochain (x.insertAt 0 z.1 z.2)‖ ^ 2 :=
        tsum_eq_sum fun z hz ↦ by simp [hs_zero z hz]
      have hcs : ‖∑ z ∈ s, (S.weightOnClique (x.insertAt 0 z.1 z.2) : ℂ) *
            v.toCochain (x.insertAt 0 z.1 z.2)‖ ^ 2 ≤
          (∑ z ∈ s, S.weightOnClique (x.insertAt 0 z.1 z.2)) *
            (∑ z ∈ s, S.weightOnClique (x.insertAt 0 z.1 z.2) *
              ‖v.toCochain (x.insertAt 0 z.1 z.2)‖ ^ 2) := by
        have htri : ‖∑ z ∈ s, (S.weightOnClique (x.insertAt 0 z.1 z.2) : ℂ) *
              v.toCochain (x.insertAt 0 z.1 z.2)‖ ≤
            ∑ z ∈ s, Real.sqrt (S.weightOnClique (x.insertAt 0 z.1 z.2)) *
              (Real.sqrt (S.weightOnClique (x.insertAt 0 z.1 z.2)) *
                ‖v.toCochain (x.insertAt 0 z.1 z.2)‖) :=
          (norm_sum_le _ _).trans_eq <| Finset.sum_congr rfl fun z _ ↦ by
            rw [norm_mul, Complex.norm_of_nonneg (S.weightOnClique_nonneg _), ← mul_assoc,
              Real.mul_self_sqrt (S.weightOnClique_nonneg _)]
        calc ‖∑ z ∈ s, (S.weightOnClique (x.insertAt 0 z.1 z.2) : ℂ) *
              v.toCochain (x.insertAt 0 z.1 z.2)‖ ^ 2
            ≤ (∑ z ∈ s, Real.sqrt (S.weightOnClique (x.insertAt 0 z.1 z.2)) *
                (Real.sqrt (S.weightOnClique (x.insertAt 0 z.1 z.2)) *
                  ‖v.toCochain (x.insertAt 0 z.1 z.2)‖)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) htri 2
          _ ≤ (∑ z ∈ s, Real.sqrt (S.weightOnClique (x.insertAt 0 z.1 z.2)) ^ 2) *
                (∑ z ∈ s, (Real.sqrt (S.weightOnClique (x.insertAt 0 z.1 z.2)) *
                  ‖v.toCochain (x.insertAt 0 z.1 z.2)‖) ^ 2) :=
              Finset.sum_mul_sq_le_sq_mul_sq s _ _
          _ = (∑ z ∈ s, S.weightOnClique (x.insertAt 0 z.1 z.2)) *
                (∑ z ∈ s, S.weightOnClique (x.insertAt 0 z.1 z.2) *
                  ‖v.toCochain (x.insertAt 0 z.1 z.2)‖ ^ 2) := by
              congr 1 <;> refine Finset.sum_congr rfl fun z _ ↦ ?_
              · exact Real.sq_sqrt (S.weightOnClique_nonneg _)
              · rw [mul_pow, Real.sq_sqrt (S.weightOnClique_nonneg _)]
      have hdeg_x : (S.weightOnClique x)⁻¹ *
            ∑ z ∈ s, S.weightOnClique (x.insertAt 0 z.1 z.2) ≤ rawDownDeg S (k' + 1) := by
        have hsum_le : ∑ z ∈ s, S.weightOnClique (x.insertAt 0 z.1 z.2) ≤
            ∑' z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x },
              S.weightOnClique (x.insertAt 0 z.1 z.2) :=
          (hdeg hlt x).sum_le_tsum s fun _ _ ↦ S.weightOnClique_nonneg _
        have hraw := rawUpDegreeAt_le_rawDownDeg S hk hbdd x
        rw [rawUpDegreeAt_def, S.faceDegree_def] at hraw
        exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hwx_pos.le)).trans hraw
      rw [hcod_eq, htsum_sq, norm_mul, norm_inv, Complex.norm_of_nonneg hwx_pos.le, mul_pow]
      have hsimp : S.weightOnClique x * ((S.weightOnClique x)⁻¹ ^ 2 *
            ‖∑ z ∈ s, (S.weightOnClique (x.insertAt 0 z.1 z.2) : ℂ) *
              v.toCochain (x.insertAt 0 z.1 z.2)‖ ^ 2) =
          (S.weightOnClique x)⁻¹ * ‖∑ z ∈ s, (S.weightOnClique (x.insertAt 0 z.1 z.2) : ℂ) *
              v.toCochain (x.insertAt 0 z.1 z.2)‖ ^ 2 := by
        field_simp [hwx_pos.ne']
      rw [hsimp]
      exact ((mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hwx_pos.le)).trans_eq
        (mul_assoc _ _ _).symm).trans
        (mul_le_mul_of_nonneg_right hdeg_x (Finset.sum_nonneg fun _ _ ↦ by
          exact mul_nonneg (S.weightOnClique_nonneg _) (sq_nonneg _)))
    have hL_fin : (Function.support fun x : OrderedClique S.graph.toSimpleGraph k' ↦
        S.weightOnClique x * ‖codifferential S k' v.toCochain x‖ ^ 2).Finite :=
      (finite_support_codifferential hv_supp).subset fun x hx ↦
        norm_ne_zero_iff.mp (pow_ne_zero_iff two_ne_zero |>.mp (right_ne_zero_of_mul hx))
    have hL_sum : Summable fun x : OrderedClique S.graph.toSimpleGraph k' ↦
        S.weightOnClique x * ‖codifferential S k' v.toCochain x‖ ^ 2 :=
      summable_of_ne_finset_zero (s := hL_fin.toFinset) fun x hx ↦ by
        by_contra hne; exact hx (hL_fin.mem_toFinset.mpr hne)
    let G_fun : (Σ x : OrderedClique S.graph.toSimpleGraph k',
        { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x }) → ℝ := fun p ↦
      S.weightOnClique (p.1.insertAt 0 p.2.1 p.2.2) *
        ‖v.toCochain (p.1.insertAt 0 p.2.1 p.2.2)‖ ^ 2
    have hG_sum : Summable G_fun := by
      rw [show G_fun = (fun y : OrderedClique S.graph.toSimpleGraph (k' + 1) ↦
          S.weightOnClique y * ‖v.toCochain y‖ ^ 2) ∘
          cliqueExtensionEquiv S.graph.toSimpleGraph k' 0 by ext ⟨_, _, _⟩; rfl]
      rw [(cliqueExtensionEquiv S.graph.toSimpleGraph k' 0).summable_iff]
      exact summable_of_ne_finset_zero (s := hv_supp.toFinset) fun y hy ↦ by
        have hvy : v.toCochain y = 0 := by by_contra hne; exact hy (hv_supp.mem_toFinset.mpr hne)
        simp [hvy]
    have hR_sum : Summable fun x : OrderedClique S.graph.toSimpleGraph k' ↦
        rawDownDeg S (k' + 1) * ∑' z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x },
          G_fun ⟨x, z⟩ :=
      ((summable_sigma_of_nonneg fun _ ↦
        mul_nonneg (S.weightOnClique_nonneg _) (sq_nonneg _)).mp hG_sum).2.mul_left _
    have htsum_G : (∑' x : OrderedClique S.graph.toSimpleGraph k',
          ∑' z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x }, G_fun ⟨x, z⟩) =
        ∑' y : OrderedClique S.graph.toSimpleGraph (k' + 1),
          S.weightOnClique y * ‖v.toCochain y‖ ^ 2 := by
      rw [← hG_sum.tsum_sigma]
      exact (cliqueExtensionEquiv S.graph.toSimpleGraph k' 0).tsum_eq
        (fun y ↦ S.weightOnClique y * ‖v.toCochain y‖ ^ 2)
    rw [weightedL2_norm_sq_eq_tsum, toCochain_codifferentialWeighted]
    have hle := hL_sum.tsum_le_tsum hpt hR_sum
    rw [tsum_mul_left, htsum_G] at hle
    have hfac_pos : (0 : ℝ) < (k' + 1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hfac_ratio : ((k' + 1).factorial : ℝ)⁻¹ * (k' + 2).factorial = ((k' + 2 : ℕ) : ℝ) := by
      rw [Nat.factorial_succ (k' + 1)]; push_cast; field_simp [hfac_pos.ne']; ring
    have hv_tsum : ∑' y : OrderedClique S.graph.toSimpleGraph (k' + 1),
        S.weightOnClique y * ‖v.toCochain y‖ ^ 2 = ((k' + 2).factorial : ℝ) * ‖v‖ ^ 2 := by
      rw [weightedL2_norm_sq_eq_tsum]
      have hne : ((k' + 2).factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
      field_simp [hne]
    calc ((k' + 1).factorial : ℝ)⁻¹ *
          ∑' x, S.weightOnClique x * ‖codifferential S k' v.toCochain x‖ ^ 2
        ≤ ((k' + 1).factorial : ℝ)⁻¹ *
            (rawDownDeg S (k' + 1) * ∑' y, S.weightOnClique y * ‖v.toCochain y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hfac_pos.le)
      _ = ((k' + 1).factorial : ℝ)⁻¹ * ((k' + 2).factorial : ℝ) *
            (rawDownDeg S (k' + 1) * ‖v‖ ^ 2) := by rw [hv_tsum]; ring
      _ = downDeg S (k' + 1) * ‖(u : skewL2Subspace S.graph.toSimpleGraph (k' + 1))‖ ^ 2 := by
          rw [hfac_ratio, downDeg_def, hv_norm]; ring

/-- Up-Laplacian Schur-type form bound
`\langle \mathbb{L}_k^+ u, u \rangle \le D_k^\uparrow \|u\|^2` on `compactUnweightedSkewCore`. -/
theorem normUpBlockForm_le (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hbdd : HasBoundedRawUpDeg S k)
    (u : compactUnweightedSkewCore S k hk) :
    (normUpBlockForm S k hk hdeg u u).re ≤
      upDeg S k * ‖(u : skewL2Subspace S.graph.toSimpleGraph k)‖ ^ 2 := by
  by_cases hlt : k < n
  · rw [normUpBlockForm_lt_self S k hlt hdeg u]
    set v := unweightedToWeightedEquiv S k hk u.1
    have hv_norm : ‖v‖ = ‖(u : skewL2Subspace S.graph.toSimpleGraph k)‖ :=
      (unweightedToWeightedEquiv S k hk).norm_map u.1
    have hv_supp : (Function.support v.toCochain).Finite :=
      mem_compactSkewCore_iff.mp (mem_compactUnweightedSkewCore_iff_weighted.mp u.2)
    have hsum_j : ∀ j : Fin (k + 2),
        Summable fun y : OrderedClique S.graph.toSimpleGraph (k + 1) ↦
          S.weightOnClique y * ‖v.toCochain (y.face j)‖ ^ 2 := fun j ↦ by
      rw [← (cliqueExtensionEquiv S.graph.toSimpleGraph k j).summable_iff]
      refine (summable_sigma_of_nonneg fun _ ↦
        mul_nonneg (S.weightOnClique_nonneg _) (sq_nonneg _)).mpr ⟨fun x ↦ ?_, ?_⟩
      · exact ((hdeg hlt x).mul_right _).congr fun z ↦ by
          dsimp; rw [S.weightOnClique_insertAt_eq x j z.1 z.2, x.face_insertAt_self j z.1 z.2]
      · refine summable_of_ne_finset_zero (s := hv_supp.toFinset) fun x hx ↦ ?_
        have hvx : v.toCochain x = 0 := by by_contra hne; exact hx (hv_supp.mem_toFinset.mpr hne)
        simp [cliqueExtensionEquiv_apply, x.face_insertAt_self, hvx]
    have hpt : ∀ y : OrderedClique S.graph.toSimpleGraph (k + 1),
        S.weightOnClique y * ‖coboundary S.graph.toSimpleGraph k v.toCochain y‖ ^ 2 ≤
          ((k + 2 : ℕ) : ℝ) * ∑ j : Fin (k + 2),
            S.weightOnClique y * ‖v.toCochain (y.face j)‖ ^ 2 := fun y ↦ by
      have htri : ‖coboundary S.graph.toSimpleGraph k v.toCochain y‖ ≤
          ∑ j : Fin (k + 2), ‖v.toCochain (y.face j)‖ :=
        (norm_sum_le _ _).trans_eq <| Finset.sum_congr rfl fun _ _ ↦ by simp
      have hcs : ‖coboundary S.graph.toSimpleGraph k v.toCochain y‖ ^ 2 ≤
          ((k + 2 : ℕ) : ℝ) * ∑ j : Fin (k + 2), ‖v.toCochain (y.face j)‖ ^ 2 := by
        simpa only [Finset.card_univ, Fintype.card_fin] using
          (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (sq_sum_le_card_mul_sum_sq
            (s := (Finset.univ : Finset (Fin (k + 2)))) (f := fun j ↦ ‖v.toCochain (y.face j)‖))
      rw [← Finset.mul_sum, mul_left_comm]
      exact mul_le_mul_of_nonneg_left hcs (S.weightOnClique_nonneg y)
    have hL_sum : Summable fun y : OrderedClique S.graph.toSimpleGraph (k + 1) ↦
        S.weightOnClique y * ‖coboundary S.graph.toSimpleGraph k v.toCochain y‖ ^ 2 :=
      Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (S.weightOnClique_nonneg _) (sq_nonneg _)) hpt
        ((summable_sum (s := Finset.univ) fun j _ ↦ hsum_j j).mul_left _)
    have h_each : ∀ j : Fin (k + 2),
        (∑' y : OrderedClique S.graph.toSimpleGraph (k + 1),
            S.weightOnClique y * ‖v.toCochain (y.face j)‖ ^ 2) =
          ∑' x : OrderedClique S.graph.toSimpleGraph k,
            (∑' z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x },
              S.weightOnClique (x.insertAt 0 z.1 z.2)) * ‖v.toCochain x‖ ^ 2 := fun j ↦ by
      rw [← (cliqueExtensionEquiv S.graph.toSimpleGraph k j).tsum_eq]
      have hsig := ((cliqueExtensionEquiv S.graph.toSimpleGraph k j).summable_iff.mpr
        (hsum_j j)).tsum_sigma
      dsimp only [Function.comp_apply] at hsig
      rw [hsig]; refine tsum_congr fun x ↦ ?_
      rw [← tsum_mul_right]
      exact tsum_congr fun z ↦ by
        simp only [cliqueExtensionEquiv_apply, S.weightOnClique_insertAt_eq, x.face_insertAt_self]
    have hstep1 : ∑' y : OrderedClique S.graph.toSimpleGraph (k + 1),
          S.weightOnClique y * ‖coboundary S.graph.toSimpleGraph k v.toCochain y‖ ^ 2 ≤
        ((k + 2 : ℕ) : ℝ) ^ 2 * ∑' x : OrderedClique S.graph.toSimpleGraph k,
          (∑' z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x },
            S.weightOnClique (x.insertAt 0 z.1 z.2)) * ‖v.toCochain x‖ ^ 2 := by
      have hle := hL_sum.tsum_le_tsum hpt
        ((summable_sum (s := Finset.univ) fun j _ ↦ hsum_j j).mul_left _)
      rw [tsum_mul_left, Summable.tsum_finsetSum fun j _ ↦ hsum_j j] at hle
      simp_rw [h_each, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
      exact hle.trans_eq (by ring)
    have hstep2 : ∑' x : OrderedClique S.graph.toSimpleGraph k,
          (∑' z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x },
            S.weightOnClique (x.insertAt 0 z.1 z.2)) * ‖v.toCochain x‖ ^ 2 ≤
        rawUpDeg S k * ∑' x : OrderedClique S.graph.toSimpleGraph k,
          S.weightOnClique x * ‖v.toCochain x‖ ^ 2 := by
      have h1 : Summable fun x : OrderedClique S.graph.toSimpleGraph k ↦
          (∑' z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x },
            S.weightOnClique (x.insertAt 0 z.1 z.2)) * ‖v.toCochain x‖ ^ 2 :=
        summable_of_ne_finset_zero (s := hv_supp.toFinset) fun x hx ↦ by
          have hvx : v.toCochain x = 0 := by by_contra hne; exact hx (hv_supp.mem_toFinset.mpr hne)
          simp [hvx]
      have h2 : Summable fun x : OrderedClique S.graph.toSimpleGraph k ↦
          rawUpDeg S k * (S.weightOnClique x * ‖v.toCochain x‖ ^ 2) :=
        (summable_of_ne_finset_zero (s := hv_supp.toFinset) fun x hx ↦ by
          have hvx : v.toCochain x = 0 := by by_contra hne; exact hx (hv_supp.mem_toFinset.mpr hne)
          simp [hvx]).mul_left _
      rw [← tsum_mul_left]
      refine h1.tsum_le_tsum (fun x ↦ ?_) h2
      have hwx : 0 < S.weightOnClique x := S.weightOnClique_pos hk x
      have hbd : (∑' z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x },
            S.weightOnClique (x.insertAt 0 z.1 z.2)) ≤ rawUpDeg S k * S.weightOnClique x := by
        have hraw := rawUpDegreeAt_le_rawUpDeg S hlt hbdd x
        rw [rawUpDegreeAt_def, S.faceDegree_def] at hraw
        have hmul := mul_le_mul_of_nonneg_left hraw hwx.le
        rwa [← mul_assoc, mul_inv_cancel₀ hwx.ne', one_mul, mul_comm] at hmul
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hbd (sq_nonneg _)
    rw [weightedL2_norm_sq_eq_tsum, toCochain_coboundaryWeighted]
    have hfac2_pos : (0 : ℝ) < (k + 2).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hv_tsum : ∑' x : OrderedClique S.graph.toSimpleGraph k,
        S.weightOnClique x * ‖v.toCochain x‖ ^ 2 = ((k + 1).factorial : ℝ) * ‖v‖ ^ 2 := by
      rw [weightedL2_norm_sq_eq_tsum]
      have hne : ((k + 1).factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
      field_simp [hne]
    have hfac_ratio : ((k + 2).factorial : ℝ)⁻¹ * (((k + 2 : ℕ) : ℝ) ^ 2 * (k + 1).factorial) =
        ((k + 2 : ℕ) : ℝ) := by
      have h1 : ((k + 1).factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
      have h2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.factorial_succ (k + 1)]; push_cast; field_simp [h1, h2]; ring
    calc ((k + 2).factorial : ℝ)⁻¹ *
          ∑' y, S.weightOnClique y * ‖coboundary S.graph.toSimpleGraph k v.toCochain y‖ ^ 2
        ≤ ((k + 2).factorial : ℝ)⁻¹ * (((k + 2 : ℕ) : ℝ) ^ 2 *
            (rawUpDeg S k * ∑' x, S.weightOnClique x * ‖v.toCochain x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (sq_nonneg _)))
            (inv_nonneg.mpr hfac2_pos.le)
      _ = ((k + 2).factorial : ℝ)⁻¹ * (((k + 2 : ℕ) : ℝ) ^ 2 * (k + 1).factorial) *
            (rawUpDeg S k * ‖v‖ ^ 2) := by rw [hv_tsum]; ring
      _ = upDeg S k * ‖(u : skewL2Subspace S.graph.toSimpleGraph k)‖ ^ 2 := by
          rw [hfac_ratio, upDeg_def, hv_norm]; ring
  · rw [normUpBlockForm_apply_of_ge S hk hlt hdeg u u, Complex.zero_re, upDeg_def,
      rawUpDeg_of_ge S (not_lt.mp hlt), mul_zero, zero_mul]

/-- Combined Schur-type Hodge form bound
`\langle \widetilde{\Delta}_k u, u \rangle \le (D_k^\downarrow + D_k^\uparrow) \|u\|^2` on
`compactUnweightedSkewCore`. -/
theorem normHodgeBlockForm_le (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hdn : HasBoundedRawDownDeg S k) (hup : HasBoundedRawUpDeg S k)
    (u : compactUnweightedSkewCore S k hk) :
    (normHodgeBlockForm S k hk hdeg u u).re ≤
      (downDeg S k + upDeg S k) * ‖(u : skewL2Subspace S.graph.toSimpleGraph k)‖ ^ 2 := by
  rw [normHodgeBlockForm_eq_add, Complex.add_re, add_mul]
  linarith [normUpBlockForm_le S k hk hdeg hup u, normDownBlockForm_le S k hk hdeg hdn u]

/-- Unique bounded positive self-adjoint down-Laplacian `\mathbb{L}_k^-` on unweighted `ℓ²`
(no local finiteness required). -/
def normDownBoundedOp (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hdn : HasBoundedRawDownDeg S k) :
    skewL2Subspace S.graph.toSimpleGraph k →L[ℂ] skewL2Subspace S.graph.toSimpleGraph k :=
  operatorOfBoundedNonnegForm (dense_compactUnweightedSkewCore S k hk) (normDownBlockForm S k hk)
    (fun u v ↦ normDownBlockForm_conj_symm S k hk u v) (normDownBlockForm_nonneg S k hk)
    (downDeg_nonneg S hdn) (normDownBlockForm_le S k hk hdeg hdn)

theorem normDownBoundedOp_def (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hdn : HasBoundedRawDownDeg S k) :
    normDownBoundedOp S k hk hdeg hdn =
      operatorOfBoundedNonnegForm (dense_compactUnweightedSkewCore S k hk)
        (normDownBlockForm S k hk) (fun u v ↦ normDownBlockForm_conj_symm S k hk u v)
        (normDownBlockForm_nonneg S k hk) (downDeg_nonneg S hdn)
        (normDownBlockForm_le S k hk hdeg hdn) := by rfl

theorem inner_normDownBoundedOp (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hdn : HasBoundedRawDownDeg S k)
    (u v : compactUnweightedSkewCore S k hk) :
    ⟪(v : skewL2Subspace S.graph.toSimpleGraph k),
      normDownBoundedOp S k hk hdeg hdn (u : skewL2Subspace S.graph.toSimpleGraph k)⟫_ℂ =
      normDownBlockForm S k hk v u :=
  inner_operatorOfBoundedNonnegForm ..

/-- Unique bounded positive self-adjoint up-Laplacian `\mathbb{L}_k^+` on unweighted `ℓ²`
(no local finiteness required). -/
def normUpBoundedOp (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hup : HasBoundedRawUpDeg S k) :
    skewL2Subspace S.graph.toSimpleGraph k →L[ℂ] skewL2Subspace S.graph.toSimpleGraph k :=
  operatorOfBoundedNonnegForm (dense_compactUnweightedSkewCore S k hk)
    (normUpBlockForm S k hk hdeg)
    (fun u v ↦ normUpBlockForm_conj_symm S k hk hdeg u v) (normUpBlockForm_nonneg S k hk hdeg)
    (upDeg_nonneg S hup) (normUpBlockForm_le S k hk hdeg hup)

theorem normUpBoundedOp_def (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hup : HasBoundedRawUpDeg S k) :
    normUpBoundedOp S k hk hdeg hup =
      operatorOfBoundedNonnegForm (dense_compactUnweightedSkewCore S k hk)
        (normUpBlockForm S k hk hdeg)
        (fun u v ↦ normUpBlockForm_conj_symm S k hk hdeg u v) (normUpBlockForm_nonneg S k hk hdeg)
        (upDeg_nonneg S hup) (normUpBlockForm_le S k hk hdeg hup) := by rfl

theorem inner_normUpBoundedOp (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hup : HasBoundedRawUpDeg S k)
    (u v : compactUnweightedSkewCore S k hk) :
    ⟪(v : skewL2Subspace S.graph.toSimpleGraph k),
      normUpBoundedOp S k hk hdeg hup (u : skewL2Subspace S.graph.toSimpleGraph k)⟫_ℂ =
      normUpBlockForm S k hk hdeg v u :=
  inner_operatorOfBoundedNonnegForm ..

/-- Unique bounded positive self-adjoint normalized Hodge Laplacian `\widetilde{\Delta}_k` on
unweighted `ℓ²` (no local finiteness required). -/
def normHodgeBoundedOp (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hdn : HasBoundedRawDownDeg S k) (hup : HasBoundedRawUpDeg S k) :
    skewL2Subspace S.graph.toSimpleGraph k →L[ℂ] skewL2Subspace S.graph.toSimpleGraph k :=
  operatorOfBoundedNonnegForm (dense_compactUnweightedSkewCore S k hk)
    (normHodgeBlockForm S k hk hdeg)
    (fun u v ↦ normHodgeBlockForm_conj_symm S k hk hdeg u v)
    (normHodgeBlockForm_nonneg S k hk hdeg)
    (add_nonneg (downDeg_nonneg S hdn) (upDeg_nonneg S hup))
    (normHodgeBlockForm_le S k hk hdeg hdn hup)

theorem normHodgeBoundedOp_def (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hdn : HasBoundedRawDownDeg S k) (hup : HasBoundedRawUpDeg S k) :
    normHodgeBoundedOp S k hk hdeg hdn hup =
      operatorOfBoundedNonnegForm (dense_compactUnweightedSkewCore S k hk)
        (normHodgeBlockForm S k hk hdeg)
        (fun u v ↦ normHodgeBlockForm_conj_symm S k hk hdeg u v)
        (normHodgeBlockForm_nonneg S k hk hdeg)
        (add_nonneg (downDeg_nonneg S hdn) (upDeg_nonneg S hup))
        (normHodgeBlockForm_le S k hk hdeg hdn hup) := by rfl

theorem inner_normHodgeBoundedOp (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hdn : HasBoundedRawDownDeg S k) (hup : HasBoundedRawUpDeg S k)
    (u v : compactUnweightedSkewCore S k hk) :
    ⟪(v : skewL2Subspace S.graph.toSimpleGraph k),
      normHodgeBoundedOp S k hk hdeg hdn hup (u : skewL2Subspace S.graph.toSimpleGraph k)⟫_ℂ =
      normHodgeBlockForm S k hk hdeg v u :=
  inner_operatorOfBoundedNonnegForm ..

/-- Additive splitting `\widetilde{\Delta}_k = \mathbb{L}_k^- + \mathbb{L}_k^+` of bounded
realizations on unweighted `ℓ²`. -/
theorem normHodgeBoundedOp_eq_add (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hdn : HasBoundedRawDownDeg S k) (hup : HasBoundedRawUpDeg S k) :
    normHodgeBoundedOp S k hk hdeg hdn hup =
      normDownBoundedOp S k hk hdeg hdn + normUpBoundedOp S k hk hdeg hup := by
  refine (operatorOfBoundedNonnegForm_unique (dense_compactUnweightedSkewCore S k hk)
    (normHodgeBlockForm S k hk hdeg) _ _ _ _ fun u v ↦ ?_).symm
  rw [add_apply, inner_add_right,
    inner_normDownBoundedOp, inner_normUpBoundedOp, normHodgeBlockForm_eq_add, add_comm]

theorem isSelfAdjoint_normDownBoundedOp (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hdn : HasBoundedRawDownDeg S k) :
    IsSelfAdjoint (normDownBoundedOp S k hk hdeg hdn) :=
  isSelfAdjoint_operatorOfBoundedNonnegForm ..

theorem isPositive_normDownBoundedOp (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hdn : HasBoundedRawDownDeg S k) :
    (normDownBoundedOp S k hk hdeg hdn).IsPositive :=
  isPositive_operatorOfBoundedNonnegForm ..

theorem opNorm_normDownBoundedOp_le (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hdn : HasBoundedRawDownDeg S k) :
    ‖normDownBoundedOp S k hk hdeg hdn‖ ≤ downDeg S k :=
  opNorm_operatorOfBoundedNonnegForm_le ..

theorem isSelfAdjoint_normUpBoundedOp (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hup : HasBoundedRawUpDeg S k) :
    IsSelfAdjoint (normUpBoundedOp S k hk hdeg hup) :=
  isSelfAdjoint_operatorOfBoundedNonnegForm ..

theorem isPositive_normUpBoundedOp (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hup : HasBoundedRawUpDeg S k) :
    (normUpBoundedOp S k hk hdeg hup).IsPositive :=
  isPositive_operatorOfBoundedNonnegForm ..

theorem opNorm_normUpBoundedOp_le (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hup : HasBoundedRawUpDeg S k) :
    ‖normUpBoundedOp S k hk hdeg hup‖ ≤ upDeg S k :=
  opNorm_operatorOfBoundedNonnegForm_le ..

theorem isSelfAdjoint_normHodgeBoundedOp (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hdn : HasBoundedRawDownDeg S k) (hup : HasBoundedRawUpDeg S k) :
    IsSelfAdjoint (normHodgeBoundedOp S k hk hdeg hdn hup) :=
  isSelfAdjoint_operatorOfBoundedNonnegForm ..

theorem isPositive_normHodgeBoundedOp (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hdn : HasBoundedRawDownDeg S k) (hup : HasBoundedRawUpDeg S k) :
    (normHodgeBoundedOp S k hk hdeg hdn hup).IsPositive :=
  isPositive_operatorOfBoundedNonnegForm ..

/-- Operator-norm bound `\|\widetilde{\Delta}_k\| \le D_k^\downarrow + D_k^\uparrow` for the
bounded normalized Hodge Laplacian. -/
theorem opNorm_normHodgeBoundedOp_le (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hdn : HasBoundedRawDownDeg S k) (hup : HasBoundedRawUpDeg S k) :
    ‖normHodgeBoundedOp S k hk hdeg hdn hup‖ ≤ downDeg S k + upDeg S k :=
  opNorm_operatorOfBoundedNonnegForm_le ..

/-- Real spectral containment
`\mathrm{spec}_{\mathbb{R}}(\mathbb{L}_k^+) \subseteq [0, D_k^\uparrow]`. -/
theorem spectrum_real_normUpBoundedOp_subset_Icc (S : WeightedFlagComplex V n) (k : ℕ)
    (hk : k ≤ n) (hdeg : S.HasFiniteUpDegrees) (hup : HasBoundedRawUpDeg S k) :
    spectrum ℝ (normUpBoundedOp S k hk hdeg hup) ⊆ Set.Icc 0 (upDeg S k) := by
  set T := normUpBoundedOp S k hk hdeg hup
  have hT_nn : 0 ≤ T := ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (isPositive_normUpBoundedOp S k hk hdeg hup)
  have hT_sa : IsSelfAdjoint T := isSelfAdjoint_normUpBoundedOp S k hk hdeg hup
  have hC : 0 ≤ upDeg S k := upDeg_nonneg S hup
  have hle : ‖T‖ ≤ upDeg S k := opNorm_normUpBoundedOp_le S k hk hdeg hup
  intro r hr
  exact ⟨spectrum_nonneg_of_nonneg hT_nn hr,
    (((hT_sa.norm_le_iff_spectrum_subset_Icc hC).mp hle) hr).2⟩

/-- Real spectral containment
`\mathrm{spec}_{\mathbb{R}}(\widetilde{\Delta}_k) \subseteq [0, D_k^\downarrow + D_k^\uparrow]`.
-/
theorem spectrum_real_normHodgeBoundedOp_subset_Icc (S : WeightedFlagComplex V n) (k : ℕ)
    (hk : k ≤ n) (hdeg : S.HasFiniteUpDegrees) (hdn : HasBoundedRawDownDeg S k)
    (hup : HasBoundedRawUpDeg S k) :
    spectrum ℝ (normHodgeBoundedOp S k hk hdeg hdn hup) ⊆ Set.Icc 0 (downDeg S k + upDeg S k) := by
  set T := normHodgeBoundedOp S k hk hdeg hdn hup
  have hT_nn : 0 ≤ T := ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (isPositive_normHodgeBoundedOp S k hk hdeg hdn hup)
  have hT_sa : IsSelfAdjoint T := isSelfAdjoint_normHodgeBoundedOp S k hk hdeg hdn hup
  have hC : 0 ≤ downDeg S k + upDeg S k := add_nonneg (downDeg_nonneg S hdn) (upDeg_nonneg S hup)
  have hle : ‖T‖ ≤ downDeg S k + upDeg S k := opNorm_normHodgeBoundedOp_le S k hk hdeg hdn hup
  intro r hr
  exact ⟨spectrum_nonneg_of_nonneg hT_nn hr,
    (((hT_sa.norm_le_iff_spectrum_subset_Icc hC).mp hle) hr).2⟩

private lemma unweighted_tsum_skewIndicator_mul {G : SimpleGraph V} {k : ℕ}
    (x₀ : OrderedClique G k) {h : OrderedClique G k → ℂ} (hh : IsSkewCochain G k h) :
    (((k + 1).factorial : ℝ)⁻¹ : ℂ) *
      ∑' y : OrderedClique G k, star (skewIndicator G k x₀ y) * h y = h x₀ := by
  classical
  let emb : Equiv.Perm (Fin (k + 1)) ↪ OrderedClique G k := ⟨x₀.permute, x₀.permute_injective⟩
  rw [tsum_eq_sum (s := Finset.univ.map emb) fun y hy ↦ by
    have hall : ∀ π, y ≠ x₀.permute π := fun π hπ ↦
      hy (Finset.mem_map.mpr ⟨π, Finset.mem_univ _, hπ.symm⟩)
    have h0 : skewIndicator G k x₀ y = 0 := by
      rw [skewIndicator_def]
      exact Finset.sum_eq_zero fun π _ ↦ by simp [hall π]
    simp [h0], Finset.sum_map]
  have hterm : ∀ π : Equiv.Perm (Fin (k + 1)),
      star (skewIndicator G k x₀ (emb π)) * h (emb π) = h x₀ := fun π ↦ by
    have hsi : skewIndicator G k x₀ (x₀.permute π) = ((Equiv.Perm.sign π : ℤ) : ℂ) := by
      rw [isSkewCochain_skewIndicator x₀ x₀ π, skewIndicator_self, mul_one]
    have hsq : ((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hπ | hπ <;> simp [hπ]
    change star (skewIndicator G k x₀ (x₀.permute π)) * h (x₀.permute π) = h x₀
    rw [hsi, hh x₀ π, Complex.star_def, ← Complex.ofReal_intCast, Complex.conj_ofReal,
      Complex.ofReal_intCast]
    linear_combination h x₀ * hsq
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [nsmul_eq_mul, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, inv_mul_cancel₀ (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne',
    Complex.ofReal_one, one_mul]

/-- Automatic `ℓ²` identification without local finiteness: for every
`u ∈ compactUnweightedSkewCore`, the Riesz vector `normHodgeBoundedOp ... u` agrees pointwise with
the cochain `normalizedSkewHodgeFun S k (unweightedToCochain u)`. -/
theorem unweightedToCochain_normHodgeBoundedOp (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hdn : HasBoundedRawDownDeg S k) (hup : HasBoundedRawUpDeg S k)
    (u : compactUnweightedSkewCore S k hk) :
    unweightedToCochain (normHodgeBoundedOp S k hk hdeg hdn hup u.1) =
      normalizedSkewHodgeFun S k (unweightedToCochain u.1) := by
  ext x₀
  let w_vec := unweightedL2OfCompact S hk (skewIndicator S.graph.toSimpleGraph k x₀)
    (isSkewCochain_skewIndicator x₀) (finite_support_skewIndicator x₀)
  let w : compactUnweightedSkewCore S k hk :=
    ⟨w_vec, unweightedL2OfCompact_mem_compactUnweightedSkewCore S hk _ _ _⟩
  have h1 := inner_normHodgeBoundedOp S k hk hdeg hdn hup u w
  rw [unweightedL2_inner_eq_tsum, normHodgeBlockForm_eq_tsum_normalizedSkewHodgeFun S k hk hdeg w u,
    show unweightedToCochain w.1 = skewIndicator S.graph.toSimpleGraph k x₀ from
      unweightedToCochain_unweightedL2OfCompact S hk _ _ _,
    unweighted_tsum_skewIndicator_mul x₀ (isSkewCochain_unweightedToCochain _),
    unweighted_tsum_skewIndicator_mul x₀
      (isSkewCochain_normalizedSkewHodgeFun S k (isSkewCochain_unweightedToCochain u.1))] at h1
  exact h1

private theorem closableFormOp_eq_toPMap_top_of_bounded {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {D₀ : Submodule ℂ H}
    (q₀ : D₀ →ₗ⋆[ℂ] D₀ →ₗ[ℂ] ℂ) (hq₀_herm : ∀ u v : D₀, conj (q₀ u v) = q₀ v u)
    (hq₀_nonneg : ∀ u : D₀, 0 ≤ (q₀ u u).re) (hD₀ : Dense (D₀ : Set H))
    (hq₀_closable : ∀ f : ℕ → D₀, Tendsto (fun j ↦ (f j : H)) atTop (nhds 0) →
      Tendsto (fun p : ℕ × ℕ ↦ q₀ (f p.1 - f p.2) (f p.1 - f p.2)) (atTop ×ˢ atTop) (nhds 0) →
      Tendsto (fun j ↦ q₀ (f j) (f j)) atTop (nhds 0))
    {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ u : D₀, (q₀ u u).re ≤ C * ‖(u : H)‖ ^ 2) :
    closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable =
      ((operatorOfBoundedNonnegForm hD₀ q₀ (fun u v ↦ hq₀_herm u v) hq₀_nonneg hC hbdd :
        H →L[ℂ] H) : H →ₗ[ℂ] H).toPMap ⊤ := by
  set T := operatorOfBoundedNonnegForm hD₀ q₀ (fun u v ↦ hq₀_herm u v) hq₀_nonneg hC hbdd
  have hT_sa : IsSelfAdjoint T := isSelfAdjoint_operatorOfBoundedNonnegForm ..
  let emb : H →L[ℂ] FormSpace q₀ hq₀_herm hq₀_nonneg :=
    (LinearMap.mkContinuous
      { toFun := fun u : D₀ ↦ ((⟨u⟩ : FormCore q₀ hq₀_herm hq₀_nonneg) :
          FormSpace q₀ hq₀_herm hq₀_nonneg)
        map_add' := fun _ _ ↦ by rw [← UniformSpace.Completion.coe_add]; congr 1
        map_smul' := fun _ _ ↦ by
          rw [RingHom.id_apply, ← UniformSpace.Completion.coe_smul]; congr 1 }
      (Real.sqrt (C + 1)) fun u ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [UniformSpace.Completion.norm_coe]
        refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
        rw [FormCore.norm_sq_eq, mul_pow, Real.sq_sqrt (by linarith)]
        change ((q₀ u) u).re + ‖(u : H)‖ ^ 2 ≤ (C + 1) * ‖(u : H)‖ ^ 2
        linarith [hbdd u]).extend (Submodule.subtypeL D₀)
  have hemb_core : ∀ u : D₀, emb (u : H) = ((⟨u⟩ : FormCore q₀ hq₀_herm hq₀_nonneg) :
      FormSpace q₀ hq₀_herm hq₀_nonneg) := fun u ↦
    ContinuousLinearMap.extend_eq _ hD₀.denseRange_val
      isUniformEmbedding_subtype_val.isUniformInducing u
  have hleft : ∀ y : H, formEmbed q₀ hq₀_herm hq₀_nonneg (emb y) = y := fun y ↦
    congrFun ((formEmbed q₀ hq₀_herm hq₀_nonneg).continuous.comp emb.continuous |>.ext_on hD₀
      continuous_id fun u hu ↦ by
        dsimp only [Function.comp_apply, id_eq]
        rw [hemb_core ⟨u, hu⟩, formEmbed_coe]) y
  have hform_eq : ∀ (v : FormSpace q₀ hq₀_herm hq₀_nonneg) (y : H),
      closedForm q₀ hq₀_herm hq₀_nonneg v (emb y) =
        ⟪formEmbed q₀ hq₀_herm hq₀_nonneg v, T y⟫_ℂ := fun v y ↦ by
    refine UniformSpace.Completion.induction_on v
      (isClosed_eq
        (by
          have : (fun z : FormSpace q₀ hq₀_herm hq₀_nonneg ↦
              closedForm q₀ hq₀_herm hq₀_nonneg z (emb y)) =
              fun z ↦ ⟪z, emb y⟫_ℂ -
                ⟪formEmbed q₀ hq₀_herm hq₀_nonneg z, formEmbed q₀ hq₀_herm hq₀_nonneg (emb y)⟫_ℂ :=
            funext fun z ↦ closedForm_apply z (emb y)
          rw [this]
          exact (continuous_id.inner continuous_const).sub
            ((formEmbed q₀ hq₀_herm hq₀_nonneg).continuous.inner continuous_const))
        ((formEmbed q₀ hq₀_herm hq₀_nonneg).continuous.inner continuous_const)) fun u ↦ ?_
    refine congrFun (((closedForm q₀ hq₀_herm hq₀_nonneg
        (u : FormSpace q₀ hq₀_herm hq₀_nonneg)).continuous.comp emb.continuous).ext_on hD₀
      (continuous_const.inner T.continuous) fun w hw ↦ ?_) y
    dsimp only [Function.comp_apply]
    rw [hemb_core ⟨w, hw⟩, closedForm_coe, formEmbed_coe,
      inner_operatorOfBoundedNonnegForm hD₀ q₀ (fun a b ↦ hq₀_herm a b) hq₀_nonneg hC hbdd
        ⟨w, hw⟩ u.val]
  symm
  refine (LinearPMap.isSelfAdjoint_toPMap_top hT_sa).eq_of_le
    (isSelfAdjoint_closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable)
    ⟨fun y _ ↦ ⟨emb y, hleft y, T y, fun v ↦ hform_eq v y⟩, fun y z hyz ↦ ?_⟩
  exact (MagneticSchrodinger.formOperator_apply_eq (injective_formEmbed hq₀_closable)
    (denseRange_formEmbed hD₀) z ((hleft (y : H)).trans hyz) (fun v ↦ hform_eq v (y : H))).symm

/-- In the bounded-degree regime, `normDownBlockOpF` equals `normDownBoundedOp` on all of `ℓ²`. -/
theorem normDownBlockOpF_eq_toPMap_top (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hdn : HasBoundedRawDownDeg S k) :
    normDownBlockOpF S k hk hdeg =
      ((normDownBoundedOp S k hk hdeg hdn : _ →ₗ[ℂ] _).toPMap ⊤) := by
  rw [normDownBlockOpF_def, normDownBoundedOp_def]
  exact closableFormOp_eq_toPMap_top_of_bounded ..

/-- In the bounded-degree regime, `normUpBlockOpF` equals `normUpBoundedOp` on all of `ℓ²`. -/
theorem normUpBlockOpF_eq_toPMap_top (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hup : HasBoundedRawUpDeg S k) :
    normUpBlockOpF S k hk hdeg =
      ((normUpBoundedOp S k hk hdeg hup : _ →ₗ[ℂ] _).toPMap ⊤) := by
  rw [normUpBlockOpF_def, normUpBoundedOp_def]
  exact closableFormOp_eq_toPMap_top_of_bounded ..

/-- In the bounded-degree regime, the normalized Friedrichs operator `normHodgeBlockOpF`
coincides everywhere with `normHodgeBoundedOp`. -/
theorem normHodgeBlockOpF_eq_toPMap_top (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hdn : HasBoundedRawDownDeg S k) (hup : HasBoundedRawUpDeg S k) :
    normHodgeBlockOpF S k hk hdeg =
      ((normHodgeBoundedOp S k hk hdeg hdn hup : _ →ₗ[ℂ] _).toPMap ⊤) := by
  rw [normHodgeBlockOpF_def, normHodgeBoundedOp_def]
  exact closableFormOp_eq_toPMap_top_of_bounded ..

/-- Under `IsLocallyFinite` and bounded degrees, `normHodgeBoundedOp` extends `normHodgeBlockPMap`.
-/
theorem normHodgeBoundedOp_apply_core (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) (hdn : HasBoundedRawDownDeg S k) (hup : HasBoundedRawUpDeg S k)
    (u : (normHodgeBlockPMap S k hk hlf).domain) :
    normHodgeBoundedOp S k hk hlf.hasFiniteUpDegrees hdn hup u.1 =
      normHodgeBlockPMap S k hk hlf u := by
  apply Subtype.ext; ext x
  have h1 := congr_fun (unweightedToCochain_normHodgeBoundedOp S k hk hlf.hasFiniteUpDegrees hdn hup
    ⟨u.1, (normHodgeBlockPMap_domain S k hk hlf) ▸ u.2⟩) x
  have h2 := congr_fun (unweightedToCochain_normHodgeBlockPMap S k hk hlf u) x
  have heq : unweightedToCochain (normHodgeBoundedOp S k hk hlf.hasFiniteUpDegrees hdn hup u.1) x =
      unweightedToCochain (normHodgeBlockPMap S k hk hlf u) x := h1.trans h2.symm
  have hfac : (Real.sqrt ((k + 1).factorial) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))).ne'
  rw [unweightedToCochain_def, unweightedToCochain_def] at heq
  exact mul_right_cancel₀ hfac heq

/-- Under `IsLocallyFinite` and bounded degrees, the closure of `normHodgeBlockPMap` equals
`normHodgeBoundedOp`. -/
theorem closure_normHodgeBlockPMap_eq (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) (hdn : HasBoundedRawDownDeg S k)
    (hup : HasBoundedRawUpDeg S k) :
    (normHodgeBlockPMap S k hk hlf).closure =
      ((normHodgeBoundedOp S k hk hlf.hasFiniteUpDegrees hdn hup : _ →ₗ[ℂ] _).toPMap ⊤) := by
  have hdense : Dense ((normHodgeBlockPMap S k hk hlf).domain :
      Set (skewL2Subspace S.graph.toSimpleGraph k)) := by
    rw [normHodgeBlockPMap_domain]
    exact dense_compactUnweightedSkewCore S k hk
  have hbdd : ∃ C : ℝ, ∀ u : (normHodgeBlockPMap S k hk hlf).domain,
      ‖normHodgeBlockPMap S k hk hlf u‖ ≤ C * ‖(u : skewL2Subspace S.graph.toSimpleGraph k)‖ :=
    ⟨‖normHodgeBoundedOp S k hk hlf.hasFiniteUpDegrees hdn hup‖, fun u ↦ by
      rw [← normHodgeBoundedOp_apply_core S k hk hlf hdn hup u]
      exact (normHodgeBoundedOp S k hk hlf.hasFiniteUpDegrees hdn hup).le_opNorm u.1⟩
  have heq : normHodgeBoundedOp S k hk hlf.hasFiniteUpDegrees hdn hup =
      extendBoundedSymmetric (normHodgeBlockPMap S k hk hlf) hbdd :=
    extendBoundedSymmetric_unique hdense hbdd
      (normHodgeBoundedOp_apply_core S k hk hlf hdn hup)
  rw [heq]
  exact closure_eq_extendBoundedSymmetric hdense hbdd

/-- Under `IsLocallyFinite` and bounded degrees, `normHodgeBlockPMap` is essentially self-adjoint
on `compactUnweightedSkewCore`. -/
theorem isEssentiallySelfAdjoint_normHodgeBlockPMap (S : WeightedFlagComplex V n) (k : ℕ)
    (hk : k ≤ n) (hlf : S.graph.IsLocallyFinite) (hdn : HasBoundedRawDownDeg S k)
    (hup : HasBoundedRawUpDeg S k) :
    (normHodgeBlockPMap S k hk hlf).IsEssentiallySelfAdjoint := by
  have hdense : Dense ((normHodgeBlockPMap S k hk hlf).domain :
      Set (skewL2Subspace S.graph.toSimpleGraph k)) := by
    rw [normHodgeBlockPMap_domain]
    exact dense_compactUnweightedSkewCore S k hk
  have hbdd : ∃ C : ℝ, ∀ u : (normHodgeBlockPMap S k hk hlf).domain,
      ‖normHodgeBlockPMap S k hk hlf u‖ ≤ C * ‖(u : skewL2Subspace S.graph.toSimpleGraph k)‖ :=
    ⟨‖normHodgeBoundedOp S k hk hlf.hasFiniteUpDegrees hdn hup‖, fun u ↦ by
      rw [← normHodgeBoundedOp_apply_core S k hk hlf hdn hup u]
      exact (normHodgeBoundedOp S k hk hlf.hasFiniteUpDegrees hdn hup).le_opNorm u.1⟩
  exact isEssentiallySelfAdjoint_of_bounded_on_dense hdense
    (normHodgeBlockPMap_isFormalAdjoint S k hk hlf) hbdd

/-- Bounded weighted down-Laplacian on `WeightedL2Cochain S k hk` via unitary transport. -/
def weightedDownBoundedOp (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hdn : HasBoundedRawDownDeg S k) :
    WeightedL2Cochain S k hk →L[ℂ] WeightedL2Cochain S k hk :=
  (unweightedToWeightedEquiv S k hk).conjStarAlgEquiv (normDownBoundedOp S k hk hdeg hdn)

theorem weightedDownBoundedOp_def (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hdn : HasBoundedRawDownDeg S k) :
    weightedDownBoundedOp S k hk hdeg hdn =
      (unweightedToWeightedEquiv S k hk).conjStarAlgEquiv (normDownBoundedOp S k hk hdeg hdn) :=
  by rfl

@[simp] theorem weightedDownBoundedOp_apply (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hdn : HasBoundedRawDownDeg S k)
    (f : WeightedL2Cochain S k hk) :
    weightedDownBoundedOp S k hk hdeg hdn f =
      (unweightedToWeightedEquiv S k hk)
        (normDownBoundedOp S k hk hdeg hdn ((unweightedToWeightedEquiv S k hk).symm f)) := by
  rw [weightedDownBoundedOp_def, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]

/-- Bounded weighted up-Laplacian on `WeightedL2Cochain S k hk` via unitary transport. -/
def weightedUpBoundedOp (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hup : HasBoundedRawUpDeg S k) :
    WeightedL2Cochain S k hk →L[ℂ] WeightedL2Cochain S k hk :=
  (unweightedToWeightedEquiv S k hk).conjStarAlgEquiv (normUpBoundedOp S k hk hdeg hup)

theorem weightedUpBoundedOp_def (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hup : HasBoundedRawUpDeg S k) :
    weightedUpBoundedOp S k hk hdeg hup =
      (unweightedToWeightedEquiv S k hk).conjStarAlgEquiv (normUpBoundedOp S k hk hdeg hup) := by
  rfl

@[simp] theorem weightedUpBoundedOp_apply (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hup : HasBoundedRawUpDeg S k)
    (f : WeightedL2Cochain S k hk) :
    weightedUpBoundedOp S k hk hdeg hup f =
      (unweightedToWeightedEquiv S k hk)
        (normUpBoundedOp S k hk hdeg hup ((unweightedToWeightedEquiv S k hk).symm f)) := by
  rw [weightedUpBoundedOp_def, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]

/-- Bounded weighted Hodge Laplacian `\Delta_k^{\mathrm{F}}` on `WeightedL2Cochain S k hk`
via unitary transport. -/
def weightedHodgeBoundedOp (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hdn : HasBoundedRawDownDeg S k) (hup : HasBoundedRawUpDeg S k) :
    WeightedL2Cochain S k hk →L[ℂ] WeightedL2Cochain S k hk :=
  (unweightedToWeightedEquiv S k hk).conjStarAlgEquiv (normHodgeBoundedOp S k hk hdeg hdn hup)

theorem weightedHodgeBoundedOp_def (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hdn : HasBoundedRawDownDeg S k) (hup : HasBoundedRawUpDeg S k) :
    weightedHodgeBoundedOp S k hk hdeg hdn hup =
      (unweightedToWeightedEquiv S k hk).conjStarAlgEquiv
        (normHodgeBoundedOp S k hk hdeg hdn hup) := by rfl

@[simp] theorem weightedHodgeBoundedOp_apply (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hdn : HasBoundedRawDownDeg S k) (hup : HasBoundedRawUpDeg S k)
    (f : WeightedL2Cochain S k hk) :
    weightedHodgeBoundedOp S k hk hdeg hdn hup f =
      (unweightedToWeightedEquiv S k hk)
        (normHodgeBoundedOp S k hk hdeg hdn hup ((unweightedToWeightedEquiv S k hk).symm f)) := by
  rw [weightedHodgeBoundedOp_def, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]

theorem weightedHodgeBoundedOp_eq_add (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hdn : HasBoundedRawDownDeg S k) (hup : HasBoundedRawUpDeg S k) :
    weightedHodgeBoundedOp S k hk hdeg hdn hup =
      weightedDownBoundedOp S k hk hdeg hdn + weightedUpBoundedOp S k hk hdeg hup := by
  rw [weightedHodgeBoundedOp_def, weightedDownBoundedOp_def, weightedUpBoundedOp_def,
    normHodgeBoundedOp_eq_add, map_add]

theorem isSelfAdjoint_weightedHodgeBoundedOp (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hdn : HasBoundedRawDownDeg S k) (hup : HasBoundedRawUpDeg S k) :
    IsSelfAdjoint (weightedHodgeBoundedOp S k hk hdeg hdn hup) := by
  rw [isSelfAdjoint_iff, weightedHodgeBoundedOp_def, ← map_star,
    (isSelfAdjoint_normHodgeBoundedOp S k hk hdeg hdn hup).star_eq]

theorem isPositive_weightedHodgeBoundedOp (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hdn : HasBoundedRawDownDeg S k) (hup : HasBoundedRawUpDeg S k) :
    (weightedHodgeBoundedOp S k hk hdeg hdn hup).IsPositive := by
  refine ContinuousLinearMap.isPositive_def'.mpr
    ⟨isSelfAdjoint_weightedHodgeBoundedOp S k hk hdeg hdn hup, fun f ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, weightedHodgeBoundedOp_apply]
  have hU : ⟪(unweightedToWeightedEquiv S k hk)
        (normHodgeBoundedOp S k hk hdeg hdn hup ((unweightedToWeightedEquiv S k hk).symm f)),
        f⟫_ℂ =
      ⟪normHodgeBoundedOp S k hk hdeg hdn hup ((unweightedToWeightedEquiv S k hk).symm f),
        (unweightedToWeightedEquiv S k hk).symm f⟫_ℂ := by
    calc ⟪(unweightedToWeightedEquiv S k hk) _, f⟫_ℂ
        = ⟪(unweightedToWeightedEquiv S k hk) _,
            (unweightedToWeightedEquiv S k hk) ((unweightedToWeightedEquiv S k hk).symm f)⟫_ℂ := by
          rw [LinearIsometryEquiv.apply_symm_apply]
      _ = _ := (unweightedToWeightedEquiv S k hk).inner_map_map _ _
  rw [hU]
  have hp := (ContinuousLinearMap.isPositive_def'.mp
    (isPositive_normHodgeBoundedOp S k hk hdeg hdn hup)).2
    ((unweightedToWeightedEquiv S k hk).symm f)
  rwa [ContinuousLinearMap.reApplyInnerSelf_apply] at hp

theorem opNorm_weightedDownBoundedOp_eq (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hdn : HasBoundedRawDownDeg S k) :
    ‖weightedDownBoundedOp S k hk hdeg hdn‖ = ‖normDownBoundedOp S k hk hdeg hdn‖ := by
  rw [weightedDownBoundedOp_def, LinearIsometryEquiv.conjStarAlgEquiv_apply,
    ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

theorem opNorm_weightedUpBoundedOp_eq (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hup : HasBoundedRawUpDeg S k) :
    ‖weightedUpBoundedOp S k hk hdeg hup‖ = ‖normUpBoundedOp S k hk hdeg hup‖ := by
  rw [weightedUpBoundedOp_def, LinearIsometryEquiv.conjStarAlgEquiv_apply,
    ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

theorem opNorm_weightedHodgeBoundedOp_eq (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hdn : HasBoundedRawDownDeg S k) (hup : HasBoundedRawUpDeg S k) :
    ‖weightedHodgeBoundedOp S k hk hdeg hdn hup‖ = ‖normHodgeBoundedOp S k hk hdeg hdn hup‖ := by
  rw [weightedHodgeBoundedOp_def, LinearIsometryEquiv.conjStarAlgEquiv_apply,
    ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

theorem opNorm_weightedHodgeBoundedOp_le (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hdn : HasBoundedRawDownDeg S k) (hup : HasBoundedRawUpDeg S k) :
    ‖weightedHodgeBoundedOp S k hk hdeg hdn hup‖ ≤ downDeg S k + upDeg S k :=
  (opNorm_weightedHodgeBoundedOp_eq S k hk hdeg hdn hup).trans_le
    (opNorm_normHodgeBoundedOp_le S k hk hdeg hdn hup)

theorem spectrum_weightedHodgeBoundedOp_eq (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hdn : HasBoundedRawDownDeg S k) (hup : HasBoundedRawUpDeg S k) :
    spectrum ℂ (weightedHodgeBoundedOp S k hk hdeg hdn hup) =
      spectrum ℂ (normHodgeBoundedOp S k hk hdeg hdn hup) := by
  rw [weightedHodgeBoundedOp_def]
  exact AlgEquiv.spectrum_eq (unweightedToWeightedEquiv S k hk).conjStarAlgEquiv.toAlgEquiv _

private lemma unitaryConj_toPMap_top {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    (U : H ≃ₗᵢ[ℂ] H') (T : H →L[ℂ] H) :
    LinearPMap.unitaryConj U ((T : H →ₗ[ℂ] H).toPMap ⊤) =
      ((U.conjStarAlgEquiv T : H' →ₗ[ℂ] H').toPMap ⊤) :=
  LinearPMap.ext (by ext x; simp) fun x _ _ ↦ by
    rw [LinearPMap.unitaryConj_apply]
    change U (T (U.symm x)) = U.conjStarAlgEquiv T x
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]

private lemma unitaryConj_unitaryConj_symm {H H' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (U : H ≃ₗᵢ[ℂ] H') (A : H' →ₗ.[ℂ] H') :
    LinearPMap.unitaryConj U (LinearPMap.unitaryConj U.symm A) = A :=
  LinearPMap.ext (by ext x; simp) fun x _ _ ↦ by
    rw [LinearPMap.unitaryConj_apply, LinearPMap.unitaryConj_apply]
    simp

/-- In the bounded-degree regime, the weighted Friedrichs Hodge operator `weightedHodgeBlockOpF`
is everywhere defined and coincides with `weightedHodgeBoundedOp` on all of `WeightedL2Cochain`. -/
theorem weightedHodgeBlockOpF_eq_toPMap_top (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hdn : HasBoundedRawDownDeg S k) (hup : HasBoundedRawUpDeg S k) :
    weightedHodgeBlockOpF S k hk hdeg =
      ((weightedHodgeBoundedOp S k hk hdeg hdn hup : _ →ₗ[ℂ] _).toPMap ⊤) := by
  have h1 := congr_arg (LinearPMap.unitaryConj (unweightedToWeightedEquiv S k hk))
    (unitaryConj_weightedHodgeBlockOpF S k hk hdeg)
  rw [unitaryConj_unitaryConj_symm (unweightedToWeightedEquiv S k hk),
    normHodgeBlockOpF_eq_toPMap_top S k hk hdeg hdn hup, unitaryConj_toPMap_top,
    ← weightedHodgeBoundedOp_def] at h1
  exact h1

/-- In the bounded-degree regime, `weightedDownBlockOpF` equals `weightedDownBoundedOp` globally on
`WeightedL2Cochain`. -/
theorem weightedDownBlockOpF_eq_toPMap_top (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hdn : HasBoundedRawDownDeg S k) :
    weightedDownBlockOpF S k hk hdeg =
      ((weightedDownBoundedOp S k hk hdeg hdn : _ →ₗ[ℂ] _).toPMap ⊤) := by
  have h1 := congr_arg (LinearPMap.unitaryConj (unweightedToWeightedEquiv S k hk))
    (unitaryConj_weightedDownBlockOpF S k hk hdeg)
  rw [unitaryConj_unitaryConj_symm (unweightedToWeightedEquiv S k hk),
    normDownBlockOpF_eq_toPMap_top S k hk hdeg hdn, unitaryConj_toPMap_top,
    ← weightedDownBoundedOp_def] at h1
  exact h1

/-- In the bounded-degree regime, `weightedUpBlockOpF` equals `weightedUpBoundedOp` globally on
`WeightedL2Cochain`. -/
theorem weightedUpBlockOpF_eq_toPMap_top (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hup : HasBoundedRawUpDeg S k) :
    weightedUpBlockOpF S k hk hdeg =
      ((weightedUpBoundedOp S k hk hdeg hup : _ →ₗ[ℂ] _).toPMap ⊤) := by
  have h1 := congr_arg (LinearPMap.unitaryConj (unweightedToWeightedEquiv S k hk))
    (unitaryConj_weightedUpBlockOpF S k hk hdeg)
  rw [unitaryConj_unitaryConj_symm (unweightedToWeightedEquiv S k hk),
    normUpBlockOpF_eq_toPMap_top S k hk hdeg hup, unitaryConj_toPMap_top,
    ← weightedUpBoundedOp_def] at h1
  exact h1

/-- Global operator sum `\Delta_k^{\mathrm{F}} = (\mathbf{L}_k^-)^{\mathrm{F}} +
(\mathbf{L}_k^+)^{\mathrm{F}}` on all of `WeightedL2Cochain S k hk` in the bounded regime. -/
theorem weightedHodgeBlockOpF_eq_add_of_bounded (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hdn : HasBoundedRawDownDeg S k) (hup : HasBoundedRawUpDeg S k) :
    weightedHodgeBlockOpF S k hk hdeg =
      weightedDownBlockOpF S k hk hdeg + weightedUpBlockOpF S k hk hdeg := by
  rw [weightedHodgeBlockOpF_eq_toPMap_top S k hk hdeg hdn hup,
    weightedDownBlockOpF_eq_toPMap_top S k hk hdeg hdn,
    weightedUpBlockOpF_eq_toPMap_top S k hk hdeg hup]
  refine LinearPMap.ext (by simp [LinearPMap.add_domain]) fun f _ _ ↦ ?_
  rw [LinearPMap.add_apply]
  change weightedHodgeBoundedOp S k hk hdeg hdn hup f =
    weightedDownBoundedOp S k hk hdeg hdn f + weightedUpBoundedOp S k hk hdeg hup f
  rw [weightedHodgeBoundedOp_eq_add, add_apply]

/-! #### Horak–Jost normalized up-Laplacian bound (`D_k^{↑,HJ} ≤ 1 ⟹ ‖𝕃_k^+‖ ≤ k + 2`) -/

/-- When the raw Horak–Jost up-degree satisfies `D_k^{\uparrow,\mathrm{HJ}} \le 1`, the
multiplicity-scaled up-degree satisfies `D_k^\uparrow \le k + 2`. -/
theorem upDeg_le_of_rawUpDeg_le_one (S : WeightedFlagComplex V n) {k : ℕ}
    (h1 : rawUpDeg S k ≤ 1) : upDeg S k ≤ (k + 2 : ℝ) := by
  rw [upDeg_def]
  calc ((k + 2 : ℕ) : ℝ) * rawUpDeg S k ≤ ((k + 2 : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = (k + 2 : ℝ) := by push_cast; ring

/-- Pointwise bound `rawUpDegreeAt S x ≤ 1` for all ordered `k`-cliques implies both
`HasBoundedRawUpDeg S k` and `upDeg S k ≤ k + 2`. -/
theorem hasBoundedRawUpDeg_and_upDeg_le_of_rawUpDegreeAt_le_one (S : WeightedFlagComplex V n)
    {k : ℕ} (h1 : ∀ x : OrderedClique S.graph.toSimpleGraph k, rawUpDegreeAt S x ≤ 1) :
    HasBoundedRawUpDeg S k ∧ upDeg S k ≤ (k + 2 : ℝ) := by
  have hbdd : HasBoundedRawUpDeg S k :=
    (hasBoundedRawUpDeg_def S k).mpr fun _ ↦ ⟨1, by rintro _ ⟨x, rfl⟩; exact h1 x⟩
  have hraw : rawUpDeg S k ≤ 1 := by
    rw [rawUpDeg_def]; split_ifs with hlt
    · rcases isEmpty_or_nonempty (OrderedClique S.graph.toSimpleGraph k) with hE | hne
      · rw [Set.range_eq_empty, Real.sSup_empty]; norm_num
      · exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact h1 x)
    · norm_num
  exact ⟨hbdd, upDeg_le_of_rawUpDeg_le_one S hraw⟩

/-- Horak–Jost normalized up-Laplacian operator-norm bound: when `D_k^{\uparrow,\mathrm{HJ}} \le 1`,
`\|\mathbb{L}_k^+\| \le k + 2`. -/
theorem opNorm_normUpBoundedOp_le_of_rawUpDeg_le_one (S : WeightedFlagComplex V n) (k : ℕ)
    (hk : k ≤ n) (hdeg : S.HasFiniteUpDegrees) (hup : HasBoundedRawUpDeg S k)
    (h1 : rawUpDeg S k ≤ 1) : ‖normUpBoundedOp S k hk hdeg hup‖ ≤ (k + 2 : ℝ) :=
  (opNorm_normUpBoundedOp_le S k hk hdeg hup).trans (upDeg_le_of_rawUpDeg_le_one S h1)

/-- Horak–Jost normalized up-Laplacian spectral inclusion: when `D_k^{\uparrow,\mathrm{HJ}} \le 1`,
`\mathrm{spec}_{\mathbb{R}}(\mathbb{L}_k^+) \subseteq [0, k + 2]`. -/
theorem spectrum_real_normUpBoundedOp_subset_Icc_of_le_one (S : WeightedFlagComplex V n) (k : ℕ)
    (hk : k ≤ n) (hdeg : S.HasFiniteUpDegrees) (hup : HasBoundedRawUpDeg S k)
    (h1 : rawUpDeg S k ≤ 1) :
    spectrum ℝ (normUpBoundedOp S k hk hdeg hup) ⊆ Set.Icc 0 (k + 2) := by
  intro r hr
  have hsub := spectrum_real_normUpBoundedOp_subset_Icc S k hk hdeg hup hr
  exact ⟨hsub.1, hsub.2.trans (upDeg_le_of_rawUpDeg_le_one S h1)⟩

/-! #### Degree-`0` normalized graph Laplacian consequences -/

/-- At degree `k = 0`, `rawUpDegreeAt S x` equals `S.graph.normalizedDegree (x.1 0)`. -/
theorem rawUpDegreeAt_zero_eq_normalizedDegree (S : WeightedFlagComplex V n)
    (x : OrderedClique S.graph.toSimpleGraph 0) :
    rawUpDegreeAt S x = S.graph.normalizedDegree (x.1 0) := by
  rw [rawUpDegreeAt_def, S.faceDegree_def, WeightedGraph.normalizedDegree_def,
    S.weightOnClique_def, S.weight_zero]
  congr 1
  have hcn : commonNeighbors S.graph.toSimpleGraph x =
      { z : V | S.graph.toSimpleGraph.Adj (x.1 0) z } := by
    ext z; simp only [mem_commonNeighbors_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h 0, fun h j ↦ by rw [Fin.eq_zero j]; exact h⟩
  have hterm : ∀ z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x },
      S.weightOnClique (x.insertAt 0 z.1 z.2) = S.graph.m₁ (x.1 0) z.1 := fun z ↦ by
    rw [S.weightOnClique_def, S.weight_one, OrderedClique.insertAt_apply_same]
    have h1 : (x.insertAt 0 z.1 z.2).1 1 = x.1 0 :=
      x.insertAt_apply_succAbove 0 z.1 z.2 0
    rw [h1, S.graph.m₁_symm]
  simp_rw [hterm]
  exact tsum_subtype_eq_of_support_subset fun z hz ↦ by
    rw [hcn, Set.mem_ofPred_eq, WeightedGraph.toSimpleGraph_adj]
    exact lt_of_le_of_ne (S.graph.m₁_nonneg _ _) (Ne.symm hz)

/-- The range of `rawUpDegreeAt S (m := 0)` equals the range of `S.graph.normalizedDegree`. -/
theorem range_rawUpDegreeAt_zero_eq (S : WeightedFlagComplex V n) :
    Set.range (rawUpDegreeAt S (m := 0)) = Set.range S.graph.normalizedDegree := by
  ext r; constructor
  · rintro ⟨x, rfl⟩; exact ⟨x.1 0, (rawUpDegreeAt_zero_eq_normalizedDegree S x).symm⟩
  · rintro ⟨v, rfl⟩
    let x : OrderedClique S.graph.toSimpleGraph 0 :=
      ⟨fun _ ↦ v, fun i j hij ↦ (hij (by rw [Fin.eq_zero i, Fin.eq_zero j])).elim⟩
    exact ⟨x, rawUpDegreeAt_zero_eq_normalizedDegree S x⟩

/-- Degree-`0` up-degree identity `D_0^\uparrow = 2 \sup_x d_{\mathcal{V}}(x)`. -/
theorem upDeg_zero_eq_two_mul_sup_normalizedDegree (S : WeightedFlagComplex V n) :
    upDeg S 0 = 2 * sSup (Set.range S.graph.normalizedDegree) := by
  rw [upDeg_def, rawUpDeg_def,
    ite_eq_left (Nat.lt_of_lt_of_le zero_lt_one S.hn),
    range_rawUpDegreeAt_zero_eq]
  norm_num

theorem hasBoundedRawUpDeg_zero_iff (S : WeightedFlagComplex V n) :
    HasBoundedRawUpDeg S 0 ↔ BddAbove (Set.range S.graph.normalizedDegree) := by
  rw [hasBoundedRawUpDeg_def, range_rawUpDegreeAt_zero_eq]
  have hpos : 0 < n := Nat.lt_of_lt_of_le zero_lt_one S.hn
  simp [hpos]

/-- General degree-`0` normalized graph Laplacian norm bound:
`\|\widetilde{\Delta}_0\| \le 2 \sup_x d_{\mathcal{V}}(x)`. -/
theorem opNorm_normHodgeBoundedOp_zero_le (S : WeightedFlagComplex V n)
    (hdeg : S.HasFiniteUpDegrees) (hbd : BddAbove (Set.range S.graph.normalizedDegree)) :
    ‖normHodgeBoundedOp S 0 (Nat.zero_le n) hdeg (hasBoundedRawDownDeg_zero S)
        ((hasBoundedRawUpDeg_zero_iff S).mpr hbd)‖ ≤
      2 * sSup (Set.range S.graph.normalizedDegree) := by
  have h := opNorm_normHodgeBoundedOp_le S 0 (Nat.zero_le n) hdeg
    (hasBoundedRawDownDeg_zero S) ((hasBoundedRawUpDeg_zero_iff S).mpr hbd)
  rwa [downDeg_zero, zero_add, upDeg_zero_eq_two_mul_sup_normalizedDegree] at h

/-- When `m_0(x) = \sum_y m_1(x, y)` for every vertex `x`, the normalized vertex degree is
identically `1`. -/
theorem normalizedDegree_eq_one_of_m₀_eq_tsum (S : WeightedFlagComplex V n)
    (hm : ∀ x : V, S.graph.m₀ x = ∑' y : V, S.graph.m₁ x y) (x : V) :
    S.graph.normalizedDegree x = 1 := by
  rw [WeightedGraph.normalizedDegree_def, ← hm x, inv_mul_cancel₀ (S.graph.m₀_ne_zero x)]

/-- When `d_{\mathcal{V}}(x) \le 1` for all `x`, the degree-`0` up-degree satisfies
`D_0^\uparrow \le 2`. -/
theorem upDeg_zero_le_two_of_normalizedDegree_le_one (S : WeightedFlagComplex V n)
    (h1 : ∀ v : V, S.graph.normalizedDegree v ≤ 1) : upDeg S 0 ≤ 2 := by
  rw [upDeg_zero_eq_two_mul_sup_normalizedDegree]
  rcases isEmpty_or_nonempty V with hE | hne
  · rw [Set.range_eq_empty, Real.sSup_empty, mul_zero]; norm_num
  · have hsup : sSup (Set.range S.graph.normalizedDegree) ≤ 1 :=
      csSup_le (Set.range_nonempty _) (by rintro _ ⟨v, rfl⟩; exact h1 v)
    linarith

/-- When `d_{\mathcal{V}}(x) = 1` for all `x` on a nonempty vertex set, `D_0^\uparrow = 2`. -/
theorem upDeg_zero_eq_two_of_normalizedDegree_eq_one (S : WeightedFlagComplex V n) [Nonempty V]
    (h1 : ∀ v : V, S.graph.normalizedDegree v = 1) : upDeg S 0 = 2 := by
  rw [upDeg_zero_eq_two_mul_sup_normalizedDegree]
  have hrng : Set.range S.graph.normalizedDegree = {1} := by
    ext r; simp only [Set.mem_range, h1, exists_const, Set.mem_singleton_iff, eq_comm]
  rw [hrng, csSup_singleton, mul_one]

/-- When `d_{\mathcal{V}}(x) \le 1` for all `x`, the real spectrum of `\widetilde{\Delta}_0` lies
in `[0, 2]`. -/
theorem spectrum_real_normHodgeBoundedOp_zero_subset_Icc_two (S : WeightedFlagComplex V n)
    (hdeg : S.HasFiniteUpDegrees) (h1 : ∀ v : V, S.graph.normalizedDegree v ≤ 1) :
    have hbd : BddAbove (Set.range S.graph.normalizedDegree) :=
      ⟨1, by rintro _ ⟨v, rfl⟩; exact h1 v⟩
    spectrum ℝ (normHodgeBoundedOp S 0 (Nat.zero_le n) hdeg (hasBoundedRawDownDeg_zero S)
      ((hasBoundedRawUpDeg_zero_iff S).mpr hbd)) ⊆ Set.Icc 0 2 := by
  intro hbd r hr
  have hsub := spectrum_real_normHodgeBoundedOp_subset_Icc S 0 (Nat.zero_le n) hdeg
    (hasBoundedRawDownDeg_zero S) ((hasBoundedRawUpDeg_zero_iff S).mpr hbd) hr
  rw [downDeg_zero, zero_add] at hsub
  exact ⟨hsub.1, hsub.2.trans (upDeg_zero_le_two_of_normalizedDegree_le_one S h1)⟩

/-- Classical normalized graph Laplacian spectral containment `\mathrm{spec}_{\mathbb{R}}
(\widetilde{\Delta}_0) \subseteq [0, 2]` under the vertex normalization
`m_0(x) = \sum_y m_1(x, y)`. -/
theorem spectrum_real_normHodgeBoundedOp_zero_subset_Icc_two_of_m₀_eq_tsum
    (S : WeightedFlagComplex V n) (hdeg : S.HasFiniteUpDegrees)
    (hm : ∀ x : V, S.graph.m₀ x = ∑' y : V, S.graph.m₁ x y) :
    have hbd : BddAbove (Set.range S.graph.normalizedDegree) :=
      ⟨1, by rintro _ ⟨v, rfl⟩; exact (normalizedDegree_eq_one_of_m₀_eq_tsum S hm v).le⟩
    spectrum ℝ (normHodgeBoundedOp S 0 (Nat.zero_le n) hdeg (hasBoundedRawDownDeg_zero S)
      ((hasBoundedRawUpDeg_zero_iff S).mpr hbd)) ⊆ Set.Icc 0 2 := by
  intro hbd r hr
  exact spectrum_real_normHodgeBoundedOp_zero_subset_Icc_two S hdeg
    (fun v ↦ (normalizedDegree_eq_one_of_m₀_eq_tsum S hm v).le) hr

end FormBoundsAndBoundedOps

end Papers.arxiv_2510_15546

end
