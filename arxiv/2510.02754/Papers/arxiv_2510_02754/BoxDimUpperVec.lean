module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lai Jiang, Xiao-Hui Li, Zhen Liang, Huo-Jun
   Ruan, "Box dimension of the graphs of recurrent fractal interpolation functions",
   arXiv:2510.02754, https://arxiv.org/abs/2510.02754. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02754.BoxDimInvariance

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.UniformSpace.Compact

/-!
# Oscillation-Vector Recurrences

Formalizes Section 5.1 of `RFIF-JLLR-1002.tex`: the restricted oscillation vector
$V(f, r, k, p)$, error vector $\xi_{r, k}$, complementary oscillation vector
$\widetilde{V}(f, r, k, p)$, and the oscillation-vector recurrence inequalities (`lem:2-3`,
`eq:xiup`, `thm:vsm-pass-tmp`).

## Main declarations

- `Papers.arxiv_2510_02754.GenAffineRFIF.gridOscSum`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.gridOscVec`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.errorCoeff`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.errorVec`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.complementOscSum`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.complementOscVec`
- `Papers.arxiv_2510_02754.GenAffineRFIF.sum_gridOscSum_child_le`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.le_sum_gridOscSum_child` (`lem:2-3`)
- `Papers.arxiv_2510_02754.GenAffineRFIF.sum_errorVec_le` (`eq:xiup`)
- `Papers.arxiv_2510_02754.GenAffineRFIF.restrictedLowerMatrix_mulVec_le_gridOscVec_succ`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.gridOscVec_succ_le_restrictedUpperMatrix_mulVec`
  (`thm:vsm-pass-tmp`)

## Source correspondence

- `RFIF-JLLR-1002.tex`:
  - Section 5.1 (`L1268-L1347`): `lem:2-3`, `eq:xiup`, `thm:vsm-pass-tmp`
-/

public section

namespace Papers.arxiv_2510_02754

open Filter Metric Set
open scoped ENNReal Matrix NNReal Topology

namespace GenAffineRFIF

section OscillationVector

/-- Grid-interval oscillation sum $O_{T_r, p}(f, I_{r, i}^{m+1})$ for `i : Fin (g.gridCount r m)`.
-/
noncomputable def gridOscSum (g : GenAffineRFIF) (r : Fin g.sccCount) (m p : ℕ)
    (i : Fin (g.gridCount r m)) : ℝ :=
  oscSum (g.period r) p g.toRFIFData.rfifFun (g.gridLeft r m i) (g.gridRight r m i)

/-- Definitional unfolding of `gridOscSum`. -/
lemma gridOscSum_def (g : GenAffineRFIF) (r : Fin g.sccCount) (m p : ℕ)
    (i : Fin (g.gridCount r m)) :
    g.gridOscSum r m p i =
      oscSum (g.period r) p g.toRFIFData.rfifFun (g.gridLeft r m i) (g.gridRight r m i) := by
  rfl

/-- Nonnegativity `0 ≤ g.gridOscSum r m p i`. -/
theorem gridOscSum_nonneg (g : GenAffineRFIF) (r : Fin g.sccCount) (m p : ℕ)
    (i : Fin (g.gridCount r m)) : 0 ≤ g.gridOscSum r m p i := by
  rw [gridOscSum_def]
  exact oscSum_nonneg _ _ _ _ _

/-- Restricted oscillation vector $V(f, r, m+1, p)$ on $\Theta_{r, m+1}$ (`L1309-L1312`). -/
noncomputable def gridOscVec (g : GenAffineRFIF) (r : Fin g.sccCount) (m p : ℕ) :
    ↥(g.thetaSet r m : Set (Fin (g.gridCount r m))) → ℝ :=
  fun i ↦ g.gridOscSum r m p i.1

/-- Entry formula for `gridOscVec`. -/
@[simp]
theorem gridOscVec_apply (g : GenAffineRFIF) (r : Fin g.sccCount) (m p : ℕ)
    (i : ↥(g.thetaSet r m : Set (Fin (g.gridCount r m)))) :
    g.gridOscVec r m p i = g.gridOscSum r m p i.1 := by
  rfl

/-- Nonnegativity `0 ≤ g.gridOscVec r m p i`. -/
theorem gridOscVec_nonneg (g : GenAffineRFIF) (r : Fin g.sccCount) (m p : ℕ)
    (i : ↥(g.thetaSet r m : Set (Fin (g.gridCount r m)))) :
    0 ≤ g.gridOscVec r m p i :=
  g.gridOscSum_nonneg r m p i.1

/-- Error coefficient $\xi_{r, m+1, i}$ (`L1282`) on $D_{r, i}^{m+1}$ with bound $M_{f,
B_{r, m+1}}$. -/
noncomputable def errorCoeff (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) : ℝ :=
  2 * absSupOn g.toRFIFData.rfifFun (g.basicSet r (m + 1)) *
      (eVariationOn (g.S (g.gridOwner r m i)) (g.gridDomain r m i)).toReal +
    (eVariationOn (g.q (g.gridOwner r m i)) (g.gridDomain r m i)).toReal

/-- Definitional unfolding of `errorCoeff`. -/
lemma errorCoeff_def (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) :
    g.errorCoeff r m i =
      2 * absSupOn g.toRFIFData.rfifFun (g.basicSet r (m + 1)) *
          (eVariationOn (g.S (g.gridOwner r m i)) (g.gridDomain r m i)).toReal +
        (eVariationOn (g.q (g.gridOwner r m i)) (g.gridDomain r m i)).toReal := by
  rfl

/-- Nonnegativity `0 ≤ g.errorCoeff r m i`. -/
theorem errorCoeff_nonneg (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) : 0 ≤ g.errorCoeff r m i := by
  rw [errorCoeff_def]
  exact add_nonneg (mul_nonneg (mul_nonneg zero_le_two (absSupOn_nonneg _ _)) ENNReal.toReal_nonneg)
    ENNReal.toReal_nonneg

/-- Error vector $\xi_{r, m+1}$ indexed by $\Theta_{r, m+1}$ (`L1313`). -/
noncomputable def errorVec (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    ↥(g.thetaSet r m : Set (Fin (g.gridCount r m))) → ℝ :=
  fun i ↦ g.errorCoeff r m i.1

/-- Entry formula for `errorVec`. -/
@[simp]
theorem errorVec_apply (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : ↥(g.thetaSet r m : Set (Fin (g.gridCount r m)))) :
    g.errorVec r m i = g.errorCoeff r m i.1 := by
  rfl

/-- Nonnegativity `0 ≤ g.errorVec r m i`. -/
theorem errorVec_nonneg (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : ↥(g.thetaSet r m : Set (Fin (g.gridCount r m)))) :
    0 ≤ g.errorVec r m i :=
  g.errorCoeff_nonneg r m i.1

/-- Complementary child oscillation sum $O_{T_r, p}^*(f, I_{r, i}^{m+1})$ (`L1321`). -/
noncomputable def complementOscSum (g : GenAffineRFIF) (r : Fin g.sccCount) (m p : ℕ)
    (i : Fin (g.gridCount r m)) : ℝ :=
  ∑ i' ∈ @Finset.filter (Fin (g.gridCount r (m + 1)))
      (fun i' ↦
        g.gridInterval r (m + 1) i' ⊆ g.gridInterval r m i \ interior (g.basicSet r (m + 2)))
      (Classical.decPred _) Finset.univ,
    g.gridOscSum r (m + 1) p i'

/-- Characterization of level-`(m+2)` intervals in $I_{r, i}^{m+1} \setminus (B_{r, m+2})^\circ$
as children outside $\Theta_{r, m+2}$. -/
theorem gridInterval_succ_subset_sdiff_interior_iff (g : GenAffineRFIF) (r : Fin g.sccCount)
    (m : ℕ) (i : Fin (g.gridCount r m)) (i' : Fin (g.gridCount r (m + 1))) :
    g.gridInterval r (m + 1) i' ⊆ g.gridInterval r m i \ interior (g.basicSet r (m + 2)) ↔
      (∃ c : Fin (g.period r), i' = g.gridChild r m i c) ∧ i' ∉ g.thetaSet r (m + 1) := by
  constructor
  · intro hsub
    refine ⟨(g.gridInterval_succ_subset_iff_exists_gridChild r m i i').mp
        (hsub.trans Set.sdiff_subset), fun hmem ↦ ?_⟩
    obtain ⟨z, hz⟩ := g.gridInterval_interior_nonempty r (m + 1) i'
    have hz_in : z ∈ interior (g.basicSet r (m + 2)) :=
      interior_mono ((g.mem_thetaSet_iff_subset_basicSet r (m + 1) i').mp hmem) hz
    exact (hsub (interior_subset hz)).2 hz_in
  · rintro ⟨⟨c, rfl⟩, hnot⟩
    refine Set.subset_sdiff.mpr ⟨g.gridInterval_gridChild_subset r m i c, ?_⟩
    rw [disjoint_left]
    intro x hxI hx_int
    have hcl : closure (interior (g.gridInterval r (m + 1) (g.gridChild r m i c))) =
        g.gridInterval r (m + 1) (g.gridChild r m i c) := by
      rw [g.gridInterval_eq_Icc, interior_Icc,
        closure_Ioo (g.gridLeft_lt_gridRight r (m + 1) _).ne]
    rw [← hcl, mem_closure_iff_nhds] at hxI
    obtain ⟨z, hz_intB, hz_intI⟩ := hxI (interior (g.basicSet r (m + 2)))
      (isOpen_interior.mem_nhds hx_int)
    have hemp := g.interior_gridInterval_inter_basicSet_empty r (m + 1) hnot
    rw [interior_inter] at hemp
    have hz_in : z ∈ interior (g.basicSet r ((m + 1) + 1)) := hz_intB
    exact (hemp ▸ ⟨hz_intI, hz_in⟩ : z ∈ (∅ : Set ℝ))

/-- Child-indexed formula for `complementOscSum`. -/
theorem complementOscSum_eq_sum_child (g : GenAffineRFIF) (r : Fin g.sccCount) (m p : ℕ)
    (i : Fin (g.gridCount r m)) :
    g.complementOscSum r m p i =
      ∑ c : Fin (g.period r),
        if g.gridChild r m i c ∉ g.thetaSet r (m + 1) then
          g.gridOscSum r (m + 1) p (g.gridChild r m i c)
        else 0 := by
  classical
  let S := @Finset.filter (Fin (g.gridCount r (m + 1)))
    (fun i' ↦ g.gridInterval r (m + 1) i' ⊆ g.gridInterval r m i \ interior (g.basicSet r (m + 2)))
    (Classical.decPred _) Finset.univ
  let C : Finset (Fin (g.period r)) := Finset.univ.filter fun c ↦
    g.gridChild r m i c ∉ g.thetaSet r (m + 1)
  have hC : (∑ c : Fin (g.period r),
      if g.gridChild r m i c ∉ g.thetaSet r (m + 1) then
        g.gridOscSum r (m + 1) p (g.gridChild r m i c)
      else 0) = ∑ c ∈ C, g.gridOscSum r (m + 1) p (g.gridChild r m i c) := by
    rw [← Finset.sum_filter (p := fun c ↦ g.gridChild r m i c ∉ g.thetaSet r (m + 1))]
  rw [complementOscSum, hC]
  refine Finset.sum_bij (fun i' hi' ↦
      ((g.gridInterval_succ_subset_sdiff_interior_iff r m i i').mp
        (Finset.mem_filter.mp hi').2).1.choose) ?_ ?_ ?_ ?_
  · intro i' hi'
    have hspec := ((g.gridInterval_succ_subset_sdiff_interior_iff r m i i').mp
      (Finset.mem_filter.mp hi').2)
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← hspec.1.choose_spec]
    exact hspec.2
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 := ((g.gridInterval_succ_subset_sdiff_interior_iff r m i i₁).mp
      (Finset.mem_filter.mp hi₁).2).1.choose_spec
    have h2 := ((g.gridInterval_succ_subset_sdiff_interior_iff r m i i₂).mp
      (Finset.mem_filter.mp hi₂).2).1.choose_spec
    rw [h1, h2, heq]
  · intro c hc
    rw [Finset.mem_filter] at hc
    have hi' : g.gridChild r m i c ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
        g.gridInterval_succ_subset_sdiff_interior_iff]
      exact ⟨⟨c, rfl⟩, hc.2⟩
    refine ⟨g.gridChild r m i c, hi', ?_⟩
    have hspec := ((g.gridInterval_succ_subset_sdiff_interior_iff r m i _).mp
      (Finset.mem_filter.mp hi').2).1.choose_spec
    exact (Prod.mk.inj (g.gridChild_injective r m hspec)).2.symm
  · intro i' hi'
    have h1 := ((g.gridInterval_succ_subset_sdiff_interior_iff r m i i').mp
      (Finset.mem_filter.mp hi').2).1.choose_spec
    rw [← h1]

/-- Complementary oscillation vector $\widetilde{V}(f, r, m+1, p)$ (`L1323`). -/
noncomputable def complementOscVec (g : GenAffineRFIF) (r : Fin g.sccCount) (m p : ℕ) :
    ↥(g.thetaSet r m : Set (Fin (g.gridCount r m))) → ℝ :=
  fun i ↦ g.complementOscSum r m p i.1

/-- Entry formula for `complementOscVec`. -/
@[simp]
theorem complementOscVec_apply (g : GenAffineRFIF) (r : Fin g.sccCount) (m p : ℕ)
    (i : ↥(g.thetaSet r m : Set (Fin (g.gridCount r m)))) :
    g.complementOscVec r m p i = g.complementOscSum r m p i.1 := by
  rfl

/-- Nonnegativity `0 ≤ g.complementOscVec r m p i`. -/
theorem complementOscVec_nonneg (g : GenAffineRFIF) (r : Fin g.sccCount) (m p : ℕ)
    (i : ↥(g.thetaSet r m : Set (Fin (g.gridCount r m)))) :
    0 ≤ g.complementOscVec r m p i := by
  rw [complementOscVec_apply, complementOscSum_eq_sum_child]
  refine Finset.sum_nonneg fun c _ ↦ ?_
  by_cases hc : g.gridChild r m i.1 c ∈ g.thetaSet r (m + 1)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd hc h]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]; exact g.gridOscSum_nonneg r (m + 1) p _

end OscillationVector

section RecurrenceLemmas

private lemma sum_eVariationOn_grid_le {h : ℝ → ℝ} {x₀ δ A B : ℝ} (hδ : 0 < δ)
    {K : Finset ℕ} (hsub : ∀ k ∈ K, Icc (x₀ + (k : ℝ) * δ) (x₀ + ((k : ℝ) + 1) * δ) ⊆ Icc A B)
    (hbv : BoundedVariationOn h (Icc A B)) :
    ∑ k ∈ K, (eVariationOn h (Icc (x₀ + (k : ℝ) * δ) (x₀ + ((k : ℝ) + 1) * δ))).toReal ≤
      (eVariationOn h (Icc A B)).toReal := by
  by_cases hne : K.Nonempty
  · set kmin := K.min' hne
    set kmax := K.max' hne + 1
    have hmin_le : kmin ≤ kmax := Nat.le_succ_of_le (K.min'_le _ (K.max'_mem hne))
    set pt : ℕ → ℝ := fun t ↦ x₀ + ((kmin + t : ℕ) : ℝ) * δ
    have hpt_mono : Monotone pt := fun s t hst ↦ by
      dsimp only [pt]; gcongr
    set n := kmax - kmin
    have hsum_ev := eVariationOn.sum' h hpt_mono (n := n)
    have hpt_sub : Icc (pt 0) (pt n) ⊆ Icc A B := by
      have h0 : x₀ + (kmin : ℝ) * δ ∈ Icc A B := by
        refine hsub kmin (K.min'_mem hne) (left_mem_Icc.mpr ?_)
        linarith
      have h1 : x₀ + ((K.max' hne : ℝ) + 1) * δ ∈ Icc A B := by
        refine hsub (K.max' hne) (K.max'_mem hne) (right_mem_Icc.mpr ?_)
        linarith
      intro y hy
      have hy0 : x₀ + (kmin : ℝ) * δ ≤ y := by simpa [pt] using hy.1
      have hy1 : y ≤ x₀ + ((K.max' hne : ℝ) + 1) * δ := by
        have hkn : kmin + n = K.max' hne + 1 := by dsimp only [n, kmax, kmin]; omega
        have hy' := hy.2
        dsimp only [pt] at hy'
        rw [hkn, Nat.cast_add, Nat.cast_one] at hy'
        exact hy'
      exact ⟨h0.1.trans hy0, hy1.trans h1.2⟩
    have hbv_range : ∀ t ∈ Finset.range n,
        eVariationOn h (Icc (pt t) (pt (t + 1))) ≠ ⊤ := fun t ht ↦ by
      refine ne_top_of_le_ne_top hbv (eVariationOn.mono h fun y hy ↦ hpt_sub ?_)
      have htn : t + 1 ≤ n := Finset.mem_range.mp ht
      exact ⟨(hpt_mono (Nat.zero_le t)).trans hy.1, hy.2.trans (hpt_mono htn)⟩
    have hsum_real :
        ∑ t ∈ Finset.range n, (eVariationOn h (Icc (pt t) (pt (t + 1)))).toReal ≤
          (eVariationOn h (Icc A B)).toReal := by
      rw [← ENNReal.toReal_sum hbv_range, hsum_ev]
      exact ENNReal.toReal_mono hbv (eVariationOn.mono h hpt_sub)
    let g_ev : ℕ → ℝ := fun t ↦ (eVariationOn h (Icc (pt t) (pt (t + 1)))).toReal
    have himg : ∑ t ∈ K.image (fun k ↦ k - kmin), g_ev t =
        ∑ k ∈ K, (eVariationOn h (Icc (x₀ + (k : ℝ) * δ) (x₀ + ((k : ℝ) + 1) * δ))).toReal := by
      rw [Finset.sum_image (f := g_ev) fun k₁ hk₁ k₂ hk₂ heq ↦ by
        have h1 := K.min'_le k₁ hk₁; have h2 := K.min'_le k₂ hk₂; omega]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_min : kmin ≤ k := K.min'_le k hk
      dsimp only [g_ev, pt]
      rw [Nat.add_sub_cancel' hk_min, show kmin + (k - kmin + 1) = k + 1 by omega,
        Nat.cast_add, Nat.cast_one]
    calc ∑ k ∈ K, (eVariationOn h (Icc (x₀ + (k : ℝ) * δ) (x₀ + ((k : ℝ) + 1) * δ))).toReal
        = ∑ t ∈ K.image (fun k ↦ k - kmin), g_ev t := himg.symm
      _ ≤ ∑ t ∈ Finset.range n, g_ev t := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht ↦ ?_)
            (fun _ _ _ ↦ ENNReal.toReal_nonneg)
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht
          have hk_min : kmin ≤ k := K.min'_le k hk
          have hk_max : k ≤ K.max' hne := K.le_max' k hk
          refine Finset.mem_range.mpr ?_
          dsimp only [n, kmax, kmin] at hk_min ⊢
          omega
      _ ≤ (eVariationOn h (Icc A B)).toReal := hsum_real
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact ENNReal.toReal_nonneg

private lemma min_max_L_gridInterval_eq (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    {i j : Fin (g.gridCount r m)} {c : Fin (g.period r)}
    (hdom : g.gridDomain r (m + 1) (g.gridChild r m i c) = g.gridInterval r m j) :
    min (g.L (g.gridOwner r m i) (g.gridLeft r m j))
        (g.L (g.gridOwner r m i) (g.gridRight r m j)) =
      g.gridLeft r (m + 1) (g.gridChild r m i c) ∧
    max (g.L (g.gridOwner r m i) (g.gridLeft r m j))
        (g.L (g.gridOwner r m i) (g.gridRight r m j)) =
      g.gridRight r (m + 1) (g.gridChild r m i c) := by
  have him := (g.gridInterval_subset_gridDomain_of_gridDomain_gridChild_eq r m hdom).2
  rw [g.gridInterval_eq_Icc r m j,
    g.image_L_Icc_min_max (g.gridOwner r m i) (g.gridLeft_lt_gridRight r m j).le,
    g.gridInterval_eq_Icc r (m + 1) (g.gridChild r m i c)] at him
  exact (Icc_eq_Icc_iff (min_le_max (a := g.L (g.gridOwner r m i) (g.gridLeft r m j))
    (b := g.L (g.gridOwner r m i) (g.gridRight r m j)))).mp him

private noncomputable def childThetaFilter (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) : Finset (Fin (g.gridCount r (m + 1))) :=
  @Finset.filter (Fin (g.gridCount r (m + 1)))
    (fun i' ↦ i' ∈ g.thetaSet r (m + 1) ∧ g.gridInterval r (m + 1) i' ⊆ g.gridInterval r m i)
    (Classical.decPred _) Finset.univ

private lemma mem_childThetaFilter_iff (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) (i' : Fin (g.gridCount r (m + 1))) :
    i' ∈ childThetaFilter g r m i ↔
      i' ∈ g.thetaSet r (m + 1) ∧ g.gridInterval r (m + 1) i' ⊆ g.gridInterval r m i := by
  classical
  simp [childThetaFilter]

private lemma lem_2_3_aux (g : GenAffineRFIF) (r : Fin g.sccCount) (m p : ℕ)
    (i : Fin (g.gridCount r m)) :
    (∑ i' ∈ childThetaFilter g r m i, g.gridOscSum r (m + 1) p i') ≤
      (∑ j ∈ g.thetaSet r m, g.upperMatrix r m i j * g.gridOscSum r m p j) + g.errorCoeff r m i ∧
    (∑ j ∈ g.thetaSet r m, g.lowerMatrix r m i j * g.gridOscSum r m p j) - g.errorCoeff r m i ≤
      ∑ i' ∈ childThetaFilter g r m i, g.gridOscSum r (m + 1) p i' := by
  classical
  let n := g.gridOwner r m i
  let f := g.toRFIFData.rfifFun
  let S_dom : Finset (Fin (g.gridCount r m)) :=
    g.thetaSet r m |>.filter fun j ↦ g.gridInterval r m j ⊆ g.gridDomain r m i
  let oscIm : Fin (g.gridCount r m) → ℝ := fun j ↦
    oscSum (g.period r) p f
      (min (g.L n (g.gridLeft r m j)) (g.L n (g.gridRight r m j)))
      (max (g.L n (g.gridLeft r m j)) (g.L n (g.gridRight r m j)))
  have hex_dom : ∀ i' ∈ childThetaFilter g r m i, ∃ j ∈ S_dom,
      ∃ c : Fin (g.period r), i' = g.gridChild r m i c ∧
        g.gridDomain r (m + 1) i' = g.gridInterval r m j := fun i' hi' ↦ by
    obtain ⟨hi'_th, hi'_sub⟩ := (mem_childThetaFilter_iff g r m i i').mp hi'
    obtain ⟨c, rfl⟩ := (g.gridInterval_succ_subset_iff_exists_gridChild r m i i').mp hi'_sub
    obtain ⟨i₁, c₁, j, _, hj, heq_ch, hdom⟩ :=
      g.exists_mem_thetaSet_gridDomain_eq_of_mem_thetaSet_succ r m hi'_th
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (g.gridChild_injective r m heq_ch)
    have hsub_dom := (g.gridInterval_subset_gridDomain_of_gridDomain_gridChild_eq r m hdom).1
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hsub_dom⟩, c, rfl, hdom⟩
  have hsum_eq : ∑ i' ∈ childThetaFilter g r m i, g.gridOscSum r (m + 1) p i' =
      ∑ j ∈ S_dom, oscIm j := by
    refine Finset.sum_bij (fun i' hi' ↦ (hex_dom i' hi').choose) ?_ ?_ ?_ ?_
    · exact fun i' hi' ↦ (hex_dom i' hi').choose_spec.1
    · intro i₁ hi₁ i₂ hi₂ heq
      obtain ⟨_, c₁, rfl, hdom₁⟩ := (hex_dom i₁ hi₁).choose_spec
      obtain ⟨_, c₂, rfl, hdom₂⟩ := (hex_dom i₂ hi₂).choose_spec
      rw [heq] at hdom₁
      rw [g.gridChild_unique_of_gridDomain_eq r m hdom₁ hdom₂]
    · intro j hj
      obtain ⟨hj_th, hj_dom⟩ := Finset.mem_filter.mp hj
      obtain ⟨c, _, hdom⟩ := g.exists_gridChild_image_eq_of_gridInterval_subset_gridDomain
        r m i j hj_dom
      let i' := g.gridChild r m i c
      have hi'_th : i' ∈ g.thetaSet r (m + 1) :=
        g.mem_thetaSet_succ_of_gridDomain_eq r m hj_th hdom
      have hi'_mem : i' ∈ childThetaFilter g r m i :=
        (mem_childThetaFilter_iff g r m i i').mpr ⟨hi'_th, g.gridInterval_gridChild_subset r m i c⟩
      refine ⟨i', hi'_mem, ?_⟩
      obtain ⟨_, _, _, hdom'⟩ := (hex_dom i' hi'_mem).choose_spec
      exact g.eq_of_gridInterval_eq r m (hdom'.symm.trans hdom)
    · intro i' hi'
      obtain ⟨_, c, rfl, hdom⟩ := (hex_dom i' hi').choose_spec
      obtain ⟨hmin, hmax⟩ := g.min_max_L_gridInterval_eq r m hdom
      dsimp only [oscIm]
      rw [gridOscSum_def, hmin, hmax]
  let xi_j : Fin (g.gridCount r m) → ℝ := fun j ↦
    2 * absSupOn f (g.basicSet r (m + 1)) * (eVariationOn (g.S n) (g.gridInterval r m j)).toReal +
      (eVariationOn (g.q n) (g.gridInterval r m j)).toReal
  have hpt : ∀ j ∈ S_dom,
      g.lowerMatrix r m i j * g.gridOscSum r m p j - xi_j j ≤ oscIm j ∧
        oscIm j ≤ g.upperMatrix r m i j * g.gridOscSum r m p j + xi_j j := fun j hj ↦ by
    obtain ⟨hj_th, hj_dom⟩ := Finset.mem_filter.mp hj
    have hD : g.gridInterval r m j ⊆ g.domainInterval n :=
      hj_dom.trans (g.gridDomain_subset_domainInterval r m i)
    have hI_eq : g.gridInterval r m j = Icc (g.gridLeft r m j) (g.gridRight r m j) :=
      g.gridInterval_eq_Icc r m j
    have hsub_I : Icc (g.gridLeft r m j) (g.gridRight r m j) ⊆ g.domainInterval n := hI_eq ▸ hD
    have hf_cont : ContinuousOn f (g.basicSet r (m + 1)) :=
      g.toRFIFData.continuousOn_rfifFun.mono (g.basicSet_subset_total r (m + 1))
    have hM_le : absSupOn f (Icc (g.gridLeft r m j) (g.gridRight r m j)) ≤
        absSupOn f (g.basicSet r (m + 1)) :=
      absSupOn_mono (g.isCompact_basicSet r (m + 1)) hf_cont
        (hI_eq ▸ (g.mem_thetaSet_iff_subset_basicSet r m j).mp hj_th) Subset.rfl
        ⟨g.gridLeft r m j, left_mem_Icc.mpr (g.gridLeft_lt_gridRight r m j).le⟩
    have hbd := g.oscSum_image_L_bounds (g.period_pos r) p n (g.gridLeft_lt_gridRight r m j)
      hsub_I (fun x hx ↦ absInfOn_le_abs (hI_eq ▸ hx))
      (fun x hx ↦ abs_le_absSupOn (g.isCompact_gridInterval r m j)
        ((g.hA2 n).1.mono hD) (hI_eq ▸ hx))
    rw [← g.lowerMatrix_apply_of_subset r m hj_dom,
      ← g.upperMatrix_apply_of_subset r m hj_dom] at hbd
    dsimp only at hbd
    rw [← g.gridOscSum_def r m p j] at hbd
    have hxi_le : 2 * absSupOn f (Icc (g.gridLeft r m j) (g.gridRight r m j)) *
          (eVariationOn (g.S n) (Icc (g.gridLeft r m j) (g.gridRight r m j))).toReal +
          (eVariationOn (g.q n) (Icc (g.gridLeft r m j) (g.gridRight r m j))).toReal ≤
        xi_j j := by
      dsimp only [xi_j]; rw [hI_eq]
      gcongr
    exact ⟨by linarith [hbd.1, hxi_le], by linarith [hbd.2, hxi_le]⟩
  have hsum_xi : ∑ j ∈ S_dom, xi_j j ≤ g.errorCoeff r m i := by
    have hS_var : ∑ j ∈ S_dom, (eVariationOn (g.S n) (g.gridInterval r m j)).toReal ≤
        (eVariationOn (g.S n) (g.gridDomain r m i)).toReal := by
      let K := S_dom.image (g.gridGlobalPos r m)
      have hK_eq : ∑ j ∈ S_dom, (eVariationOn (g.S n) (g.gridInterval r m j)).toReal =
          ∑ k ∈ K, (eVariationOn (g.S n) (Icc (g.x 0 + (k : ℝ) * g.gridLen r m)
            (g.x 0 + ((k : ℝ) + 1) * g.gridLen r m))).toReal := by
        rw [Finset.sum_image (fun j₁ _ j₂ _ heq ↦ g.gridGlobalPos_injective r m heq)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [g.gridInterval_eq_global r m j]
      rw [hK_eq, g.gridDomain_eq_Icc r m i]
      refine sum_eVariationOn_grid_le (g.gridLen_pos r m) (fun k hk ↦ ?_)
        ((g.hA2 n).2.1.mono (g.gridDomain_eq_Icc r m i ▸ g.gridDomain_subset_domainInterval r m i))
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      rw [← g.gridInterval_eq_global r m j, ← g.gridDomain_eq_Icc r m i]
      exact (Finset.mem_filter.mp hj).2
    have hq_var : ∑ j ∈ S_dom, (eVariationOn (g.q n) (g.gridInterval r m j)).toReal ≤
        (eVariationOn (g.q n) (g.gridDomain r m i)).toReal := by
      let K := S_dom.image (g.gridGlobalPos r m)
      have hK_eq : ∑ j ∈ S_dom, (eVariationOn (g.q n) (g.gridInterval r m j)).toReal =
          ∑ k ∈ K, (eVariationOn (g.q n) (Icc (g.x 0 + (k : ℝ) * g.gridLen r m)
            (g.x 0 + ((k : ℝ) + 1) * g.gridLen r m))).toReal := by
        rw [Finset.sum_image (fun j₁ _ j₂ _ heq ↦ g.gridGlobalPos_injective r m heq)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [g.gridInterval_eq_global r m j]
      rw [hK_eq, g.gridDomain_eq_Icc r m i]
      refine sum_eVariationOn_grid_le (g.gridLen_pos r m) (fun k hk ↦ ?_)
        ((g.hA3 n).2.mono (g.gridDomain_eq_Icc r m i ▸ g.gridDomain_subset_domainInterval r m i))
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      rw [← g.gridInterval_eq_global r m j, ← g.gridDomain_eq_Icc r m i]
      exact (Finset.mem_filter.mp hj).2
    calc ∑ j ∈ S_dom, xi_j j
        = 2 * absSupOn f (g.basicSet r (m + 1)) *
            (∑ j ∈ S_dom, (eVariationOn (g.S n) (g.gridInterval r m j)).toReal) +
            ∑ j ∈ S_dom, (eVariationOn (g.q n) (g.gridInterval r m j)).toReal := by
          simp only [xi_j, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ g.errorCoeff r m i := by
          rw [errorCoeff_def]
          exact add_le_add (mul_le_mul_of_nonneg_left hS_var
            (mul_nonneg zero_le_two (absSupOn_nonneg _ _))) hq_var
  have hup_dom : ∑ j ∈ S_dom, g.upperMatrix r m i j * g.gridOscSum r m p j =
      ∑ j ∈ g.thetaSet r m, g.upperMatrix r m i j * g.gridOscSum r m p j := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot ↦ ?_
    have hnsub : ¬ g.gridInterval r m j ⊆ g.gridDomain r m i := fun h ↦
      hnot (Finset.mem_filter.mpr ⟨hj, h⟩)
    rw [g.upperMatrix_apply_of_not_subset r m hnsub, zero_mul]
  have hlo_dom : ∑ j ∈ S_dom, g.lowerMatrix r m i j * g.gridOscSum r m p j =
      ∑ j ∈ g.thetaSet r m, g.lowerMatrix r m i j * g.gridOscSum r m p j := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot ↦ ?_
    have hnsub : ¬ g.gridInterval r m j ⊆ g.gridDomain r m i := fun h ↦
      hnot (Finset.mem_filter.mpr ⟨hj, h⟩)
    rw [g.lowerMatrix_apply_of_not_subset r m hnsub, zero_mul]
  rw [hsum_eq]
  refine ⟨?_, ?_⟩
  · calc ∑ j ∈ S_dom, oscIm j
        ≤ ∑ j ∈ S_dom, (g.upperMatrix r m i j * g.gridOscSum r m p j + xi_j j) :=
          Finset.sum_le_sum fun j hj ↦ (hpt j hj).2
      _ = (∑ j ∈ g.thetaSet r m, g.upperMatrix r m i j * g.gridOscSum r m p j) +
            ∑ j ∈ S_dom, xi_j j := by rw [Finset.sum_add_distrib, hup_dom]
      _ ≤ (∑ j ∈ g.thetaSet r m, g.upperMatrix r m i j * g.gridOscSum r m p j) +
            g.errorCoeff r m i := add_le_add le_rfl hsum_xi
  · calc (∑ j ∈ g.thetaSet r m, g.lowerMatrix r m i j * g.gridOscSum r m p j) - g.errorCoeff r m i
        ≤ (∑ j ∈ S_dom, g.lowerMatrix r m i j * g.gridOscSum r m p j) - ∑ j ∈ S_dom, xi_j j := by
          rw [hlo_dom]; exact sub_le_sub_left hsum_xi _
      _ = ∑ j ∈ S_dom, (g.lowerMatrix r m i j * g.gridOscSum r m p j - xi_j j) := by
          rw [Finset.sum_sub_distrib]
      _ ≤ ∑ j ∈ S_dom, oscIm j := Finset.sum_le_sum fun j hj ↦ (hpt j hj).1

/-- **Lemma `lem:2-3`(1), `eq:lem2-3-1`** (`L1279`). -/
theorem sum_gridOscSum_child_le (g : GenAffineRFIF) (r : Fin g.sccCount) (m p : ℕ)
    (i : Fin (g.gridCount r m)) :
    (∑ i' ∈ @Finset.filter (Fin (g.gridCount r (m + 1)))
        (fun i' ↦ i' ∈ g.thetaSet r (m + 1) ∧ g.gridInterval r (m + 1) i' ⊆ g.gridInterval r m i)
        (Classical.decPred _) Finset.univ,
        g.gridOscSum r (m + 1) p i') ≤
      (∑ j ∈ g.thetaSet r m, g.upperMatrix r m i j * g.gridOscSum r m p j) +
        g.errorCoeff r m i := by
  have h_eq : @Finset.filter (Fin (g.gridCount r (m + 1)))
        (fun i' ↦ i' ∈ g.thetaSet r (m + 1) ∧ g.gridInterval r (m + 1) i' ⊆ g.gridInterval r m i)
        (Classical.decPred _) Finset.univ = childThetaFilter g r m i := by
    classical
    ext i'; simp [mem_childThetaFilter_iff]
  rw [h_eq]
  exact (lem_2_3_aux g r m p i).1

/-- **Lemma `lem:2-3`(2), `eq:lem2-3-2`** (`L1280`). -/
theorem le_sum_gridOscSum_child (g : GenAffineRFIF) (r : Fin g.sccCount) (m p : ℕ)
    (i : Fin (g.gridCount r m)) :
    (∑ j ∈ g.thetaSet r m, g.lowerMatrix r m i j * g.gridOscSum r m p j) - g.errorCoeff r m i ≤
      ∑ i' ∈ @Finset.filter (Fin (g.gridCount r (m + 1)))
        (fun i' ↦ i' ∈ g.thetaSet r (m + 1) ∧ g.gridInterval r (m + 1) i' ⊆ g.gridInterval r m i)
        (Classical.decPred _) Finset.univ,
        g.gridOscSum r (m + 1) p i' := by
  have h_eq : @Finset.filter (Fin (g.gridCount r (m + 1)))
        (fun i' ↦ i' ∈ g.thetaSet r (m + 1) ∧ g.gridInterval r (m + 1) i' ⊆ g.gridInterval r m i)
        (Classical.decPred _) Finset.univ = childThetaFilter g r m i := by
    classical
    ext i'; simp [mem_childThetaFilter_iff]
  rw [h_eq]
  exact (lem_2_3_aux g r m p i).2

private lemma gridDomain_indexEquiv_eq_Icc (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (t : Fin (g.sccCard r)) (j : Fin (g.period r ^ m)) :
    let n := g.sccElem r t
    let δ := (g.x (g.r n) - g.x (g.l n)) / (g.period r ^ m : ℝ)
    let k := if 0 < g.a n then j.1 else g.period r ^ m - 1 - j.1
    g.gridDomain r m (g.gridIndexEquiv r m (t, j)) =
      Icc (g.x (g.l n) + (k : ℝ) * δ) (g.x (g.l n) + ((k : ℝ) + 1) * δ) := by
  intro n δ k
  let i := g.gridIndexEquiv r m (t, j)
  have hown : g.gridOwner r m i = n := g.gridOwner_gridIndexEquiv r m t j
  have hoff : g.gridOffset r m i = j.1 := g.gridOffset_gridIndexEquiv r m t j
  have hTp_pos : (0 : ℝ) < (g.period r ^ m : ℝ) := by positivity [g.period_pos r]
  have hTp_ne : (g.period r ^ m : ℝ) ≠ 0 := hTp_pos.ne'
  have hlen : g.gridLen r m = g.stepLen / (g.period r ^ m : ℝ) := g.gridLen_def r m
  have hk_lt : k < g.period r ^ m := by
    dsimp only [k]; split_ifs
    · exact j.isLt
    · have := pow_pos (g.period_pos r) m; omega
  have hIcc_sub : Icc (g.x (g.l n) + (k : ℝ) * δ) (g.x (g.l n) + ((k : ℝ) + 1) * δ) ⊆
      g.domainInterval n := by
    have hδ_pos : 0 < δ := div_pos (sub_pos.mpr (g.toRFIFData.x_l_lt_r n)) hTp_pos
    have hk1 : (k : ℝ) + 1 ≤ (g.period r ^ m : ℝ) := by exact_mod_cast hk_lt
    rw [RFIFData.domainInterval_def]
    refine Icc_subset_Icc (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hδ_pos.le)) ?_
    calc g.x (g.l n) + ((k : ℝ) + 1) * δ
        ≤ g.x (g.l n) + (g.period r ^ m : ℝ) * δ := by gcongr
      _ = g.x (g.r n) := by dsimp only [δ]; rw [mul_div_cancel₀ _ hTp_ne]; ring
  have him : g.L n '' Icc (g.x (g.l n) + (k : ℝ) * δ) (g.x (g.l n) + ((k : ℝ) + 1) * δ) =
      g.gridInterval r m i := by
    rcases g.domainMap_cases n with ⟨ha, hL, _, hlen_L⟩ | ⟨ha, hL, _, hlen_L⟩
    · have hk_eq : k = j.1 := ite_eq_left_iff.mpr fun h ↦ absurd ha h
      rw [g.image_L_Icc, ite_eq_left_iff.mpr fun h ↦ absurd ha h, g.gridInterval_def, hown, hoff,
        hk_eq, hL, hL]
      have ha_pos : g.a n * δ = g.gridLen r m := by
        dsimp only [δ]; rw [mul_div_assoc', hlen_L, g.subinterval_len_eq n, hlen]
      congr 1
      · have h1 : g.x n.castSucc + g.a n * (g.x (g.l n) + (j.1 : ℝ) * δ - g.x (g.l n)) =
            g.x n.castSucc + (j.1 : ℝ) * (g.a n * δ) := by ring
        rw [h1, ha_pos]
      · have h2 : g.x n.castSucc + g.a n * (g.x (g.l n) + ((j.1 : ℝ) + 1) * δ - g.x (g.l n)) =
            g.x n.castSucc + ((j.1 : ℝ) + 1) * (g.a n * δ) := by ring
        rw [h2, ha_pos]
    · have hnot : ¬ (0 < g.a n) := not_lt.mpr ha.le
      have hk_eq : k = g.period r ^ m - 1 - j.1 := ite_eq_right_iff.mpr fun h ↦ absurd h hnot
      have hj1 : j.1 + 1 ≤ g.period r ^ m := j.isLt
      have hk_real : (k : ℝ) = (g.period r ^ m : ℝ) - 1 - (j.1 : ℝ) := by
        rw [hk_eq, Nat.cast_sub (by omega), Nat.cast_sub (pow_pos (g.period_pos r) m),
          Nat.cast_one, Nat.cast_pow]
      rw [g.image_L_Icc, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, g.gridInterval_def, hown,
        hoff, hk_real, hL, hL]
      have ha_neg : -g.a n * δ = g.gridLen r m := by
        dsimp only [δ]; rw [mul_div_assoc', hlen_L, g.subinterval_len_eq n, hlen]
      have hstep_eq : g.x n.succ - g.x n.castSucc = (g.period r ^ m : ℝ) * g.gridLen r m := by
        rw [g.subinterval_len_eq n, hlen, mul_div_cancel₀ _ hTp_ne]
      congr 1
      · calc g.x n.succ + g.a n * (g.x (g.l n) + ((g.period r ^ m : ℝ) - 1 - j.1 + 1) * δ -
              g.x (g.l n))
            = g.x n.succ - ((g.period r ^ m : ℝ) - j.1) * (-g.a n * δ) := by ring
          _ = g.x n.succ - ((g.period r ^ m : ℝ) - j.1) * g.gridLen r m := by rw [ha_neg]
          _ = g.x n.castSucc + (j.1 : ℝ) * g.gridLen r m := by linarith [hstep_eq]
      · calc g.x n.succ + g.a n * (g.x (g.l n) + ((g.period r ^ m : ℝ) - 1 - j.1) * δ -
              g.x (g.l n))
            = g.x n.succ - ((g.period r ^ m : ℝ) - (j.1 + 1)) * (-g.a n * δ) := by ring
          _ = g.x n.succ - ((g.period r ^ m : ℝ) - (j.1 + 1)) * g.gridLen r m := by rw [ha_neg]
          _ = g.x n.castSucc + ((j.1 : ℝ) + 1) * g.gridLen r m := by linarith [hstep_eq]
  rw [gridDomain_def, hown, ← him, g.image_domainMapInv_image_L n hIcc_sub]

/-- **Equation `eq:xiup`** (`L1314-L1316`):
$\|\xi_{r, k}\|_1 \le \sum_{n \in \Lambda_r} (2 M_{f, B_{r, k}} \mathrm{Var}(S_n, D_n) +
\mathrm{Var}(q_n, D_n))$. -/
theorem sum_errorVec_le (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    ∑ i : ↥(g.thetaSet r m : Set (Fin (g.gridCount r m))), g.errorVec r m i ≤
      ∑ n ∈ g.toRFIFData.scc r,
        (2 * absSupOn g.toRFIFData.rfifFun (g.basicSet r (m + 1)) *
            (eVariationOn (g.S n) (g.domainInterval n)).toReal +
          (eVariationOn (g.q n) (g.domainInterval n)).toReal) := by
  classical
  have hθ_le : ∑ i : ↥(g.thetaSet r m : Set (Fin (g.gridCount r m))), g.errorVec r m i ≤
      ∑ i : Fin (g.gridCount r m), g.errorCoeff r m i := by
    have h1 : ∑ i : ↥(g.thetaSet r m : Set (Fin (g.gridCount r m))), g.errorVec r m i =
        ∑ i ∈ g.thetaSet r m, g.errorCoeff r m i :=
      Finset.sum_bij (fun i _ ↦ i.1) (fun i _ ↦ i.2) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun i hi ↦ ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩) fun i _ ↦ g.errorVec_apply r m i
    rw [h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ ↦ g.errorCoeff_nonneg r m i
  have hfull_eq : ∑ i : Fin (g.gridCount r m), g.errorCoeff r m i =
      ∑ t : Fin (g.sccCard r), ∑ j : Fin (g.period r ^ m),
        g.errorCoeff r m (g.gridIndexEquiv r m (t, j)) := by
    rw [← (g.gridIndexEquiv r m).sum_comp, Fintype.sum_prod_type]
  have ht_bound : ∀ t : Fin (g.sccCard r),
      ∑ j : Fin (g.period r ^ m), g.errorCoeff r m (g.gridIndexEquiv r m (t, j)) ≤
        2 * absSupOn g.toRFIFData.rfifFun (g.basicSet r (m + 1)) *
            (eVariationOn (g.S (g.sccElem r t)) (g.domainInterval (g.sccElem r t))).toReal +
          (eVariationOn (g.q (g.sccElem r t)) (g.domainInterval (g.sccElem r t))).toReal := by
    intro t
    let n := g.sccElem r t
    let δ := (g.x (g.r n) - g.x (g.l n)) / (g.period r ^ m : ℝ)
    have hδ_pos : 0 < δ :=
      div_pos (sub_pos.mpr (g.toRFIFData.x_l_lt_r n)) (by positivity [g.period_pos r])
    let perm : Fin (g.period r ^ m) ≃ Fin (g.period r ^ m) :=
      if 0 < g.a n then Equiv.refl _
      else
        { toFun := fun j ↦ ⟨g.period r ^ m - 1 - j.1, by
            have := pow_pos (g.period_pos r) m; omega⟩
          invFun := fun k ↦ ⟨g.period r ^ m - 1 - k.1, by
            have := pow_pos (g.period_pos r) m; omega⟩
          left_inv := fun j ↦ Fin.ext (by dsimp; have := j.isLt; omega)
          right_inv := fun k ↦ Fin.ext (by dsimp; have := k.isLt; omega) }
    have hperm_val : ∀ j : Fin (g.period r ^ m),
        (perm j).1 = if 0 < g.a n then j.1 else g.period r ^ m - 1 - j.1 := fun j ↦ by
      dsimp only [perm]; split_ifs <;> rfl
    have hvar_le : ∀ (h : ℝ → ℝ), BoundedVariationOn h (g.domainInterval n) →
        ∑ j : Fin (g.period r ^ m),
          (eVariationOn h (g.gridDomain r m (g.gridIndexEquiv r m (t, j)))).toReal ≤
          (eVariationOn h (g.domainInterval n)).toReal := fun h hbv ↦ by
      have hrewrite : ∑ j : Fin (g.period r ^ m),
            (eVariationOn h (g.gridDomain r m (g.gridIndexEquiv r m (t, j)))).toReal =
          ∑ k ∈ Finset.range (g.period r ^ m),
            (eVariationOn h (Icc (g.x (g.l n) + (k : ℝ) * δ)
              (g.x (g.l n) + ((k : ℝ) + 1) * δ))).toReal := by
        by_cases ha : 0 < g.a n
        · rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [g.gridDomain_indexEquiv_eq_Icc r m t j, ite_eq_left_iff.mpr fun h ↦ absurd ha h]
        · rw [← Fin.sum_univ_eq_sum_range, ← perm.sum_comp]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [g.gridDomain_indexEquiv_eq_Icc r m t (perm j),
            ite_eq_right_iff.mpr fun h ↦ absurd h ha,
            hperm_val j, ite_eq_right_iff.mpr fun h ↦ absurd h ha,
            show g.period r ^ m - 1 - (g.period r ^ m - 1 - j.1) = j.1 by have := j.isLt; omega]
      rw [hrewrite, RFIFData.domainInterval_def]
      refine sum_eVariationOn_grid_le hδ_pos (fun k hk ↦ ?_) hbv
      have hk1 : (k : ℝ) + 1 ≤ (g.period r ^ m : ℝ) := by
        exact_mod_cast Finset.mem_range.mp hk
      refine Icc_subset_Icc (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hδ_pos.le)) ?_
      calc g.x (g.l n) + ((k : ℝ) + 1) * δ
          ≤ g.x (g.l n) + (g.period r ^ m : ℝ) * δ := by gcongr
        _ = g.x (g.r n) := by
            dsimp only [δ]
            rw [mul_div_cancel₀ _ (pow_pos (Nat.cast_pos.mpr (g.period_pos r)) m).ne']
            ring
    have hS := hvar_le (g.S n) (g.hA2 n).2.1
    have hq := hvar_le (g.q n) (g.hA3 n).2
    simp only [errorCoeff_def, g.gridOwner_gridIndexEquiv]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add
      (mul_le_mul_of_nonneg_left hS (mul_nonneg zero_le_two (absSupOn_nonneg _ _))) hq
  have hscc_sum :
      ∑ t : Fin (g.sccCard r),
          (2 * absSupOn g.toRFIFData.rfifFun (g.basicSet r (m + 1)) *
              (eVariationOn (g.S (g.sccElem r t)) (g.domainInterval (g.sccElem r t))).toReal +
            (eVariationOn (g.q (g.sccElem r t)) (g.domainInterval (g.sccElem r t))).toReal) =
        ∑ n ∈ g.toRFIFData.scc r,
          (2 * absSupOn g.toRFIFData.rfifFun (g.basicSet r (m + 1)) *
              (eVariationOn (g.S n) (g.domainInterval n)).toReal +
            (eVariationOn (g.q n) (g.domainInterval n)).toReal) := by
    refine Finset.sum_bij (fun t _ ↦ g.sccElem r t)
      (fun t _ ↦ g.sccElem_mem_scc r t)
      (fun t₁ _ t₂ _ heq ↦ (g.sccElem r).injective heq) ?_ (fun _ _ ↦ rfl)
    intro n hn
    obtain ⟨t, rfl⟩ := g.exists_sccElem_eq_of_mem_scc r hn
    exact ⟨t, Finset.mem_univ t, rfl⟩
  exact hθ_le.trans (hfull_eq.symm ▸ ((Finset.sum_le_sum fun t _ ↦ ht_bound t).trans_eq hscc_sum))

private lemma gridOscSum_succ_eq_sum_filter (g : GenAffineRFIF) (r : Fin g.sccCount) (m p : ℕ)
    (i : Fin (g.gridCount r m)) :
    g.gridOscSum r m (p + 1) i =
      (∑ i' ∈ @Finset.filter (Fin (g.gridCount r (m + 1)))
          (fun i' ↦ i' ∈ g.thetaSet r (m + 1) ∧ g.gridInterval r (m + 1) i' ⊆ g.gridInterval r m i)
          (Classical.decPred _) Finset.univ,
          g.gridOscSum r (m + 1) p i') +
        g.complementOscSum r m p i := by
  classical
  rw [gridOscSum_def, g.oscSum_gridInterval_succ_filter r m p g.toRFIFData.rfifFun i,
    complementOscSum]
  simp_rw [← gridOscSum_def]
  let A : Finset (Fin (g.gridCount r (m + 1))) := Finset.univ.filter fun i' ↦
    g.gridInterval r (m + 1) i' ⊆ g.gridInterval r m i
  have hA_eq : @Finset.filter (Fin (g.gridCount r (m + 1)))
      (fun i' ↦ g.gridInterval r (m + 1) i' ⊆ g.gridInterval r m i)
      (Classical.decPred _) Finset.univ = A := by
    ext i'; simp [A]
  have hB_eq : @Finset.filter (Fin (g.gridCount r (m + 1)))
      (fun i' ↦ i' ∈ g.thetaSet r (m + 1) ∧ g.gridInterval r (m + 1) i' ⊆ g.gridInterval r m i)
      (Classical.decPred _) Finset.univ = A.filter (fun i' ↦ i' ∈ g.thetaSet r (m + 1)) := by
    ext i'; simp [A, and_comm]
  have hC_eq : @Finset.filter (Fin (g.gridCount r (m + 1)))
      (fun i' ↦ g.gridInterval r (m + 1) i' ⊆
        g.gridInterval r m i \ interior (g.basicSet r (m + 2)))
      (Classical.decPred _) Finset.univ = A.filter (fun i' ↦ i' ∉ g.thetaSet r (m + 1)) := by
    ext i'
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and,
      g.gridInterval_succ_subset_sdiff_interior_iff,
      g.gridInterval_succ_subset_iff_exists_gridChild]
  rw [hA_eq, hB_eq, hC_eq, Finset.sum_filter_add_sum_filter_not]

/-- **Theorem `thm:vsm-pass-tmp`(1), `eq:3-vector-pass-1`** (`L1331`):
$V(f, r, m+1, p+1) \ge (\underline{M}_{r, m+1}|_{\Theta_{r, m+1}}) V(f, r, m+1, p) +
\widetilde{V}(f, r, m+1, p) - \xi_{r, m+1}$. -/
theorem restrictedLowerMatrix_mulVec_le_gridOscVec_succ (g : GenAffineRFIF) (r : Fin g.sccCount)
    (m p : ℕ) (i : ↥(g.thetaSet r m : Set (Fin (g.gridCount r m)))) :
    (g.restrictedLowerMatrix r m *ᵥ g.gridOscVec r m p) i + g.complementOscVec r m p i -
        g.errorVec r m i ≤
      g.gridOscVec r m (p + 1) i := by
  classical
  have hmul : (g.restrictedLowerMatrix r m *ᵥ g.gridOscVec r m p) i =
      ∑ j ∈ g.thetaSet r m, g.lowerMatrix r m i.1 j * g.gridOscSum r m p j := by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_bij (fun j _ ↦ j.1) (fun j _ ↦ j.2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun j hj ↦ ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩)
      fun j _ ↦ ?_
    rw [restrictedLowerMatrix_apply, gridOscVec_apply]
  rw [hmul, complementOscVec_apply, errorVec_apply, gridOscVec_apply,
    g.gridOscSum_succ_eq_sum_filter r m p i.1]
  linarith [g.le_sum_gridOscSum_child r m p i.1]

/-- **Theorem `thm:vsm-pass-tmp`(2), `eq:3-vector-pass-2`** (`L1332`):
$V(f, r, m+1, p+1) \le (\overline{M}_{r, m+1}|_{\Theta_{r, m+1}}) V(f, r, m+1, p) +
\widetilde{V}(f, r, m+1, p) + \xi_{r, m+1}$. -/
theorem gridOscVec_succ_le_restrictedUpperMatrix_mulVec (g : GenAffineRFIF) (r : Fin g.sccCount)
    (m p : ℕ) (i : ↥(g.thetaSet r m : Set (Fin (g.gridCount r m)))) :
    g.gridOscVec r m (p + 1) i ≤
      (g.restrictedUpperMatrix r m *ᵥ g.gridOscVec r m p) i + g.complementOscVec r m p i +
        g.errorVec r m i := by
  classical
  have hmul : (g.restrictedUpperMatrix r m *ᵥ g.gridOscVec r m p) i =
      ∑ j ∈ g.thetaSet r m, g.upperMatrix r m i.1 j * g.gridOscSum r m p j := by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_bij (fun j _ ↦ j.1) (fun j _ ↦ j.2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun j hj ↦ ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩)
      fun j _ ↦ ?_
    rw [restrictedUpperMatrix_apply, gridOscVec_apply]
  rw [hmul, complementOscVec_apply, errorVec_apply, gridOscVec_apply,
    g.gridOscSum_succ_eq_sum_filter r m p i.1]
  linarith [g.sum_gridOscSum_child_le r m p i.1]

end RecurrenceLemmas

end GenAffineRFIF

end Papers.arxiv_2510_02754
