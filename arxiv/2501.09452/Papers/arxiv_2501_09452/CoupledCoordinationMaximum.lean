/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Bayon, P. Fortuny Ayuso, P. J.
   Garcia-Nieto, J. A. Otero, P. M. Suarez, C. Tasis, "Mid-term bio-economic optimization of
   multi-species fisheries", arXiv:2501.09452, https://arxiv.org/abs/2501.09452v1, DOI:
   https://doi.org/10.1016/j.apm.2018.09.032. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09452.CoordinationMaximum

/-!
# Coupled-Slice Theorem 1 with Interior Partner Harvests

Proves `fishery_necessary_maximum_condition_coupled`, extending Theorem 1 of Section 3.2 of
L. Bayón, P. Fortuny Ayuso, P. J. García-Nieto, J. A. Otero, P. M. Suárez, and C. Tasis,
*Mid-term bio-economic optimization of multi-species fisheries* (`arXiv:2501.09452`,
*Applied Mathematical Modelling* 66 (2019), 548–561), directly to the coupled multi-species slice
`coupledCoordSlice P s i` under standard Lean axioms whenever the partner species harvests remain
uniformly interior to `[P.hMin j, P.hMax j]`.

## Main declarations

- `Papers.arxiv_2501_09452.fishery_necessary_maximum_condition_coupled`.

## Source correspondence

- `20180904-AMM-pesca.tex` (`arXiv:2501.09452`), Section 3.2,
  Theorem 1 (`\label{T1}`–`\label{T3}`): `fishery_necessary_maximum_condition_coupled`.
-/

@[expose] public section

namespace Papers.arxiv_2501_09452

open Dynamics MeasureTheory Set Filter
open scoped Topology

section CoupledSliceTheoremOne

private noncomputable def coupledPartnerHarvest {n : ℕ} (P : FisheryProblem n)
    (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n) (t y : ℝ) (j : Fin n) : ℝ :=
  inverseHarvestRate P.bio (coordUpdate s i (fun _ ↦ y) t)
    (derivWithin (fun σ ↦ s σ j) (Icc 0 P.horizon) t) j

private lemma coupledPartnerHarvest_deriv_val {n : ℕ} (P : FisheryProblem n)
    (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n) (t : ℝ) {y : ℝ} (hy : y ≠ 0)
    {j : Fin n} (hj : j ≠ i) :
    let d_h := -(P.bio.c₂ j i * (P.bio.γ₂ j i * y ^ (P.bio.γ₂ j i - 1)) *
        (s t j) ^ P.bio.β₂ j i +
      ∑ m ∈ Finset.univ.filter (fun m ↦ i < m ∧ m ≠ j),
        P.bio.c₃ j i m * (s t j) ^ P.bio.β₃ j i m *
          (P.bio.γ₃ j i m * y ^ (P.bio.γ₃ j i m - 1)) * (s t m) ^ P.bio.γ₃ j m i +
      ∑ m ∈ Finset.univ.filter (fun m ↦ m < i ∧ m ≠ j),
        P.bio.c₃ j m i * (s t j) ^ P.bio.β₃ j m i * (s t m) ^ P.bio.γ₃ j m i *
          (P.bio.γ₃ j i m * y ^ (P.bio.γ₃ j i m - 1)))
    HasDerivAt (fun z ↦ coupledPartnerHarvest P s i t z j) d_h y := by
  intro d_h
  have hfn : (fun z ↦ coupledPartnerHarvest P s i t z j) = fun z ↦
      logisticGrowth (P.bio.r j) (P.bio.k j) (s t j) -
        ((∑ m ∈ Finset.univ.filter (fun m ↦ m ≠ j),
          P.bio.c₂ j m * (s t j) ^ P.bio.β₂ j m *
            (if m = i then z else s t m) ^ P.bio.γ₂ j m) +
        ∑ m : Fin n, ∑ k ∈ Finset.univ.filter (fun k ↦ m < k ∧ m ≠ j ∧ k ≠ j),
          P.bio.c₃ j m k * (s t j) ^ P.bio.β₃ j m k *
            (if m = i then z else s t m) ^ P.bio.γ₃ j m k *
            (if k = i then z else s t k) ^ P.bio.γ₃ j k m) -
        derivWithin (fun σ ↦ s σ j) (Icc 0 P.horizon) t := by
    ext z; simp only [coupledPartnerHarvest, inverseHarvestRate_apply,
      coordUpdate_apply_ne _ _ _ _ hj, speciesCoupling_apply]
    congr 2; congr 1
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hm : m = i <;> simp [hm]
    · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hm : m = i <;> by_cases hk : k = i <;> simp [hm, hk]
  have hd_pair : HasDerivAt (fun z ↦ ∑ m ∈ Finset.univ.filter (fun m ↦ m ≠ j),
      P.bio.c₂ j m * (s t j) ^ P.bio.β₂ j m * (if m = i then z else s t m) ^ P.bio.γ₂ j m)
      (P.bio.c₂ j i * (P.bio.γ₂ j i * y ^ (P.bio.γ₂ j i - 1)) * (s t j) ^ P.bio.β₂ j i) y := by
    have hterm₂ : ∀ m : Fin n, HasDerivAt
        (fun z ↦ P.bio.c₂ j m * (s t j) ^ P.bio.β₂ j m *
          (if m = i then z else s t m) ^ P.bio.γ₂ j m)
        (if m = i then P.bio.c₂ j i * (P.bio.γ₂ j i * y ^ (P.bio.γ₂ j i - 1)) *
          (s t j) ^ P.bio.β₂ j i else 0) y := fun m ↦ by
      by_cases hm : m = i
      · subst hm; simp only [↓reduceIte]
        have hd := (Real.hasDerivAt_rpow_const (Or.inl hy) (p := P.bio.γ₂ j m)).const_mul
          (P.bio.c₂ j m * (s t j) ^ P.bio.β₂ j m)
        refine hd.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_) |>.congr_deriv ?_
        · simp
        · ring
      · simp only [hm, ↓reduceIte]
        exact hasDerivAt_const y (P.bio.c₂ j m * (s t j) ^ P.bio.β₂ j m * (s t m) ^ P.bio.γ₂ j m)
    have hsum := HasDerivAt.fun_sum (u := Finset.univ.filter (fun m ↦ m ≠ j))
      fun m _ ↦ hterm₂ m
    refine hsum.congr_deriv ?_
    refine (Finset.sum_eq_single i (fun m _ hm ↦ by simp [hm])
      (fun hi ↦ False.elim (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hj.symm⟩)))).trans ?_
    simp
  have hd_trip : HasDerivAt (fun z ↦ ∑ m : Fin n,
      ∑ k ∈ Finset.univ.filter (fun k ↦ m < k ∧ m ≠ j ∧ k ≠ j),
        P.bio.c₃ j m k * (s t j) ^ P.bio.β₃ j m k *
          (if m = i then z else s t m) ^ P.bio.γ₃ j m k *
          (if k = i then z else s t k) ^ P.bio.γ₃ j k m)
      (∑ m ∈ Finset.univ.filter (fun m ↦ i < m ∧ m ≠ j),
        P.bio.c₃ j i m * (s t j) ^ P.bio.β₃ j i m *
          (P.bio.γ₃ j i m * y ^ (P.bio.γ₃ j i m - 1)) * (s t m) ^ P.bio.γ₃ j m i +
      ∑ m ∈ Finset.univ.filter (fun m ↦ m < i ∧ m ≠ j),
        P.bio.c₃ j m i * (s t j) ^ P.bio.β₃ j m i * (s t m) ^ P.bio.γ₃ j m i *
          (P.bio.γ₃ j i m * y ^ (P.bio.γ₃ j i m - 1))) y := by
    have hterm : ∀ m k : Fin n, m < k → m ≠ j → k ≠ j →
        HasDerivAt (fun z ↦ P.bio.c₃ j m k * (s t j) ^ P.bio.β₃ j m k *
          (if m = i then z else s t m) ^ P.bio.γ₃ j m k *
          (if k = i then z else s t k) ^ P.bio.γ₃ j k m)
          (if m = i then P.bio.c₃ j i k * (s t j) ^ P.bio.β₃ j i k *
            (P.bio.γ₃ j i k * y ^ (P.bio.γ₃ j i k - 1)) * (s t k) ^ P.bio.γ₃ j k i
          else if k = i then P.bio.c₃ j m i * (s t j) ^ P.bio.β₃ j m i *
            (s t m) ^ P.bio.γ₃ j m i * (P.bio.γ₃ j i m * y ^ (P.bio.γ₃ j i m - 1))
          else 0) y := fun m k hmk _ _ ↦ by
      by_cases hm : m = i
      · subst hm; have hki : k ≠ m := hmk.ne'
        simp only [↓reduceIte]
        have hd := (((Real.hasDerivAt_rpow_const (Or.inl hy) (p := P.bio.γ₃ j m k)).const_mul
          (P.bio.c₃ j m k * (s t j) ^ P.bio.β₃ j m k)).mul_const ((s t k) ^ P.bio.γ₃ j k m))
        refine hd.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_) |>.congr_deriv ?_
        · simp [hki]
        · ring
      · by_cases hk : k = i
        · subst hk; simp only [hm, ↓reduceIte]
          have hd := (Real.hasDerivAt_rpow_const (Or.inl hy) (p := P.bio.γ₃ j k m)).const_mul
            (P.bio.c₃ j m k * (s t j) ^ P.bio.β₃ j m k * (s t m) ^ P.bio.γ₃ j m k)
          refine hd.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_) |>.congr_deriv ?_
          · simp
          · ring
        · simp only [hm, hk, ↓reduceIte]
          exact hasDerivAt_const y (P.bio.c₃ j m k * (s t j) ^ P.bio.β₃ j m k *
            (s t m) ^ P.bio.γ₃ j m k * (s t k) ^ P.bio.γ₃ j k m)
    have hd_all : HasDerivAt (fun z ↦ ∑ m : Fin n,
        ∑ k ∈ Finset.univ.filter (fun k ↦ m < k ∧ m ≠ j ∧ k ≠ j),
          P.bio.c₃ j m k * (s t j) ^ P.bio.β₃ j m k *
            (if m = i then z else s t m) ^ P.bio.γ₃ j m k *
            (if k = i then z else s t k) ^ P.bio.γ₃ j k m)
        (∑ m : Fin n, ∑ k ∈ Finset.univ.filter (fun k ↦ m < k ∧ m ≠ j ∧ k ≠ j),
          if m = i then P.bio.c₃ j i k * (s t j) ^ P.bio.β₃ j i k *
            (P.bio.γ₃ j i k * y ^ (P.bio.γ₃ j i k - 1)) * (s t k) ^ P.bio.γ₃ j k i
          else if k = i then P.bio.c₃ j m i * (s t j) ^ P.bio.β₃ j m i *
            (s t m) ^ P.bio.γ₃ j m i * (P.bio.γ₃ j i m * y ^ (P.bio.γ₃ j i m - 1))
          else 0) y := by
      refine HasDerivAt.fun_sum fun m _ ↦ HasDerivAt.fun_sum fun k hk ↦ ?_
      have hk' := (Finset.mem_filter.mp hk).2
      exact hterm m k hk'.1 hk'.2.1 hk'.2.2
    refine hd_all.congr_deriv ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · refine Finset.sum_congr (by ext k; simp [hj.symm, and_comm]) fun k _ ↦ by simp
    · have hf1 : ∀ m ∈ Finset.univ.erase i,
          (∑ k ∈ Finset.univ.filter (fun k ↦ m < k ∧ m ≠ j ∧ k ≠ j),
            if m = i then P.bio.c₃ j i k * (s t j) ^ P.bio.β₃ j i k *
              (P.bio.γ₃ j i k * y ^ (P.bio.γ₃ j i k - 1)) * (s t k) ^ P.bio.γ₃ j k i
            else if k = i then P.bio.c₃ j m i * (s t j) ^ P.bio.β₃ j m i *
              (s t m) ^ P.bio.γ₃ j m i * (P.bio.γ₃ j i m * y ^ (P.bio.γ₃ j i m - 1))
            else 0) = if m ∈ Finset.univ.filter (fun m ↦ m < i ∧ m ≠ j) then
              P.bio.c₃ j m i * (s t j) ^ P.bio.β₃ j m i * (s t m) ^ P.bio.γ₃ j m i *
                (P.bio.γ₃ j i m * y ^ (P.bio.γ₃ j i m - 1)) else 0 := fun m hm ↦ by
        have hmi := Finset.ne_of_mem_erase hm
        simp only [hmi, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hcond
        · refine (Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki])
            (fun hi ↦ False.elim (hi (Finset.mem_filter.mpr
              ⟨Finset.mem_univ i, hcond.1, hcond.2, hj.symm⟩)))).trans ?_
          simp
        · refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hk' := (Finset.mem_filter.mp hk).2
          split_ifs with hki
          · subst hki; exact False.elim (hcond ⟨hk'.1, hk'.2.1⟩)
          · rfl
      rw [Finset.sum_congr rfl hf1, Finset.sum_ite_mem]
      refine Finset.sum_congr (by
        ext m; simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, ne_eq,
          Finset.mem_filter, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.1.ne, trivial⟩, h⟩⟩) fun _ _ ↦ rfl
  rw [hfn]
  have hd_full := ((hasDerivAt_const y (logisticGrowth (P.bio.r j) (P.bio.k j) (s t j))).fun_sub
    (hd_pair.fun_add hd_trip)).sub_const (derivWithin (fun σ ↦ s σ j) (Icc 0 P.horizon) t)
  refine hd_full.congr_deriv ?_; dsimp only [d_h]; ring

private lemma continuousOn_coupledPartnerHarvest {n : ℕ} {P : FisheryProblem n}
    (hwp : P.IsWellPosed) (i : Fin n) {s : ℝ → EuclideanSpace ℝ (Fin n)}
    (hs_c : ContinuousOn s (Icc 0 P.horizon))
    (hs_pos : ∀ t ∈ Icc 0 P.horizon, ∀ j : Fin n, 0 < s t j)
    (hs_cd : ∀ j ≠ i, ContDiffOn ℝ 1 (fun τ ↦ s τ j) (uIcc 0 P.horizon))
    {j : Fin n} (hj : j ≠ i) :
    ContinuousOn (fun q : ℝ × ℝ ↦ coupledPartnerHarvest P s i q.1 q.2 j)
      (Icc 0 P.horizon ×ˢ Ioi 0) := by
  let S := Icc 0 P.horizon ×ˢ Ioi (0 : ℝ)
  have hT := hwp.1
  have hds_c : ContinuousOn (fun t ↦ derivWithin (fun σ ↦ s σ j) (Icc 0 P.horizon) t)
      (Icc 0 P.horizon) :=
    ((uIcc_of_le hT.le ▸ (hs_cd j hj)).derivWithin (uniqueDiffOn_Icc hT)
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn
  have hsc : ∀ m : Fin n, ContinuousOn (fun q : ℝ × ℝ ↦ s q.1 m) S := fun m ↦
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) m).continuousOn.comp
      (hs_c.comp continuousOn_fst fun _ hq ↦ hq.1) (mapsTo_univ _ _)
  have hcoord : ∀ m : Fin n, ContinuousOn (fun q : ℝ × ℝ ↦ if m = i then q.2 else s q.1 m) S :=
    fun m ↦ by by_cases hm : m = i <;> simp [hm, continuousOn_snd, hsc m]
  have hcoord_nz : ∀ m : Fin n, ∀ q ∈ S, (if m = i then q.2 else s q.1 m) ≠ 0 := fun m q hq ↦ by
    by_cases hm : m = i
    · simp [hm, hq.2.ne']
    · simp [hm, (hs_pos q.1 hq.1 m).ne']
  have hfn : (fun q : ℝ × ℝ ↦ coupledPartnerHarvest P s i q.1 q.2 j) = fun q ↦
      logisticGrowth (P.bio.r j) (P.bio.k j) (s q.1 j) -
        ((∑ m ∈ Finset.univ.filter (fun m ↦ m ≠ j),
          P.bio.c₂ j m * (s q.1 j) ^ P.bio.β₂ j m *
            (if m = i then q.2 else s q.1 m) ^ P.bio.γ₂ j m) +
        ∑ m : Fin n, ∑ k ∈ Finset.univ.filter (fun k ↦ m < k ∧ m ≠ j ∧ k ≠ j),
          P.bio.c₃ j m k * (s q.1 j) ^ P.bio.β₃ j m k *
            (if m = i then q.2 else s q.1 m) ^ P.bio.γ₃ j m k *
            (if k = i then q.2 else s q.1 k) ^ P.bio.γ₃ j k m) -
        derivWithin (fun σ ↦ s σ j) (Icc 0 P.horizon) q.1 := by
    ext q; simp only [coupledPartnerHarvest, inverseHarvestRate_apply,
      coordUpdate_apply_ne _ _ _ _ hj, speciesCoupling_apply]
    congr 2; congr 1
    · refine Finset.sum_congr rfl fun m _ ↦ ?_; by_cases hm : m = i <;> simp [hm]
    · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hm : m = i <;> by_cases hk : k = i <;> simp [hm, hk]
  rw [hfn]
  have hlog : ContinuousOn (fun q : ℝ × ℝ ↦ logisticGrowth (P.bio.r j) (P.bio.k j) (s q.1 j)) S :=
    (contDiff_logisticGrowth (P.bio.r j) (P.bio.k j)).continuous.comp_continuousOn (hsc j)
  have hp₂ : ContinuousOn (fun q : ℝ × ℝ ↦ ∑ m ∈ Finset.univ.filter (fun m ↦ m ≠ j),
      P.bio.c₂ j m * (s q.1 j) ^ P.bio.β₂ j m *
        (if m = i then q.2 else s q.1 m) ^ P.bio.γ₂ j m) S :=
    continuousOn_finsetSum _ fun m _ ↦
      ((continuousOn_const.mul ((hsc j).rpow_const fun q hq ↦
        Or.inl (hs_pos q.1 hq.1 j).ne')).mul
        ((hcoord m).rpow_const fun q hq ↦ Or.inl (hcoord_nz m q hq)))
  have hp₃ : ContinuousOn (fun q : ℝ × ℝ ↦ ∑ m : Fin n,
      ∑ k ∈ Finset.univ.filter (fun k ↦ m < k ∧ m ≠ j ∧ k ≠ j),
        P.bio.c₃ j m k * (s q.1 j) ^ P.bio.β₃ j m k *
          (if m = i then q.2 else s q.1 m) ^ P.bio.γ₃ j m k *
          (if k = i then q.2 else s q.1 k) ^ P.bio.γ₃ j k m) S :=
    continuousOn_finsetSum _ fun m _ ↦ continuousOn_finsetSum _ fun k _ ↦
      (((continuousOn_const.mul ((hsc j).rpow_const fun q hq ↦
        Or.inl (hs_pos q.1 hq.1 j).ne')).mul
        ((hcoord m).rpow_const fun q hq ↦ Or.inl (hcoord_nz m q hq))).mul
        ((hcoord k).rpow_const fun q hq ↦ Or.inl (hcoord_nz k q hq)))
  exact (hlog.sub (hp₂.add hp₃)).sub (hds_c.comp continuousOn_fst fun _ hq ↦ hq.1)

private lemma coupled_deriv_eq_derivWithin {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (uIcc 0 T)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    deriv f t = derivWithin f (Icc 0 T) t := by
  have hmem : uIcc 0 T ∈ 𝓝 t := (uIcc_of_le hT.le).symm ▸ Icc_mem_nhds ht.1 ht.2
  have hd : DifferentiableAt ℝ f t :=
    ((hf.differentiableOn one_ne_zero) t (mem_of_mem_nhds hmem)).differentiableAt hmem
  exact hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t (Ioo_subset_Icc_self ht))
    |>.symm

private noncomputable def coupledSliceIntegrand {n : ℕ} (P : FisheryProblem n)
    (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n) (t y v : ℝ) : ℝ :=
  discountedRevenue P.econ P.δ t (coordUpdate s i (fun _ ↦ y) t)
    (coordUpdate (fun τ ↦ (WithLp.equiv 2 (Fin n → ℝ)).symm fun j ↦
      inverseHarvestRate P.bio (coordUpdate s i (fun _ ↦ y) τ)
        (derivWithin (fun σ ↦ s σ j) (Icc 0 P.horizon) τ) j)
      i (fun _ ↦ v) t)

private lemma coupled_admissible_and_profit {n : ℕ} {P : FisheryProblem n} (hwp : P.IsWellPosed)
    (i : Fin n) {s : ℝ → EuclideanSpace ℝ (Fin n)} (hs_adm : s ∈ admissibleSet P)
    (hs_pw : TauCeti.IsPiecewiseC1On s 0 P.horizon)
    (hs_cd : ∀ j ≠ i, ContDiffOn ℝ 1 (fun τ ↦ s τ j) (uIcc 0 P.horizon))
    {x_star y v : ℝ → ℝ} {I_x : Set ℝ} {r_loc : ℝ}
    (hpartner_in : ∀ j ≠ i, ∀ t ∈ Icc 0 P.horizon, ∀ y₀ ∈ I_x, |y₀ - x_star t| ≤ r_loc →
      P.hMin j ≤ coupledPartnerHarvest P s i t y₀ j ∧
        coupledPartnerHarvest P s i t y₀ j ≤ P.hMax j)
    (hy_pw : TauCeti.IsPiecewiseC1On y 0 P.horizon) (hy_Ix : ∀ t ∈ Icc 0 P.horizon, y t ∈ I_x)
    (hy_rad : ∀ t ∈ Icc 0 P.horizon, |y t - x_star t| ≤ r_loc)
    (hv_mem : ∀ t ∈ Icc 0 P.horizon, v t ∈ Icc (P.hMin i) (P.hMax i))
    {F_d : Finset ℝ} (hv_ode : ∀ t ∈ Ioo 0 P.horizon \ (F_d : Set ℝ),
      v t = inverseHarvestRate P.bio (coordUpdate s i y t) (deriv y t) i)
    (hy0 : y 0 = P.x₀ i) (hyT : y P.horizon = P.xT i) :
    coordUpdate s i y ∈ admissibleSet P ∧
      (∫ t in (0 : ℝ)..P.horizon, coupledSliceIntegrand P s i t (y t) (v t)) =
        stateProfit P (coordUpdate s i y) := by
  have hT := hwp.1
  obtain ⟨hs0, hsT, -, F_s, -⟩ := mem_admissibleSet_iff.mp hs_adm
  have hadm : coordUpdate s i y ∈ admissibleSet P := by
    rw [mem_admissibleSet_iff]
    refine ⟨by ext j; by_cases hj : j = i <;> simp [hj, hy0, hs0],
      by ext j; by_cases hj : j = i <;> simp [hj, hyT, hsT],
      isPiecewiseC1On_coordUpdate hs_pw hy_pw, F_d ∪ F_s, fun t ht j ↦ ?_⟩
    by_cases hj : j = i
    · subst hj
      have ht_d : t ∈ Ioo 0 P.horizon \ (F_d : Set ℝ) :=
        ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_left F_s h))⟩
      have hveq : inverseHarvestRate P.bio (coordUpdate s j y t)
          (deriv (fun τ ↦ coordUpdate s j y τ j) t) j = v t := by
        rw [funext (coordUpdate_apply_same s j y), (hv_ode t ht_d).symm]
      rw [hveq]; exact hv_mem t (Ioo_subset_Icc_self ht.1)
    · have heq : (fun τ ↦ coordUpdate s i y τ j) = fun τ ↦ s τ j :=
        funext fun τ ↦ coordUpdate_apply_ne s i y τ hj
      have htI := Ioo_subset_Icc_self ht.1
      rw [heq, coupled_deriv_eq_derivWithin hT (hs_cd j hj) ht.1]
      have hcu : coordUpdate s i y t = coordUpdate s i (fun _ ↦ y t) t := by
        ext m; by_cases hm : m = i <;> simp [hm]
      change P.hMin j ≤ inverseHarvestRate P.bio (coordUpdate s i y t)
        (derivWithin (fun σ ↦ s σ j) (Icc 0 P.horizon) t) j ∧ _
      rw [hcu]
      exact hpartner_in j hj t htI (y t) (hy_Ix t htI) (hy_rad t htI)
  have heq_int : (∫ t in (0 : ℝ)..P.horizon, coupledSliceIntegrand P s i t (y t) (v t)) =
      stateProfit P (coordUpdate s i y) := by
    rw [stateProfit_apply, fisheryProfit_def]
    refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le hT.le]
    filter_upwards [ae_notMem_finset_real (insert P.horizon (insert 0 F_d))] with t ht htI
    have ht_oo : t ∈ Ioo 0 P.horizon \ (F_d : Set ℝ) :=
      ⟨⟨htI.1, htI.2.lt_of_ne fun h ↦ ht (by simp [h])⟩, fun h ↦ ht (by simp [h])⟩
    dsimp only [coupledSliceIntegrand]
    rw [discountedRevenue_apply, discountedRevenue_apply]
    have hx_vec : coordUpdate s i (fun _ ↦ y t) t = coordUpdate s i y t := by
      ext j; by_cases hj : j = i <;> simp [hj]
    have hu_vec : coordUpdate (fun τ ↦ (WithLp.equiv 2 (Fin n → ℝ)).symm fun j ↦
        inverseHarvestRate P.bio (coordUpdate s i (fun _ ↦ y t) τ)
          (derivWithin (fun σ ↦ s σ j) (Icc 0 P.horizon) τ) j) i (fun _ ↦ v t) t =
        stateInducedHarvest P (coordUpdate s i y) t := by
      ext j; by_cases hj : j = i
      · subst hj; rw [coordUpdate_apply_same, stateInducedHarvest_apply,
          funext (coordUpdate_apply_same s j y), ← hv_ode t ht_oo]
      · simp only [coordUpdate_apply_ne _ _ _ _ hj, WithLp.equiv_symm_apply,
          stateInducedHarvest_apply, hx_vec]
        have hdw := coupled_deriv_eq_derivWithin hT (hs_cd j hj) ht_oo.1
        have heq_j : (fun σ ↦ coordUpdate s i y σ j) = fun σ ↦ s σ j :=
          funext fun σ ↦ coordUpdate_apply_ne s i y σ hj
        rw [← hdw]
    rw [hx_vec, hu_vec]
  exact ⟨hadm, heq_int⟩

private noncomputable def coupledPartnerDeriv {n : ℕ} (P : FisheryProblem n)
    (s : ℝ → EuclideanSpace ℝ (Fin n)) (i j : Fin n) (t y : ℝ) : ℝ :=
  -(P.bio.c₂ j i * (P.bio.γ₂ j i * y ^ (P.bio.γ₂ j i - 1)) * (s t j) ^ P.bio.β₂ j i +
    ∑ m ∈ Finset.univ.filter (fun m ↦ i < m ∧ m ≠ j),
      P.bio.c₃ j i m * (s t j) ^ P.bio.β₃ j i m *
        (P.bio.γ₃ j i m * y ^ (P.bio.γ₃ j i m - 1)) * (s t m) ^ P.bio.γ₃ j m i +
    ∑ m ∈ Finset.univ.filter (fun m ↦ m < i ∧ m ≠ j),
      P.bio.c₃ j m i * (s t j) ^ P.bio.β₃ j m i * (s t m) ^ P.bio.γ₃ j m i *
        (P.bio.γ₃ j i m * y ^ (P.bio.γ₃ j i m - 1)))

private lemma continuousOn_coupledPartnerDeriv {n : ℕ} {P : FisheryProblem n}
    (i j : Fin n) {s : ℝ → EuclideanSpace ℝ (Fin n)} (hs_c : ContinuousOn s (Icc 0 P.horizon))
    (hs_pos : ∀ t ∈ Icc 0 P.horizon, ∀ m : Fin n, 0 < s t m)
    {I_x : Set ℝ} (hI_x_pos : ∀ y ∈ I_x, 0 < y) :
    ContinuousOn (fun q : ℝ × ℝ ↦ coupledPartnerDeriv P s i j q.1 q.2)
      (Icc 0 P.horizon ×ˢ I_x) := by
  let S := Icc 0 P.horizon ×ˢ I_x
  have hsc : ∀ m : Fin n, ContinuousOn (fun q : ℝ × ℝ ↦ s q.1 m) S := fun m ↦
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) m).continuousOn.comp
      (hs_c.comp continuousOn_fst fun _ hq ↦ hq.1) (mapsTo_univ _ _)
  have hy_r : ∀ e : ℝ, ContinuousOn (fun q : ℝ × ℝ ↦ q.2 ^ e) S := fun e ↦
    continuousOn_snd.rpow_const fun q hq ↦ Or.inl (hI_x_pos q.2 hq.2).ne'
  have hs_r : ∀ m : Fin n, ∀ e : ℝ, ContinuousOn (fun q : ℝ × ℝ ↦ (s q.1 m) ^ e) S := fun m e ↦
    (hsc m).rpow_const fun q hq ↦ Or.inl (hs_pos q.1 hq.1 m).ne'
  have h1 : ContinuousOn (fun q : ℝ × ℝ ↦
      P.bio.c₂ j i * (P.bio.γ₂ j i * q.2 ^ (P.bio.γ₂ j i - 1)) * (s q.1 j) ^ P.bio.β₂ j i) S :=
    (continuousOn_const.mul (continuousOn_const.mul (hy_r _))).mul (hs_r j _)
  have h2 : ContinuousOn (fun q : ℝ × ℝ ↦
      ∑ m ∈ Finset.univ.filter (fun m ↦ i < m ∧ m ≠ j),
        P.bio.c₃ j i m * (s q.1 j) ^ P.bio.β₃ j i m *
          (P.bio.γ₃ j i m * q.2 ^ (P.bio.γ₃ j i m - 1)) * (s q.1 m) ^ P.bio.γ₃ j m i) S :=
    continuousOn_finsetSum _ fun m _ ↦ (((continuousOn_const.mul (hs_r j _)).mul
      (continuousOn_const.mul (hy_r _))).mul (hs_r m _))
  have h3 : ContinuousOn (fun q : ℝ × ℝ ↦
      ∑ m ∈ Finset.univ.filter (fun m ↦ m < i ∧ m ≠ j),
        P.bio.c₃ j m i * (s q.1 j) ^ P.bio.β₃ j m i * (s q.1 m) ^ P.bio.γ₃ j m i *
          (P.bio.γ₃ j i m * q.2 ^ (P.bio.γ₃ j i m - 1))) S :=
    continuousOn_finsetSum _ fun m _ ↦ (((continuousOn_const.mul (hs_r j _)).mul
      (hs_r m _)).mul (continuousOn_const.mul (hy_r _)))
  exact ((h1.add h2).add h3).neg

private lemma coupledSliceIntegrand_eq {n : ℕ} (P : FisheryProblem n)
    (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n) (t y v : ℝ) :
    coupledSliceIntegrand P s i t y v =
      (speciesRevenue (P.econ.p₀ i) (P.econ.p₁ i) (P.econ.c i) (P.econ.α i) y v +
        ∑ j ∈ Finset.univ.erase i, speciesRevenue (P.econ.p₀ j) (P.econ.p₁ j) (P.econ.c j)
          (P.econ.α j) (s t j) (coupledPartnerHarvest P s i t y j)) *
        Real.exp (-P.δ * t) := by
  dsimp only [coupledSliceIntegrand, coupledPartnerHarvest]; rw [discountedRevenue_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), coordUpdate_apply_same,
    coordUpdate_apply_same]
  congr 2; refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [coordUpdate_apply_ne _ _ _ _ (Finset.ne_of_mem_erase hj), WithLp.equiv_symm_apply]

private lemma coupledSlice_proj_s_continuousOn {n : ℕ} {P : FisheryProblem n} (i : Fin n)
    {s : ℝ → EuclideanSpace ℝ (Fin n)} (hs_c : ContinuousOn s (Icc 0 P.horizon))
    {I_x : Set ℝ} {j : Fin n} :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ s p.1 j)
      (Icc 0 P.horizon ×ˢ I_x ×ˢ Icc (P.hMin i) (P.hMax i)) :=
  (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).continuousOn.comp
    (hs_c.comp continuousOn_fst fun _ hp ↦ hp.1) (mapsTo_univ _ _)

private lemma coupledSlice_proj_h_continuousOn {n : ℕ} {P : FisheryProblem n}
    (hwp : P.IsWellPosed) (i : Fin n) {s : ℝ → EuclideanSpace ℝ (Fin n)}
    (hs_c : ContinuousOn s (Icc 0 P.horizon))
    (hs_pos : ∀ t ∈ Icc 0 P.horizon, ∀ j : Fin n, 0 < s t j)
    (hs_cd : ∀ j ≠ i, ContDiffOn ℝ 1 (fun τ ↦ s τ j) (uIcc 0 P.horizon))
    {I_x : Set ℝ} (hI_x_pos : ∀ y ∈ I_x, 0 < y) {j : Fin n} (hj : j ≠ i) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ coupledPartnerHarvest P s i p.1 p.2.1 j)
      (Icc 0 P.horizon ×ˢ I_x ×ˢ Icc (P.hMin i) (P.hMax i)) := by
  have hg : Continuous (fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.1)) := by fun_prop
  change ContinuousOn ((fun q : ℝ × ℝ ↦ coupledPartnerHarvest P s i q.1 q.2 j) ∘
      fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.1)) _
  exact (continuousOn_coupledPartnerHarvest hwp i hs_c hs_pos hs_cd hj).comp
    hg.continuousOn fun p hp ↦ ⟨hp.1, hI_x_pos p.2.1 hp.2.1⟩

private lemma coupledSlice_proj_dh_continuousOn {n : ℕ} {P : FisheryProblem n}
    (i : Fin n) {s : ℝ → EuclideanSpace ℝ (Fin n)} (hs_c : ContinuousOn s (Icc 0 P.horizon))
    (hs_pos : ∀ t ∈ Icc 0 P.horizon, ∀ j : Fin n, 0 < s t j)
    {I_x : Set ℝ} (hI_x_pos : ∀ y ∈ I_x, 0 < y) (j : Fin n) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ coupledPartnerDeriv P s i j p.1 p.2.1)
      (Icc 0 P.horizon ×ˢ I_x ×ˢ Icc (P.hMin i) (P.hMax i)) := by
  have hg : Continuous (fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.1)) := by fun_prop
  change ContinuousOn ((fun q : ℝ × ℝ ↦ coupledPartnerDeriv P s i j q.1 q.2) ∘
      fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.1)) _
  exact (continuousOn_coupledPartnerDeriv i j hs_c hs_pos hI_x_pos).comp
    hg.continuousOn fun p hp ↦ ⟨hp.1, hp.2.1⟩

private lemma coupledSlice_rev_continuousOn {n : ℕ} {P : FisheryProblem n}
    (hwp : P.IsWellPosed) (i : Fin n) {s : ℝ → EuclideanSpace ℝ (Fin n)}
    (hs_c : ContinuousOn s (Icc 0 P.horizon))
    (hs_pos : ∀ t ∈ Icc 0 P.horizon, ∀ j : Fin n, 0 < s t j)
    (hs_cd : ∀ j ≠ i, ContDiffOn ℝ 1 (fun τ ↦ s τ j) (uIcc 0 P.horizon))
    {I_x : Set ℝ} (hI_x_pos : ∀ y ∈ I_x, 0 < y) {j : Fin n} (hj : j ≠ i) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ speciesRevenue (P.econ.p₀ j) (P.econ.p₁ j) (P.econ.c j)
      (P.econ.α j) (s p.1 j) (coupledPartnerHarvest P s i p.1 p.2.1 j))
      (Icc 0 P.horizon ×ˢ I_x ×ˢ Icc (P.hMin i) (P.hMax i)) := by
  let Dom := Icc 0 P.horizon ×ˢ I_x ×ˢ Icc (P.hMin i) (P.hMax i)
  have hsj := coupledSlice_proj_s_continuousOn i hs_c (I_x := I_x) (j := j)
  have hhj := coupledSlice_proj_h_continuousOn hwp i hs_c hs_pos hs_cd hI_x_pos hj
  have hα : 1 ≤ P.econ.α j := hwp.2.2.2.2.1 j
  have hrp : Continuous (fun v : ℝ ↦ v ^ P.econ.α j) :=
    Real.continuous_rpow_const (by linarith)
  have hc : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦
      P.econ.p₀ j * coupledPartnerHarvest P s i p.1 p.2.1 j -
      P.econ.p₁ j * coupledPartnerHarvest P s i p.1 p.2.1 j ^ 2 -
      P.econ.c j * coupledPartnerHarvest P s i p.1 p.2.1 j ^ P.econ.α j / s p.1 j) Dom :=
    ((continuousOn_const.mul hhj).sub (continuousOn_const.mul (hhj.pow 2))).sub
      ((continuousOn_const.mul (hrp.continuousOn.comp hhj (mapsTo_univ _ _))).div
        hsj fun p hp ↦ (hs_pos p.1 hp.1 j).ne')
  exact hc.congr fun p _ ↦ (speciesRevenue_apply _ _ _ _ _ _).symm

private lemma coupledSlice_mhr_continuousOn {n : ℕ} {P : FisheryProblem n}
    (hwp : P.IsWellPosed) (i : Fin n) {s : ℝ → EuclideanSpace ℝ (Fin n)}
    (hs_c : ContinuousOn s (Icc 0 P.horizon))
    (hs_pos : ∀ t ∈ Icc 0 P.horizon, ∀ j : Fin n, 0 < s t j)
    (hs_cd : ∀ j ≠ i, ContDiffOn ℝ 1 (fun τ ↦ s τ j) (uIcc 0 P.horizon))
    {I_x : Set ℝ} (hI_x_pos : ∀ y ∈ I_x, 0 < y) {j : Fin n} (hj : j ≠ i) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ marginalHarvestRevenue (P.econ.p₀ j) (P.econ.p₁ j)
      (P.econ.c j) (P.econ.α j) (s p.1 j) (coupledPartnerHarvest P s i p.1 p.2.1 j) *
      coupledPartnerDeriv P s i j p.1 p.2.1)
      (Icc 0 P.horizon ×ˢ I_x ×ˢ Icc (P.hMin i) (P.hMax i)) := by
  let Dom := Icc 0 P.horizon ×ˢ I_x ×ˢ Icc (P.hMin i) (P.hMax i)
  have hsj := coupledSlice_proj_s_continuousOn i hs_c (I_x := I_x) (j := j)
  have hhj := coupledSlice_proj_h_continuousOn hwp i hs_c hs_pos hs_cd hI_x_pos hj
  have hdhj := coupledSlice_proj_dh_continuousOn i hs_c hs_pos hI_x_pos j
  have hα : 1 ≤ P.econ.α j := hwp.2.2.2.2.1 j
  have hrp1 : Continuous (fun v : ℝ ↦ v ^ (P.econ.α j - 1)) :=
    Real.continuous_rpow_const (sub_nonneg.mpr hα)
  have hc : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦
      (P.econ.p₀ j - 2 * P.econ.p₁ j * coupledPartnerHarvest P s i p.1 p.2.1 j -
        P.econ.c j * P.econ.α j * coupledPartnerHarvest P s i p.1 p.2.1 j ^ (P.econ.α j - 1) /
          s p.1 j) * coupledPartnerDeriv P s i j p.1 p.2.1) Dom :=
    (((continuousOn_const.sub (continuousOn_const.mul hhj)).sub
      ((continuousOn_const.mul (hrp1.continuousOn.comp hhj (mapsTo_univ _ _))).div
        hsj fun p hp ↦ (hs_pos p.1 hp.1 j).ne')).mul hdhj)
  exact hc.congr fun p _ ↦ by rw [marginalHarvestRevenue_apply]

private lemma coupledSlice_regularity {n : ℕ} {P : FisheryProblem n} (hwp : P.IsWellPosed)
    (i : Fin n) {s : ℝ → EuclideanSpace ℝ (Fin n)} (hs_c : ContinuousOn s (Icc 0 P.horizon))
    (hs_pos : ∀ t ∈ Icc 0 P.horizon, ∀ j : Fin n, 0 < s t j)
    (hs_cd : ∀ j ≠ i, ContDiffOn ℝ 1 (fun τ ↦ s τ j) (uIcc 0 P.horizon))
    {I_x : Set ℝ} (hI_x_pos : ∀ y ∈ I_x, 0 < y) :
    let dF_x_fun : ℝ → ℝ → ℝ → ℝ := fun t y v ↦
      ((P.econ.c i * v ^ P.econ.α i / y ^ 2) + ∑ j ∈ Finset.univ.erase i,
        marginalHarvestRevenue (P.econ.p₀ j) (P.econ.p₁ j) (P.econ.c j) (P.econ.α j) (s t j)
          (coupledPartnerHarvest P s i t y j) * coupledPartnerDeriv P s i j t y) *
        Real.exp (-P.δ * t)
    let dF_u_fun : ℝ → ℝ → ℝ → ℝ := fun t y v ↦
      marginalHarvestRevenue (P.econ.p₀ i) (P.econ.p₁ i) (P.econ.c i) (P.econ.α i) y v *
        Real.exp (-P.δ * t)
    let Dom := Icc 0 P.horizon ×ˢ I_x ×ˢ Icc (P.hMin i) (P.hMax i)
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ coupledSliceIntegrand P s i p.1 p.2.1 p.2.2) Dom ∧
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ dF_x_fun p.1 p.2.1 p.2.2) Dom ∧
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ dF_u_fun p.1 p.2.1 p.2.2) Dom ∧
    (∀ t ∈ Icc 0 P.horizon, ∀ y ∈ I_x, ∀ v ∈ Icc (P.hMin i) (P.hMax i),
      HasDerivAt (fun z ↦ coupledSliceIntegrand P s i t z v) (dF_x_fun t y v) y) ∧
    (∀ t ∈ Icc 0 P.horizon, ∀ y ∈ I_x, ∀ v ∈ Icc (P.hMin i) (P.hMax i),
      HasDerivAt (fun w ↦ coupledSliceIntegrand P s i t y w) (dF_u_fun t y v) v) := by
  intro dF_x_fun dF_u_fun Dom
  have hα : ∀ j : Fin n, 1 ≤ P.econ.α j := hwp.2.2.2.2.1
  have ht_f : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ p.1) Dom := continuousOn_fst
  have hy_f : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ p.2.1) Dom :=
    (continuous_fst.comp continuous_snd).continuousOn
  have hv_f : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ p.2.2) Dom :=
    (continuous_snd.comp continuous_snd).continuousOn
  have hexp_d : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ Real.exp (-P.δ * p.1)) Dom :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.comp ht_f
      (mapsTo_univ _ _)
  have hrpow_i : Continuous (fun v : ℝ ↦ v ^ P.econ.α i) :=
    Real.continuous_rpow_const (by linarith [hα i])
  have hrpow1_i : Continuous (fun v : ℝ ↦ v ^ (P.econ.α i - 1)) :=
    Real.continuous_rpow_const (sub_nonneg.mpr (hα i))
  have hF_c : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦
      coupledSliceIntegrand P s i p.1 p.2.1 p.2.2) Dom := by
    have hr_i : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦
        speciesRevenue (P.econ.p₀ i) (P.econ.p₁ i) (P.econ.c i) (P.econ.α i) p.2.1 p.2.2) Dom :=
      (((continuousOn_const.mul hv_f).sub (continuousOn_const.mul (hv_f.pow 2))).sub
        ((continuousOn_const.mul (hrpow_i.continuousOn.comp hv_f (mapsTo_univ _ _))).div
          hy_f fun p hp ↦ (hI_x_pos p.2.1 hp.2.1).ne')).congr
        fun p _ ↦ (speciesRevenue_apply _ _ _ _ _ _).symm
    have hr_j : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ ∑ j ∈ Finset.univ.erase i,
        speciesRevenue (P.econ.p₀ j) (P.econ.p₁ j) (P.econ.c j) (P.econ.α j) (s p.1 j)
          (coupledPartnerHarvest P s i p.1 p.2.1 j)) Dom :=
      continuousOn_finsetSum _ fun j hj ↦
        coupledSlice_rev_continuousOn hwp i hs_c hs_pos hs_cd hI_x_pos
          (Finset.ne_of_mem_erase hj)
    exact ((hr_i.add hr_j).mul hexp_d).congr
      fun p _ ↦ coupledSliceIntegrand_eq P s i p.1 p.2.1 p.2.2
  have hdFx_c : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ dF_x_fun p.1 p.2.1 p.2.2) Dom := by
    have hd_i : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦
        P.econ.c i * p.2.2 ^ P.econ.α i / p.2.1 ^ 2) Dom :=
      (continuousOn_const.mul (hrpow_i.continuousOn.comp hv_f (mapsTo_univ _ _))).div
        (hy_f.pow 2) fun p hp ↦ pow_ne_zero 2 (hI_x_pos p.2.1 hp.2.1).ne'
    have hd_j : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ ∑ j ∈ Finset.univ.erase i,
        marginalHarvestRevenue (P.econ.p₀ j) (P.econ.p₁ j) (P.econ.c j) (P.econ.α j) (s p.1 j)
          (coupledPartnerHarvest P s i p.1 p.2.1 j) * coupledPartnerDeriv P s i j p.1 p.2.1)
        Dom :=
      continuousOn_finsetSum _ fun j hj ↦
        coupledSlice_mhr_continuousOn hwp i hs_c hs_pos hs_cd hI_x_pos
          (Finset.ne_of_mem_erase hj)
    exact (hd_i.add hd_j).mul hexp_d
  have hdFu_c : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ dF_u_fun p.1 p.2.1 p.2.2) Dom :=
    ((((continuousOn_const (c := P.econ.p₀ i)).sub
      ((continuousOn_const (c := 2 * P.econ.p₁ i)).mul hv_f)).sub
      (((continuousOn_const (c := P.econ.c i * P.econ.α i)).mul
        (hrpow1_i.continuousOn.comp hv_f (mapsTo_univ _ _))).div hy_f
        fun p hp ↦ (hI_x_pos p.2.1 hp.2.1).ne')).mul hexp_d).congr
      fun p _ ↦ by dsimp only [dF_u_fun, marginalHarvestRevenue_apply]; rfl
  refine ⟨hF_c, hdFx_c, hdFu_c, fun t _ y hy v _ ↦ ?_, fun t _ y _ v _ ↦ ?_⟩
  · have hy_ne := (hI_x_pos y hy).ne'
    have hdj : HasDerivAt (fun z ↦ ∑ j ∈ Finset.univ.erase i,
        speciesRevenue (P.econ.p₀ j) (P.econ.p₁ j) (P.econ.c j) (P.econ.α j) (s t j)
          (coupledPartnerHarvest P s i t z j))
        (∑ j ∈ Finset.univ.erase i, marginalHarvestRevenue (P.econ.p₀ j) (P.econ.p₁ j)
          (P.econ.c j) (P.econ.α j) (s t j) (coupledPartnerHarvest P s i t y j) *
          coupledPartnerDeriv P s i j t y) y := by
      refine HasDerivAt.fun_sum fun j hj ↦ ?_
      have hdrv : HasDerivAt
          (speciesRevenue (P.econ.p₀ j) (P.econ.p₁ j) (P.econ.c j) (P.econ.α j) (s t j))
          (marginalHarvestRevenue (P.econ.p₀ j) (P.econ.p₁ j) (P.econ.c j) (P.econ.α j)
            (s t j) (coupledPartnerHarvest P s i t y j))
          (coupledPartnerHarvest P s i t y j) :=
        hasDerivAt_speciesRevenue_marginalHarvestRevenue (P.econ.p₀ j) (P.econ.p₁ j)
          (P.econ.c j) (P.econ.α j) (s t j) (coupledPartnerHarvest P s i t y j) (Or.inr (hα j))
      exact hdrv.comp y
        (coupledPartnerHarvest_deriv_val P s i t hy_ne (Finset.ne_of_mem_erase hj))
    exact (((hasDerivAt_speciesRevenue_stock (P.econ.p₀ i) (P.econ.p₁ i) (P.econ.c i)
      (P.econ.α i) hy_ne v).fun_add hdj).mul_const (Real.exp (-P.δ * t))).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ coupledSliceIntegrand_eq P s i t z v)
  · exact (((hasDerivAt_speciesRevenue_marginalHarvestRevenue (P.econ.p₀ i) (P.econ.p₁ i)
      (P.econ.c i) (P.econ.α i) y v (Or.inr (hα i))).add_const _).mul_const
      (Real.exp (-P.δ * t))).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ coupledSliceIntegrand_eq P s i t y w)

/-- **Theorem 1 (`\label{T1}`–`\label{T3}`), coupled slice form with interior partner harvests:**
When `x_star ∈ coupledCoordSlice P s i` maximizes the true coupled objective
`z ↦ stateProfit P (coordUpdate s i z)` on `coupledCoordSlice P s i` and the partner species
`j ≠ i` (`ContDiffOn ℝ 1` on `[0, T]`) have uniform strict harvest margin `δ_s > 0` inside
`[P.hMin j, P.hMax j]`, `unidimCoordinationFun` of the true coupled slice integrand
`F_coupled(t, y, v)` satisfies the coordination trichotomy at every `t ∈ Ioo 0 P.horizon \ F_u`. -/
theorem fishery_necessary_maximum_condition_coupled {n : ℕ} {P : FisheryProblem n}
    (hwp : P.IsWellPosed) (i : Fin n) (hbounds : P.hMin i < P.hMax i)
    {s : ℝ → EuclideanSpace ℝ (Fin n)} (hs_adm : s ∈ admissibleSet P)
    (hs_pw : TauCeti.IsPiecewiseC1On s 0 P.horizon)
    (hs_pos : ∀ t ∈ Icc 0 P.horizon, ∀ j : Fin n, 0 < s t j)
    {x_star : ℝ → ℝ} (hx_mem : x_star ∈ coupledCoordSlice P s i)
    (hx_pos : ∀ t ∈ Icc 0 P.horizon, 0 < x_star t)
    (hmax : IsMaxOn (fun z ↦ stateProfit P (coordUpdate s i z)) (coupledCoordSlice P s i) x_star)
    {u_star : ℝ → ℝ} (hu_mem : ∀ t ∈ Icc 0 P.horizon, u_star t ∈ Icc (P.hMin i) (P.hMax i))
    {F_u F_ode : Finset ℝ}
    (hu_cont : ContinuousOn u_star (Icc 0 P.horizon \ (F_u : Set ℝ)))
    (hu_ode : ∀ t ∈ Ioo 0 P.horizon \ (F_ode : Set ℝ),
      u_star t = inverseHarvestRate P.bio (coordUpdate s i x_star t) (deriv x_star t) i)
    {δ_s : ℝ} (hδ_s : 0 < δ_s)
    (hs_cd : ∀ j ≠ i, ContDiffOn ℝ 1 (fun τ ↦ s τ j) (uIcc 0 P.horizon))
    (hs_margin : ∀ j ≠ i, ∀ t ∈ Icc 0 P.horizon,
      P.hMin j + δ_s ≤ inverseHarvestRate P.bio (coordUpdate s i x_star t)
        (derivWithin (fun σ ↦ s σ j) (Icc 0 P.horizon) t) j ∧
      inverseHarvestRate P.bio (coordUpdate s i x_star t)
        (derivWithin (fun σ ↦ s σ j) (Icc 0 P.horizon) t) j ≤ P.hMax j - δ_s) :
    let F_coupled : ℝ → ℝ → ℝ → ℝ := fun t y v ↦
      discountedRevenue P.econ P.δ t (coordUpdate s i (fun _ ↦ y) t)
        (coordUpdate (fun τ ↦ (WithLp.equiv 2 (Fin n → ℝ)).symm fun j ↦
          inverseHarvestRate P.bio (coordUpdate s i (fun _ ↦ y) τ)
            (derivWithin (fun σ ↦ s σ j) (Icc 0 P.horizon) τ) j)
          i (fun _ ↦ v) t)
    ∃ K : ℝ, ∀ t ∈ Ioo 0 P.horizon \ (F_u : Set ℝ),
      ((P.hMin i < u_star t ∧ u_star t < P.hMax i) →
        unidimCoordinationFun F_coupled (unidimRHS P s i) x_star u_star t = K) ∧
      (u_star t = P.hMin i →
        unidimCoordinationFun F_coupled (unidimRHS P s i) x_star u_star t ≤ K) ∧
      (u_star t = P.hMax i →
        K ≤ unidimCoordinationFun F_coupled (unidimRHS P s i) x_star u_star t) := by
  intro F_coupled
  have hT := hwp.1
  have hs_c : ContinuousOn s (Icc 0 P.horizon) := uIcc_of_le hT.le ▸ hs_pw.continuousOn
  have hs_nz : ∀ t ∈ Icc 0 P.horizon, ∀ j ≠ i, s t j ≠ 0 := fun t ht j _ ↦ (hs_pos t ht j).ne'
  have hk_ne : P.bio.k i ≠ 0 := (hwp.2.2.1 i).2.ne'
  have hx_adm := mem_coupledCoordSlice_iff.mp hx_mem
  obtain ⟨hx_s0, hx_sT, hupd_pw, -⟩ := mem_admissibleSet_iff.mp hx_adm
  have hx_pw : TauCeti.IsPiecewiseC1On x_star 0 P.horizon :=
    ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin n ↦ ℝ) i).contDiff.contDiffOn.comp_isPiecewiseC1On
      hupd_pw (mapsTo_univ _ _)).congr fun t _ ↦ (coordUpdate_apply_same s i x_star t).symm
  have hx_c : ContinuousOn x_star (Icc 0 P.horizon) := uIcc_of_le hT.le ▸ hx_pw.continuousOn
  obtain ⟨m_x, hm_x_mem, hm_x_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hT.le⟩ hx_c
  obtain ⟨M_x, _, hM_x_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT.le⟩ hx_c
  have hm_x_pos : 0 < x_star m_x := hx_pos m_x hm_x_mem
  let I_x : Set ℝ := Ioo (x_star m_x / 2) (x_star M_x + 1)
  have hI_x_pos : ∀ y ∈ I_x, 0 < y := fun y hy ↦ by linarith [hy.1]
  have hx_mem_Ix : ∀ t ∈ Icc 0 P.horizon, x_star t ∈ I_x := fun t ht ↦ by
    have hmin_t : x_star m_x ≤ x_star t := hm_x_min ht
    have hmax_t : x_star t ≤ x_star M_x := hM_x_max ht
    exact ⟨by linarith, by linarith⟩
  have hpartner_ex : ∀ j : Fin n, ∃ r_j > 0, j ≠ i →
      ∀ t ∈ Icc 0 P.horizon, ∀ y ∈ I_x, |y - x_star t| ≤ r_j →
        P.hMin j ≤ coupledPartnerHarvest P s i t y j ∧
          coupledPartnerHarvest P s i t y j ≤ P.hMax j := fun j ↦ by
    by_cases hj : j = i
    · exact ⟨1, one_pos, fun hne ↦ False.elim (hne hj)⟩
    · have hc_comp : ContinuousOn (fun q : ℝ × ℝ ↦ coupledPartnerHarvest P s i q.1 q.2 j)
          (Icc 0 P.horizon ×ˢ Icc (x_star m_x / 2) (x_star M_x + 1)) :=
        (continuousOn_coupledPartnerHarvest hwp i hs_c hs_pos hs_cd hj).mono
          fun _ hq ↦ ⟨hq.1, show 0 < _ by linarith [hq.2.1, hm_x_pos]⟩
      have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hc_comp
      obtain ⟨ρ, hρ, huc'⟩ := Metric.uniformContinuousOn_iff.mp huc (δ_s / 2) (half_pos hδ_s)
      refine ⟨ρ / 2, half_pos hρ, fun _ t ht y hy hdist ↦ ?_⟩
      have hd : dist (t, y) (t, x_star t) < ρ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
        exact hdist.trans_lt (half_lt_self hρ)
      have hdiff := Real.dist_eq _ _ ▸ huc' (t, y) ⟨ht, hy.1.le, hy.2.le⟩
        (t, x_star t) ⟨ht, (hx_mem_Ix t ht).1.le, (hx_mem_Ix t ht).2.le⟩ hd
      have hmg := hs_margin j hj t ht
      change P.hMin j + δ_s ≤ coupledPartnerHarvest P s i t (x_star t) j ∧
        coupledPartnerHarvest P s i t (x_star t) j ≤ P.hMax j - δ_s at hmg
      exact ⟨by linarith [(abs_lt.mp hdiff).1], by linarith [(abs_lt.mp hdiff).2]⟩
  choose r_j hr_j_pos hr_j_bnd using hpartner_ex
  let r_loc : ℝ := Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ r_j
  have hr_loc_pos : 0 < r_loc :=
    (Finset.lt_inf'_iff ⟨i, Finset.mem_univ i⟩).mpr fun j _ ↦ hr_j_pos j
  have hpartner_in : ∀ j ≠ i, ∀ t ∈ Icc 0 P.horizon, ∀ y ∈ I_x, |y - x_star t| ≤ r_loc →
      P.hMin j ≤ coupledPartnerHarvest P s i t y j ∧
        coupledPartnerHarvest P s i t y j ≤ P.hMax j := fun j hj t ht y hy hdist ↦
    hr_j_bnd j hj t ht y hy (hdist.trans (Finset.inf'_le r_j (Finset.mem_univ j)))
  obtain ⟨hF_c, hdFx_c, hdFu_c, hFx_d, hFu_d⟩ :=
    coupledSlice_regularity hwp i hs_c hs_pos hs_cd hI_x_pos
  have hx_star0 : x_star 0 = P.x₀ i := by
    simpa [coordUpdate_apply_same] using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hx_s0
  have hx_starT : x_star P.horizon = P.xT i := by
    simpa [coordUpdate_apply_same] using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hx_sT
  have hopt_loc : ∀ x u : ℝ → ℝ, TauCeti.IsPiecewiseC1On x 0 P.horizon →
      x 0 = P.x₀ i → x P.horizon = P.xT i →
      (∀ t ∈ Icc 0 P.horizon, |x t - x_star t| ≤ r_loc) →
      (∀ t ∈ Icc 0 P.horizon, x t ∈ I_x) →
      (∀ t ∈ Icc 0 P.horizon, u t ∈ Icc (P.hMin i) (P.hMax i)) →
      (∃ F_u' : Finset ℝ, ContinuousOn u (Icc 0 P.horizon \ (F_u' : Set ℝ))) →
      (∃ F' : Finset ℝ, ∀ t ∈ Ioo 0 P.horizon \ (F' : Set ℝ),
        HasDerivAt x (unidimDrift P s i t (x t) - u t) t) →
      (∫ t in (0 : ℝ)..P.horizon, coupledSliceIntegrand P s i t (x t) (u t)) ≤
        ∫ t in (0 : ℝ)..P.horizon, coupledSliceIntegrand P s i t (x_star t) (u_star t) := by
    intro x u hx_pw' hx0' hxT' hx_rad hx_Ix' hu_mem' _ ⟨F', hdx'⟩
    obtain ⟨hadm_x, heq_x⟩ := coupled_admissible_and_profit hwp i hs_adm hs_pw hs_cd hpartner_in
      hx_pw' hx_Ix' hx_rad hu_mem' (fun t ht ↦
        (eq_inverseHarvestRate_coordUpdate_iff P s i x t (deriv x t) (u t)).mpr
          (by rw [(hdx' t ht).deriv, unidimRHS_apply])) hx0' hxT'
    obtain ⟨-, heq_star⟩ := coupled_admissible_and_profit hwp i hs_adm hs_pw hs_cd hpartner_in
      hx_pw hx_mem_Ix (fun _ _ ↦ by simpa only [sub_self, abs_zero] using hr_loc_pos.le)
      hu_mem hu_ode hx_star0 hx_starT
    rw [heq_x, heq_star]; exact hmax (mem_coupledCoordSlice_iff.mpr hadm_x)
  have hdrift_Ix : ContinuousOn (fun q : ℝ × ℝ ↦ unidimDrift P s i q.1 q.2)
      (Icc 0 P.horizon ×ˢ I_x) :=
    (continuousOn_unidimDrift P i hs_c hs_nz).mono fun (q : ℝ × ℝ) hq ↦ ⟨hq.1, hI_x_pos q.2 hq.2⟩
  let df_x_fn : ℝ → ℝ → ℝ := fun t y ↦
    P.bio.r i * (1 - 2 * y / P.bio.k i) -
      derivSpeciesCouplingDiag P.bio (coordUpdate s i (fun _ ↦ y) t).ofLp i
  have hdf_Ix : ContinuousOn (fun q : ℝ × ℝ ↦ df_x_fn q.1 q.2) (Icc 0 P.horizon ×ˢ I_x) := by
    refine ContinuousOn.congr (f := fun q : ℝ × ℝ ↦ deriv (unidimDrift P s i q.1) q.2) ?_ ?_
    · exact (continuousOn_deriv_unidimDrift P i hk_ne hs_c hs_nz).mono
        fun (q : ℝ × ℝ) (hq : q ∈ Icc 0 P.horizon ×ˢ I_x) ↦ ⟨hq.1, hI_x_pos q.2 hq.2⟩
    · intro q hq
      exact ((hasDerivAt_unidimDrift_state P s i hk_ne q.1 (hI_x_pos q.2 hq.2).ne').deriv).symm
  obtain ⟨F_0_x, hF_0_x⟩ := hx_pw.exists_finset_differentiableAt
  exact exists_coordination_const_of_isLocalOptimalUnidim hT hbounds hr_loc_pos isOpen_Ioo
    hdrift_Ix (fun t _ y hy ↦ hasDerivAt_unidimDrift_state P s i hk_ne t (hI_x_pos y hy).ne')
    hdf_Ix hF_c hFx_d hFu_d hdFx_c hdFu_c hx_pw hx_star0 hx_starT hx_mem_Ix hu_mem hu_cont
    (F_ode := F_0_x ∪ F_ode)
    (fun t ht ↦ by
      have hderiv := ((eq_inverseHarvestRate_coordUpdate_iff P s i x_star t (deriv x_star t)
        (u_star t)).mp (hu_ode t ⟨ht.1,
          fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_right F_0_x h))⟩))
      rw [unidimRHS_apply] at hderiv
      have ht0 : t ∈ Ioo (min 0 P.horizon) (max 0 P.horizon) \ (F_0_x : Set ℝ) := by
        rw [min_eq_left hT.le, max_eq_right hT.le]
        exact ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_left F_ode h))⟩
      exact hderiv ▸ (hF_0_x t ht0).hasDerivAt)
    hopt_loc

end CoupledSliceTheoremOne

end Papers.arxiv_2501_09452
