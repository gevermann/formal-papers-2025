/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor I. Korzyuk, Jan V. Rudzko,
   Vladislav V. Kolyachko, "A Mixed Problem for the Wave Equation in a Curvilinear Half-Strip with
   Discontinuous Initial Data", arXiv:2507.08859 (v1), https://arxiv.org/abs/2507.08859, DOI:
   10.29235/1561-2430-2025-61-3-183-194. Original paper copyright (c) 2025 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_08859.CharacteristicReflections

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Characteristic Preimages, Cell Closures, and Unique Differentiability

This module establishes characteristic coordinate preimage characterizations, topological closures
of open and partition cells, and `UniqueDiffOn` on every tridiagonal closed partition cell
$\overline{Q^{(i, j)}}$ ($|i - j| \le 1$) of `arXiv:2507.08859v1`.

## Main declarations

* `Papers.arxiv_2507_08859.closure_interiorCell_eq_closedCell`
* `Papers.arxiv_2507_08859.closure_partCell_eq_closedCell`
* `Papers.arxiv_2507_08859.uniqueDiffOn_closedCell`

## Source correspondence

* `KRK_preprint_vesti.tex` (`arXiv:2507.08859v1`), Section 3,
  Eqs. (10)–(12): geometric regularity (`UniqueDiffOn`) and closure properties of the cells
  $\overline{Q^{(i, j)}}$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_08859

open Filter Set
open scoped Topology

section PartitionCells

variable {a l : ℝ} {γ : ℝ → ℝ}

private lemma tridiag_nat_cases {i j : ℕ} (hij : |(i : ℤ) - (j : ℤ)| ≤ 1) :
    (i = 0 ∧ j = 0) ∨ (∃ k, i = k + 1 ∧ j = k + 1) ∨ j = i + 1 ∨ i = j + 1 := by
  have h1 := abs_le.mp hij
  rcases eq_or_ne i j with rfl | hne
  · cases i with
    | zero => exact Or.inl ⟨rfl, rfl⟩
    | succ k => exact Or.inr (Or.inl ⟨k, rfl, rfl⟩)
  · omega

private lemma charMid_coords {a : ℝ} (ha : a ≠ 0) (ξ η : ℝ) :
    ((ξ + η) / 2 - a * ((η - ξ) / (2 * a)) = ξ) ∧
    ((ξ + η) / 2 + a * ((η - ξ) / (2 * a)) = η) := by
  constructor <;> (field_simp [ha]; ring)

/-! #### Characteristic preimage characterizations, closure, and `UniqueDiffOn` -/

/-- Image of `(ξ, η)` with `0 < ξ < η < l` under characteristic midpoint coordinates lies in
`interiorCell a l γ 0 0`. -/
theorem charMid_openStrip_zero_zero (h : IsCurvilinearHalfStrip a l γ) {ξ η : ℝ}
    (hξ0 : 0 < ξ) (hξη : ξ < η) (hηl : η < l) :
    ((η - ξ) / (2 * a), (ξ + η) / 2) ∈ interiorCell a l γ 0 0 := by
  have ht_pos : 0 < (η - ξ) / (2 * a) := div_pos (sub_pos.mpr hξη) (mul_pos two_pos h.a_pos)
  have hγlt : γ ((η - ξ) / (2 * a)) < (ξ + η) / 2 := by
    have hlt := gamma_lt_mul_of_pos h ht_pos
    have hm : a * ((η - ξ) / (2 * a)) = (η - ξ) / 2 := by field_simp [h.a_pos.ne']
    linarith
  obtain ⟨hc1, hc2⟩ := charMid_coords h.a_pos.ne' ξ η
  refine ⟨⟨ht_pos, hγlt, by linarith⟩, ?_, ?_⟩
  · rw [hc1, knotG_one h, knotG_zero]; exact ⟨hξ0, hξη.trans hηl⟩
  · rw [hc2, knotP_zero, knotP_one]; exact ⟨hξ0.trans hξη, hηl⟩

/-- Image of `(ξ, η)` on the superdiagonal rectangle with `ξ + η < 2 * l` lies in
`interiorCell a l γ j (j + 1)`. -/
theorem charMid_mem_interiorCell_superdiag (h : IsCurvilinearHalfStrip a l γ) (j : ℕ)
    {ξ η : ℝ} (hξ : ξ ∈ Ioo (knotG a l γ (j + 1)) (knotG a l γ j))
    (hη : η ∈ Ioo (knotP a l γ (j + 1)) (knotP a l γ (j + 2))) (hsum : ξ + η < 2 * l) :
    ((η - ξ) / (2 * a), (ξ + η) / 2) ∈ interiorCell a l γ j (j + 1) := by
  obtain ⟨hc1, hc2⟩ := charMid_coords h.a_pos.ne' ξ η
  cases j with
  | zero =>
    have hξ' : ξ ∈ Ioo 0 l := by rwa [knotG_one h, knotG_zero] at hξ
    have hη' : η ∈ Ioo l (knotP a l γ 2) := by rwa [knotP_one] at hη
    have hξη : ξ < η := hξ'.2.trans hη'.1
    have ht_pos : 0 < (η - ξ) / (2 * a) := div_pos (sub_pos.mpr hξη) (mul_pos two_pos h.a_pos)
    have hγlt : γ ((η - ξ) / (2 * a)) < (ξ + η) / 2 := by
      have hlt := gamma_lt_mul_of_pos h ht_pos
      have hm : a * ((η - ξ) / (2 * a)) = (η - ξ) / 2 := by field_simp [h.a_pos.ne']
      linarith [hξ'.1]
    exact ⟨⟨ht_pos, hγlt, by linarith⟩, hc1.symm ▸ hξ, hc2.symm ▸ hη⟩
  | succ k =>
    have hξc := Ioo_subset_Icc_self hξ
    have hηc := Ioo_subset_Icc_self hη
    have hξ0 : ξ ∈ Iic 0 := nonpos_of_mem_charIntervalG_succ h hξc
    have hη0 : η ∈ Ici 0 := (knotP_nonneg h (k + 2)).trans hηc.1
    have ht_pos : 0 < (η - ξ) / (2 * a) := by
      have hpos : 0 < knotP a l γ (k + 2) := by
        simpa only [knotP_zero] using (knotP_lt_succ h 0).trans_le
          ((strictMono_knotP h).monotone (by omega))
      exact div_pos (by linarith [show ξ ≤ 0 from hξ0, hη.1]) (mul_pos two_pos h.a_pos)
    have hγlt : γ ((η - ξ) / (2 * a)) < (ξ + η) / 2 :=
      (gamma_lt_charMid_iff h hξ0 hη0).mpr (((gammaPlus_phiMinus_mem_charIntervalP h hξc).2.trans
        (knotP_lt_succ h (k + 1)).le).trans_lt hη.1)
    exact ⟨⟨ht_pos, hγlt, by linarith⟩, hc1.symm ▸ hξ, hc2.symm ▸ hη⟩

/-- Image of `(ξ, η)` above the epigraph curve `gammaPlus a γ (phiMinus a γ ξ) < η` lies in
`interiorCell a l γ (i + 1) i`. -/
theorem charMid_mem_interiorCell_subdiag (h : IsCurvilinearHalfStrip a l γ) (i : ℕ)
    {ξ η : ℝ} (hξ : ξ ∈ Ioo (knotG a l γ (i + 2)) (knotG a l γ (i + 1)))
    (hη : η ∈ Ioo (knotP a l γ i) (knotP a l γ (i + 1)))
    (hepi : gammaPlus a γ (phiMinus a γ ξ) < η) :
    ((η - ξ) / (2 * a), (ξ + η) / 2) ∈ interiorCell a l γ (i + 1) i := by
  have hξc := Ioo_subset_Icc_self hξ
  have hξ0 : ξ ∈ Iic 0 := nonpos_of_mem_charIntervalG_succ h hξc
  have hη0 : η ∈ Ici 0 := (knotP_nonneg h i).trans hη.1.le
  have ht_pos : 0 < (η - ξ) / (2 * a) := by
    have hξ_neg : ξ < 0 := hξ.2.trans_le (knotG_succ_nonpos h i)
    exact div_pos (by linarith [show 0 ≤ η from hη0]) (mul_pos two_pos h.a_pos)
  have hγlt : γ ((η - ξ) / (2 * a)) < (ξ + η) / 2 := (gamma_lt_charMid_iff h hξ0 hη0).mpr hepi
  have hxl : (ξ + η) / 2 < l := by
    have hsum := two_mul_l_sub_knotP_succ h i
    have hlt := knotG_succ_lt h i
    linarith [hξ.2, hη.2]
  obtain ⟨hc1, hc2⟩ := charMid_coords h.a_pos.ne' ξ η
  exact ⟨⟨ht_pos, hγlt, hxl⟩, hc1.symm ▸ hξ, hc2.symm ▸ hη⟩

private lemma interiorCell_nonempty_of_tridiag (h : IsCurvilinearHalfStrip a l γ) {i j : ℕ}
    (hij : |(i : ℤ) - (j : ℤ)| ≤ 1) :
    (interiorCell a l γ i j).Nonempty := by
  rcases tridiag_nat_cases hij with ⟨rfl, rfl⟩ | ⟨k, rfl, rfl⟩ | rfl | rfl
  · exact ⟨_, charMid_openStrip_zero_zero h (ξ := l / 4) (η := 3 * l / 4)
      (by linarith [h.l_pos]) (by linarith [h.l_pos]) (by linarith [h.l_pos])⟩
  · have hG := knotG_succ_lt h (k + 1)
    have hP := knotP_lt_succ h (k + 1)
    exact ⟨_, charMid_mem_interiorCell_diag_succ h k
      (ξ := (knotG a l γ (k + 2) + knotG a l γ (k + 1)) / 2)
      (η := (knotP a l γ (k + 1) + knotP a l γ (k + 2)) / 2)
      ⟨by change knotG a l γ (k + 2) < (knotG a l γ (k + 2) + knotG a l γ (k + 1)) / 2; linarith,
       by change (knotG a l γ (k + 2) + knotG a l γ (k + 1)) / 2 < knotG a l γ (k + 1); linarith⟩
      ⟨by change knotP a l γ (k + 1) < (knotP a l γ (k + 1) + knotP a l γ (k + 2)) / 2; linarith,
       by change (knotP a l γ (k + 1) + knotP a l γ (k + 2)) / 2 < knotP a l γ (k + 2); linarith⟩⟩
  · have hG := knotG_succ_lt h i
    have hP := knotP_lt_succ h (i + 1)
    have hsum1 := two_mul_l_sub_knotP_succ h i
    have hsum2 := two_mul_l_sub_knotP_succ h (i + 1)
    exact ⟨_, charMid_mem_interiorCell_superdiag h i
      (ξ := (3 * knotG a l γ (i + 1) + knotG a l γ i) / 4)
      (η := (3 * knotP a l γ (i + 1) + knotP a l γ (i + 2)) / 4)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)⟩
  · have hG := knotG_succ_lt h (j + 1)
    let ξ₀ := (knotG a l γ (j + 2) + knotG a l γ (j + 1)) / 2
    have hξ₀ : ξ₀ ∈ Ioo (knotG a l γ (j + 2)) (knotG a l γ (j + 1)) :=
      ⟨by simp only [ξ₀]; linarith, by simp only [ξ₀]; linarith⟩
    have hξ₀_0 : ξ₀ ∈ Iic 0 := nonpos_of_mem_charIntervalG_succ h (Ioo_subset_Icc_self hξ₀)
    have ht_lt : phiMinus a γ ξ₀ < rSeq a l γ (j + 1) := by
      have h1 := strictAntiOn_phiMinus h (knotG_succ_nonpos h (j + 1)) hξ₀_0 hξ₀.1
      rwa [knotG_succ, phiMinus_gammaMinus h (rSeq_nonneg h (j + 1))] at h1
    have hgp_lt : gammaPlus a γ (phiMinus a γ ξ₀) < knotP a l γ (j + 1) := by
      rw [knotP_eq_gammaPlus_rSeq h (j + 1)]
      exact strictMonoOn_gammaPlus h (phiMinus_nonneg h hξ₀_0) (rSeq_nonneg h (j + 1)) ht_lt
    have hgp_ge : knotP a l γ j ≤ gammaPlus a γ (phiMinus a γ ξ₀) :=
      (gammaPlus_phiMinus_mem_charIntervalP h (Ioo_subset_Icc_self hξ₀)).1
    exact ⟨_, charMid_mem_interiorCell_subdiag h j (ξ := ξ₀)
      (η := (gammaPlus a γ (phiMinus a γ ξ₀) + knotP a l γ (j + 1)) / 2)
      hξ₀ ⟨by change knotP a l γ j < (gammaPlus a γ (phiMinus a γ ξ₀) + knotP a l γ (j + 1)) / 2
              linarith,
           by change (gammaPlus a γ (phiMinus a γ ξ₀) + knotP a l γ (j + 1)) / 2 <
                knotP a l γ (j + 1)
              linarith⟩
      (by linarith)⟩

private lemma tendsto_affine_comb (u u₀ : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) * u + 1 / ((n : ℝ) + 2) * u₀) atTop (𝓝 u) := by
  have hε : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have h1 := (tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact h1.congr fun n ↦ by push_cast; ring_nf
  have hlim : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) * u + 1 / ((n : ℝ) + 2) * u₀) atTop
      (𝓝 ((1 - 0) * u + 0 * u₀)) :=
    ((tendsto_const_nhds.sub hε).mul tendsto_const_nhds).add (hε.mul tendsto_const_nhds)
  simpa using hlim

private lemma affine_comb_mem_Ioo {A B u u₀ : ℝ} (hu : u ∈ Icc A B) (hu₀ : u₀ ∈ Ioo A B) (n : ℕ) :
    (1 - 1 / ((n : ℝ) + 2)) * u + 1 / ((n : ℝ) + 2) * u₀ ∈ Ioo A B := by
  have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hε0 : 0 < 1 / ((n : ℝ) + 2) := div_pos one_pos hden
  have hε1 : 1 / ((n : ℝ) + 2) < 1 :=
    (div_lt_one hden).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact ⟨by nlinarith [hu.1, hu₀.1], by nlinarith [hu.2, hu₀.2]⟩

private lemma closedCell_mem_closure_interiorCell (h : IsCurvilinearHalfStrip a l γ) {i j : ℕ}
    (hij : |(i : ℤ) - (j : ℤ)| ≤ 1) {p : ℝ × ℝ} (hp : p ∈ closedCell a l γ i j) :
    p ∈ closure (interiorCell a l γ i j) := by
  obtain ⟨q₀, hq₀⟩ := interiorCell_nonempty_of_tridiag h hij
  let ξp := p.2 - a * p.1
  let ηp := p.2 + a * p.1
  let ξ₀ := q₀.2 - a * q₀.1
  let η₀ := q₀.2 + a * q₀.1
  have hξp : ξp ∈ charIntervalG a l γ i := hp.2.1
  have hηp : ηp ∈ charIntervalP a l γ j := hp.2.2
  have hξ₀ : ξ₀ ∈ Ioo (knotG a l γ (i + 1)) (knotG a l γ i) := hq₀.2.1
  have hη₀ : η₀ ∈ Ioo (knotP a l γ j) (knotP a l γ (j + 1)) := hq₀.2.2
  set Φ : ℝ × ℝ → ℝ × ℝ := fun r ↦ ((r.2 - r.1) / (2 * a), (r.1 + r.2) / 2)
  have hΦ_cont : Continuous Φ := by fun_prop
  have hΦp : Φ (ξp, ηp) = p := by
    ext <;> dsimp [Φ, ξp, ηp] <;> field_simp [h.a_pos.ne'] <;> ring
  let εn : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  let ξn : ℕ → ℝ := fun n ↦ (1 - εn n) * ξp + εn n * ξ₀
  let ηn_lin : ℕ → ℝ := fun n ↦ (1 - εn n) * ηp + εn n * η₀
  have hξn_lim : Tendsto ξn atTop (𝓝 ξp) := tendsto_affine_comb ξp ξ₀
  have hηn_lin_lim : Tendsto ηn_lin atTop (𝓝 ηp) := tendsto_affine_comb ηp η₀
  have hξn_mem : ∀ n, ξn n ∈ Ioo (knotG a l γ (i + 1)) (knotG a l γ i) :=
    fun n ↦ affine_comb_mem_Ioo hξp hξ₀ n
  have hηn_lin_mem : ∀ n, ηn_lin n ∈ Ioo (knotP a l γ j) (knotP a l γ (j + 1)) :=
    fun n ↦ affine_comb_mem_Ioo hηp hη₀ n
  rcases tridiag_nat_cases hij with ⟨rfl, rfl⟩ | ⟨k, rfl, rfl⟩ | rfl | rfl
  · rw [← hΦp]
    refine mem_closure_of_tendsto (hΦ_cont.tendsto _ |>.comp (hξn_lim.prodMk_nhds hηn_lin_lim))
      (Eventually.of_forall fun n ↦ ?_)
    have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hε0 : 0 < εn n := div_pos one_pos hden
    have hε1 : εn n < 1 := (div_lt_one hden).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hξηp : ξp ≤ ηp := by dsimp [ξp, ηp]; nlinarith [h.a_pos, hp.1.1]
    have hξη₀ : ξ₀ < η₀ := by dsimp [ξ₀, η₀]; nlinarith [h.a_pos, hq₀.1.1]
    have hξ' := hξn_mem n; rw [knotG_one h, knotG_zero] at hξ'
    have hη' := hηn_lin_mem n; rw [knotP_zero, knotP_one] at hη'
    exact charMid_openStrip_zero_zero h hξ'.1 (by dsimp [ξn, ηn_lin]; nlinarith) hη'.2
  · rw [← hΦp]
    exact mem_closure_of_tendsto (hΦ_cont.tendsto _ |>.comp (hξn_lim.prodMk_nhds hηn_lin_lim))
      (Eventually.of_forall fun n ↦ charMid_mem_interiorCell_diag_succ h k (hξn_mem n)
        (hηn_lin_mem n))
  · rw [← hΦp]
    refine mem_closure_of_tendsto (hΦ_cont.tendsto _ |>.comp (hξn_lim.prodMk_nhds hηn_lin_lim))
      (Eventually.of_forall fun n ↦ ?_)
    have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hε0 : 0 < εn n := div_pos one_pos hden
    have hε1 : εn n < 1 := (div_lt_one hden).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hsump : ξp + ηp ≤ 2 * l := by dsimp [ξp, ηp]; linarith [hp.1.2.2]
    have hsum0 : ξ₀ + η₀ < 2 * l := by dsimp [ξ₀, η₀]; linarith [hq₀.1.2.2]
    exact charMid_mem_interiorCell_superdiag h i (hξn_mem n) (hηn_lin_mem n)
      (by dsimp [ξn, ηn_lin]; nlinarith)
  · let ψ : ℝ → ℝ := fun ξ ↦ gammaPlus a γ (phiMinus a γ ξ)
    have hξp0 : ξp ∈ Iic 0 := nonpos_of_mem_charIntervalG_succ h hξp
    have hηp0 : ηp ∈ Ici 0 := (knotP_nonneg h j).trans hηp.1
    have hψp_le : ψ ξp ≤ ηp := (gamma_le_charMid_iff h hξp0 hηp0).mp (by
      have hfst : (ηp - ξp) / (2 * a) = p.1 := congrArg Prod.fst hΦp
      have hsnd : (ξp + ηp) / 2 = p.2 := congrArg Prod.snd hΦp
      rw [hfst, hsnd]; exact hp.1.2.1)
    set topP := knotP a l γ (j + 1)
    let s : ℝ := if ηp = ψ ξp then 0 else (ηp - ψ ξp) / (topP - ψ ξp)
    have hs01 : 0 ≤ s ∧ s ≤ 1 := by
      dsimp [s]; split_ifs with hne
      · exact ⟨le_rfl, zero_le_one⟩
      · have hlt : ψ ξp < ηp := lt_of_le_of_ne hψp_le (Ne.symm hne)
        have hden : 0 < topP - ψ ξp := by linarith [hηp.2]
        exact ⟨div_nonneg (sub_nonneg.mpr hlt.le) hden.le,
          (div_le_one hden).mpr (sub_le_sub_right hηp.2 _)⟩
    let sn : ℕ → ℝ := fun n ↦ (1 - εn n) * s + εn n * (1 / 2)
    let ηn : ℕ → ℝ := fun n ↦ (1 - sn n) * ψ (ξn n) + sn n * topP
    have hψ_cont : ContinuousOn ψ (Iic 0) :=
      (continuousOn_gammaPlus h).comp (continuousOn_phiMinus h) fun _ hz ↦ phiMinus_nonneg h hz
    have hψ_lim : Tendsto (fun n ↦ ψ (ξn n)) atTop (𝓝 (ψ ξp)) :=
      (hψ_cont ξp hξp0).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hξn_lim,
        Eventually.of_forall fun n ↦ nonpos_of_mem_charIntervalG_succ h
          (Ioo_subset_Icc_self (hξn_mem n))⟩)
    have hsn_lim : Tendsto sn atTop (𝓝 s) := tendsto_affine_comb s (1 / 2)
    have hηn_lim : Tendsto ηn atTop (𝓝 ηp) := by
      have hηp_eq : (1 - s) * ψ ξp + s * topP = ηp := by
        dsimp [s]; split_ifs with hne
        · rw [hne]; ring
        · have hlt : ψ ξp < ηp := lt_of_le_of_ne hψp_le (Ne.symm hne)
          have hne' : topP - ψ ξp ≠ 0 := by linarith [hηp.2]
          field_simp [hne']; ring
      rw [← hηp_eq]
      exact ((tendsto_const_nhds.sub hsn_lim).mul hψ_lim).add (hsn_lim.mul tendsto_const_nhds)
    rw [← hΦp]
    refine mem_closure_of_tendsto (hΦ_cont.tendsto _ |>.comp (hξn_lim.prodMk_nhds hηn_lim))
      (Eventually.of_forall fun n ↦ ?_)
    have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hε_pos : 0 < εn n := div_pos one_pos hden
    have hε_le : εn n ≤ 1 / 2 := by
      dsimp [εn]; rw [div_le_div_iff₀ hden two_pos]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hsn0 : 0 < sn n := by
      have h1 : 0 ≤ (1 - εn n) * s := mul_nonneg (by linarith) hs01.1
      dsimp [sn]; linarith
    have hsn1 : sn n < 1 := by
      have h1 : (1 - εn n) * s ≤ 1 - εn n := mul_le_of_le_one_right (by linarith) hs01.2
      dsimp [sn]; linarith
    have hψ_in := gammaPlus_phiMinus_mem_charIntervalP h (Ioo_subset_Icc_self (hξn_mem n))
    have hψ_lt_top : ψ (ξn n) < topP := by
      have hξn0 : ξn n ∈ Iic 0 :=
        nonpos_of_mem_charIntervalG_succ h (Ioo_subset_Icc_self (hξn_mem n))
      have ht_lt : phiMinus a γ (ξn n) < rSeq a l γ (j + 1) := by
        have h1 := strictAntiOn_phiMinus h (knotG_succ_nonpos h (j + 1)) hξn0 (hξn_mem n).1
        rwa [knotG_succ, phiMinus_gammaMinus h (rSeq_nonneg h (j + 1))] at h1
      rw [show topP = gammaPlus a γ (rSeq a l γ (j + 1)) from knotP_eq_gammaPlus_rSeq h (j + 1)]
      exact strictMonoOn_gammaPlus h (phiMinus_nonneg h hξn0) (rSeq_nonneg h (j + 1)) ht_lt
    have hηn_gt_ψ : ψ (ξn n) < ηn n := by dsimp [ηn]; nlinarith
    have hηn_lt_top : ηn n < topP := by dsimp [ηn]; nlinarith
    exact charMid_mem_interiorCell_subdiag h j (hξn_mem n)
      ⟨hψ_in.1.trans_lt hηn_gt_ψ, hηn_lt_top⟩ hηn_gt_ψ

/-- For tridiagonal indices $|i - j| \le 1$, `closure (interiorCell a l γ i j) =
closedCell a l γ i j`. -/
theorem closure_interiorCell_eq_closedCell (h : IsCurvilinearHalfStrip a l γ) {i j : ℕ}
    (hij : |(i : ℤ) - (j : ℤ)| ≤ 1) :
    closure (interiorCell a l γ i j) = closedCell a l γ i j :=
  Subset.antisymm
    ((isClosed_closedCell h i j).closure_subset_iff.mpr interiorCell_subset_closedCell)
    fun _ hp ↦ closedCell_mem_closure_interiorCell h hij hp

/-- For tridiagonal indices $|i - j| \le 1$, `closure (partCell a l γ i j) =
closedCell a l γ i j`. -/
theorem closure_partCell_eq_closedCell (h : IsCurvilinearHalfStrip a l γ) {i j : ℕ}
    (hij : |(i : ℤ) - (j : ℤ)| ≤ 1) :
    closure (partCell a l γ i j) = closedCell a l γ i j :=
  Subset.antisymm
    ((isClosed_closedCell h i j).closure_subset_iff.mpr partCell_subset_closedCell)
    ((closure_interiorCell_eq_closedCell h hij).symm.trans_subset
      (closure_mono interiorCell_subset_partCell))

/-! #### `UniqueDiffOn` on tridiagonal closed cells -/

private lemma dense_span_of_two_vectors {S : Submodule ℝ (ℝ × ℝ)} {u₁ v₁ u₂ v₂ : ℝ}
    (h1 : (u₁, v₁) ∈ S) (h2 : (u₂, v₂) ∈ S) (hdet : u₁ * v₂ - u₂ * v₁ ≠ 0) :
    Dense (S : Set (ℝ × ℝ)) := by
  suffices htop : S = ⊤ by rw [htop]; exact dense_univ
  rw [eq_top_iff]
  rintro ⟨x, y⟩ -
  set D := u₁ * v₂ - u₂ * v₁
  let c₁ := (x * v₂ - u₂ * y) / D
  let c₂ := (u₁ * y - x * v₁) / D
  have hlin : (x, y) = c₁ • (u₁, v₁) + c₂ • (u₂, v₂) := by
    ext <;> dsimp [c₁, c₂] <;> field_simp [hdet] <;> dsimp [D] <;> ring
  rw [hlin]
  exact S.add_mem (S.smul_mem c₁ h1) (S.smul_mem c₂ h2)

private lemma mem_tangentConeAt_nhdsGT_planar {s : Set (ℝ × ℝ)} {p v : ℝ × ℝ} {d : ℝ → ℝ × ℝ}
    (hd1 : Tendsto (fun δ ↦ (d δ).1) (𝓝[>] 0) (𝓝 0))
    (hd2 : Tendsto (fun δ ↦ (d δ).2) (𝓝[>] 0) (𝓝 0))
    (hmem : ∀ᶠ δ in 𝓝[>] (0 : ℝ), p + d δ ∈ s)
    (hlim : Tendsto (fun δ : ℝ ↦ (δ⁻¹ * (d δ).1, δ⁻¹ * (d δ).2)) (𝓝[>] 0) (𝓝 v)) :
    v ∈ tangentConeAt ℝ s p := by
  have hd0 : Tendsto d (𝓝[>] 0) (𝓝 (0 : ℝ × ℝ)) := by
    rw [← Prod.mk_zero_zero]; exact hd1.prodMk_nhds hd2
  exact mem_tangentConeAt_of_seq (𝓝[>] (0 : ℝ)) (fun δ ↦ δ⁻¹) d hd0 hmem hlim

private lemma convex_charPreimage_box {a : ℝ} {I J : Set ℝ}
    (hI : Convex ℝ I) (hJ : Convex ℝ J) :
    Convex ℝ { q : ℝ × ℝ | q.2 - a * q.1 ∈ I ∧ q.2 + a * q.1 ∈ J } := by
  let L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun q ↦ (q.2 - a * q.1, q.2 + a * q.1)
      map_add' := fun p q ↦ by ext <;> dsimp <;> ring
      map_smul' := fun c q ↦ by ext <;> dsimp <;> ring }
  exact (hI.prod hJ).linear_preimage L

private lemma uniqueDiffOn_subdiag_closedCell (h : IsCurvilinearHalfStrip a l γ) (j : ℕ) :
    UniqueDiffOn ℝ (closedCell a l γ (j + 1) j) := by
  let r₀ := rSeq a l γ j
  let r₁ := rSeq a l γ (j + 1)
  have hr₀ : 0 ≤ r₀ := rSeq_nonneg h j
  have hr : r₀ < r₁ := strictMono_rSeq h (Nat.lt_succ_self j)
  have hr₁ : 0 ≤ r₁ := hr₀.trans hr.le
  have hsum_strict : knotG a l γ (j + 1) + knotP a l γ (j + 1) < 2 * l := by
    have h1 := two_mul_l_sub_knotP_succ h j
    linarith [knotG_succ_lt h j]
  have hid0 : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  intro ⟨t, x⟩ hp
  have ht0 : 0 ≤ t := hp.1.1
  have hG : x - a * t ∈ Icc (gammaMinus a γ r₁) (gammaMinus a γ r₀) := hp.2.1
  have hP : x + a * t ∈ Icc (gammaPlus a γ r₀) (gammaPlus a γ r₁) := by
    have hP0 := hp.2.2
    rwa [charIntervalP_def, knotP_eq_gammaPlus_rSeq h j, knotP_eq_gammaPlus_rSeq h (j + 1)] at hP0
  rcases lt_or_eq_of_le hp.1.2.1 with hγ_lt | hγ_eq
  · have ht_pos : 0 < t := by
      by_contra ht_le
      have ht_eq : t = 0 := le_antisymm (not_lt.mp ht_le) ht0
      subst ht_eq
      have h2 : gammaMinus a γ r₀ ≤ 0 := gammaMinus_nonpos h hr₀
      linarith [h.gamma_zero, hG.2]
    have hxl : x < l := by
      have h2 : (x - a * t) + (x + a * t) ≤ knotG a l γ (j + 1) + knotP a l γ (j + 1) :=
        add_le_add hp.2.1.2 hp.2.2.2
      linarith
    have hpQ : (t, x) ∈ openStrip l γ := ⟨ht_pos, hγ_lt, hxl⟩
    let R : Set (ℝ × ℝ) :=
      { q | q.2 - a * q.1 ∈ charIntervalG a l γ (j + 1) ∧
            q.2 + a * q.1 ∈ charIntervalP a l γ j }
    have hR_conv : Convex ℝ R := convex_charPreimage_box (convex_Icc _ _) (convex_Icc _ _)
    have hR_int : (interior R).Nonempty := by
      obtain ⟨q₀, hq₀⟩ := interiorCell_nonempty_of_tridiag h (i := j + 1) (j := j) (by norm_num)
      exact ⟨q₀, mem_interior.mpr
        ⟨{ q | q.2 - a * q.1 ∈ Ioo (knotG a l γ (j + 2)) (knotG a l γ (j + 1)) ∧
               q.2 + a * q.1 ∈ Ioo (knotP a l γ j) (knotP a l γ (j + 1)) },
          fun _ hq ↦ ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩,
          (isOpen_Ioo.preimage (by fun_prop)).inter (isOpen_Ioo.preimage (by fun_prop)),
          hq₀.2⟩⟩
    exact ((uniqueDiffOn_convex hR_conv hR_int (t, x) hp.2).inter
      (h.isOpen_openStrip.mem_nhds hpQ)).mono
      fun q ⟨hqR, hqQ⟩ ↦ ⟨openStrip_subset_closedStrip hqQ, hqR⟩
  · have hγ_eq' : γ t = x := hγ_eq
    subst x
    have hG1 : γ r₁ - a * r₁ ≤ γ t - a * t := hG.1
    have hG2 : γ t - a * t ≤ γ r₀ - a * r₀ := hG.2
    have htr₀ : r₀ ≤ t := (strictAntiOn_gammaMinus h).le_iff_ge ht0 hr₀ |>.mp hG2
    have htr₁ : t ≤ r₁ := (strictAntiOn_gammaMinus h).le_iff_ge hr₁ ht0 |>.mp hG1
    rcases lt_or_eq_of_le htr₁ with ht_lt_r₁ | rfl
    · refine ⟨dense_span_of_two_vectors (u₁ := 1) (v₁ := a)
        (u₂ := 1) (v₂ := derivWithin γ (Ici 0) t) ?_ ?_ ?_, subset_closure hp⟩
      · refine Submodule.subset_span (mem_tangentConeAt_nhdsGT_planar (d := fun δ ↦ (δ, a * δ))
          hid0 (by simpa using hid0.const_mul a) ?_ ?_)
        · have hgp_lt : gammaPlus a γ t < gammaPlus a γ r₁ :=
            strictMonoOn_gammaPlus h ht0 hr₁ ht_lt_r₁
          have hγt_lt_l : γ t < l := h.gamma_lt_l t ht0
          have heps : 0 < min ((gammaPlus a γ r₁ - gammaPlus a γ t) / (2 * a)) ((l - γ t) / a) :=
            lt_min (div_pos (sub_pos.mpr hgp_lt) (mul_pos two_pos h.a_pos))
              (div_pos (sub_pos.mpr hγt_lt_l) h.a_pos)
          filter_upwards [Ioo_mem_nhdsGT heps] with δ ⟨hδ0, hδ_lt⟩
          have h2aδ : 2 * a * δ < (γ r₁ + a * r₁) - (γ t + a * t) := by
            have hlt := (lt_div_iff₀ (mul_pos two_pos h.a_pos)).mp
              (hδ_lt.trans_le (min_le_left _ _))
            simp only [gammaPlus_apply] at hlt; linarith
          have haδ : a * δ < l - γ t := by
            have hlt := (lt_div_iff₀ h.a_pos).mp (hδ_lt.trans_le (min_le_right _ _))
            linarith
          have htδ0 : t + δ ∈ Ici 0 := by change 0 ≤ t + δ; linarith
          have hgm_le : γ (t + δ) - a * (t + δ) ≤ γ t - a * t :=
            (strictAntiOn_gammaMinus h).antitoneOn ht0 htδ0 (by linarith)
          refine ⟨⟨htδ0, by dsimp; linarith, by dsimp; linarith⟩, ?_, ?_⟩
          · rw [charIntervalG_succ]
            simp only [Prod.fst_add, Prod.snd_add, gammaMinus_apply]
            exact ⟨by linarith [hG.1], by linarith [hG.2]⟩
          · rw [charIntervalP_def, knotP_eq_gammaPlus_rSeq h j, knotP_eq_gammaPlus_rSeq h (j + 1)]
            have hP1 : γ r₀ + a * r₀ ≤ γ t + a * t := hP.1
            simp only [Prod.fst_add, Prod.snd_add, gammaPlus_apply]
            exact ⟨by linarith [mul_pos h.a_pos hδ0], by linarith⟩
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
          ext <;> dsimp <;> field_simp [hδ.ne']
      · have hadd_Ioi : Tendsto (fun δ : ℝ ↦ t + δ) (𝓝[>] 0) (𝓝[>] t) :=
          tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_const_nhds.add hid0, by
            filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ); change t < t + δ; linarith⟩
        have hIoi_sub : Ioi t ⊆ Ici 0 := fun s (hs : t < s) ↦ by change 0 ≤ s; linarith
        have hd : HasDerivWithinAt γ (derivWithin γ (Ici 0) t) (Ioi t) t :=
          ((h.differentiableOn_gamma t ht0).hasDerivWithinAt).mono hIoi_sub
        have hslope : Tendsto (slope γ t) (𝓝[>] t) (𝓝 (derivWithin γ (Ici 0) t)) :=
          (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp hd
        have hγ_cont : Tendsto (fun δ ↦ γ (t + δ) - γ t) (𝓝[>] 0) (𝓝 0) := by
          simpa [Function.comp_def, sub_self] using
            (hd.continuousWithinAt.tendsto.comp hadd_Ioi).sub (tendsto_const_nhds (x := γ t))
        refine Submodule.subset_span (mem_tangentConeAt_nhdsGT_planar
          (d := fun δ ↦ (δ, γ (t + δ) - γ t)) hid0 hγ_cont ?_ ?_)
        · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht_lt_r₁)] with δ ⟨hδ0, hδ_lt⟩
          have htδ0 : t + δ ∈ Ici 0 := by change 0 ≤ t + δ; linarith
          simpa using leftBoundary_mem_closedCell h j ⟨htr₀.trans (by linarith), by linarith⟩
        · have h2 : Tendsto (fun δ : ℝ ↦ δ⁻¹ * (γ (t + δ) - γ t)) (𝓝[>] 0)
              (𝓝 (derivWithin γ (Ici 0) t)) := by
            simpa [slope, Function.comp_def] using hslope.comp hadd_Ioi
          refine (tendsto_const_nhds.prodMk_nhds h2).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ); simp [inv_mul_cancel₀ hδ.ne']
      · linarith [h.deriv_gamma_lt_a ht0]
    · have hr₁_pos : 0 < r₁ := hr₀.trans_lt hr
      refine ⟨dense_span_of_two_vectors (u₁ := -1) (v₁ := a)
        (u₂ := -1) (v₂ := -derivWithin γ (Ici 0) r₁) ?_ ?_ ?_, subset_closure hp⟩
      · refine Submodule.subset_span (mem_tangentConeAt_nhdsGT_planar (d := fun δ ↦ (-δ, a * δ))
          (by simpa using hid0.neg) (by simpa using hid0.const_mul a) ?_ ?_)
        · have hgm_lt : gammaMinus a γ r₁ < gammaMinus a γ r₀ :=
            strictAntiOn_gammaMinus h hr₀ hr₁ hr
          have hγt_lt_l : γ r₁ < l := h.gamma_lt_l r₁ hr₁
          have heps : 0 < min (r₁ - r₀)
              (min ((gammaMinus a γ r₀ - gammaMinus a γ r₁) / (2 * a)) ((l - γ r₁) / a)) :=
            lt_min (sub_pos.mpr hr)
              (lt_min (div_pos (sub_pos.mpr hgm_lt) (mul_pos two_pos h.a_pos))
                (div_pos (sub_pos.mpr hγt_lt_l) h.a_pos))
          filter_upwards [Ioo_mem_nhdsGT heps] with δ ⟨hδ0, hδ_lt⟩
          have hδ0' : δ < r₁ - r₀ := hδ_lt.trans_le (min_le_left _ _)
          have h2aδ : 2 * a * δ < (γ r₀ - a * r₀) - (γ r₁ - a * r₁) := by
            have hlt := (lt_div_iff₀ (mul_pos two_pos h.a_pos)).mp
              ((hδ_lt.trans_le (min_le_right _ _)).trans_le (min_le_left _ _))
            simp only [gammaMinus_apply] at hlt; linarith
          have haδ : a * δ < l - γ r₁ := by
            have hlt := (lt_div_iff₀ h.a_pos).mp
              ((hδ_lt.trans_le (min_le_right _ _)).trans_le (min_le_right _ _))
            linarith
          have htδ0 : r₁ + -δ ∈ Ici 0 := by change 0 ≤ r₁ + -δ; linarith
          have hgp_le : γ (r₁ + -δ) + a * (r₁ + -δ) ≤ γ r₁ + a * r₁ :=
            (strictMonoOn_gammaPlus h).monotoneOn htδ0 hr₁ (by linarith)
          refine ⟨⟨htδ0, by dsimp; linarith, by dsimp; linarith⟩, ?_, ?_⟩
          · rw [charIntervalG_succ]
            simp only [Prod.fst_add, Prod.snd_add, gammaMinus_apply]
            exact ⟨by linarith [hG.1, mul_pos h.a_pos hδ0], by linarith⟩
          · rw [charIntervalP_def, knotP_eq_gammaPlus_rSeq h j, knotP_eq_gammaPlus_rSeq h (j + 1)]
            have hP1 : γ r₀ + a * r₀ ≤ γ r₁ + a * r₁ := hP.1
            have hP2 : γ r₁ + a * r₁ ≤ γ r₁ + a * r₁ := le_rfl
            simp only [Prod.fst_add, Prod.snd_add, gammaPlus_apply]
            exact ⟨by linarith, by linarith⟩
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
          ext <;> dsimp <;> field_simp [hδ.ne']
      · have hsub_Iio : Tendsto (fun δ : ℝ ↦ r₁ - δ) (𝓝[>] 0) (𝓝[<] r₁) :=
          tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_const_nhds.sub hid0, by
            filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ); change r₁ - δ < r₁; linarith⟩
        have hd : HasDerivWithinAt γ (derivWithin γ (Ici 0) r₁) (Iio r₁) r₁ :=
          (((h.differentiableOn_gamma r₁ hr₁).hasDerivWithinAt).hasDerivAt
            (Ici_mem_nhds hr₁_pos)).hasDerivWithinAt
        have hslope : Tendsto (slope γ r₁) (𝓝[<] r₁) (𝓝 (derivWithin γ (Ici 0) r₁)) :=
          (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl r₁)).mp hd
        have hγ_cont : Tendsto (fun δ ↦ γ (r₁ - δ) - γ r₁) (𝓝[>] 0) (𝓝 0) := by
          simpa [Function.comp_def, sub_self] using
            (hd.continuousWithinAt.tendsto.comp hsub_Iio).sub (tendsto_const_nhds (x := γ r₁))
        refine Submodule.subset_span (mem_tangentConeAt_nhdsGT_planar
          (d := fun δ ↦ (-δ, γ (r₁ - δ) - γ r₁)) (by simpa using hid0.neg) hγ_cont ?_ ?_)
        · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hr)] with δ ⟨hδ0, hδ_lt⟩
          simpa [sub_eq_add_neg] using
            leftBoundary_mem_closedCell h j ⟨by linarith, by linarith⟩
        · have h2 : Tendsto (fun δ : ℝ ↦ (-δ)⁻¹ * (γ (r₁ - δ) - γ r₁)) (𝓝[>] 0)
              (𝓝 (derivWithin γ (Ici 0) r₁)) :=
            (hslope.comp hsub_Iio).congr' (Eventually.of_forall fun δ ↦ by
              dsimp [slope, Function.comp_def]; congr 2; ring)
          have h3 : Tendsto (fun δ : ℝ ↦ δ⁻¹ * (γ (r₁ - δ) - γ r₁)) (𝓝[>] 0)
              (𝓝 (-derivWithin γ (Ici 0) r₁)) := by
            have heq : (fun δ : ℝ ↦ δ⁻¹ * (γ (r₁ - δ) - γ r₁)) =
                fun δ : ℝ ↦ -((-δ)⁻¹ * (γ (r₁ - δ) - γ r₁)) := by ext δ; ring
            rw [heq]; exact h2.neg
          refine (tendsto_const_nhds.prodMk_nhds h3).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
          simp [inv_mul_cancel₀ hδ.ne']
      · linarith [h.deriv_gamma_gt_neg_a hr₁]

/-- For tridiagonal indices $|i - j| \le 1$, `closedCell a l γ i j` has unique differentials
everywhere on $\mathbb{R}^2$. -/
theorem uniqueDiffOn_closedCell (h : IsCurvilinearHalfStrip a l γ) {i j : ℕ}
    (hij : |(i : ℤ) - (j : ℤ)| ≤ 1) :
    UniqueDiffOn ℝ (closedCell a l γ i j) := by
  obtain ⟨q₀, hq₀⟩ := interiorCell_nonempty_of_tridiag h hij
  have hint_nonempty : (interior (closedCell a l γ i j)).Nonempty :=
    ⟨q₀, mem_interior.mpr ⟨interiorCell a l γ i j, interiorCell_subset_closedCell,
      isOpen_interiorCell h i j, hq₀⟩⟩
  rcases tridiag_nat_cases hij with ⟨rfl, rfl⟩ | ⟨k, rfl, rfl⟩ | rfl | rfl
  · have heq : closedCell a l γ 0 0 =
        { q : ℝ × ℝ | 0 ≤ q.1 } ∩ { q : ℝ × ℝ | q.2 ≤ l } ∩
          { q : ℝ × ℝ | q.2 - a * q.1 ∈ charIntervalG a l γ 0 ∧
              q.2 + a * q.1 ∈ charIntervalP a l γ 0 } := by
      ext ⟨t, x⟩; constructor
      · rintro ⟨hqQ, hqG, hqP⟩; exact ⟨⟨hqQ.1, hqQ.2.2⟩, hqG, hqP⟩
      · rintro ⟨⟨ht0, hxl⟩, hqG, hqP⟩
        have hG0 : 0 ≤ x - a * t := by rw [charIntervalG_zero h] at hqG; exact hqG.1
        have hγx : γ t ≤ x := by
          rcases eq_or_lt_of_le (show 0 ≤ t from ht0) with rfl | ht_pos
          · rw [h.gamma_zero]; linarith
          · linarith [gamma_lt_mul_of_pos h ht_pos]
        exact ⟨⟨ht0, hγx, hxl⟩, hqG, hqP⟩
    rw [heq]
    refine uniqueDiffOn_convex ?_ (by rwa [← heq])
    have h1 : Convex ℝ { q : ℝ × ℝ | 0 ≤ q.1 } :=
      (convex_Ici (0 : ℝ)).linear_preimage (LinearMap.fst ℝ ℝ ℝ)
    have h2 : Convex ℝ { q : ℝ × ℝ | q.2 ≤ l } :=
      (convex_Iic l).linear_preimage (LinearMap.snd ℝ ℝ ℝ)
    have h3 : Convex ℝ { q : ℝ × ℝ | q.2 - a * q.1 ∈ charIntervalG a l γ 0 ∧
        q.2 + a * q.1 ∈ charIntervalP a l γ 0 } :=
      convex_charPreimage_box (convex_Icc _ _) (convex_Icc _ _)
    exact (h1.inter h2).inter h3
  · have heq : closedCell a l γ (k + 1) (k + 1) =
        { q : ℝ × ℝ | q.2 - a * q.1 ∈ charIntervalG a l γ (k + 1) ∧
            q.2 + a * q.1 ∈ charIntervalP a l γ (k + 1) } := by
      ext ⟨t, x⟩; constructor
      · rintro ⟨_, hqG, hqP⟩; exact ⟨hqG, hqP⟩
      · rintro ⟨hqG, hqP⟩
        have hc := charMid_mem_closedCell_diag_succ h k hqG hqP
        have hmid : (((x + a * t) - (x - a * t)) / (2 * a),
            ((x - a * t) + (x + a * t)) / 2) = (t, x) := by
          ext <;> dsimp <;> field_simp [h.a_pos.ne'] <;> ring
        rwa [hmid] at hc
    rw [heq]
    exact uniqueDiffOn_convex (convex_charPreimage_box (convex_Icc _ _) (convex_Icc _ _))
      (by rwa [← heq])
  · have heq : closedCell a l γ i (i + 1) =
        { q : ℝ × ℝ | 0 ≤ q.1 } ∩ { q : ℝ × ℝ | q.2 ≤ l } ∩
          { q : ℝ × ℝ | q.2 - a * q.1 ∈ charIntervalG a l γ i ∧
              q.2 + a * q.1 ∈ charIntervalP a l γ (i + 1) } := by
      ext ⟨t, x⟩; constructor
      · rintro ⟨hqQ, hqG, hqP⟩; exact ⟨⟨hqQ.1, hqQ.2.2⟩, hqG, hqP⟩
      · rintro ⟨⟨ht0, hxl⟩, hqG, hqP⟩
        have hγx : γ t ≤ x := by
          cases i with
          | zero =>
            rw [charIntervalG_zero h] at hqG
            rcases eq_or_lt_of_le (show 0 ≤ t from ht0) with rfl | ht_pos
            · rw [h.gamma_zero]; linarith [hqG.1]
            · linarith [gamma_lt_mul_of_pos h ht_pos, hqG.1]
          | succ m =>
            have hξ0 : x - a * t ∈ Iic 0 := nonpos_of_mem_charIntervalG_succ h hqG
            have hη0 : x + a * t ∈ Ici 0 := (knotP_nonneg h (m + 2)).trans hqP.1
            have hgp : gammaPlus a γ (phiMinus a γ (x - a * t)) ≤ x + a * t :=
              (gammaPlus_phiMinus_mem_charIntervalP h hqG).2.trans
                ((knotP_lt_succ h (m + 1)).le.trans hqP.1)
            have hle := (gamma_le_charMid_iff h hξ0 hη0).mpr hgp
            have h1 : ((x + a * t) - (x - a * t)) / (2 * a) = t := by
              field_simp [h.a_pos.ne']; ring
            have h2 : ((x - a * t) + (x + a * t)) / 2 = x := by ring
            rwa [h1, h2] at hle
        exact ⟨⟨ht0, hγx, hxl⟩, hqG, hqP⟩
    rw [heq]
    refine uniqueDiffOn_convex ?_ (by rwa [← heq])
    have h1 : Convex ℝ { q : ℝ × ℝ | 0 ≤ q.1 } :=
      (convex_Ici (0 : ℝ)).linear_preimage (LinearMap.fst ℝ ℝ ℝ)
    have h2 : Convex ℝ { q : ℝ × ℝ | q.2 ≤ l } :=
      (convex_Iic l).linear_preimage (LinearMap.snd ℝ ℝ ℝ)
    have h3 : Convex ℝ { q : ℝ × ℝ | q.2 - a * q.1 ∈ charIntervalG a l γ i ∧
        q.2 + a * q.1 ∈ charIntervalP a l γ (i + 1) } :=
      convex_charPreimage_box (convex_Icc _ _) (convex_Icc _ _)
    exact (h1.inter h2).inter h3
  · exact uniqueDiffOn_subdiag_closedCell h j

end PartitionCells

end Papers.arxiv_2507_08859
