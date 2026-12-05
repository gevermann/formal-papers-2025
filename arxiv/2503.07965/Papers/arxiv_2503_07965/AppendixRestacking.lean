module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Updike, Nicholas Bohlsen, Hong Qin,
   Nathaniel Fisch, "On Minimizing Phase Space Energies", arXiv:2503.07965 (v1),
   https://arxiv.org/abs/2503.07965v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_07965.AppendixRestackingBoxes

import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Equivalence of Gardner and Nonlinear Hamiltonian Gromov Energies

This module completes the formalization of Section 1 (`2nd_draft.tex`, lines 90–96) and Appendix
Section 4.2 (`2nd_draft.tex`, lines 303–317) of Updike, Bohlsen, Qin, and Fisch
(`arXiv:2503.07965v1`, *On Minimizing Phase Space Energies*). Building on
`Papers.arxiv_2503_07965.AppendixRestackingGrid` and
`Papers.arxiv_2503_07965.AppendixRestackingBoxes`, we prove convergence of the sorted dyadic
discrete restacking energy `dyadicDiscreteEnergy` to `gardnerEnergy` and establish the nonlinear
equivalence `hamGromovEnergy ℰ f₀ = gardnerEnergy ℰ f₀` (`1 ≤ n`). All results are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2503_07965.forall_pos_exists_radius_dyadicDiscreteEnergy_close` and
  `Papers.arxiv_2503_07965.exists_radius_tendsto_dyadicDiscreteEnergy_gardnerEnergy`: asymptotic
  convergence of `dyadicDiscreteEnergy` to `gardnerEnergy` for continuous bounded-below `ℰ` and
  continuous compactly supported nonnegative `f₀`.
* `Papers.arxiv_2503_07965.hamGromovEnergy_eq_gardnerEnergy`: main Appendix 4.2 equivalence
  `hamGromovEnergy ℰ f₀ = gardnerEnergy ℰ f₀` (`1 ≤ n`).

## Source correspondence

* Section 4.2 (`2nd_draft.tex`, lines 309–311):
  `forall_pos_exists_radius_dyadicDiscreteEnergy_close`, and
  `exists_radius_tendsto_dyadicDiscreteEnergy_gardnerEnergy`.
* Section 1 (`2nd_draft.tex`, lines 92–95) & Section 4.2 (`2nd_draft.tex`, lines 313–317):
  `hamGromovEnergy_eq_gardnerEnergy`.

## Formalization Notes

* In Section 4.2 (`2nd_draft.tex`, line 315), the trimmed cell collar is taken with `0 < δ` and
  `2 * δ < dyadicStep k` (`δ → 0+`), repairing the sign typo `δ = exp(1 / h)` documented in
  `Papers.arxiv_2503_07965.AppendixRestackingGrid`.
-/

public section

open Filter Matrix MeasureTheory Set
open scoped BigOperators ContDiff NNReal ENNReal Topology

namespace Papers.arxiv_2503_07965

/-! ### 1. Discrete Bathtub, Abel Summation, and Dyadic Energy Convergence -/

/-- Finite bathtub inequality: for an antitone nonnegative vector `a : Fin N → ℝ` and weights
`0 ≤ θ_i ≤ 1` with `∑ θ_i ≤ J`, `∑ a_i θ_i` never exceeds the sum of the first `J` entries of
`a`. -/
private lemma sum_mul_le_sum_take_of_antitone {N J : ℕ} (hJN : J ≤ N)
    {a θ : Fin N → ℝ} (ha_anti : Antitone a) (ha_nn : ∀ i, 0 ≤ a i)
    (hθ0 : ∀ i, 0 ≤ θ i) (hθ1 : ∀ i, θ i ≤ 1) (hsum : ∑ i : Fin N, θ i ≤ (J : ℝ)) :
    ∑ i : Fin N, a i * θ i ≤ ∑ i : Fin N, if (i : ℕ) < J then a i else 0 := by
  rcases eq_or_lt_of_le hJN with rfl | hlt
  · refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [i.2, ↓reduceIte]
    exact (mul_le_mul_of_nonneg_left (hθ1 i) (ha_nn i)).trans_eq (mul_one _)
  · let j₀ : Fin N := ⟨J, hlt⟩
    let p := a j₀
    have hp : 0 ≤ p := ha_nn j₀
    have hpt : ∀ i : Fin N,
        a i * θ i - (if (i : ℕ) < J then a i else 0) ≤
          p * (θ i - if (i : ℕ) < J then 1 else 0) := by
      intro i
      by_cases hi : (i : ℕ) < J
      · have hij : i ≤ j₀ := Fin.le_iff_val_le_val.mpr hi.le
        have hpa : p ≤ a i := ha_anti hij
        have hθi := hθ1 i
        simp only [hi, ↓reduceIte]
        nlinarith
      · have hij : j₀ ≤ i := Fin.le_iff_val_le_val.mpr (not_lt.mp hi)
        have hap : a i ≤ p := ha_anti hij
        have hθi := hθ0 i
        simp only [hi, ↓reduceIte]
        nlinarith
    have hsum_ind : (∑ i : Fin N, if (i : ℕ) < J then (1 : ℝ) else 0) = (J : ℝ) := by
      rw [Finset.sum_boole]
      congr 1
      have hbij : (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < J) =
          Finset.map ⟨fun r : Fin J ↦ ⟨r.1, r.2.trans hlt⟩,
            fun r₁ r₂ h ↦ Fin.ext (Fin.mk.inj h)⟩ Finset.univ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.2⟩
      rw [hbij, Finset.card_map, Finset.card_fin]
    have htot := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum_ind] at htot
    nlinarith

/-- Discrete Abel summation for antitone nonnegative weights `d : Fin N → ℝ` when every prefix sum
of `y` is bounded by the corresponding prefix sum of `x` plus `δ`. -/
private lemma sum_mul_le_of_prefix_le {N : ℕ} (hN : 0 < N) {d x y : Fin N → ℝ} {δ : ℝ}
    (hd_anti : Antitone d) (hd_nn : ∀ i, 0 ≤ d i)
    (hpref : ∀ J : ℕ, 1 ≤ J → J ≤ N →
      (∑ i : Fin N, if (i : ℕ) < J then y i else 0) ≤
        (∑ i : Fin N, if (i : ℕ) < J then x i else 0) + δ) :
    ∑ i : Fin N, d i * y i ≤ (∑ i : Fin N, d i * x i) + d ⟨0, hN⟩ * δ := by
  let g : ℕ → ℝ := fun k ↦ if hk : k < N then d ⟨k, hk⟩ else 0
  have hg_diff_nn : ∀ k ∈ Finset.range N, 0 ≤ g k - g (k + 1) := by
    intro k hk
    have hkN : k < N := Finset.mem_range.mp hk
    simp only [g, hkN, ↓reduceDIte]
    split_ifs with hk1
    · exact sub_nonneg.mpr (hd_anti (Fin.le_iff_val_le_val.mpr (Nat.le_succ k)))
    · exact sub_nonneg.mpr (hd_nn ⟨k, hkN⟩)
  have habel : ∀ z : Fin N → ℝ,
      ∑ i : Fin N, d i * z i =
        ∑ k ∈ Finset.range N,
          (g k - g (k + 1)) * ∑ i : Fin N, if (i : ℕ) < k + 1 then z i else 0 := by
    intro z
    have htel : ∀ i : Fin N,
        d i = ∑ k ∈ Finset.range N, if (i : ℕ) < k + 1 then g k - g (k + 1) else 0 := by
      intro i
      have hsplit : (∑ k ∈ Finset.range N, (g k - g (k + 1))) =
          (∑ k ∈ Finset.range i.1, (g k - g (k + 1))) +
            ∑ k ∈ Finset.range N, if (i : ℕ) < k + 1 then g k - g (k + 1) else 0 := by
        rw [← Finset.sum_filter]
        have hunion : Finset.range N = Finset.range i.1 ∪
            (Finset.range N).filter (fun k ↦ (i : ℕ) < k + 1) := by
          ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_filter]; omega
        have hdisj : Disjoint (Finset.range i.1)
            ((Finset.range N).filter fun k ↦ (i : ℕ) < k + 1) := by
          rw [Finset.disjoint_left]
          intro k hk₁ hk₂
          simp only [Finset.mem_range, Finset.mem_filter] at hk₁ hk₂; omega
        conv_lhs => rw [hunion]
        exact Finset.sum_union hdisj
      have hrN := Finset.sum_range_sub' g N
      have hri := Finset.sum_range_sub' g i.1
      have hgN : g N = 0 := by simp [g]
      have hgi : g i.1 = d i := by simp [g, i.2]
      linarith
    calc ∑ i : Fin N, d i * z i
        = ∑ i : Fin N, ∑ k ∈ Finset.range N,
            (if (i : ℕ) < k + 1 then g k - g (k + 1) else 0) * z i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_mul, ← htel i]
      _ = ∑ k ∈ Finset.range N, ∑ i : Fin N,
            (g k - g (k + 1)) * (if (i : ℕ) < k + 1 then z i else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> ring
      _ = ∑ k ∈ Finset.range N,
            (g k - g (k + 1)) * ∑ i : Fin N, if (i : ℕ) < k + 1 then z i else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
  rw [habel y, habel x]
  have hstep : ∑ k ∈ Finset.range N,
      (g k - g (k + 1)) * (∑ i : Fin N, if (i : ℕ) < k + 1 then y i else 0) ≤
      ∑ k ∈ Finset.range N,
        (g k - g (k + 1)) * ((∑ i : Fin N, if (i : ℕ) < k + 1 then x i else 0) + δ) :=
    Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
      (hpref (k + 1) (by omega) (by have := Finset.mem_range.mp hk; omega)) (hg_diff_nn k hk)
  have hsum_g : (∑ k ∈ Finset.range N, (g k - g (k + 1))) = d ⟨0, hN⟩ := by
    rw [Finset.sum_range_sub' g N]
    simp [g, hN]
  calc ∑ k ∈ Finset.range N,
        (g k - g (k + 1)) * (∑ i : Fin N, if (i : ℕ) < k + 1 then y i else 0)
      ≤ ∑ k ∈ Finset.range N,
          ((g k - g (k + 1)) * (∑ i : Fin N, if (i : ℕ) < k + 1 then x i else 0) +
            (g k - g (k + 1)) * δ) := by
        simpa only [mul_add] using hstep
    _ = (∑ k ∈ Finset.range N,
          (g k - g (k + 1)) * ∑ i : Fin N, if (i : ℕ) < k + 1 then x i else 0) +
        (∑ k ∈ Finset.range N, (g k - g (k + 1))) * δ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = (∑ k ∈ Finset.range N,
          (g k - g (k + 1)) * ∑ i : Fin N, if (i : ℕ) < k + 1 then x i else 0) +
        d ⟨0, hN⟩ * δ := by rw [hsum_g]

private lemma sortDesc_eq_zero_of_ge_card {N N₀ : ℕ} {fv : Fin N → ℝ}
    (hfv_nn : ∀ i, 0 ≤ fv i)
    (hsupp : (Finset.univ.filter fun i : Fin N ↦ fv i ≠ 0).card ≤ N₀)
    {r : Fin N} (hr : N₀ ≤ (r : ℕ)) :
    fv (Tuple.sortDesc fv r) = 0 := by
  by_contra hne
  have hpos : 0 < fv (Tuple.sortDesc fv r) := lt_of_le_of_ne (hfv_nn _) (Ne.symm hne)
  have hanti := Tuple.antitone_sortDesc fv
  let S_idx := Finset.univ.filter fun j : Fin N ↦ (j : ℕ) ≤ (r : ℕ)
  have hsub : S_idx.map (Tuple.sortDesc fv).toEmbedding ⊆
      Finset.univ.filter fun i : Fin N ↦ fv i ≠ 0 := by
    intro i hi
    simp only [S_idx, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply] at hi ⊢
    obtain ⟨j, hj, rfl⟩ := hi
    have hjr : j ≤ r := Fin.le_iff_val_le_val.mpr hj
    exact (lt_of_lt_of_le hpos (hanti hjr)).ne'
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_map] at hcard_le
  have hcard_S : (r : ℕ) + 1 ≤ S_idx.card := by
    have heq : S_idx = Finset.map
        ⟨fun k : Fin ((r : ℕ) + 1) ↦ ⟨k.1, lt_of_lt_of_le k.2 r.2⟩,
          fun k₁ k₂ h ↦ Fin.ext (Fin.mk.inj h)⟩ Finset.univ := by
      ext j
      simp only [S_idx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hj ↦ ⟨⟨j.1, Nat.lt_succ_of_le hj⟩, rfl⟩,
        fun ⟨k, hk⟩ ↦ hk ▸ Nat.le_of_lt_succ k.2⟩
    rw [heq, Finset.card_map, Finset.card_fin]
  omega

private lemma sort_le_of_lt_card {N N₀ : ℕ} {Ev : Fin N → ℝ} {C₀ : ℝ}
    (hlow : N₀ ≤ (Finset.univ.filter fun i : Fin N ↦ Ev i ≤ C₀).card)
    {r : Fin N} (hr : (r : ℕ) < N₀) :
    Ev (Tuple.sort Ev r) ≤ C₀ := by
  by_contra hgt
  push Not at hgt
  have hmono := Tuple.monotone_sort Ev
  let T_idx := Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < (r : ℕ)
  have hsub : (Finset.univ.filter fun i : Fin N ↦ Ev i ≤ C₀).map
      (Tuple.sort Ev).symm.toEmbedding ⊆ T_idx := by
    intro j hj
    simp only [T_idx, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply] at hj ⊢
    obtain ⟨i, hi, rfl⟩ := hj
    by_contra hge
    have hrj : r ≤ (Tuple.sort Ev).symm i := Fin.le_iff_val_le_val.mpr (not_lt.mp hge)
    have hle := hmono hrj
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hle
    linarith
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_map] at hcard_le
  have hcard_T : T_idx.card = (r : ℕ) := by
    have heq : T_idx = Finset.map
        ⟨fun k : Fin (r : ℕ) ↦ ⟨k.1, k.2.trans r.2⟩,
          fun k₁ k₂ h ↦ Fin.ext (Fin.mk.inj h)⟩ Finset.univ := by
      ext j
      simp only [T_idx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.2⟩
    rw [heq, Finset.card_map, Finset.card_fin]
  omega

/-- Quantitative approximation between the piecewise-translation energy of `dyadicPermEquiv` and
its discrete Riemann sum on `dyadicCubeGrid n k R` when `tsupport f₀ ⊆ [-L₀, L₀)^{2n}` (`L₀ ≤ R`).
-/
private lemma abs_distributionEnergy_dyadicPermEquiv_sub_le {n k L₀ R : ℕ} (hLR : L₀ ≤ R)
    {ℰ f₀ : PhaseSpace n → ℝ} (hℰ_cont : Continuous ℰ) (hf_cont : Continuous f₀)
    (hf_supp_sub : tsupport f₀ ⊆ Set.pi Set.univ fun _ : Fin n ⊕ Fin n ↦ Ico (-(L₀ : ℝ)) (L₀ : ℝ))
    (σ : Equiv.Perm (dyadicCubeGrid n k R))
    {ωE ωf ME Mf : ℝ} (hωE_nn : 0 ≤ ωE) (hωf_nn : 0 ≤ ωf) (hME_nn : 0 ≤ ME) (hMf_nn : 0 ≤ Mf)
    (hME : ∀ z ∈ Set.pi Set.univ (fun _ : Fin n ⊕ Fin n ↦ Icc (-(R : ℝ)) (R : ℝ)), |ℰ z| ≤ ME)
    (hMf : ∀ z, |f₀ z| ≤ Mf)
    (hωE : ∀ m ∈ dyadicCubeGrid n k R, ∀ z ∈ dyadicCell n k m,
      |ℰ z - ℰ (dyadicVertex k m)| ≤ ωE)
    (hωf : ∀ m ∈ dyadicCubeGrid n k L₀, ∀ z ∈ dyadicCell n k m,
      |f₀ z - f₀ (dyadicVertex k m)| ≤ ωf) :
    let ψ := dyadicPermEquiv k (dyadicCubeGrid n k R) σ
    Integrable (fun z ↦ ℰ z * f₀ (ψ.1.symm z)) ∧
    |distributionEnergy ℰ (fun z ↦ f₀ (ψ.1.symm z)) -
      dyadicStep k ^ (2 * n) *
        ∑ m : dyadicCubeGrid n k R,
          f₀ (dyadicVertex k m.1) * ℰ (dyadicVertex k (σ m).1)| ≤
      (2 * (L₀ : ℝ)) ^ (2 * n) * (ωE * Mf + ME * ωf) := by
  intro ψ
  let Λ := dyadicCubeGrid n k R
  let QR : Set (PhaseSpace n) := Set.pi Set.univ fun _ ↦ Ico (-(R : ℝ)) (R : ℝ)
  let QR_closed : Set (PhaseSpace n) := Set.pi Set.univ fun _ ↦ Icc (-(R : ℝ)) (R : ℝ)
  have hQR_sub : QR ⊆ QR_closed := fun z hz i hi ↦ Ico_subset_Icc_self (hz i hi)
  have hQL_sub : (Set.pi Set.univ fun _ : Fin n ⊕ Fin n ↦ Ico (-(L₀ : ℝ)) (L₀ : ℝ)) ⊆ QR :=
    fun _ hz i hi ↦ ⟨by linarith [(hz i hi).1, (show (L₀ : ℝ) ≤ R by exact_mod_cast hLR)],
      by linarith [(hz i hi).2, (show (L₀ : ℝ) ≤ R by exact_mod_cast hLR)]⟩
  have hQR_eq : (⋃ m ∈ Λ, dyadicCell n k m) = QR := biUnion_dyadicCubeGrid_eq_pi_Ico n k R
  have hQR_meas : MeasurableSet QR := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hQR_fin : volume QR < ⊤ := by
    change (Measure.pi fun _ : Fin n ⊕ Fin n ↦ (volume : Measure ℝ)) QR < ⊤
    rw [Measure.pi_pi]
    exact ENNReal.prod_lt_top fun _ _ ↦ by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top
  let F : PhaseSpace n → ℝ := fun z ↦ ℰ z * f₀ (ψ.1.symm z)
  have hF_zero_out : ∀ z ∉ QR, F z = 0 := by
    intro z hz
    have hidx : dyadicCellIndex k z ∉ Λ := fun hm ↦
      hz (hQR_eq ▸ mem_biUnion hm (mem_dyadicCell_iff_eq_dyadicCellIndex.mpr rfl))
    have hsymm : ψ.1.symm z = z := by
      rw [dyadicPermEquiv_symm_apply, dyadicPermFun_eq_self σ.symm hidx]
    have hnot_supp : z ∉ tsupport f₀ := fun hs ↦ hz (hQL_sub (hf_supp_sub hs))
    simp [F, hsymm, image_eq_zero_of_notMem_tsupport hnot_supp]
  have hF_meas : AEStronglyMeasurable F volume :=
    (hℰ_cont.measurable.mul (hf_cont.measurable.comp ψ.1.symm.measurable)).aestronglyMeasurable
  have hF_eq_ind : F = QR.indicator F := by
    ext z; by_cases hz : z ∈ QR <;> [simp [hz]; simp [hz, hF_zero_out z hz]]
  have hF_int : Integrable F volume := by
    rw [hF_eq_ind, integrable_indicator_iff hQR_meas]
    refine Measure.integrableOn_of_bounded hQR_fin.ne hF_meas (M := ME * Mf) ?_
    filter_upwards [ae_restrict_mem hQR_meas] with z hz
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hME z (hQR_sub hz)) (hMf _) (abs_nonneg _) hME_nn
  refine ⟨hF_int, ?_⟩
  rw [distributionEnergy_def]
  have hint_QR : ∫ z, F z = ∫ z in QR, F z := by
    conv_lhs => rw [hF_eq_ind]
    exact integral_indicator hQR_meas
  rw [hint_QR, ← hQR_eq,
    integral_biUnion_finset Λ (fun m _ ↦ measurableSet_dyadicCell n k m)
      (fun m₁ _ m₂ _ hne ↦ pairwiseDisjoint_dyadicCell n k hne)
      (fun m _ ↦ hF_int.integrableOn)]
  have hsum_cells :
      (∑ m ∈ Λ, ∫ z in dyadicCell n k m, F z) =
        ∑ m : Λ, ∫ z in dyadicCell n k (σ m).1, F z := by
    rw [← Finset.sum_coe_sort Λ (fun m ↦ ∫ z in dyadicCell n k m, F z)]
    exact (Equiv.sum_comp σ fun m : Λ ↦ ∫ z in dyadicCell n k m.1, F z).symm
  rw [hsum_cells]
  have hpow_vol : ∀ m : Λ,
      dyadicStep k ^ (2 * n) * (f₀ (dyadicVertex k m.1) * ℰ (dyadicVertex k (σ m).1)) =
        ∫ _ in dyadicCell n k (σ m).1,
          f₀ (dyadicVertex k m.1) * ℰ (dyadicVertex k (σ m).1) := by
    intro m
    rw [setIntegral_const, Measure.real, volume_dyadicCell,
      ENNReal.toReal_ofReal (pow_nonneg (dyadicStep_nonneg k) _), smul_eq_mul]
  rw [Finset.mul_sum]
  simp_rw [hpow_vol]
  rw [← Finset.sum_sub_distrib]
  have hcell_zero : ∀ m : Λ, m.1 ∉ dyadicCubeGrid n k L₀ →
      (∫ z in dyadicCell n k (σ m).1, F z) -
        ∫ _ in dyadicCell n k (σ m).1,
          f₀ (dyadicVertex k m.1) * ℰ (dyadicVertex k (σ m).1) = 0 := by
    intro m hmL
    have hf_m_zero : ∀ w ∈ dyadicCell n k m.1, f₀ w = 0 := by
      intro w hw
      refine image_eq_zero_of_notMem_tsupport fun hsupp ↦ hmL ?_
      have hwL := hf_supp_sub hsupp
      rw [← biUnion_dyadicCubeGrid_eq_pi_Ico n k L₀, mem_iUnion₂] at hwL
      obtain ⟨m', hm', hwm'⟩ := hwL
      have heq := (mem_dyadicCell_iff_eq_dyadicCellIndex.mp hw).symm.trans
        (mem_dyadicCell_iff_eq_dyadicCellIndex.mp hwm')
      rwa [heq]
    have hv_mem : dyadicVertex k m.1 ∈ dyadicCell n k m.1 := by
      rw [mem_dyadicCell_iff]
      exact fun i ↦ ⟨by simp [dyadicVertex_apply], by simp [dyadicVertex_apply, dyadicStep_pos k]⟩
    have hF_z : ∀ z ∈ dyadicCell n k (σ m).1, F z = 0 := by
      intro z hz
      have hsymm : ψ.1.symm z ∈ dyadicCell n k m.1 := by
        rw [dyadicPermEquiv_symm_apply, dyadicPermFun_eq_on_cell σ.symm (σ m) hz,
          Equiv.symm_apply_apply]
        exact add_sub_dyadicVertex_mem_dyadicCell hz
      simp [F, hf_m_zero _ hsymm]
    rw [setIntegral_eq_zero_of_forall_eq_zero hF_z, hf_m_zero _ hv_mem, zero_mul,
      setIntegral_const, smul_zero, sub_zero]
  have hcell_bound : ∀ m : Λ, m.1 ∈ dyadicCubeGrid n k L₀ →
      |(∫ z in dyadicCell n k (σ m).1, F z) -
        ∫ _ in dyadicCell n k (σ m).1,
          f₀ (dyadicVertex k m.1) * ℰ (dyadicVertex k (σ m).1)| ≤
        dyadicStep k ^ (2 * n) * (ωE * Mf + ME * ωf) := by
    intro m hmL
    rw [← integral_sub hF_int.integrableOn
      (integrableOn_const (by rw [volume_dyadicCell]; exact ENNReal.ofReal_ne_top))]
    have hpt : ∀ z ∈ dyadicCell n k (σ m).1,
        ‖F z - f₀ (dyadicVertex k m.1) * ℰ (dyadicVertex k (σ m).1)‖ ≤ ωE * Mf + ME * ωf := by
      intro z hz
      have hsymm_eq : ψ.1.symm z =
          z + (dyadicVertex k m.1 - dyadicVertex k (σ m).1) := by
        rw [dyadicPermEquiv_symm_apply, dyadicPermFun_eq_on_cell σ.symm (σ m) hz,
          Equiv.symm_apply_apply]
      have hsymm_mem : ψ.1.symm z ∈ dyadicCell n k m.1 :=
        hsymm_eq ▸ add_sub_dyadicVertex_mem_dyadicCell hz
      have hz_QR : z ∈ QR_closed :=
        hQR_sub (hQR_eq ▸ mem_biUnion (σ m).2 hz)
      have he₁ : |ℰ z - ℰ (dyadicVertex k (σ m).1)| ≤ ωE := hωE (σ m).1 (σ m).2 z hz
      have hf₁ : |f₀ (ψ.1.symm z) - f₀ (dyadicVertex k m.1)| ≤ ωf :=
        hωf m.1 hmL (ψ.1.symm z) hsymm_mem
      have hdecomp : F z - f₀ (dyadicVertex k m.1) * ℰ (dyadicVertex k (σ m).1) =
          (ℰ z - ℰ (dyadicVertex k (σ m).1)) * f₀ (ψ.1.symm z) +
          ℰ (dyadicVertex k (σ m).1) * (f₀ (ψ.1.symm z) - f₀ (dyadicVertex k m.1)) := by
        dsimp [F]; ring
      have hv_QR : dyadicVertex k (σ m).1 ∈ QR_closed := by
        refine hQR_sub (hQR_eq ▸ mem_biUnion (σ m).2 ?_)
        rw [mem_dyadicCell_iff]
        exact fun i ↦ ⟨by simp [dyadicVertex_apply], by simp [dyadicVertex_apply, dyadicStep_pos k]⟩
      rw [Real.norm_eq_abs, hdecomp]
      calc |(ℰ z - ℰ (dyadicVertex k (σ m).1)) * f₀ (ψ.1.symm z) +
              ℰ (dyadicVertex k (σ m).1) * (f₀ (ψ.1.symm z) - f₀ (dyadicVertex k m.1))|
          ≤ |(ℰ z - ℰ (dyadicVertex k (σ m).1)) * f₀ (ψ.1.symm z)| +
              |ℰ (dyadicVertex k (σ m).1) * (f₀ (ψ.1.symm z) - f₀ (dyadicVertex k m.1))| :=
            abs_add_le _ _
        _ = |ℰ z - ℰ (dyadicVertex k (σ m).1)| * |f₀ (ψ.1.symm z)| +
              |ℰ (dyadicVertex k (σ m).1)| * |f₀ (ψ.1.symm z) - f₀ (dyadicVertex k m.1)| := by
            rw [abs_mul, abs_mul]
        _ ≤ ωE * Mf + ME * ωf := add_le_add
            (mul_le_mul he₁ (hMf _) (abs_nonneg _) hωE_nn)
            (mul_le_mul (hME _ hv_QR) hf₁ (abs_nonneg _) hME_nn)
    have hnorm := norm_setIntegral_le_of_norm_le_const
      (by rw [volume_dyadicCell]; exact ENNReal.ofReal_lt_top) hpt
    rw [Real.norm_eq_abs, Measure.real, volume_dyadicCell,
      ENNReal.toReal_ofReal (pow_nonneg (dyadicStep_nonneg k) _)] at hnorm
    exact hnorm.trans_eq (mul_comm _ _)
  let S_sub := Finset.univ.filter fun m : Λ ↦ m.1 ∈ dyadicCubeGrid n k L₀
  have hsum_restrict :
      (∑ m : Λ, ((∫ z in dyadicCell n k (σ m).1, F z) -
        ∫ _ in dyadicCell n k (σ m).1,
          f₀ (dyadicVertex k m.1) * ℰ (dyadicVertex k (σ m).1))) =
      ∑ m ∈ S_sub, ((∫ z in dyadicCell n k (σ m).1, F z) -
        ∫ _ in dyadicCell n k (σ m).1,
          f₀ (dyadicVertex k m.1) * ℰ (dyadicVertex k (σ m).1)) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun m _ hm ↦ ?_
    simp only [S_sub, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact hcell_zero m hm
  have hcard_S : S_sub.card ≤ (dyadicCubeGrid n k L₀).card := by
    have hmap : S_sub.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ dyadicCubeGrid n k L₀ := by
      intro x hx
      simp only [S_sub, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk] at hx
      obtain ⟨m, hm, rfl⟩ := hx; exact hm
    simpa using Finset.card_le_card hmap
  have hvol_L₀ : (S_sub.card : ℝ) * dyadicStep k ^ (2 * n) ≤ (2 * (L₀ : ℝ)) ^ (2 * n) := by
    have hcard_R : ((dyadicCubeGrid n k L₀).card : ℝ) * dyadicStep k ^ (2 * n) =
        (2 * (L₀ : ℝ)) ^ (2 * n) := by
      rw [card_dyadicCubeGrid, dyadicStep_def]; push_cast; rw [← mul_pow]; congr 1
      calc 2 * (L₀ : ℝ) * (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k
          = 2 * (L₀ : ℝ) * ((2 : ℝ) * (2 : ℝ)⁻¹) ^ k := by
              rw [mul_assoc (2 * (L₀ : ℝ)), ← mul_pow]
        _ = 2 * (L₀ : ℝ) := by rw [mul_inv_cancel₀ (by norm_num), one_pow, mul_one]
    calc (S_sub.card : ℝ) * dyadicStep k ^ (2 * n)
        ≤ ((dyadicCubeGrid n k L₀).card : ℝ) * dyadicStep k ^ (2 * n) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_S)
            (pow_nonneg (dyadicStep_nonneg k) _)
      _ = (2 * (L₀ : ℝ)) ^ (2 * n) := hcard_R
  rw [hsum_restrict]
  calc |∑ m ∈ S_sub, ((∫ z in dyadicCell n k (σ m).1, F z) -
          ∫ _ in dyadicCell n k (σ m).1,
            f₀ (dyadicVertex k m.1) * ℰ (dyadicVertex k (σ m).1))|
      ≤ ∑ m ∈ S_sub, |(∫ z in dyadicCell n k (σ m).1, F z) -
          ∫ _ in dyadicCell n k (σ m).1,
            f₀ (dyadicVertex k m.1) * ℰ (dyadicVertex k (σ m).1)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ S_sub, dyadicStep k ^ (2 * n) * (ωE * Mf + ME * ωf) :=
        Finset.sum_le_sum fun m hm ↦ hcell_bound m (Finset.mem_filter.mp hm).2
    _ = ((S_sub.card : ℝ) * dyadicStep k ^ (2 * n)) * (ωE * Mf + ME * ωf) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (2 * (L₀ : ℝ)) ^ (2 * n) * (ωE * Mf + ME * ωf) :=
        mul_le_mul_of_nonneg_right hvol_L₀ (by positivity)

/-- Uniform convergence over large radii of the sorted discrete dyadic restacking energy
`dyadicDiscreteEnergy` (`2nd_draft.tex`, line 309, repaired with `h^{2n}`) to `gardnerEnergy ℰ f₀`
for any continuous bounded-below `ℰ` and continuous compactly supported nonnegative `f₀`. -/
theorem forall_pos_exists_radius_dyadicDiscreteEnergy_close {n : ℕ}
    {ℰ f₀ : PhaseSpace n → ℝ} (hℰ_cont : Continuous ℰ) (hbdd : BddBelow (Set.range ℰ))
    (hf_cont : Continuous f₀) (hf_supp : HasCompactSupport f₀) (hf_nonneg : ∀ z, 0 ≤ f₀ z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℕ, 1 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R →
      ∀ᶠ k in atTop,
        |dyadicDiscreteEnergy k (dyadicCubeGrid n k R) ℰ f₀ - gardnerEnergy ℰ f₀| < ε := by
  have hf_int : Integrable f₀ := hf_cont.integrable_of_hasCompactSupport hf_supp
  have hℰf_int : Integrable (fun z ↦ ℰ z * f₀ z) :=
    (hℰ_cont.mul hf_cont).integrable_of_hasCompactSupport (hf_supp.mul_left)
  obtain ⟨m₀, hm₀_mem⟩ := hbdd
  have hm₀ : ∀ z, m₀ ≤ ℰ z := fun z ↦ hm₀_mem ⟨z, rfl⟩
  obtain ⟨C_supp, hC_supp⟩ := hf_supp.isCompact.isBounded.subset_closedBall 0
  obtain ⟨L₀, hL₀_gt⟩ := exists_nat_gt (max C_supp 1)
  have hL₀_pos : 1 ≤ L₀ := by exact_mod_cast (lt_of_le_of_lt (le_max_right _ _) hL₀_gt).le
  have hf_supp_sub :
      tsupport f₀ ⊆ Set.pi Set.univ fun _ : Fin n ⊕ Fin n ↦ Ico (-(L₀ : ℝ)) (L₀ : ℝ) := by
    intro z hz i _
    have hzb : z ∈ Metric.closedBall (0 : PhaseSpace n) C_supp := hC_supp hz
    rw [Metric.mem_closedBall, dist_zero_right] at hzb
    have hi : |z i| ≤ ‖z‖ := norm_le_pi_norm z i
    have hCL : C_supp < (L₀ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hL₀_gt
    exact ⟨by linarith [abs_le.mp hi], by linarith [abs_le.mp hi]⟩
  let KL_closed : Set (PhaseSpace n) := Set.pi Set.univ fun _ ↦ Icc (-(L₀ : ℝ)) (L₀ : ℝ)
  have hKL_cpt : IsCompact KL_closed := isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨C₀_raw, hC₀_raw⟩ :=
    hKL_cpt.exists_bound_of_continuousOn hℰ_cont.continuousOn
  let C₀ : ℝ := max (max C₀_raw 0) m₀
  have hC₀_nn : 0 ≤ C₀ := le_trans (le_max_right C₀_raw 0) (le_max_left _ _)
  have hm₀_C₀ : m₀ ≤ C₀ := le_max_right _ _
  have hℰ_le_C₀ : ∀ z ∈ KL_closed, ℰ z ≤ C₀ := fun z hz ↦
    (le_abs_self (ℰ z)).trans ((Real.norm_eq_abs (ℰ z) ▸ hC₀_raw z hz).trans
      ((le_max_left C₀_raw 0).trans (le_max_left _ _)))
  obtain ⟨Mf_raw, hMf_raw⟩ :=
    hf_supp.isCompact.exists_bound_of_continuousOn hf_cont.continuousOn
  let Mf := max Mf_raw 0
  have hMf_nn : 0 ≤ Mf := le_max_right _ _
  have hMf : ∀ z, |f₀ z| ≤ Mf := fun z ↦ by
    by_cases hz : z ∈ tsupport f₀
    · exact (Real.norm_eq_abs _ ▸ hMf_raw z hz).trans (le_max_left _ _)
    · simp [image_eq_zero_of_notMem_tsupport hz, hMf_nn]
  obtain ⟨ϕ, hϕ_int, hϕ_lt⟩ := exists_lt_gardnerEnergy_add hℰf_int (half_pos (half_pos hε))
  let g : PhaseSpace n → ℝ := fun z ↦ f₀ (ϕ.1.symm z)
  have hsymm_mp : MeasurePreserving ϕ.1.symm volume volume := ϕ.2.symm ϕ.1
  have hg_int : Integrable g := (hsymm_mp.integrable_comp hf_int.aestronglyMeasurable).mpr hf_int
  have hg_nn : ∀ z, 0 ≤ g z := fun z ↦ hf_nonneg _
  have hℰg_int : Integrable (fun z ↦ ℰ z * g z) := hϕ_int
  have htail₁ := (tendsto_setIntegral_compl_cube_zero hϕ_int.norm).eventually
    (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 8))
  have htail₂ := (tendsto_setIntegral_compl_cube_zero hg_int).eventually
    (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / (8 * (C₀ + 1))))
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp (htail₁.and htail₂)
  let R₀ := max L₀ R₁
  refine ⟨R₀, le_trans hL₀_pos (le_max_left _ _), fun R hR ↦ ?_⟩
  have hLR : L₀ ≤ R := le_trans (le_max_left _ _) hR
  have hRR₁ : R₁ ≤ R := le_trans (le_max_right _ _) hR
  obtain ⟨ht₁, ht₂⟩ := hR₁ R hRR₁
  rw [Real.dist_eq, sub_zero] at ht₁ ht₂
  let QR : Set (PhaseSpace n) := Set.pi Set.univ fun _ ↦ Ico (-(R : ℝ)) (R : ℝ)
  let QR_closed : Set (PhaseSpace n) := Set.pi Set.univ fun _ ↦ Icc (-(R : ℝ)) (R : ℝ)
  have hQR_cpt : IsCompact QR_closed := isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨ME_raw, hME_raw⟩ := hQR_cpt.exists_bound_of_continuousOn hℰ_cont.continuousOn
  let ME := max ME_raw 0
  have hME_nn : 0 ≤ ME := le_max_right _ _
  have hME : ∀ z ∈ QR_closed, |ℰ z| ≤ ME := fun z hz ↦
    (Real.norm_eq_abs _ ▸ hME_raw z hz).trans (le_max_left _ _)
  have huc_E := Metric.uniformContinuousOn_iff.mp
    (hQR_cpt.uniformContinuousOn_of_continuous hℰ_cont.continuousOn)
  have huc_f := Metric.uniformContinuousOn_iff.mp
    (hKL_cpt.uniformContinuousOn_of_continuous hf_cont.continuousOn)
  let vol_L : ℝ := (2 * (L₀ : ℝ)) ^ (2 * n)
  let mass_f : ℝ := ∫ z, f₀ z
  have hmass_nn : 0 ≤ mass_f := integral_nonneg hf_nonneg
  let εE : ℝ := ε / (16 * (vol_L * Mf + mass_f + 1))
  let εf : ℝ := ε / (16 * (vol_L * (ME + (C₀ - m₀) + C₀ + 1) + 1))
  have hεE : 0 < εE := by positivity
  have hεf : 0 < εf := by positivity
  obtain ⟨δE, hδE_pos, hδE⟩ := huc_E εE hεE
  obtain ⟨δf, hδf_pos, hδf⟩ := huc_f εf hεf
  have hev_step := (tendsto_dyadicStep_atTop.eventually
    (Metric.ball_mem_nhds 0 (lt_min hδE_pos hδf_pos)))
  filter_upwards [hev_step] with k hk_step
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (dyadicStep_nonneg k)] at hk_step
  have hk_E : dyadicStep k < δE := (lt_min_iff.mp hk_step).1
  have hk_f : dyadicStep k < δf := (lt_min_iff.mp hk_step).2
  have hωE : ∀ m ∈ dyadicCubeGrid n k R, ∀ z ∈ dyadicCell n k m,
      |ℰ z - ℰ (dyadicVertex k m)| ≤ εE := by
    intro m hm z hz
    have hQR_eq := biUnion_dyadicCubeGrid_eq_pi_Ico n k R
    have hz_in : z ∈ QR_closed :=
      fun i hi ↦ Ico_subset_Icc_self ((hQR_eq ▸ mem_biUnion hm hz) i hi)
    have hv_in : dyadicVertex k m ∈ QR_closed := by
      refine fun i hi ↦ Ico_subset_Icc_self ((hQR_eq ▸ mem_biUnion hm ?_) i hi)
      rw [mem_dyadicCell_iff]
      exact fun j ↦ ⟨by simp [dyadicVertex_apply], by simp [dyadicVertex_apply, dyadicStep_pos k]⟩
    exact (Real.dist_eq _ _ ▸ hδE z hz_in (dyadicVertex k m) hv_in
      ((dist_dyadicVertex_lt_dyadicStep hz).trans hk_E)).le
  have hωf : ∀ m ∈ dyadicCubeGrid n k L₀, ∀ z ∈ dyadicCell n k m,
      |f₀ z - f₀ (dyadicVertex k m)| ≤ εf := by
    intro m hm z hz
    have hQL_eq := biUnion_dyadicCubeGrid_eq_pi_Ico n k L₀
    have hz_in : z ∈ KL_closed :=
      fun i hi ↦ Ico_subset_Icc_self ((hQL_eq ▸ mem_biUnion hm hz) i hi)
    have hv_in : dyadicVertex k m ∈ KL_closed := by
      refine fun i hi ↦ Ico_subset_Icc_self ((hQL_eq ▸ mem_biUnion hm ?_) i hi)
      rw [mem_dyadicCell_iff]
      exact fun j ↦ ⟨by simp [dyadicVertex_apply], by simp [dyadicVertex_apply, dyadicStep_pos k]⟩
    exact (Real.dist_eq _ _ ▸ hδf z hz_in (dyadicVertex k m) hv_in
      ((dist_dyadicVertex_lt_dyadicStep hz).trans hk_f)).le
  let Λ := dyadicCubeGrid n k R
  obtain ⟨σ_opt, hσ_opt⟩ := exists_perm_eq_dyadicDiscreteEnergy k Λ ℰ f₀
  obtain ⟨hψ_int, hψ_approx⟩ := abs_distributionEnergy_dyadicPermEquiv_sub_le hLR hℰ_cont hf_cont
    hf_supp_sub σ_opt hεE.le hεf.le hME_nn hMf_nn hME hMf hωE hωf
  rw [hσ_opt] at hψ_approx
  have hlow_err : vol_L * (εE * Mf + ME * εf) < ε := by
    have h1 : vol_L * Mf * εE < ε / 8 := by
      dsimp [εE]
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [show 0 ≤ vol_L * Mf by positivity, hmass_nn, hε]
    have h2 : vol_L * ME * εf < ε / 8 := by
      dsimp [εf]
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hsub : 0 ≤ C₀ - m₀ := sub_nonneg.mpr hm₀_C₀
      have hle : vol_L * ME ≤ vol_L * (ME + (C₀ - m₀) + C₀ + 1) + 1 := by
        nlinarith [show 0 ≤ vol_L by positivity]
      have hden : 1 ≤ vol_L * (ME + (C₀ - m₀) + C₀ + 1) + 1 := by
        nlinarith [show 0 ≤ vol_L by positivity, hME_nn, hC₀_nn]
      nlinarith
    nlinarith
  have hlower_bound :
      gardnerEnergy ℰ f₀ - ε < dyadicDiscreteEnergy k Λ ℰ f₀ := by
    have hge := gardnerEnergy_le ⟨m₀, hm₀_mem⟩ hf_nonneg hf_int
      (dyadicPermEquiv k Λ σ_opt) hψ_int
    have habs := (abs_sub_le_iff.mp hψ_approx).1
    linarith
  have hupper_bound :
      dyadicDiscreteEnergy k Λ ℰ f₀ < gardnerEnergy ℰ f₀ + ε := by
    let N := Λ.card
    have hR_pos : 1 ≤ R := le_trans hL₀_pos hLR
    have hN_pos : 0 < N := by dsimp [N, Λ]; rw [card_dyadicCubeGrid]; positivity
    let e := Λ.equivFin.symm
    let fv : Fin N → ℝ := fun i ↦ f₀ (dyadicVertex k (e i).1)
    let Ev : Fin N → ℝ := fun i ↦ ℰ (dyadicVertex k (e i).1)
    let πf := Tuple.sortDesc fv
    let πE := Tuple.sort Ev
    let f_star : Fin N → ℝ := fv ∘ πf
    let E_star : Fin N → ℝ := Ev ∘ πE
    let hstep := dyadicStep k
    let hvol := hstep ^ (2 * n)
    have hhvol_pos : 0 < hvol := pow_pos (dyadicStep_pos k) _
    let u_star : Fin N → ℝ :=
      fun r ↦ hvol⁻¹ * ∫ z in dyadicCell n k (e (πE r)).1, g z
    have hu_nn : ∀ r, 0 ≤ u_star r := fun r ↦
      mul_nonneg (inv_nonneg.mpr hhvol_pos.le) (setIntegral_nonneg
        (measurableSet_dyadicCell n k _) fun z _ ↦ hg_nn z)
    let N₀ := (dyadicCubeGrid n k L₀).card
    have hfv_supp : (Finset.univ.filter fun i : Fin N ↦ fv i ≠ 0).card ≤ N₀ := by
      have hsub : (Finset.univ.filter fun i : Fin N ↦ fv i ≠ 0).map
          ⟨fun i ↦ (e i).1, fun i₁ i₂ h ↦ e.injective (Subtype.ext h)⟩ ⊆
          dyadicCubeGrid n k L₀ := by
        intro m hm
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, fv] at hm
        obtain ⟨i, hi, rfl⟩ := hm
        have hv_supp : dyadicVertex k (e i).1 ∈ tsupport f₀ := subset_tsupport f₀ hi
        have hv_QL := hf_supp_sub hv_supp
        rw [← biUnion_dyadicCubeGrid_eq_pi_Ico n k L₀, mem_iUnion₂] at hv_QL
        obtain ⟨m', hm', hvm'⟩ := hv_QL
        have hv_mem : dyadicVertex k (e i).1 ∈ dyadicCell n k (e i).1 := by
          rw [mem_dyadicCell_iff]
          exact fun j ↦
            ⟨by simp [dyadicVertex_apply], by simp [dyadicVertex_apply, dyadicStep_pos k]⟩
        have heq := (mem_dyadicCell_iff_eq_dyadicCellIndex.mp hv_mem).symm.trans
          (mem_dyadicCell_iff_eq_dyadicCellIndex.mp hvm')
        change (e i).1 ∈ dyadicCubeGrid n k L₀; rwa [heq]
      simpa using Finset.card_le_card hsub
    have hEv_low : N₀ ≤ (Finset.univ.filter fun i : Fin N ↦ Ev i ≤ C₀).card := by
      have hsubL : dyadicCubeGrid n k L₀ ⊆ Λ := by
        intro m hm
        rw [mem_dyadicCubeGrid_iff] at hm ⊢
        intro j
        obtain ⟨h1, h2⟩ := hm j
        have hLR_z : (L₀ : ℤ) ≤ (R : ℤ) := by exact_mod_cast hLR
        have hp2 : (0 : ℤ) ≤ 2 ^ k := by positivity
        exact ⟨by nlinarith, by nlinarith⟩
      let emb : (dyadicCubeGrid n k L₀) ↪ Fin N :=
        ⟨fun m ↦ e.symm ⟨m.1, hsubL m.2⟩,
          fun m₁ m₂ h ↦ Subtype.ext (Subtype.mk.inj (e.symm.injective h))⟩
      have hmap : Finset.univ.map emb ⊆ Finset.univ.filter fun i : Fin N ↦ Ev i ≤ C₀ := by
        intro i hi
        simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, emb] at hi ⊢
        obtain ⟨m, rfl⟩ := hi
        change Ev (e.symm ⟨m.1, hsubL m.2⟩) ≤ C₀
        simp only [Ev, Equiv.apply_symm_apply]
        refine hℰ_le_C₀ _ fun j _ ↦ Ico_subset_Icc_self ?_
        have hQL_eq := biUnion_dyadicCubeGrid_eq_pi_Ico n k L₀
        refine (hQL_eq ▸ mem_biUnion m.2 ?_) j (mem_univ j)
        rw [mem_dyadicCell_iff]
        exact fun l ↦ ⟨by simp [dyadicVertex_apply], by simp [dyadicVertex_apply, dyadicStep_pos k]⟩
      simpa [N₀] using Finset.card_le_card hmap
    let E_cap : Fin N → ℝ := fun r ↦ min (E_star r) C₀
    let d : Fin N → ℝ := fun r ↦ C₀ - E_cap r
    have hd_nn : ∀ r, 0 ≤ d r := fun r ↦ sub_nonneg.mpr (min_le_right _ _)
    have hd_anti : Antitone d := fun r₁ r₂ hr ↦
      sub_le_sub_left (min_le_min_right C₀ (Tuple.monotone_sort Ev hr)) C₀
    have hd0_le : d ⟨0, hN_pos⟩ ≤ C₀ - m₀ := by
      dsimp [d, E_cap]
      have hm : m₀ ≤ min (E_star ⟨0, hN_pos⟩) C₀ := le_min (hm₀ _) hm₀_C₀; linarith
    have hf_approx_err :
        ∫ w, |f₀ w - dyadicApproxDist k f₀ w| ≤ vol_L * εf := by
      let QL : Set (PhaseSpace n) := Set.pi Set.univ fun _ ↦ Ico (-(L₀ : ℝ)) (L₀ : ℝ)
      have hQL_eq := biUnion_dyadicCubeGrid_eq_pi_Ico n k L₀
      have hQL_meas : MeasurableSet QL := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
      let diff_fn : PhaseSpace n → ℝ := fun w ↦ |f₀ w - dyadicApproxDist k f₀ w|
      have hdiff_zero : ∀ w ∉ QL, diff_fn w = 0 := by
        intro w hw
        have hw_supp : w ∉ tsupport f₀ := fun hs ↦ hw (hf_supp_sub hs)
        have hidx_not : dyadicCellIndex k w ∉ dyadicCubeGrid n k L₀ := fun hm ↦ hw <| by
          dsimp only [QL]
          exact hQL_eq ▸ mem_biUnion hm (mem_dyadicCell_iff_eq_dyadicCellIndex.mpr rfl)
        have hv_not : dyadicVertex k (dyadicCellIndex k w) ∉ tsupport f₀ := fun hs ↦ by
          have hv_QL := hf_supp_sub hs
          rw [← hQL_eq, mem_iUnion₂] at hv_QL
          obtain ⟨m', hm', hvm'⟩ := hv_QL
          have hv_mem : dyadicVertex k (dyadicCellIndex k w) ∈
              dyadicCell n k (dyadicCellIndex k w) := by
            rw [mem_dyadicCell_iff]
            exact fun j ↦
              ⟨by simp [dyadicVertex_apply], by simp [dyadicVertex_apply, dyadicStep_pos k]⟩
          have heq := (mem_dyadicCell_iff_eq_dyadicCellIndex.mp hv_mem).symm.trans
            (mem_dyadicCell_iff_eq_dyadicCellIndex.mp hvm')
          exact hidx_not (heq ▸ hm')
        simp [diff_fn, dyadicApproxDist_apply, image_eq_zero_of_notMem_tsupport hw_supp,
          image_eq_zero_of_notMem_tsupport hv_not]
      have hQL_fin : volume QL < ⊤ := by
        change (Measure.pi fun _ : Fin n ⊕ Fin n ↦ (volume : Measure ℝ)) QL < ⊤
        rw [Measure.pi_pi]
        exact ENNReal.prod_lt_top fun _ _ ↦ by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top
      have hQL_vol : volume.real QL = vol_L := by
        rw [Measure.real]
        change ((Measure.pi fun _ : Fin n ⊕ Fin n ↦ (volume : Measure ℝ)) QL).toReal = _
        have hc : volume (Ico (-(L₀ : ℝ)) (L₀ : ℝ)) = ENNReal.ofReal (2 * (L₀ : ℝ)) := by
          rw [Real.volume_Ico]; congr 1; ring
        rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_sum,
          Fintype.card_fin, ← two_mul, hc, ← ENNReal.ofReal_pow (by positivity),
          ENNReal.toReal_ofReal (by positivity)]
      have hdiff_pt : ∀ w ∈ QL, ‖diff_fn w‖ ≤ εf := by
        intro w hw
        dsimp only [QL] at hw; rw [← hQL_eq, mem_iUnion₂] at hw
        obtain ⟨m, hm, hwm⟩ := hw
        rw [Real.norm_eq_abs, abs_abs]
        rw [dyadicApproxDist_eq_on_cell k f₀ hwm]; exact hωf m hm w hwm
      have hdiff_ind : diff_fn = QL.indicator diff_fn := by
        ext w; by_cases hw : w ∈ QL <;> [simp [hw]; simp [hw, hdiff_zero w hw]]
      change ∫ w, diff_fn w ≤ _
      rw [hdiff_ind, integral_indicator hQL_meas]
      have hle := norm_setIntegral_le_of_norm_le_const hQL_fin hdiff_pt
      rw [Real.norm_of_nonneg (setIntegral_nonneg hQL_meas fun w _ ↦ abs_nonneg _),
        hQL_vol, mul_comm] at hle
      exact hle
    have hpref : ∀ J : ℕ, 1 ≤ J → J ≤ N →
        (∑ r : Fin N, if (r : ℕ) < J then u_star r else 0) ≤
          (∑ r : Fin N, if (r : ℕ) < J then f_star r else 0) + hvol⁻¹ * (vol_L * εf) := by
      intro J _ hJN
      let S_J := Finset.univ.filter fun r : Fin N ↦ (r : ℕ) < J
      let A_J : Set (PhaseSpace n) := ⋃ r ∈ S_J, dyadicCell n k (e (πE r)).1
      have hAJ_meas : MeasurableSet A_J :=
        Finset.measurableSet_biUnion S_J fun r _ ↦ measurableSet_dyadicCell n k _
      have hdisj_AJ : (S_J : Set (Fin N)).PairwiseDisjoint
          fun r ↦ dyadicCell n k (e (πE r)).1 :=
        fun r₁ _ r₂ _ hne ↦ pairwiseDisjoint_dyadicCell n k fun h ↦
          hne (πE.injective (e.injective (Subtype.ext h)))
      have hcard_SJ : S_J.card = J := by
        rcases eq_or_lt_of_le hJN with rfl | hlt
        · simp [S_J, N]
        · have heq : S_J = Finset.map ⟨fun r : Fin J ↦ ⟨r.1, r.2.trans hlt⟩,
              fun r₁ r₂ h ↦ Fin.ext (Fin.mk.inj h)⟩ Finset.univ := by
            ext r; simp only [S_J, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
            exact ⟨fun hr ↦ ⟨⟨r.1, hr⟩, rfl⟩, fun ⟨q, hq⟩ ↦ hq ▸ q.2⟩
          rw [heq, Finset.card_map, Finset.card_fin]
      have hvol_AJ : volume A_J = ENNReal.ofReal ((J : ℝ) * hvol) := by
        rw [measure_biUnion_finset hdisj_AJ fun r _ ↦ measurableSet_dyadicCell n k _]
        simp_rw [volume_dyadicCell, Finset.sum_const, hcard_SJ, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg J)]
        simp [hvol, hstep]
      let B_J : Set (PhaseSpace n) := ϕ.1.symm '' A_J
      have hBJ_eq : B_J = ϕ.1 ⁻¹' A_J := by
        ext w; simp only [B_J, mem_image, mem_preimage]
        exact ⟨fun ⟨z, hz, hzw⟩ ↦ by rw [← hzw, MeasurableEquiv.apply_symm_apply]; exact hz,
          fun hw ↦ ⟨ϕ.1 w, hw, MeasurableEquiv.symm_apply_apply _ _⟩⟩
      have hBJ_meas : MeasurableSet B_J := hBJ_eq ▸ hAJ_meas.preimage ϕ.1.measurable
      have hvol_BJ : volume B_J = ENNReal.ofReal ((J : ℝ) * hvol) := by
        rw [hBJ_eq, ϕ.2.measure_preimage hAJ_meas.nullMeasurableSet, hvol_AJ]
      have hu_sum : hvol * (∑ r : Fin N, if (r : ℕ) < J then u_star r else 0) =
          ∫ w in B_J, f₀ w := by
        rw [← Finset.sum_filter, Finset.mul_sum]
        have hmul : ∀ r ∈ S_J, hvol * u_star r = ∫ z in dyadicCell n k (e (πE r)).1, g z :=
          fun r _ ↦ mul_inv_cancel_left₀ hhvol_pos.ne' _
        rw [Finset.sum_congr rfl hmul,
          ← integral_biUnion_finset S_J (fun r _ ↦ measurableSet_dyadicCell n k _) hdisj_AJ
            (fun r _ ↦ hg_int.integrableOn)]
        have hind : ∫ z in A_J, g z = ∫ z, A_J.indicator g z := (integral_indicator hAJ_meas).symm
        have hcomp_ind : ∀ z, A_J.indicator g z = (B_J.indicator f₀) (ϕ.1.symm z) := by
          intro z
          by_cases hz : z ∈ A_J
          · have hbz : ϕ.1.symm z ∈ B_J := ⟨z, hz, rfl⟩
            simp [hz, hbz, g]
          · have hbz : ϕ.1.symm z ∉ B_J := by
              rw [hBJ_eq, mem_preimage, MeasurableEquiv.apply_symm_apply]; exact hz
            simp [hz, hbz]
        rw [hind]
        simp_rw [hcomp_ind]
        rw [hsymm_mp.integral_comp' (B_J.indicator f₀), integral_indicator hBJ_meas]
      let θ : Fin N → ℝ :=
        fun r ↦ hvol⁻¹ * volume.real (B_J ∩ dyadicCell n k (e (πf r)).1)
      have hθ0 : ∀ r, 0 ≤ θ r := fun r ↦ mul_nonneg (inv_nonneg.mpr hhvol_pos.le)
        ENNReal.toReal_nonneg
      have hθ1 : ∀ r, θ r ≤ 1 := by
        intro r
        have hle_vol : volume (B_J ∩ dyadicCell n k (e (πf r)).1) ≤ ENNReal.ofReal hvol :=
          (measure_mono inter_subset_right).trans (volume_dyadicCell n k _).le
        have hreal : volume.real (B_J ∩ dyadicCell n k (e (πf r)).1) ≤ hvol := by
          rw [Measure.real]
          exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_vol).trans
            (ENNReal.toReal_ofReal hhvol_pos.le).le
        exact (mul_le_mul_of_nonneg_left hreal (inv_nonneg.mpr hhvol_pos.le)).trans
          (inv_mul_cancel₀ hhvol_pos.ne').le
      have hθ_sum : ∑ r : Fin N, θ r ≤ (J : ℝ) := by
        rw [← Finset.mul_sum]
        have hdisj_f : ((Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint
            fun r ↦ B_J ∩ dyadicCell n k (e (πf r)).1 :=
          fun r₁ _ r₂ _ hne ↦ (pairwiseDisjoint_dyadicCell n k fun h ↦
            hne (πf.injective (e.injective (Subtype.ext h)))).mono
            inter_subset_right inter_subset_right
        have hsum_real : (∑ r : Fin N, volume.real (B_J ∩ dyadicCell n k (e (πf r)).1)) =
            volume.real (⋃ r ∈ (Finset.univ : Finset (Fin N)),
              B_J ∩ dyadicCell n k (e (πf r)).1) := by
          simp only [Measure.real]
          rw [measure_biUnion_finset hdisj_f
            (fun r _ ↦ hBJ_meas.inter (measurableSet_dyadicCell n k _)),
            ENNReal.toReal_sum fun r _ ↦ ((measure_mono inter_subset_right).trans_lt
              (by rw [volume_dyadicCell]; exact ENNReal.ofReal_lt_top)).ne]
        have hsub_BJ : (⋃ r ∈ (Finset.univ : Finset (Fin N)),
            B_J ∩ dyadicCell n k (e (πf r)).1) ⊆ B_J :=
          iUnion₂_subset fun _ _ ↦ inter_subset_left
        have hle_J : volume.real (⋃ r ∈ (Finset.univ : Finset (Fin N)),
            B_J ∩ dyadicCell n k (e (πf r)).1) ≤ (J : ℝ) * hvol := by
          have hm := measure_mono (μ := volume) hsub_BJ
          rw [hvol_BJ] at hm
          exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans
            (ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg J) hhvol_pos.le)).le
        calc hvol⁻¹ * ∑ r : Fin N, volume.real (B_J ∩ dyadicCell n k (e (πf r)).1)
            ≤ hvol⁻¹ * ((J : ℝ) * hvol) := by
              rw [hsum_real]
              exact mul_le_mul_of_nonneg_left hle_J (inv_nonneg.mpr hhvol_pos.le)
          _ = (J : ℝ) := by field_simp [hhvol_pos.ne']
      have hstep_BJ : ∫ w in B_J, dyadicApproxDist k f₀ w =
          hvol * ∑ r : Fin N, f_star r * θ r := by
        have hQL_sub : (Set.pi Set.univ fun _ : Fin n ⊕ Fin n ↦ Ico (-(L₀ : ℝ)) (L₀ : ℝ)) ⊆ QR :=
          fun z hz i hi ↦ ⟨by linarith [(hz i hi).1, (show (L₀ : ℝ) ≤ R by exact_mod_cast hLR)],
            by linarith [(hz i hi).2, (show (L₀ : ℝ) ≤ R by exact_mod_cast hLR)]⟩
        have happrox_eq : dyadicApproxDist k f₀ =
            fun w ↦ ∑ r : Fin N,
              (dyadicCell n k (e (πf r)).1).indicator (fun _ ↦ f_star r) w := by
          ext w
          by_cases hm : dyadicCellIndex k w ∈ Λ
          · let r₀ := πf.symm (e.symm ⟨dyadicCellIndex k w, hm⟩)
            have hr₀ : (e (πf r₀)).1 = dyadicCellIndex k w := by
              dsimp only [r₀]; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            rw [dyadicApproxDist_apply, Finset.sum_eq_single r₀]
            · have hmem : w ∈ dyadicCell n k (e (πf r₀)).1 :=
                mem_dyadicCell_iff_eq_dyadicCellIndex.mpr hr₀.symm
              rw [indicator_of_mem hmem]; dsimp only [f_star, Function.comp_apply, fv]; rw [hr₀]
            · intro b _ hb
              have hnot : w ∉ dyadicCell n k (e (πf b)).1 := fun hwb ↦ hb <| by
                have heq := mem_dyadicCell_iff_eq_dyadicCellIndex.mp hwb
                apply πf.injective; apply e.injective; apply Subtype.ext
                exact heq.symm.trans hr₀.symm
              rw [indicator_of_notMem hnot]
            · intro hnot; exact False.elim (hnot (Finset.mem_univ r₀))
          · rw [Finset.sum_eq_zero]
            · have hv_not : dyadicVertex k (dyadicCellIndex k w) ∉ tsupport f₀ := fun hs ↦ by
                have hv_QR := hQL_sub (hf_supp_sub hs)
                dsimp only [QR] at hv_QR
                rw [← biUnion_dyadicCubeGrid_eq_pi_Ico n k R, mem_iUnion₂] at hv_QR
                obtain ⟨m', hm', hvm'⟩ := hv_QR
                have hv_mem : dyadicVertex k (dyadicCellIndex k w) ∈
                    dyadicCell n k (dyadicCellIndex k w) := by
                  rw [mem_dyadicCell_iff]
                  exact fun j ↦
                    ⟨by simp [dyadicVertex_apply], by simp [dyadicVertex_apply, dyadicStep_pos k]⟩
                have heq := (mem_dyadicCell_iff_eq_dyadicCellIndex.mp hv_mem).symm.trans
                  (mem_dyadicCell_iff_eq_dyadicCellIndex.mp hvm')
                exact hm (heq ▸ hm')
              simp [dyadicApproxDist_apply, image_eq_zero_of_notMem_tsupport hv_not]
            · intro b _
              exact indicator_of_notMem
                (fun hwb ↦ hm (mem_dyadicCell_iff_eq_dyadicCellIndex.mp hwb ▸ (e (πf b)).2)) _
        have hind_int : ∀ r : Fin N, IntegrableOn
            ((dyadicCell n k (e (πf r)).1).indicator (fun _ ↦ f_star r)) B_J volume := by
          intro r
          refine (integrable_indicator_iff (measurableSet_dyadicCell n k _)).mpr
            (integrableOn_const (by rw [volume_dyadicCell]; exact ENNReal.ofReal_ne_top))
            |>.integrableOn
        conv_lhs => rw [happrox_eq]
        rw [integral_finsetSum Finset.univ (fun r _ ↦ hind_int r), Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [setIntegral_indicator (measurableSet_dyadicCell n k _), setIntegral_const,
          smul_eq_mul]
        dsimp [θ]
        field_simp [hhvol_pos.ne']
      have hstep_int : Integrable (dyadicApproxDist k f₀) :=
        integrable_dyadicApproxDist hf_supp_sub
      have hBJ_diff : ∫ w in B_J, f₀ w ≤ (∫ w in B_J, dyadicApproxDist k f₀ w) + vol_L * εf := by
        have hsub_le : (∫ w in B_J, f₀ w) - (∫ w in B_J, dyadicApproxDist k f₀ w) ≤
            ∫ w, |f₀ w - dyadicApproxDist k f₀ w| := by
          rw [← integral_sub hf_int.integrableOn hstep_int.integrableOn]
          calc ∫ w in B_J, (f₀ w - dyadicApproxDist k f₀ w)
              ≤ ∫ w in B_J, |f₀ w - dyadicApproxDist k f₀ w| :=
                integral_mono (hf_int.sub hstep_int).integrableOn
                  (hf_int.sub hstep_int).norm.integrableOn fun w ↦ le_abs_self _
            _ ≤ ∫ w, |f₀ w - dyadicApproxDist k f₀ w| :=
                setIntegral_le_integral (hf_int.sub hstep_int).norm
                  (Filter.Eventually.of_forall fun w ↦ abs_nonneg _)
        linarith [hf_approx_err]
      have hbath := sum_mul_le_sum_take_of_antitone hJN (Tuple.antitone_sortDesc fv)
        (fun r ↦ hf_nonneg _) hθ0 hθ1 hθ_sum
      have hscaled : hvol * (∑ r : Fin N, if (r : ℕ) < J then u_star r else 0) ≤
          hvol * ((∑ r : Fin N, if (r : ℕ) < J then f_star r else 0) +
            hvol⁻¹ * (vol_L * εf)) := by
        rw [hu_sum, mul_add, mul_inv_cancel_left₀ hhvol_pos.ne']
        linarith [hBJ_diff, hstep_BJ, mul_le_mul_of_nonneg_left hbath hhvol_pos.le]
      exact (mul_le_mul_iff_right₀ hhvol_pos).mp hscaled
    have habel_ineq := sum_mul_le_of_prefix_le hN_pos hd_anti hd_nn hpref
    have hmul_abel := mul_le_mul_of_nonneg_left habel_ineq hhvol_pos.le
    rw [mul_add, ← mul_assoc, mul_comm hvol (d ⟨0, hN_pos⟩), mul_assoc,
      mul_inv_cancel_left₀ hhvol_pos.ne'] at hmul_abel
    have hcap_f : ∑ r : Fin N, E_cap r * f_star r = ∑ r : Fin N, f_star r * E_star r := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hr : (r : ℕ) < N₀
      · have hle : E_star r ≤ C₀ := sort_le_of_lt_card hEv_low hr
        dsimp only [E_cap]; rw [min_eq_left hle, mul_comm]
      · have hz0 : f_star r = 0 :=
          sortDesc_eq_zero_of_ge_card (fun i ↦ hf_nonneg _) hfv_supp (not_lt.mp hr)
        rw [hz0, mul_zero, zero_mul]
    have hcap_u : ∑ r : Fin N, E_cap r * u_star r ≤ ∑ r : Fin N, E_star r * u_star r :=
      Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right (min_le_left _ _) (hu_nn r)
    have hdisc_le :
        dyadicDiscreteEnergy k Λ ℰ f₀ ≤ hvol * ∑ r : Fin N, f_star r * E_star r := by
      let τ : Equiv.Perm Λ := e.symm.trans ((πf.symm.trans πE).trans e)
      have hsum : (∑ m : Λ, f₀ (dyadicVertex k m.1) * ℰ (dyadicVertex k (τ m).1)) =
          ∑ r : Fin N, f_star r * E_star r := by
        rw [← Equiv.sum_comp e, ← Equiv.sum_comp πf]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [show τ (e (πf r)) = e (πE r) by
          simp only [τ, Equiv.trans_apply, Equiv.symm_apply_apply]]
        rfl
      rw [dyadicDiscreteEnergy_eq_iInf]
      exact (ciInf_le (Finite.bddBelow_range _) τ).trans_eq (by rw [hsum])
    have hsum_f_mass : hvol * ∑ r : Fin N, f_star r ≤ mass_f + vol_L * εf := by
      have hQL_sub : (Set.pi Set.univ fun _ : Fin n ⊕ Fin n ↦ Ico (-(L₀ : ℝ)) (L₀ : ℝ)) ⊆ QR :=
        fun z hz i hi ↦ ⟨by linarith [(hz i hi).1, (show (L₀ : ℝ) ≤ R by exact_mod_cast hLR)],
          by linarith [(hz i hi).2, (show (L₀ : ℝ) ≤ R by exact_mod_cast hLR)]⟩
      have hsum_eq_int : hvol * ∑ r : Fin N, f_star r = ∫ w, dyadicApproxDist k f₀ w := by
        rw [← Equiv.sum_comp πf.symm]
        simp only [f_star, Function.comp_apply, Equiv.apply_symm_apply]
        have heq_fn : dyadicApproxDist k f₀ =
            fun w ↦ ∑ i : Fin N,
              (dyadicCell n k (e i).1).indicator (fun _ ↦ fv i) w := by
          ext w
          by_cases hm : dyadicCellIndex k w ∈ Λ
          · let i₀ := e.symm ⟨dyadicCellIndex k w, hm⟩
            have hi₀ : (e i₀).1 = dyadicCellIndex k w := by
              dsimp only [i₀]; rw [Equiv.apply_symm_apply]
            rw [dyadicApproxDist_apply, Finset.sum_eq_single i₀]
            · rw [indicator_of_mem (mem_dyadicCell_iff_eq_dyadicCellIndex.mpr hi₀.symm)]
              dsimp only [fv]; rw [hi₀]
            · intro b _ hb
              have hnot : w ∉ dyadicCell n k (e b).1 := fun hwb ↦ hb <| by
                apply e.injective; apply Subtype.ext
                exact (mem_dyadicCell_iff_eq_dyadicCellIndex.mp hwb).symm.trans hi₀.symm
              rw [indicator_of_notMem hnot]
            · intro hnot; exact False.elim (hnot (Finset.mem_univ i₀))
          · rw [Finset.sum_eq_zero]
            · have hv_not : dyadicVertex k (dyadicCellIndex k w) ∉ tsupport f₀ := fun hs ↦ by
                have hv_QR := hQL_sub (hf_supp_sub hs)
                dsimp only [QR] at hv_QR
                rw [← biUnion_dyadicCubeGrid_eq_pi_Ico n k R, mem_iUnion₂] at hv_QR
                obtain ⟨m', hm', hvm'⟩ := hv_QR
                have hv_mem : dyadicVertex k (dyadicCellIndex k w) ∈
                    dyadicCell n k (dyadicCellIndex k w) := by
                  rw [mem_dyadicCell_iff]
                  exact fun j ↦
                    ⟨by simp [dyadicVertex_apply], by simp [dyadicVertex_apply, dyadicStep_pos k]⟩
                have heq := (mem_dyadicCell_iff_eq_dyadicCellIndex.mp hv_mem).symm.trans
                  (mem_dyadicCell_iff_eq_dyadicCellIndex.mp hvm')
                exact hm (heq ▸ hm')
              simp [dyadicApproxDist_apply, image_eq_zero_of_notMem_tsupport hv_not]
            · intro b _
              exact indicator_of_notMem
                (fun hwb ↦ hm (mem_dyadicCell_iff_eq_dyadicCellIndex.mp hwb ▸ (e b).2)) _
        rw [heq_fn, integral_finsetSum Finset.univ fun i _ ↦
          (integrable_indicator_iff (measurableSet_dyadicCell n k _)).mpr
            (integrableOn_const (by rw [volume_dyadicCell]; exact ENNReal.ofReal_ne_top)),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_indicator (measurableSet_dyadicCell n k _), setIntegral_const,
          Measure.real, volume_dyadicCell, ENNReal.toReal_ofReal hhvol_pos.le, smul_eq_mul]
      have hstep_int : Integrable (dyadicApproxDist k f₀) :=
        integrable_dyadicApproxDist hf_supp_sub
      have hdiff_int : (∫ w, dyadicApproxDist k f₀ w) - mass_f ≤
          ∫ w, |f₀ w - dyadicApproxDist k f₀ w| := by
        dsimp [mass_f]
        rw [← integral_sub hstep_int hf_int]
        refine integral_mono (hstep_int.sub hf_int) (hf_int.sub hstep_int).norm fun w ↦ ?_
        rw [abs_sub_comm]; exact le_abs_self _
      linarith [hsum_eq_int, hf_approx_err]
    have hsum_u_mass : mass_f - ∫ z in QRᶜ, g z = hvol * ∑ r : Fin N, u_star r := by
      have hQR_meas : MeasurableSet QR := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
      have hg_tot : ∫ z, g z = mass_f := hsymm_mp.integral_comp' f₀
      have hsplit := integral_add_compl hQR_meas hg_int
      have hu_QR : hvol * ∑ r : Fin N, u_star r = ∫ z in QR, g z := by
        rw [Finset.mul_sum]
        have hm : ∀ r : Fin N, hvol * u_star r = ∫ z in dyadicCell n k (e (πE r)).1, g z :=
          fun r ↦ mul_inv_cancel_left₀ hhvol_pos.ne' _
        simp_rw [hm]
        rw [← Equiv.sum_comp πE.symm]; simp only [Equiv.apply_symm_apply]
        rw [← Equiv.sum_comp e.symm]; simp only [Equiv.apply_symm_apply]
        rw [Finset.sum_coe_sort Λ (fun m ↦ ∫ z in dyadicCell n k m, g z),
          ← integral_biUnion_finset Λ (fun m _ ↦ measurableSet_dyadicCell n k m)
            (fun m₁ _ m₂ _ hne ↦ pairwiseDisjoint_dyadicCell n k hne)
            (fun m _ ↦ hg_int.integrableOn),
          biUnion_dyadicCubeGrid_eq_pi_Ico]
      linarith
    have hu_energy :
        hvol * ∑ r : Fin N, E_star r * u_star r ≤
          distributionEnergy ℰ g + (∫ z in QRᶜ, ‖ℰ z * g z‖) + εE * mass_f := by
      have hQR_meas : MeasurableSet QR := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
      have hlhs : hvol * ∑ r : Fin N, E_star r * u_star r =
          ∑ m ∈ Λ, ℰ (dyadicVertex k m) * ∫ z in dyadicCell n k m, g z := by
        rw [Finset.mul_sum]
        have hm : ∀ r : Fin N, hvol * (E_star r * u_star r) =
            ℰ (dyadicVertex k (e (πE r)).1) * ∫ z in dyadicCell n k (e (πE r)).1, g z := by
          intro r; dsimp [E_star, Ev, u_star]; field_simp [hhvol_pos.ne']
        simp_rw [hm]
        rw [← Equiv.sum_comp πE.symm]; simp only [Equiv.apply_symm_apply]
        rw [← Equiv.sum_comp e.symm]; simp only [Equiv.apply_symm_apply]
        exact Finset.sum_coe_sort Λ fun m ↦
          ℰ (dyadicVertex k m) * ∫ z in dyadicCell n k m, g z
      have hcell_le : ∀ m ∈ Λ,
          ℰ (dyadicVertex k m) * ∫ z in dyadicCell n k m, g z ≤
            (∫ z in dyadicCell n k m, ℰ z * g z) + εE * ∫ z in dyadicCell n k m, g z := by
        intro m hm
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add hℰg_int.integrableOn (hg_int.const_mul εE).integrableOn]
        refine setIntegral_mono_on (hg_int.const_mul _).integrableOn
          (hℰg_int.add (hg_int.const_mul εE)).integrableOn (measurableSet_dyadicCell n k m)
          fun z hz ↦ ?_
        have he := (abs_le.mp (hωE m hm z hz)).1
        calc ℰ (dyadicVertex k m) * g z
            ≤ (ℰ z + εE) * g z :=
              mul_le_mul_of_nonneg_right (by linarith only [he]) (hg_nn z)
          _ = ℰ z * g z + εE * g z := add_mul _ _ _
      have hsum_le := Finset.sum_le_sum hcell_le
      rw [Finset.sum_add_distrib, ← Finset.mul_sum,
        ← integral_biUnion_finset Λ (fun m _ ↦ measurableSet_dyadicCell n k m)
          (fun m₁ _ m₂ _ hne ↦ pairwiseDisjoint_dyadicCell n k hne)
          (fun m _ ↦ hℰg_int.integrableOn),
        ← integral_biUnion_finset Λ (fun m _ ↦ measurableSet_dyadicCell n k m)
          (fun m₁ _ m₂ _ hne ↦ pairwiseDisjoint_dyadicCell n k hne)
          (fun m _ ↦ hg_int.integrableOn),
        biUnion_dyadicCubeGrid_eq_pi_Ico] at hsum_le
      have hQR_Eg :
          ∫ z in QR, ℰ z * g z ≤ distributionEnergy ℰ g + ∫ z in QRᶜ, ‖ℰ z * g z‖ := by
        rw [distributionEnergy_def, ← integral_add_compl hQR_meas hℰg_int]
        have hcompl : -∫ z in QRᶜ, ℰ z * g z ≤ ∫ z in QRᶜ, ‖ℰ z * g z‖ := by
          rw [← integral_neg]
          exact integral_mono hℰg_int.neg.integrableOn hℰg_int.norm.integrableOn
            fun z ↦ (neg_le_abs _).trans_eq (Real.norm_eq_abs _).symm
        linarith only [hcompl]
      have hQR_g : ∫ z in QR, g z ≤ mass_f := by
        have h1 := setIntegral_le_integral (s := QR) hg_int (Filter.Eventually.of_forall hg_nn)
        rwa [hsymm_mp.integral_comp' f₀] at h1
      have hmul := mul_le_mul_of_nonneg_left hQR_g hεE.le
      linarith only [hlhs, hsum_le, hQR_Eg, hmul]
    have hexpand_u : hvol * ∑ r : Fin N, d r * u_star r =
        C₀ * (hvol * ∑ r : Fin N, u_star r) - hvol * ∑ r : Fin N, E_cap r * u_star r := by
      simp only [d, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    have hexpand_f : hvol * ∑ r : Fin N, d r * f_star r =
        C₀ * (hvol * ∑ r : Fin N, f_star r) - hvol * ∑ r : Fin N, E_cap r * f_star r := by
      simp only [d, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    rw [hexpand_u, hexpand_f, hcap_f] at hmul_abel
    have h1 : dyadicDiscreteEnergy k Λ ℰ f₀ ≤
        hvol * ∑ r : Fin N, E_star r * u_star r +
          C₀ * (hvol * ∑ r : Fin N, f_star r - hvol * ∑ r : Fin N, u_star r) +
          (C₀ - m₀) * (vol_L * εf) := by
      have hc1 := mul_le_mul_of_nonneg_left hcap_u hhvol_pos.le
      have hc2 :=
        mul_le_mul_of_nonneg_right hd0_le (mul_nonneg (by positivity : 0 ≤ vol_L) hεf.le)
      linarith only [hmul_abel, hdisc_le, hc1, hc2]
    have htail_g_nn : 0 ≤ ∫ z in QRᶜ, g z :=
      setIntegral_nonneg (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).compl
        fun z _ ↦ hg_nn z
    have htail_g_lt : C₀ * ∫ z in QRᶜ, g z < ε / 8 := by
      have habs : ∫ z in QRᶜ, g z < ε / (8 * (C₀ + 1)) := by rwa [abs_of_nonneg htail_g_nn] at ht₂
      calc C₀ * ∫ z in QRᶜ, g z
          ≤ (C₀ + 1) * ∫ z in QRᶜ, g z :=
            mul_le_mul_of_nonneg_right (by linarith only) htail_g_nn
        _ < (C₀ + 1) * (ε / (8 * (C₀ + 1))) := mul_lt_mul_of_pos_left habs (by positivity)
        _ = ε / 8 := by field_simp [show (C₀ + 1) ≠ 0 by positivity]
    have htail_Eg_lt : ∫ z in QRᶜ, ‖ℰ z * g z‖ < ε / 8 :=
      (le_abs_self _).trans_lt ht₁
    have herr_E : εE * mass_f < ε / 16 := by
      dsimp [εE]
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hvol0 : 0 ≤ vol_L * Mf := by positivity
      calc ε * mass_f * 16
          < ε * (vol_L * Mf + mass_f + 1) * 16 :=
            mul_lt_mul_of_pos_right
              (mul_lt_mul_of_pos_left (by linarith only [hvol0]) hε) (by norm_num)
        _ = ε * (16 * (vol_L * Mf + mass_f + 1)) := by ring
    have herr_f : (C₀ + (C₀ - m₀)) * (vol_L * εf) < ε / 16 := by
      dsimp [εf]
      rw [← mul_assoc, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hlt_den : (C₀ + (C₀ - m₀)) * vol_L < vol_L * (ME + (C₀ - m₀) + C₀ + 1) + 1 := by
        have hle : C₀ + (C₀ - m₀) ≤ ME + (C₀ - m₀) + C₀ + 1 := by linarith only [hME_nn]
        have hmul := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ vol_L)
        linarith only [hmul]
      calc (C₀ + (C₀ - m₀)) * vol_L * ε * 16
          < (vol_L * (ME + (C₀ - m₀) + C₀ + 1) + 1) * ε * 16 :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hlt_den hε) (by norm_num)
        _ = ε * (16 * (vol_L * (ME + (C₀ - m₀) + C₀ + 1) + 1)) := by ring
    have hmass_diff :
        C₀ * (hvol * ∑ r : Fin N, f_star r - hvol * ∑ r : Fin N, u_star r) ≤
          C₀ * (∫ z in QRᶜ, g z) + C₀ * (vol_L * εf) := by
      have hd_m : hvol * ∑ r : Fin N, f_star r - hvol * ∑ r : Fin N, u_star r ≤
          (∫ z in QRᶜ, g z) + vol_L * εf := by linarith only [hsum_f_mass, hsum_u_mass]
      exact (mul_le_mul_of_nonneg_left hd_m hC₀_nn).trans_eq (mul_add _ _ _)
    have hϕ_lt' : distributionEnergy ℰ g < gardnerEnergy ℰ f₀ + ε / 2 / 2 := hϕ_lt
    linarith only [hϕ_lt', h1, hu_energy, hmass_diff, htail_g_lt, htail_Eg_lt, herr_E, herr_f,
      hε]
  exact abs_lt.mpr ⟨by linarith only [hlower_bound], by linarith only [hupper_bound]⟩

/-- Existence of a monotone grid-radius schedule `R : ℕ → ℕ` along which the sorted discrete
restacking energy `dyadicDiscreteEnergy k (dyadicCubeGrid n k (R k)) ℰ f₀` converges to
`gardnerEnergy ℰ f₀` as `k → ∞` (`2nd_draft.tex`, line 310). -/
theorem exists_radius_tendsto_dyadicDiscreteEnergy_gardnerEnergy {n : ℕ}
    {ℰ f₀ : PhaseSpace n → ℝ} (hℰ_cont : Continuous ℰ) (hbdd : BddBelow (Set.range ℰ))
    (hf_cont : Continuous f₀) (hf_supp : HasCompactSupport f₀) (hf_nonneg : ∀ z, 0 ≤ f₀ z) :
    ∃ R : ℕ → ℕ, Monotone R ∧
      Tendsto (fun k ↦ dyadicDiscreteEnergy k (dyadicCubeGrid n k (R k)) ℰ f₀)
        atTop (𝓝 (gardnerEnergy ℰ f₀)) := by
  have hstep : ∀ (R_prev K_prev m : ℕ), ∃ R_next K_next : ℕ,
      R_prev ≤ R_next ∧ K_prev < K_next ∧
      ∀ k ≥ K_next,
        |dyadicDiscreteEnergy k (dyadicCubeGrid n k R_next) ℰ f₀ - gardnerEnergy ℰ f₀| <
          1 / ((m : ℝ) + 1) := by
    intro R_prev K_prev m
    obtain ⟨R₀, _, hR₀⟩ := forall_pos_exists_radius_dyadicDiscreteEnergy_close
      hℰ_cont hbdd hf_cont hf_supp hf_nonneg (ε := 1 / ((m : ℝ) + 1)) (by positivity)
    let R_next := max R_prev R₀
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hR₀ R_next (le_max_right _ _))
    refine ⟨R_next, max K₀ (K_prev + 1), le_max_left _ _, by omega, fun k hk ↦ ?_⟩
    exact hK₀ k (le_trans (le_max_left _ _) hk)
  choose R_next K_next hR_mono hK_lt hbound using hstep
  let pairSeq : ℕ → ℕ × ℕ :=
    Nat.rec (0, 0) fun m p ↦ (R_next p.1 p.2 m, K_next p.1 p.2 m)
  let R_seq : ℕ → ℕ := fun m ↦ (pairSeq m).1
  let K_seq : ℕ → ℕ := fun m ↦ (pairSeq m).2
  have hK_strict : StrictMono K_seq := strictMono_nat_of_lt_succ fun m ↦
    hK_lt (pairSeq m).1 (pairSeq m).2 m
  have hK_le_self : ∀ m : ℕ, m ≤ K_seq m := hK_strict.id_le
  have hm_ex : ∀ k : ℕ, ∃ m, k < K_seq m := fun k ↦
    ⟨k + 1, Nat.lt_of_lt_of_le (Nat.lt_add_one k) (hK_le_self (k + 1))⟩
  let m_of_k : ℕ → ℕ := fun k ↦ Nat.find (hm_ex k)
  have hm_spec : ∀ k : ℕ, k < K_seq (m_of_k k) := fun k ↦ Nat.find_spec (hm_ex k)
  have hm_min : ∀ k j : ℕ, j < m_of_k k → K_seq j ≤ k := fun k j hj ↦
    not_lt.mp (Nat.find_min (hm_ex k) hj)
  have hm_pos : ∀ k : ℕ, 0 < m_of_k k := by
    intro k; by_contra h0
    have h0' : m_of_k k = 0 := by omega
    have := hm_spec k; rw [h0'] at this; simp [K_seq, pairSeq] at this
  let idx : ℕ → ℕ := fun k ↦ m_of_k k - 1
  have hidx_mono : Monotone idx := by
    intro k₁ k₂ hk
    by_contra hlt
    push Not at hlt
    have hm_lt : m_of_k k₂ < m_of_k k₁ := by
      dsimp only [idx] at hlt; have hp1 := hm_pos k₁; have hp2 := hm_pos k₂; omega
    exact (not_le_of_gt (hm_spec k₂)) ((hm_min k₁ (m_of_k k₂) hm_lt).trans hk)
  have hR_seq_mono : Monotone R_seq := monotone_nat_of_le_succ fun m ↦
    hR_mono (pairSeq m).1 (pairSeq m).2 m
  refine ⟨fun k ↦ R_seq (idx k), hR_seq_mono.comp hidx_mono, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
  refine ⟨K_seq (M + 1), fun k hk ↦ ?_⟩
  have hm_ge : M + 2 ≤ m_of_k k := by
    by_contra hlt
    push Not at hlt
    have hk_lt : k < K_seq (M + 1) :=
      (hm_spec k).trans_le (hK_strict.monotone (by omega : m_of_k k ≤ M + 1))
    omega
  have hidx_ge : M + 1 ≤ idx k := by dsimp [idx]; omega
  have hK_le_k : K_seq (idx k) ≤ k :=
    hm_min k (idx k) (by have := hm_pos k; dsimp [idx]; omega)
  have hidx_succ : idx k + 1 = m_of_k k := by have := hm_pos k; dsimp [idx]; omega
  rcases Nat.eq_zero_or_pos (idx k) with h0 | hpos
  · omega
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hK_j : K_next (pairSeq j).1 (pairSeq j).2 j ≤ k := by rw [hj] at hK_le_k; exact hK_le_k
    have hbd := hbound (pairSeq j).1 (pairSeq j).2 j k hK_j
    have hR_eq : R_next (pairSeq j).1 (pairSeq j).2 j = R_seq (idx k) := by rw [hj]
    rw [hR_eq, ← Real.dist_eq] at hbd
    refine hbd.trans ?_
    have hjM : M ≤ j := by omega
    have h1 : 1 / ((j : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) := by gcongr
    exact h1.trans_lt hM

/-! ### 2. Main Equivalence: `hamGromovEnergy ℰ f₀ = gardnerEnergy ℰ f₀` (`1 ≤ n`) -/

/-- Main Theorem of Appendix Section 4.2 (`2nd_draft.tex`, lines 303–317; Section 1, lines
92–95): for `1 ≤ n`, any continuous bounded-below phase-space energy density `ℰ`, and any
continuous compactly supported nonnegative distribution `f₀`, the infimum over compactly supported
Hamiltonian diffeomorphisms coincides with the Gardner infimum over all volume-preserving
measurable bijections:
`hamGromovEnergy ℰ f₀ = gardnerEnergy ℰ f₀`. -/
theorem hamGromovEnergy_eq_gardnerEnergy {n : ℕ} (hn : 1 ≤ n)
    {ℰ f₀ : PhaseSpace n → ℝ} (hℰ_cont : Continuous ℰ) (hbdd : BddBelow (Set.range ℰ))
    (hf_cont : Continuous f₀) (hf_supp : HasCompactSupport f₀) (hf_nonneg : ∀ z, 0 ≤ f₀ z) :
    hamGromovEnergy ℰ f₀ = gardnerEnergy ℰ f₀ := by
  have hf_int : Integrable f₀ := hf_cont.integrable_of_hasCompactSupport hf_supp
  have hℰf_int : Integrable (fun z ↦ ℰ z * f₀ z) :=
    (hℰ_cont.mul hf_cont).integrable_of_hasCompactSupport (hf_supp.mul_left)
  refine le_antisymm ?_
    (gardnerEnergy_le_hamGromovEnergy hℰ_cont hbdd hf_cont hf_nonneg hf_int hℰf_int)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨C_supp, hC_supp⟩ := hf_supp.isCompact.isBounded.subset_closedBall 0
  obtain ⟨L₀, hL₀_gt⟩ := exists_nat_gt (max C_supp 1)
  have hL₀_pos : 1 ≤ L₀ := by exact_mod_cast (lt_of_le_of_lt (le_max_right _ _) hL₀_gt).le
  have hf_supp_sub :
      tsupport f₀ ⊆ Set.pi Set.univ fun _ : Fin n ⊕ Fin n ↦ Ico (-(L₀ : ℝ)) (L₀ : ℝ) := by
    intro z hz i _
    have hzb : z ∈ Metric.closedBall (0 : PhaseSpace n) C_supp := hC_supp hz
    rw [Metric.mem_closedBall, dist_zero_right] at hzb
    have hi : |z i| ≤ ‖z‖ := norm_le_pi_norm z i
    have hCL : C_supp < (L₀ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hL₀_gt
    exact ⟨by linarith [abs_le.mp hi], by linarith [abs_le.mp hi]⟩
  obtain ⟨R₀, hR₀_pos, hR₀_close⟩ := forall_pos_exists_radius_dyadicDiscreteEnergy_close
    hℰ_cont hbdd hf_cont hf_supp hf_nonneg (ε := ε / 4) (by positivity)
  let R := max R₀ L₀
  have hLR : L₀ ≤ R := le_max_right _ _
  have hRR₀ : R₀ ≤ R := le_max_left _ _
  let QR : Set (PhaseSpace n) := Set.pi Set.univ fun _ ↦ Ico (-(R : ℝ)) (R : ℝ)
  let QR_closed : Set (PhaseSpace n) := Set.pi Set.univ fun _ ↦ Icc (-(R : ℝ)) (R : ℝ)
  have hQR_cpt : IsCompact QR_closed := isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨ME_raw, hME_raw⟩ := hQR_cpt.exists_bound_of_continuousOn hℰ_cont.continuousOn
  let ME := max ME_raw 0
  have hME_nn : 0 ≤ ME := le_max_right _ _
  have hME : ∀ z ∈ QR_closed, |ℰ z| ≤ ME := fun z hz ↦
    (Real.norm_eq_abs _ ▸ hME_raw z hz).trans (le_max_left _ _)
  obtain ⟨Mf_raw, hMf_raw⟩ :=
    hf_supp.isCompact.exists_bound_of_continuousOn hf_cont.continuousOn
  let Mf := max Mf_raw 0
  have hMf_nn : 0 ≤ Mf := le_max_right _ _
  have hMf : ∀ z, |f₀ z| ≤ Mf := fun z ↦ by
    by_cases hz : z ∈ tsupport f₀
    · exact (Real.norm_eq_abs _ ▸ hMf_raw z hz).trans (le_max_left _ _)
    · simp [image_eq_zero_of_notMem_tsupport hz, hMf_nn]
  let KL_closed : Set (PhaseSpace n) := Set.pi Set.univ fun _ ↦ Icc (-(L₀ : ℝ)) (L₀ : ℝ)
  have hKL_cpt : IsCompact KL_closed := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have huc_E := Metric.uniformContinuousOn_iff.mp
    (hQR_cpt.uniformContinuousOn_of_continuous hℰ_cont.continuousOn)
  have huc_f := Metric.uniformContinuousOn_iff.mp
    (hKL_cpt.uniformContinuousOn_of_continuous hf_cont.continuousOn)
  let vol_L : ℝ := (2 * (L₀ : ℝ)) ^ (2 * n)
  let εE : ℝ := ε / (8 * (vol_L * Mf + 1))
  let εf : ℝ := ε / (8 * (vol_L * ME + 1))
  have hεE : 0 < εE := by positivity
  have hεf : 0 < εf := by positivity
  obtain ⟨δE, hδE_pos, hδE⟩ := huc_E εE hεE
  obtain ⟨δf, hδf_pos, hδf⟩ := huc_f εf hεf
  have hev_step := (tendsto_dyadicStep_atTop.eventually
    (Metric.ball_mem_nhds 0 (lt_min hδE_pos hδf_pos)))
  obtain ⟨k, hk_close, hk_step⟩ := ((hR₀_close R hRR₀).and hev_step).exists
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (dyadicStep_nonneg k)] at hk_step
  have hk_E : dyadicStep k < δE := (lt_min_iff.mp hk_step).1
  have hk_f : dyadicStep k < δf := (lt_min_iff.mp hk_step).2
  have hωE : ∀ m ∈ dyadicCubeGrid n k R, ∀ z ∈ dyadicCell n k m,
      |ℰ z - ℰ (dyadicVertex k m)| ≤ εE := by
    intro m hm z hz
    have hQR_eq := biUnion_dyadicCubeGrid_eq_pi_Ico n k R
    have hz_in : z ∈ QR_closed :=
      fun i hi ↦ Ico_subset_Icc_self ((hQR_eq ▸ mem_biUnion hm hz) i hi)
    have hv_in : dyadicVertex k m ∈ QR_closed := by
      refine fun i hi ↦ Ico_subset_Icc_self ((hQR_eq ▸ mem_biUnion hm ?_) i hi)
      rw [mem_dyadicCell_iff]
      exact fun j ↦ ⟨by simp [dyadicVertex_apply], by simp [dyadicVertex_apply, dyadicStep_pos k]⟩
    exact (Real.dist_eq _ _ ▸ hδE z hz_in (dyadicVertex k m) hv_in
      ((dist_dyadicVertex_lt_dyadicStep hz).trans hk_E)).le
  have hωf : ∀ m ∈ dyadicCubeGrid n k L₀, ∀ z ∈ dyadicCell n k m,
      |f₀ z - f₀ (dyadicVertex k m)| ≤ εf := by
    intro m hm z hz
    have hQL_eq := biUnion_dyadicCubeGrid_eq_pi_Ico n k L₀
    have hz_in : z ∈ KL_closed :=
      fun i hi ↦ Ico_subset_Icc_self ((hQL_eq ▸ mem_biUnion hm hz) i hi)
    have hv_in : dyadicVertex k m ∈ KL_closed := by
      refine fun i hi ↦ Ico_subset_Icc_self ((hQL_eq ▸ mem_biUnion hm ?_) i hi)
      rw [mem_dyadicCell_iff]
      exact fun j ↦ ⟨by simp [dyadicVertex_apply], by simp [dyadicVertex_apply, dyadicStep_pos k]⟩
    exact (Real.dist_eq _ _ ▸ hδf z hz_in (dyadicVertex k m) hv_in
      ((dist_dyadicVertex_lt_dyadicStep hz).trans hk_f)).le
  let Λ := dyadicCubeGrid n k R
  obtain ⟨σ, hσ⟩ := exists_perm_eq_dyadicDiscreteEnergy k Λ ℰ f₀
  let ψ := dyadicPermEquiv k Λ σ
  obtain ⟨hψ_int, hψ_approx⟩ := abs_distributionEnergy_dyadicPermEquiv_sub_le hLR hℰ_cont hf_cont
    hf_supp_sub σ hεE.le hεf.le hME_nn hMf_nn hME hMf hωE hωf
  rw [hσ] at hψ_approx
  have hψ_close : distributionEnergy ℰ (fun z ↦ f₀ (ψ.1.symm z)) ≤ gardnerEnergy ℰ f₀ + ε / 2 := by
    have herr : vol_L * (εE * Mf + ME * εf) < ε / 4 := by
      have h1 : vol_L * Mf * εE < ε / 8 := by
        dsimp [εE]; rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [show 0 ≤ vol_L * Mf by positivity, hε]
      have h2 : vol_L * ME * εf < ε / 8 := by
        dsimp [εf]; rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [show 0 ≤ vol_L * ME by positivity, hε]
      nlinarith
    have h1 := (abs_sub_lt_iff.mp (hψ_approx.trans_lt herr)).1
    have h2 := (abs_sub_lt_iff.mp hk_close).1
    linarith
  obtain ⟨K_box, hK_cpt, hbox⟩ := exists_hamDiff_permute_trimmedBoxes hn k Λ σ
  have hQR_sub_QRc : QR ⊆ QR_closed := fun z hz i hi ↦ Ico_subset_Icc_self (hz i hi)
  let K_tot := K_box ∪ QR_closed
  have hK_tot_cpt : IsCompact K_tot := hK_cpt.union hQR_cpt
  obtain ⟨M_tot_raw, hM_tot_raw⟩ :=
    hK_tot_cpt.exists_bound_of_continuousOn hℰ_cont.continuousOn
  let M_tot := max M_tot_raw 0
  have hM_tot_nn : 0 ≤ M_tot := le_max_right _ _
  have hM_tot : ∀ z ∈ K_tot, |ℰ z| ≤ M_tot := fun z hz ↦
    (Real.norm_eq_abs _ ▸ hM_tot_raw z hz).trans (le_max_left _ _)
  let h := dyadicStep k
  have hh_pos : 0 < h := dyadicStep_pos k
  have hvol_trim :
      Tendsto (fun δ : ℝ ↦ ((Λ.card : ℝ) * (h ^ (2 * n) - (h - 2 * δ) ^ (2 * n))) *
        (2 * M_tot * Mf)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Continuous (fun δ : ℝ ↦ ((Λ.card : ℝ) * (h ^ (2 * n) - (h - 2 * δ) ^ (2 * n))) *
        (2 * M_tot * Mf)) := by fun_prop
    have hev0 : ((Λ.card : ℝ) * (h ^ (2 * n) - (h - 2 * (0 : ℝ)) ^ (2 * n))) *
        (2 * M_tot * Mf) = 0 := by simp
    simpa [hev0] using (h0.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcol_mem : ∀ᶠ δ in 𝓝[>] 0, δ ∈ Ioo 0 (h / 2) ∧
      ((Λ.card : ℝ) * (h ^ (2 * n) - (h - 2 * δ) ^ (2 * n))) * (2 * M_tot * Mf) < ε / 2 :=
    Filter.Eventually.and (Ioo_mem_nhdsGT (half_pos hh_pos))
      (hvol_trim.eventually (Iio_mem_nhds (by positivity : 0 < ε / 2)))
  obtain ⟨δ, ⟨hδ_pos, hδ_lt⟩, hδ_err⟩ := hcol_mem.exists
  have h2δ_lt : 2 * δ < h := by linarith
  obtain ⟨φ, hφ_ham, hφ_out, hφ_box⟩ := hbox hδ_pos h2δ_lt
  let φ_inv := (Equiv.ofBijective φ hφ_ham.bijective).symm
  have hφ_inv_ham : IsCompactlySupportedHamDiff n φ_inv := hφ_ham.symm
  have hφ_inv_out : ∀ z ∉ K_box, φ_inv z = z := fun z hz ↦ by
    dsimp [φ_inv]; conv_lhs => rw [← hφ_out z hz]
    exact Equiv.ofBijective_symm_apply_apply φ hφ_ham.bijective z
  have hφ_inv_box : ∀ m : Λ, ∀ z ∈ trimmedDyadicCell n k δ (σ m).1,
      φ_inv z = z + (dyadicVertex k m.1 - dyadicVertex k (σ m).1) := fun m z hz ↦ by
    let w := z + (dyadicVertex k m.1 - dyadicVertex k (σ m).1)
    have hw : w ∈ trimmedDyadicCell n k δ m.1 := add_sub_dyadicVertex_mem_trimmedDyadicCell hz
    have hφw : φ w = z := by rw [hφ_box m w hw]; dsimp [w]; abel
    dsimp [φ_inv]; conv_lhs => rw [← hφw]
    rw [Equiv.ofBijective_symm_apply_apply]
  have htrim_eq : ∀ m : Λ, ∀ z ∈ trimmedDyadicCell n k δ (σ m).1,
      φ_inv z = ψ.1.symm z := by
    intro m z hz
    have hz_cell : z ∈ dyadicCell n k (σ m).1 := trimmedDyadicCell_subset_dyadicCell hδ_pos _ hz
    rw [hφ_inv_box m z hz, dyadicPermEquiv_symm_apply,
      dyadicPermFun_eq_on_cell σ.symm (σ m) hz_cell, Equiv.symm_apply_apply]
  let trimUnion : Set (PhaseSpace n) := ⋃ m ∈ Λ, trimmedDyadicCell n k δ m
  have htrim_meas : MeasurableSet trimUnion :=
    Finset.measurableSet_biUnion Λ fun m _ ↦ measurableSet_trimmedDyadicCell n k δ m
  have hQR_eq := biUnion_dyadicCubeGrid_eq_pi_Ico n k R
  have htrim_sub_QR : trimUnion ⊆ QR := by
    dsimp only [trimUnion, QR]; rw [← hQR_eq]
    exact iUnion₂_mono fun m _ ↦ trimmedDyadicCell_subset_dyadicCell hδ_pos m
  have hQR_meas : MeasurableSet QR := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hQL_sub : (Set.pi Set.univ fun _ : Fin n ⊕ Fin n ↦ Ico (-(L₀ : ℝ)) (L₀ : ℝ)) ⊆ QR := by
    intro z hz i hi
    have hLR' : (L₀ : ℝ) ≤ (R : ℝ) := by exact_mod_cast hLR
    exact ⟨by linarith [(hz i hi).1], by linarith [(hz i hi).2]⟩
  have hφ_inv_trim_iff : ∀ z, φ_inv z ∈ trimUnion ↔ z ∈ trimUnion := by
    intro z
    constructor
    · intro hmem
      rw [mem_iUnion₂] at hmem ⊢
      obtain ⟨m, hm, hzm⟩ := hmem
      refine ⟨(σ ⟨m, hm⟩).1, (σ ⟨m, hm⟩).2, ?_⟩
      have hφ_val := hφ_box ⟨m, hm⟩ (φ_inv z) hzm
      have hφφ : φ (φ_inv z) = z := Equiv.ofBijective_apply_symm_apply φ hφ_ham.bijective z
      rw [hφφ] at hφ_val
      rw [hφ_val]
      exact add_sub_dyadicVertex_mem_trimmedDyadicCell hzm
    · intro hmem
      rw [mem_iUnion₂] at hmem ⊢
      obtain ⟨m, hm, hzm⟩ := hmem
      let m' : Λ := σ.symm ⟨m, hm⟩
      have hm'_eq : (σ m').1 = m := by simp [m']
      refine ⟨m'.1, m'.2, ?_⟩
      rw [hφ_inv_box m' z (hm'_eq ▸ hzm)]
      exact add_sub_dyadicVertex_mem_trimmedDyadicCell (hm'_eq ▸ hzm)
  let E₁ : Set (PhaseSpace n) := (φ_inv ⁻¹' QR) \ trimUnion
  let E₂ : Set (PhaseSpace n) := QR \ trimUnion
  have hφ_inv_mp : MeasurePreserving φ_inv volume volume :=
    measurePreserving_of_isCompactlySupportedHamDiff hφ_inv_ham
  have hE₁_eq : E₁ = φ_inv ⁻¹' E₂ := by
    ext z; simp [E₁, E₂, hφ_inv_trim_iff z]
  have hE₁_meas : MeasurableSet E₁ :=
    (hQR_meas.preimage hφ_inv_ham.continuous.measurable).diff htrim_meas
  have hE₂_meas : MeasurableSet E₂ := hQR_meas.diff htrim_meas
  have hQR_fin : volume QR < ⊤ := by
    change (Measure.pi fun _ : Fin n ⊕ Fin n ↦ (volume : Measure ℝ)) QR < ⊤
    rw [Measure.pi_pi]
    exact ENNReal.prod_lt_top fun _ _ ↦ by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top
  have hvol_trimUnion :
      volume trimUnion = ENNReal.ofReal ((Λ.card : ℝ) * (h - 2 * δ) ^ (2 * n)) := by
    have hdisj : (Λ : Set (Fin n ⊕ Fin n → ℤ)).PairwiseDisjoint (trimmedDyadicCell n k δ) :=
      fun m₁ _ m₂ _ hne ↦ pairwiseDisjoint_trimmedDyadicCell hδ_pos hne
    rw [show trimUnion = ⋃ m ∈ Λ, trimmedDyadicCell n k δ m from rfl,
      measure_biUnion_finset hdisj fun m _ ↦ measurableSet_trimmedDyadicCell n k δ m]
    simp_rw [volume_trimmedDyadicCell h2δ_lt.le, Finset.sum_const, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    simp [h]
  have hvol_QR : volume QR = ENNReal.ofReal ((Λ.card : ℝ) * h ^ (2 * n)) := by
    have hdisj : (Λ : Set (Fin n ⊕ Fin n → ℤ)).PairwiseDisjoint (dyadicCell n k) :=
      fun m₁ _ m₂ _ hne ↦ pairwiseDisjoint_dyadicCell n k hne
    dsimp only [QR]
    rw [← hQR_eq, measure_biUnion_finset hdisj fun m _ ↦ measurableSet_dyadicCell n k m]
    simp_rw [volume_dyadicCell, Finset.sum_const, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    simp [h]
  have hvol_E₂ : volume.real E₂ = (Λ.card : ℝ) * (h ^ (2 * n) - (h - 2 * δ) ^ (2 * n)) := by
    have hfin_trim : volume trimUnion ≠ ⊤ := (measure_mono htrim_sub_QR |>.trans_lt hQR_fin).ne
    have hdiff_vol : volume E₂ = volume QR - volume trimUnion :=
      measure_sdiff htrim_sub_QR htrim_meas.nullMeasurableSet hfin_trim
    rw [Measure.real, hdiff_vol, hvol_QR, hvol_trimUnion,
      ← ENNReal.ofReal_sub _ (mul_nonneg (Nat.cast_nonneg _)
        (pow_nonneg (by linarith) _)),
      ENNReal.toReal_ofReal]
    · ring
    · have hpow : (h - 2 * δ) ^ (2 * n) ≤ h ^ (2 * n) :=
        pow_le_pow_left₀ (by linarith) (by linarith) _
      nlinarith [show (0 : ℝ) ≤ Λ.card by positivity]
  have hvol_E₁ : volume.real E₁ = volume.real E₂ := by
    rw [Measure.real, hE₁_eq, hφ_inv_mp.measure_preimage hE₂_meas.nullMeasurableSet]; rfl
  let Fφ : PhaseSpace n → ℝ := fun z ↦ ℰ z * f₀ (φ_inv z)
  let Fψ : PhaseSpace n → ℝ := fun z ↦ ℰ z * f₀ (ψ.1.symm z)
  have hFφ_int : Integrable Fφ := hφ_ham.integrable_mul_comp_symm hℰ_cont hf_cont hℰf_int
  have hFφ_zero : ∀ z ∉ trimUnion ∪ E₁, Fφ z = 0 := by
    intro z hz
    have hz_not_QR : φ_inv z ∉ QR := fun hmem ↦ by
      by_cases hzt : z ∈ trimUnion
      · exact hz (Or.inl hzt)
      · exact hz (Or.inr ⟨hmem, hzt⟩)
    have hnot_supp : φ_inv z ∉ tsupport f₀ := fun hs ↦ hz_not_QR (hQL_sub (hf_supp_sub hs))
    simp [Fφ, image_eq_zero_of_notMem_tsupport hnot_supp]
  have hFψ_zero : ∀ z ∉ trimUnion ∪ E₂, Fψ z = 0 := by
    intro z hz
    have hz_not_QR : z ∉ QR := fun hmem ↦ by
      by_cases hzt : z ∈ trimUnion
      · exact hz (Or.inl hzt)
      · exact hz (Or.inr ⟨hmem, hzt⟩)
    have hidx : dyadicCellIndex k z ∉ Λ := fun hm ↦ hz_not_QR <| by
      dsimp only [QR]
      exact hQR_eq ▸ mem_biUnion hm (mem_dyadicCell_iff_eq_dyadicCellIndex.mpr rfl)
    have hsymm : ψ.1.symm z = z := by
      rw [dyadicPermEquiv_symm_apply, dyadicPermFun_eq_self σ.symm hidx]
    have hnot_supp : z ∉ tsupport f₀ := fun hs ↦ hz_not_QR (hQL_sub (hf_supp_sub hs))
    simp [Fψ, hsymm, image_eq_zero_of_notMem_tsupport hnot_supp]
  have hFφ_split : ∫ z, Fφ z = (∫ z in trimUnion, Fφ z) + ∫ z in E₁, Fφ z := by
    have hind : Fφ = (trimUnion ∪ E₁).indicator Fφ := by
      ext z; by_cases hz : z ∈ trimUnion ∪ E₁ <;> [simp [hz]; simp [hz, hFφ_zero z hz]]
    conv_lhs => rw [hind, integral_indicator (htrim_meas.union hE₁_meas)]
    exact setIntegral_union disjoint_sdiff_self_right hE₁_meas
      hFφ_int.integrableOn hFφ_int.integrableOn
  have hFψ_split : ∫ z, Fψ z = (∫ z in trimUnion, Fψ z) + ∫ z in E₂, Fψ z := by
    have hind : Fψ = (trimUnion ∪ E₂).indicator Fψ := by
      ext z; by_cases hz : z ∈ trimUnion ∪ E₂ <;> [simp [hz]; simp [hz, hFψ_zero z hz]]
    conv_lhs => rw [hind, integral_indicator (htrim_meas.union hE₂_meas)]
    exact setIntegral_union disjoint_sdiff_self_right hE₂_meas
      hψ_int.integrableOn hψ_int.integrableOn
  have htrim_int_eq : ∫ z in trimUnion, Fφ z = ∫ z in trimUnion, Fψ z := by
    refine setIntegral_congr_fun htrim_meas fun z hz ↦ ?_
    rw [mem_iUnion₂] at hz
    obtain ⟨m, hm, hzm⟩ := hz
    let m' : Λ := σ.symm ⟨m, hm⟩
    have hm'_eq : (σ m').1 = m := by simp [m']
    simp [Fφ, Fψ, htrim_eq m' z (hm'_eq ▸ hzm)]
  have hE₁_sub_K : E₁ ⊆ K_tot := by
    intro z ⟨hz_pre, _⟩
    by_cases hz_box : z ∈ K_box
    · exact Or.inl hz_box
    · refine Or.inr (hQR_sub_QRc ?_)
      rwa [mem_preimage, hφ_inv_out z hz_box] at hz_pre
  have hE₂_sub_K : E₂ ⊆ K_tot := fun z hz ↦ Or.inr (hQR_sub_QRc hz.1)
  have hE₁_fin : volume E₁ < ⊤ := by
    rw [hE₁_eq, hφ_inv_mp.measure_preimage hE₂_meas.nullMeasurableSet]
    exact (measure_mono sdiff_subset).trans_lt hQR_fin
  have hE₂_fin : volume E₂ < ⊤ := (measure_mono sdiff_subset).trans_lt hQR_fin
  have hE₁_bd : |∫ z in E₁, Fφ z| ≤ volume.real E₂ * (M_tot * Mf) := by
    have hpt : ∀ z ∈ E₁, ‖Fφ z‖ ≤ M_tot * Mf := fun z hz ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hM_tot z (hE₁_sub_K hz)) (hMf _) (abs_nonneg _) hM_tot_nn
    have hle := norm_setIntegral_le_of_norm_le_const hE₁_fin hpt
    rwa [Real.norm_eq_abs, hvol_E₁, mul_comm] at hle
  have hE₂_bd : |∫ z in E₂, Fψ z| ≤ volume.real E₂ * (M_tot * Mf) := by
    have hpt : ∀ z ∈ E₂, ‖Fψ z‖ ≤ M_tot * Mf := fun z hz ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hM_tot z (hE₂_sub_K hz)) (hMf _) (abs_nonneg _) hM_tot_nn
    have hle := norm_setIntegral_le_of_norm_le_const hE₂_fin hpt
    rwa [Real.norm_eq_abs, mul_comm] at hle
  have hdiff_le : distributionEnergy ℰ (fun z ↦ f₀ (φ_inv z)) ≤
      distributionEnergy ℰ (fun z ↦ f₀ (ψ.1.symm z)) + ε / 2 := by
    rw [distributionEnergy_def, distributionEnergy_def]
    change ∫ z, Fφ z ≤ (∫ z, Fψ z) + ε / 2
    rw [hFφ_split, hFψ_split, htrim_int_eq]
    have h1 := (abs_le.mp hE₁_bd).2
    have h2 := (abs_le.mp hE₂_bd).1
    have herr : 2 * (volume.real E₂ * (M_tot * Mf)) < ε / 2 := by
      rw [hvol_E₂]
      linarith [show ((Λ.card : ℝ) * (h ^ (2 * n) - (h - 2 * δ) ^ (2 * n))) * (2 * M_tot * Mf) =
        2 * (((Λ.card : ℝ) * (h ^ (2 * n) - (h - 2 * δ) ^ (2 * n))) * (M_tot * Mf)) by ring]
    linarith
  have hham_le := hamGromovEnergy_le hℰ_cont hbdd hf_cont hf_nonneg hf_int hℰf_int hφ_ham
  linarith

end Papers.arxiv_2503_07965
