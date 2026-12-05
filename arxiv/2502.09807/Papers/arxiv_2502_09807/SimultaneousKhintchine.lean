module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, Benjamin Ward, "A note on
   limsup sets of annuli", arXiv:2502.09807, https://arxiv.org/abs/2502.09807v1, DOI:
   https://doi.org/10.1112/mtk.70023. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.MeasureTheory.Covering.RectangleUbiquity
import PaperLib.NumberTheory.ArithmeticFunction.TotientSum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Covering.LiminfLimsup
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2502_09807.CoprimeTotientHelpers
import Papers.arxiv_2502_09807.ShiftedBalls

/-!
# Simultaneous Khintchine Full-Measure Theorem with Interior Numerators

This module proves the full Lebesgue measure theorem on `[0, 1]^n` (`1 ≤ n`) for supremum-norm
open balls centered at rational points `p / q` with interior numerators `1 ≤ p_i ≤ q - 1` and
antitone radii `r : ℕ → ℝ` satisfying `∑ q ^ n * r(q) ^ n = ∞`, used in Mumtaz Hussain and
Benjamin Ward, *A note on limsup sets of annuli* (`arXiv:2502.09807`, *Mathematika*,
DOI `10.1112/mtk.70023`).

## Main declarations

- `Papers.arxiv_2502_09807.interiorBallLimsup`
- `Papers.arxiv_2502_09807.volume_Icc_diff_interiorBallLimsup_eq_zero`
- `Papers.arxiv_2502_09807.volume_Icc_inter_interiorBallLimsup_eq_one`
- `Papers.arxiv_2502_09807.volume_restrict_ball_inter_interiorBallLimsup_eq`

## Source correspondence

- `main.tex` (`arXiv:2502.09807`, Sections 2–3, lines 140, 227,
  380–388): `interiorBallLimsup`, `volume_Icc_diff_interiorBallLimsup_eq_zero`,
  `volume_Icc_inter_interiorBallLimsup_eq_one`, `volume_restrict_ball_inter_interiorBallLimsup_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2502_09807

/-- The `limsup` set as `q → ∞` of supremum-norm open balls `Metric.ball (p / q) (r q)` on
`Fin n → ℝ` centered at rational points with interior numerators `1 ≤ p_i ≤ q - 1`. -/
noncomputable def interiorBallLimsup (n : ℕ) (r : ℕ → ℝ) : Set (Fin n → ℝ) :=
  Filter.limsup
    (fun q : ℕ ↦ ⋃ (p : Fin n → ℤ) (_ : ∀ i, 1 ≤ p i ∧ p i ≤ (q : ℤ) - 1),
      Metric.ball (fun i ↦ (p i : ℝ) / (q : ℝ)) (r q))
    Filter.atTop

/-- Explicit `Filter.limsup` formula for `Papers.arxiv_2502_09807.interiorBallLimsup`. -/
theorem interiorBallLimsup_def (n : ℕ) (r : ℕ → ℝ) :
    interiorBallLimsup n r =
      Filter.limsup
        (fun q : ℕ ↦ ⋃ (p : Fin n → ℤ) (_ : ∀ i, 1 ≤ p i ∧ p i ≤ (q : ℤ) - 1),
          Metric.ball (fun i ↦ (p i : ℝ) / (q : ℝ)) (r q))
        Filter.atTop := rfl

/-- Filter-frequent membership characterization of
`Papers.arxiv_2502_09807.interiorBallLimsup`. -/
@[simp, grind =]
theorem mem_interiorBallLimsup_iff {n : ℕ} {r : ℕ → ℝ} {x : Fin n → ℝ} :
    x ∈ interiorBallLimsup n r ↔
      ∃ᶠ q : ℕ in Filter.atTop, ∃ p : Fin n → ℤ, (∀ i, 1 ≤ p i ∧ p i ≤ (q : ℤ) - 1) ∧
        x ∈ Metric.ball (fun i ↦ (p i : ℝ) / (q : ℝ)) (r q) := by
  simp [interiorBallLimsup_def, mem_limsup_iff_frequently_mem]

/-- Borel measurability of `Papers.arxiv_2502_09807.interiorBallLimsup`. -/
theorem measurableSet_interiorBallLimsup (n : ℕ) (r : ℕ → ℝ) :
    MeasurableSet (interiorBallLimsup n r) := by
  rw [interiorBallLimsup_def, limsup_eq_iInf_iSup_of_nat]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ Metric.isOpen_ball.measurableSet

private lemma volume_unitCube_eq_one (n : ℕ) :
    volume (Set.Icc (0 : Fin n → ℝ) 1) = 1 := by
  rw [Real.volume_Icc_pi]; simp

private lemma volume_Icc_inter_eq_one_of_diff_eq_zero {n : ℕ} {L : Set (Fin n → ℝ)}
    (hL : MeasurableSet L) (hdiff : volume (Set.Icc (0 : Fin n → ℝ) 1 \ L) = 0) :
    volume (Set.Icc (0 : Fin n → ℝ) 1 ∩ L) = 1 := by
  have hadd := measure_inter_add_sdiff (μ := volume) (s := Set.Icc (0 : Fin n → ℝ) 1) hL
  rwa [hdiff, add_zero, volume_unitCube_eq_one] at hadd

private lemma volumeReal_univ_pi {n : ℕ} (s : Fin n → Set ℝ) :
    volume.real (Set.univ.pi s) = ∏ i : Fin n, volume.real (s i) := by
  rw [measureReal_def, MeasureTheory.volume_pi_pi, ENNReal.toReal_prod]; rfl

private lemma sum_filter_lt_swap {P : Finset ℕ} (g : ℕ → ℕ → ℝ) :
    ∑ p ∈ P, ∑ p' ∈ P.filter (p < ·), g p p' =
      ∑ p' ∈ P, ∑ p ∈ P.filter (· < p'), g p p' := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ ↦ ⟨x.2, x.1⟩) (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ ?_)
    (fun y hy ↦ ⟨⟨y.2, y.1⟩, ?_, rfl⟩) fun _ _ ↦ rfl
  · simp only [Finset.mem_sigma, Finset.mem_filter] at hx ⊢; exact ⟨hx.2.1, hx.1, hx.2.2⟩
  · rcases x₁ with ⟨a₁, b₁⟩; rcases x₂ with ⟨a₂, b₂⟩
    simp only [Sigma.mk.injEq, heq_eq_eq] at h; exact Sigma.ext h.2 (heq_of_eq h.1)
  · simp only [Finset.mem_sigma, Finset.mem_filter] at hy ⊢; exact ⟨hy.2.1, hy.1, hy.2.2⟩

private lemma double_sum_split_lt {P : Finset ℕ} {g : ℕ → ℕ → ℝ}
    (hsym : ∀ a b, g a b = g b a) :
    ∑ p ∈ P, ∑ p' ∈ P, g p p' =
      (∑ p ∈ P, g p p) + 2 * ∑ p ∈ P, ∑ p' ∈ P.filter (p < ·), g p p' := by
  have hrow : ∀ p ∈ P, ∑ p' ∈ P, g p p' =
      g p p + ∑ p' ∈ P.filter (p < ·), g p p' + ∑ p' ∈ P.filter (· < p), g p p' := by
    intro p hp
    rw [← Finset.sum_erase_add _ _ hp]
    have herase : P.erase p = P.filter (p < ·) ∪ P.filter (· < p) := by
      ext p'; by_cases hp' : p' ∈ P <;> simp [hp']; omega
    rw [herase, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ Nat.lt_asymm h1 h2)]
    ring
  have h3 : ∑ x ∈ P, ∑ p' ∈ P.filter (· < x), g x p' =
      ∑ p ∈ P, ∑ p' ∈ P.filter (p < ·), g p p' := by
    calc ∑ x ∈ P, ∑ p' ∈ P.filter (· < x), g x p'
        = ∑ x ∈ P, ∑ p' ∈ P.filter (· < x), g p' x :=
            Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun p' _ ↦ hsym x p'
      _ = ∑ p ∈ P, ∑ p' ∈ P.filter (p < ·), g p p' :=
            (sum_filter_lt_swap (P := P) g).symm
  rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, Finset.sum_add_distrib, h3]
  ring

private lemma volume_openCube_inter_interiorBallLimsup_eq_one {n : ℕ} (hn : 1 ≤ n) {r' : ℕ → ℝ}
    (hr'_nonneg : ∀ q, 1 ≤ q → 0 ≤ r' q)
    (hr'_lt_half : ∀ q, 1 ≤ q → r' q < 1 / (2 * (q : ℝ)))
    (hr'_anti : ∀ ⦃q₁ q₂ : ℕ⦄, 1 ≤ q₁ → q₁ ≤ q₂ → r' q₂ ≤ r' q₁)
    (hdiv' : ¬ Summable (fun q : ℕ ↦ (q : ℝ) ^ n * (r' q) ^ n))
    (hIcc_diff_Ioo :
      volume (Set.Icc (0 : Fin n → ℝ) 1 \ Set.univ.pi (fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1)) = 0)
    (hW_pos :
      volume (Set.univ.pi (fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1) ∩ interiorBallLimsup n r') ≠ 0) :
    volume (Set.univ.pi (fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1) ∩ interiorBallLimsup n r') = 1 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have : IsUnifLocDoublingMeasure (volume : Measure (Fin n → ℝ)) := inferInstance
  let cubeOpen : Set (Fin n → ℝ) := Set.univ.pi (fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1)
  let W : Set (Fin n → ℝ) := cubeOpen ∩ interiorBallLimsup n r'
  obtain ⟨d, hdW, hd_dens⟩ : ∃ d, d ∈ W ∧ ∀ {ι : Type} {l : Filter ι} (w : ι → Fin n → ℝ)
      (δ : ι → ℝ), Tendsto δ l (𝓝[>] 0) → (∀ᶠ j in l, d ∈ Metric.closedBall (w j) (2 * δ j)) →
        Tendsto (fun j ↦ volume (W ∩ Metric.closedBall (w j) (δ j)) /
          volume (Metric.closedBall (w j) (δ j))) l (𝓝 1) :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hW_pos
      (IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div volume W 2)
  have hd_ioo : ∀ i : Fin n, d i ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦ hdW.1 i trivial
  let u_s : ℕ → Fin n → ℤ := fun s i ↦ ⌊((2 ^ s : ℕ) : ℝ) * d i⌋
  let w_s : ℕ → Fin n → ℝ := fun s i ↦ ((u_s s i : ℝ) + 1 / 2) / ((2 ^ s : ℕ) : ℝ)
  let δ_s : ℕ → ℝ := fun s ↦ 1 / (2 * ((2 ^ s : ℕ) : ℝ))
  have hδ_pos : ∀ s : ℕ, 0 < δ_s s := fun _ ↦ by positivity
  have hδ_tend : Tendsto δ_s Filter.atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hδ_pos⟩
    have hpow_atTop : Tendsto (fun s : ℕ ↦ ((2 ^ s : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
      simpa using tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ)) (by norm_num)
    have hinv_tend : Tendsto (fun s : ℕ ↦ ((2 ^ s : ℕ) : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hpow_atTop
    simpa [δ_s, one_div, mul_comm] using hinv_tend.mul_const (2⁻¹ : ℝ)
  have hd_in_ball : ∀ s : ℕ, d ∈ Metric.closedBall (w_s s) (δ_s s) := fun s ↦ by
    rw [Metric.mem_closedBall, dist_pi_le_iff (hδ_pos s).le]
    intro i
    have h2sR : (0 : ℝ) < ((2 ^ s : ℕ) : ℝ) := by positivity
    have hfl := Int.floor_le (((2 ^ s : ℕ) : ℝ) * d i)
    have hlt := Int.lt_floor_add_one (((2 ^ s : ℕ) : ℝ) * d i)
    rw [Real.dist_eq, abs_le]
    dsimp [w_s, δ_s, u_s]
    constructor
    · rw [le_sub_iff_add_le]
      calc -(1 / (2 * ((2 ^ s : ℕ) : ℝ))) +
            ((⌊((2 ^ s : ℕ) : ℝ) * d i⌋ : ℝ) + 1 / 2) / ((2 ^ s : ℕ) : ℝ)
          = (2 * (⌊((2 ^ s : ℕ) : ℝ) * d i⌋ : ℝ)) / (2 * ((2 ^ s : ℕ) : ℝ)) := by
              field_simp [h2sR.ne']; ring
        _ ≤ (2 * (((2 ^ s : ℕ) : ℝ) * d i)) / (2 * ((2 ^ s : ℕ) : ℝ)) :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = d i := by field_simp [h2sR.ne']
    · rw [sub_le_iff_le_add]
      calc d i = (2 * (((2 ^ s : ℕ) : ℝ) * d i)) / (2 * ((2 ^ s : ℕ) : ℝ)) := by
              field_simp [h2sR.ne']
        _ ≤ (2 * ((⌊((2 ^ s : ℕ) : ℝ) * d i⌋ : ℝ) + 1)) / (2 * ((2 ^ s : ℕ) : ℝ)) :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = 1 / (2 * ((2 ^ s : ℕ) : ℝ)) +
              ((⌊((2 ^ s : ℕ) : ℝ) * d i⌋ : ℝ) + 1 / 2) / ((2 ^ s : ℕ) : ℝ) := by
              field_simp [h2sR.ne']; ring
  have hd_in_2ball : ∀ s : ℕ, d ∈ Metric.closedBall (w_s s) (2 * δ_s s) := fun s ↦
    Metric.closedBall_subset_closedBall (by linarith [hδ_pos s]) (hd_in_ball s)
  have hdens_s := hd_dens w_s δ_s hδ_tend (Filter.Eventually.of_forall hd_in_2ball)
  have hu_bounds : ∀ᶠ s : ℕ in Filter.atTop, ∀ i : Fin n, 0 ≤ u_s s i ∧ u_s s i < (2 ^ s : ℤ) := by
    rw [Filter.eventually_all]; intro i
    have h1 : Tendsto (fun s : ℕ ↦ 1 / ((2 ^ s : ℕ) : ℝ)) Filter.atTop (𝓝 0) := by
      have hpow_atTop : Tendsto (fun s : ℕ ↦ ((2 ^ s : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
        simpa using tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ)) (by norm_num)
      have hinv_tend : Tendsto (fun s : ℕ ↦ ((2 ^ s : ℕ) : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hpow_atTop
      simpa [one_div] using hinv_tend
    filter_upwards [h1.eventually (gt_mem_nhds (sub_pos.mpr (hd_ioo i).2))] with s hs
    have h2sR : (0 : ℝ) < ((2 ^ s : ℕ) : ℝ) := by positivity
    refine ⟨Int.floor_nonneg.mpr (mul_nonneg h2sR.le (hd_ioo i).1.le), ?_⟩
    rw [Int.floor_lt]
    have hlt1 : ((2 ^ s : ℕ) : ℝ) * d i < ((2 ^ s : ℕ) : ℝ) := by
      have hmul : ((2 ^ s : ℕ) : ℝ) * (1 - d i) > 1 := by
        rw [div_lt_iff₀ h2sR] at hs; linarith
      nlinarith
    exact_mod_cast hlt1
  refine le_antisymm ((measure_mono Set.inter_subset_left).trans_eq <| by
    rw [Real.volume_pi_Ioo]; simp) ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have h1_sub : (1 : ℝ≥0∞) - ENNReal.ofReal ε < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨s, hs_u, hs_dens⟩ :=
    (hu_bounds.and (hdens_s.eventually (lt_mem_nhds h1_sub))).exists
  have h2sR : (0 : ℝ) < ((2 ^ s : ℕ) : ℝ) := by positivity
  let D_s : Set (Fin n → ℝ) := Set.univ.pi fun i : Fin n ↦
    Set.Ioo ((u_s s i : ℝ) / ((2 ^ s : ℕ) : ℝ)) (((u_s s i : ℝ) + 1) / ((2 ^ s : ℕ) : ℝ))
  have hDs_sub_B : D_s ⊆ Metric.closedBall (w_s s) (δ_s s) := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_pi_le_iff (hδ_pos s).le]; intro i
    have hxi := hx i trivial
    simp only [Set.mem_Ioo] at hxi
    rw [Real.dist_eq, abs_le]; dsimp [w_s, δ_s]
    constructor
    · rw [le_sub_iff_add_le]
      have h1 : (u_s s i : ℝ) / ((2 ^ s : ℕ) : ℝ) =
          (2 * (u_s s i : ℝ)) / (2 * ((2 ^ s : ℕ) : ℝ)) := by field_simp [h2sR.ne']
      have h2 : -(1 / (2 * ((2 ^ s : ℕ) : ℝ))) +
            ((u_s s i : ℝ) + 1 / 2) / ((2 ^ s : ℕ) : ℝ) =
          (2 * (u_s s i : ℝ)) / (2 * ((2 ^ s : ℕ) : ℝ)) := by field_simp [h2sR.ne']; ring
      rw [h1] at hxi; rw [h2]; exact hxi.1.le
    · rw [sub_le_iff_le_add]
      have h1 : ((u_s s i : ℝ) + 1) / ((2 ^ s : ℕ) : ℝ) =
          (2 * (u_s s i : ℝ) + 2) / (2 * ((2 ^ s : ℕ) : ℝ)) := by field_simp [h2sR.ne']
      have h2 : 1 / (2 * ((2 ^ s : ℕ) : ℝ)) +
            ((u_s s i : ℝ) + 1 / 2) / ((2 ^ s : ℕ) : ℝ) =
          (2 * (u_s s i : ℝ) + 2) / (2 * ((2 ^ s : ℕ) : ℝ)) := by field_simp [h2sR.ne']; ring
      rw [h1] at hxi; rw [h2]; exact hxi.2.le
  have hvol_B : volume (Metric.closedBall (w_s s) (δ_s s)) =
      ENNReal.ofReal ((1 / ((2 ^ s : ℕ) : ℝ)) ^ n) := by
    rw [Real.volume_pi_closedBall (w_s s) (hδ_pos s).le, Fintype.card_fin]
    congr 1; dsimp [δ_s]; field_simp [h2sR.ne']
  have hvol_Ds : volume D_s = ENNReal.ofReal ((1 / ((2 ^ s : ℕ) : ℝ)) ^ n) := by
    rw [Real.volume_pi_Ioo]
    have hlen : ∀ i : Fin n,
        ENNReal.ofReal (((u_s s i : ℝ) + 1) / ((2 ^ s : ℕ) : ℝ) -
          (u_s s i : ℝ) / ((2 ^ s : ℕ) : ℝ)) = ENNReal.ofReal (1 / ((2 ^ s : ℕ) : ℝ)) := fun i ↦ by
      congr 1; field_simp [h2sR.ne']; ring
    simp_rw [hlen, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (div_nonneg zero_le_one h2sR.le)]
  have hB_diff_Ds : volume (Metric.closedBall (w_s s) (δ_s s) \ D_s) = 0 := by
    have hDs_meas : MeasurableSet D_s :=
      MeasurableSet.univ_pi fun _ ↦ isOpen_Ioo.measurableSet
    have hadd := measure_inter_add_sdiff (μ := volume) (Metric.closedBall (w_s s) (δ_s s)) hDs_meas
    rw [Set.inter_eq_right.mpr hDs_sub_B, hvol_Ds, hvol_B] at hadd
    exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp (by rw [add_zero]; exact hadd)
  have hW_Ds_eq : volume (W ∩ D_s) = volume (W ∩ Metric.closedBall (w_s s) (δ_s s)) := by
    refine le_antisymm (measure_mono (Set.inter_subset_inter_right W hDs_sub_B)) ?_
    have hcov : W ∩ Metric.closedBall (w_s s) (δ_s s) ⊆
        (W ∩ D_s) ∪ (Metric.closedBall (w_s s) (δ_s s) \ D_s) := fun x ⟨hxW, hxB⟩ ↦ by
      by_cases hxD : x ∈ D_s <;> [exact Or.inl ⟨hxW, hxD⟩; exact Or.inr ⟨hxB, hxD⟩]
    exact (measure_mono hcov).trans ((measure_union_le _ _).trans (by rw [hB_diff_Ds, add_zero]))
  let Φ : (Fin n → ℝ) → (Fin n → ℝ) := fun x i ↦ ((2 ^ s : ℕ) : ℝ) * x i - (u_s s i : ℝ)
  have hΦ_meas : Measurable Φ :=
    Measurable.of_eval fun i ↦ (measurable_const.mul (measurable_pi_apply i)).sub
      measurable_const
  have hΦ_inj : Function.Injective Φ := by
    intro x y hxy; ext i
    have hi := congrFun hxy i; dsimp [Φ] at hi
    exact mul_left_cancel₀ h2sR.ne' (sub_left_inj.mp hi)
  have hΦ_sub_Ioo : Φ '' (W ∩ D_s) ⊆ cubeOpen := by
    rintro y ⟨x, ⟨_, hxD⟩, rfl⟩ i _
    refine ⟨?_, ?_⟩
    · have hxi := (hxD i trivial).1
      rw [div_lt_iff₀ h2sR] at hxi; dsimp [Φ]; linarith
    · have hxi := (hxD i trivial).2
      rw [lt_div_iff₀ h2sR] at hxi; dsimp [Φ]; linarith
  have hr'_pos : ∀ q, 1 ≤ q → 0 < r' q := by
    intro q hq
    by_contra hle; push Not at hle
    have h0 : r' q = 0 := le_antisymm hle (hr'_nonneg q hq)
    refine hdiv' ((summable_nat_add_iff q).mp ?_)
    have hzero_fn : (fun k : ℕ ↦ ((k + q : ℕ) : ℝ) ^ n * (r' (k + q)) ^ n) = fun _ ↦ 0 := by
      ext k
      have hkm : r' (k + q) = 0 :=
        le_antisymm ((hr'_anti hq (Nat.le_add_left q k)).trans_eq h0)
          (hr'_nonneg _ (hq.trans (Nat.le_add_left q k)))
      simp [hkm, show n ≠ 0 by omega]
    rw [hzero_fn]
    exact summable_zero
  have hΦ_sub_scaled : Φ '' (W ∩ D_s) ⊆
      interiorBallLimsup n (fun q ↦ ((2 ^ s : ℕ) : ℝ) * r' q) := by
    rintro y ⟨x, ⟨hxW, hxD⟩, rfl⟩
    have hy_ioo : Φ x ∈ cubeOpen := hΦ_sub_Ioo ⟨x, ⟨hxW, hxD⟩, rfl⟩
    let δ_min : ℝ :=
      Finset.univ.inf' Finset.univ_nonempty (fun i : Fin n ↦ min (Φ x i) (1 - Φ x i))
    have hδ_min_pos : 0 < δ_min :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
        lt_min (hy_ioo i trivial).1 (sub_pos.mpr (hy_ioo i trivial).2)
    have hscaled_tend :
        Tendsto (fun q : ℕ ↦ ((2 ^ s : ℕ) : ℝ) * r' q) Filter.atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero' (g := fun q : ℕ ↦ ((2 ^ s : ℕ) : ℝ) * (1 / (2 * (q : ℝ))))
          (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_)
      · filter_upwards [Filter.eventually_ge_atTop 1] with q hq1
        rw [Real.norm_of_nonneg (mul_nonneg h2sR.le (hr'_nonneg q hq1))]
        exact mul_le_mul_of_nonneg_left (hr'_lt_half q hq1).le h2sR.le
      · have h1 : Tendsto (fun q : ℕ ↦ 1 / (2 * (q : ℝ))) Filter.atTop (𝓝 0) := by
          have h2 : Tendsto (fun q : ℕ ↦ (2 * (q : ℝ))⁻¹) Filter.atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.const_mul_atTop (zero_lt_two (α := ℝ)))
          simpa only [one_div] using h2
        simpa using h1.const_mul ((2 ^ s : ℕ) : ℝ)
    have hx_lim := mem_interiorBallLimsup_iff.mp hxW.2
    rw [mem_interiorBallLimsup_iff]
    have hcomb := hx_lim.and_eventually
      ((Filter.eventually_ge_atTop 3).and (hscaled_tend.eventually (gt_mem_nhds hδ_min_pos)))
    refine hcomb.mono fun q ⟨⟨p, hp, hball⟩, hq3, hlt_δ⟩ ↦ ?_
    have hqR : (0 : ℝ) < (q : ℝ) := by positivity
    let p' : Fin n → ℤ := fun i ↦ ((2 ^ s : ℕ) : ℤ) * p i - (q : ℤ) * u_s s i
    have hdist_p' : ∀ i : Fin n,
        |Φ x i - (p' i : ℝ) / (q : ℝ)| < ((2 ^ s : ℕ) : ℝ) * r' q := fun i ↦ by
      have hxi : |x i - (p i : ℝ) / (q : ℝ)| < r' q := by
        simpa [Real.dist_eq] using (dist_pi_lt_iff (hr'_pos q (by omega))).mp hball i
      have hid : Φ x i - (p' i : ℝ) / (q : ℝ) =
          ((2 ^ s : ℕ) : ℝ) * (x i - (p i : ℝ) / (q : ℝ)) := by
        dsimp [Φ, p']; push_cast; field_simp [hqR.ne']; ring
      rw [hid, abs_mul, abs_of_pos h2sR]
      exact mul_lt_mul_of_pos_left hxi h2sR
    refine ⟨p', fun i ↦ ?_, ?_⟩
    · have hδ_i : δ_min ≤ min (Φ x i) (1 - Φ x i) :=
        Finset.inf'_le (fun j : Fin n ↦ min (Φ x j) (1 - Φ x j)) (Finset.mem_univ i)
      have hlo_real : (0 : ℝ) < (p' i : ℝ) / (q : ℝ) := by
        have := (abs_lt.mp (hdist_p' i)).2
        linarith [le_min_iff.mp hδ_i]
      have hhi_real : (p' i : ℝ) / (q : ℝ) < 1 := by
        have := (abs_lt.mp (hdist_p' i)).1
        linarith [le_min_iff.mp hδ_i]
      rw [div_pos_iff_of_pos_right hqR] at hlo_real
      rw [div_lt_one hqR] at hhi_real
      have hp_gt0 : (0 : ℤ) < p' i := by exact_mod_cast hlo_real
      have hp_ltq : p' i < (q : ℤ) := by exact_mod_cast hhi_real
      exact ⟨by omega, by omega⟩
    · rw [Metric.mem_ball, dist_pi_lt_iff (mul_pos h2sR (hr'_pos q (by omega)))]
      exact fun i ↦ by simpa [Real.dist_eq] using hdist_p' i
  let e_coord : Fin n → (ℝ ≃ᵐ ℝ) := fun i ↦
    ((Homeomorph.mulLeft₀ (((2 ^ s : ℕ) : ℝ)) h2sR.ne').trans
      (Homeomorph.addRight (-(u_s s i : ℝ)))).toMeasurableEquiv
  let e_pi : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) := MeasurableEquiv.piCongrRight e_coord
  have he_pi_apply : ∀ x : Fin n → ℝ, e_pi x = Φ x := fun x ↦ by
    ext i
    simp [e_pi, MeasurableEquiv.piCongrRight, e_coord, Φ, sub_eq_add_neg]
  have hmap_coord_Ioc : ∀ (i : Fin n) (a b : ℝ),
      (volume : Measure ℝ).map (e_coord i).symm (Set.Ioc a b) =
        (ENNReal.ofReal (((2 ^ s : ℕ) : ℝ)) • (volume : Measure ℝ)) (Set.Ioc a b) := fun i a b ↦ by
    rw [MeasurableEquiv.map_apply, smul_apply, smul_eq_mul, Real.volume_Ioc]
    have hpre : (e_coord i).symm ⁻¹' Set.Ioc a b =
        Set.Ioc (((2 ^ s : ℕ) : ℝ) * a - (u_s s i : ℝ))
          (((2 ^ s : ℕ) : ℝ) * b - (u_s s i : ℝ)) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_Ioc]
      have hy_eq : ((2 ^ s : ℕ) : ℝ) * (e_coord i).symm y - (u_s s i : ℝ) = y := by
        have h1 : e_coord i ((e_coord i).symm y) = y := (e_coord i).apply_symm_apply y
        simp only [e_coord, Homeomorph.toMeasurableEquiv_coe, Homeomorph.trans_apply] at h1
        change ((2 ^ s : ℕ) : ℝ) * (e_coord i).symm y + -(u_s s i : ℝ) = y at h1
        linarith
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by nlinarith, by nlinarith⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by nlinarith, by nlinarith⟩
    rw [hpre, Real.volume_Ioc, ← ENNReal.ofReal_mul h2sR.le]
    congr 1; ring
  have hmap_coord : ∀ i : Fin n,
      (volume : Measure ℝ).map (e_coord i).symm =
        ENNReal.ofReal (((2 ^ s : ℕ) : ℝ)) • (volume : Measure ℝ) := fun i ↦ by
    refine Measure.ext_of_Ioc' _ _ (fun a b _ ↦ ?_) (fun a b _ ↦ hmap_coord_Ioc i a b)
    rw [hmap_coord_Ioc i a b, smul_apply]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_Ioc_lt_top.ne
  have hmap_pi : (volume : Measure (Fin n → ℝ)).map e_pi.symm =
      ENNReal.ofReal (((2 ^ s : ℕ) : ℝ) ^ n) • (volume : Measure (Fin n → ℝ)) := by
    have hcs_eq : ENNReal.ofReal (((2 ^ s : ℕ) : ℝ)) • (volume : Measure ℝ) =
        Real.toNNReal (((2 ^ s : ℕ) : ℝ)) • (volume : Measure ℝ) := by
      ext S _
      simp [MeasureTheory.Measure.nnreal_smul_coe_apply, ENNReal.ofReal]
    have hsf : ∀ _ : Fin n,
        SigmaFinite (ENNReal.ofReal (((2 ^ s : ℕ) : ℝ)) • (volume : Measure ℝ)) :=
      fun _ ↦ by rw [hcs_eq]; infer_instance
    have hsmul_pi : ENNReal.ofReal (((2 ^ s : ℕ) : ℝ) ^ n) • (volume : Measure (Fin n → ℝ)) =
        Measure.pi (fun _ : Fin n ↦ ENNReal.ofReal (((2 ^ s : ℕ) : ℝ)) • (volume : Measure ℝ)) := by
      symm; refine @Measure.pi_eq _ _ _ _ _ hsf _ fun A _ ↦ ?_
      rw [smul_apply, smul_eq_mul, MeasureTheory.volume_pi_pi]
      simp only [smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow h2sR.le]
    rw [hsmul_pi]; symm
    refine @Measure.pi_eq _ _ _ _ _ hsf _ fun A _ ↦ ?_
    rw [MeasurableEquiv.map_apply]
    have hpre : e_pi.symm ⁻¹' (Set.univ.pi A) =
        Set.univ.pi fun i : Fin n ↦ (e_coord i).symm ⁻¹' (A i) := by
      ext y; exact Iff.rfl
    rw [hpre, MeasureTheory.volume_pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← MeasurableEquiv.map_apply, hmap_coord i]
  have hvol_Φ : volume (Φ '' (W ∩ D_s)) =
      ENNReal.ofReal (((2 ^ s : ℕ) : ℝ) ^ n) * volume (W ∩ D_s) := by
    have himg : Φ '' (W ∩ D_s) = e_pi.symm ⁻¹' (W ∩ D_s) := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy, ← he_pi_apply, e_pi.symm_apply_apply]; exact hx,
        fun hy ↦ ⟨e_pi.symm y, hy, by rw [← he_pi_apply, MeasurableEquiv.apply_symm_apply]⟩⟩
    rw [himg, ← MeasurableEquiv.map_apply, hmap_pi, smul_apply, smul_eq_mul]
  let QType := Σ q : {q : ℕ // 3 ≤ q}, {p : Fin n → ℤ // ∀ i, 1 ≤ p i ∧ p i ≤ (q.1 : ℤ) - 1}
  have hQ_inf : Infinite QType := by
    refine Infinite.of_injective
      (fun m : ℕ ↦
        (⟨⟨m + 3, by omega⟩, ⟨fun _ ↦ 1, fun _ ↦ ⟨le_rfl, by push_cast; omega⟩⟩⟩ : QType)) ?_
    intro m₁ m₂ h
    have h1 := congrArg (fun z : QType ↦ z.1.1) h
    dsimp at h1; omega
  let e_idx : ℕ ≃ QType := (Classical.choice (nonempty_denumerable QType)).eqv.symm
  have hq_bddAbove : ∀ M : ℕ, BddAbove (e_idx ⁻¹' {z : QType | z.1.1 < M}) := fun M ↦ by
    let S_fin : Set QType := {z : QType | z.1.1 < M}
    have hS_fin : S_fin.Finite := by
      let f_emb : S_fin → Fin M × (Fin n → Fin M) := fun z ↦
        (⟨z.1.1.1, z.2⟩, fun i ↦ ⟨(z.1.2.1 i).toNat, by
          have hb1 : 0 ≤ z.1.2.1 i := by linarith [(z.1.2.2 i).1]
          have hb2 := (z.1.2.2 i).2; have hz2 : z.1.1.1 < M := z.2; omega⟩)
      refine Finite.of_injective f_emb fun z₁ z₂ heq ↦ ?_
      have hq_eq : z₁.1.1.1 = z₂.1.1.1 := congrArg (fun w ↦ w.1.1) heq
      have hp_eq : ∀ i, z₁.1.2.1 i = z₂.1.2.1 i := fun i ↦ by
        have hi := congrArg (fun w ↦ (w.2 i).1) heq
        dsimp only [f_emb] at hi
        have hb1 : 0 ≤ z₁.1.2.1 i := by linarith [(z₁.1.2.2 i).1]
        have hb2 : 0 ≤ z₂.1.2.1 i := by linarith [(z₂.1.2.2 i).1]
        have h1 := Int.toNat_of_nonneg hb1
        have h2 := Int.toNat_of_nonneg hb2
        rw [← h1, ← h2, hi]
      apply Subtype.ext
      rcases z₁ with ⟨⟨⟨q₁, hq₁⟩, ⟨p₁, hp₁⟩⟩, hz₁⟩
      rcases z₂ with ⟨⟨⟨q₂, hq₂⟩, ⟨p₂, hp₂⟩⟩, hz₂⟩
      dsimp at hq_eq hp_eq; subst hq_eq
      have hp_fun : p₁ = p₂ := funext hp_eq; subst hp_fun; rfl
    exact (hS_fin.preimage e_idx.injective.injOn).bddAbove
  let q_seq : ℕ → ℕ := fun k ↦ (e_idx k).1.1
  let p_seq : ℕ → Fin n → ℤ := fun k ↦ (e_idx k).2.1
  let c_seq : ℕ → Fin n → ℝ := fun k i ↦ (p_seq k i : ℝ) / (q_seq k : ℝ)
  let R_seq : ℕ → ℝ := fun k ↦ ((2 ^ s : ℕ) : ℝ) * r' (q_seq k)
  have hq_ge3 : ∀ k, 3 ≤ q_seq k := fun k ↦ (e_idx k).1.2
  have hp_bounds : ∀ k i, 1 ≤ p_seq k i ∧ p_seq k i ≤ (q_seq k : ℤ) - 1 :=
    fun k i ↦ (e_idx k).2.2 i
  have hc_mem : ∀ k, c_seq k ∈ prodSet (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) := fun k ↦ by
    rw [prodSet_unitInterval_eq]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have hqR : (0 : ℝ) < (q_seq k : ℝ) := by have := hq_ge3 k; positivity
      have hp1 : (1 : ℝ) ≤ (p_seq k i : ℝ) := by exact_mod_cast (hp_bounds k i).1
      exact div_nonneg (by linarith) hqR.le
    · have hqR : (0 : ℝ) < (q_seq k : ℝ) := by have := hq_ge3 k; positivity
      have hpq : (p_seq k i : ℝ) ≤ (q_seq k : ℝ) := by
        have := (hp_bounds k i).2; exact_mod_cast (by omega : p_seq k i ≤ (q_seq k : ℤ))
      exact (div_le_one hqR).mpr hpq
  have hq_tend : Tendsto q_seq Filter.atTop Filter.atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    obtain ⟨K, hK⟩ := hq_bddAbove M
    refine ⟨K + 1, fun k hk ↦ ?_⟩
    by_contra hlt; push Not at hlt
    have hk_mem : k ∈ e_idx ⁻¹' {z : QType | z.1.1 < M} := hlt
    have := hK hk_mem
    omega
  have hR_pos : ∀ k, 0 < R_seq k := fun k ↦
    mul_pos h2sR (hr'_pos (q_seq k) (by have := hq_ge3 k; omega))
  have hR_tend : Tendsto R_seq Filter.atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ (hR_pos k).le)
      (fun k ↦ mul_le_mul_of_nonneg_left
        (hr'_lt_half (q_seq k) (by have := hq_ge3 k; omega)).le h2sR.le) ?_
    have h1 : Tendsto (fun k : ℕ ↦ (2 * (q_seq k : ℝ))⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.comp hq_tend).const_mul_atTop (zero_lt_two (α := ℝ)))
    simpa [one_div] using h1.const_mul ((2 ^ s : ℕ) : ℝ)
  let μ_cube := prodMeasure (fun _ : Fin n ↦ (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
  have hcassels_eq : μ_cube (Filter.limsup
      (fun k ↦ Metric.ball (c_seq k) (R_seq k)) Filter.atTop) =
      μ_cube (Filter.limsup (fun k ↦ Metric.ball (c_seq k) (r' (q_seq k))) Filter.atTop) := by
    refine measure_limsup_ball_eq (fun _ ↦ isAhlforsProbFactor_unitInterval) hc_mem hR_pos hR_tend
      (fun _ ↦ Metric.isOpen_ball.measurableSet) (fun k ↦ Metric.ball_subset_ball ?_)
      ⟨(1 / (2 * ((2 ^ s : ℕ) : ℝ))) ^ n, by positivity, fun k ↦ ?_⟩
    · have h1 : (1 : ℝ) ≤ ((2 ^ s : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      exact le_mul_of_one_le_left (hr'_pos (q_seq k) (by have := hq_ge3 k; omega)).le h1
    · have hpi_ball : ∀ (c : Fin n → ℝ) {ρ : ℝ} (hρ : 0 < ρ),
          μ_cube (Metric.ball c ρ) =
            ∏ i : Fin n, ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
              (Metric.ball (c i) ρ) := fun c {ρ} hρ ↦ by
        have hball_pi : Metric.ball c ρ = Set.univ.pi fun i : Fin n ↦ Metric.ball (c i) ρ := by
          ext z; simp [Metric.mem_ball, dist_pi_lt_iff hρ]
        dsimp [μ_cube]; rw [prodMeasure_def, hball_pi, Measure.pi_pi]
      have hpow_prod : ENNReal.ofReal (1 / (2 * ((2 ^ s : ℕ) : ℝ))) ^ n =
          ∏ _ : Fin n, ENNReal.ofReal (1 / (2 * ((2 ^ s : ℕ) : ℝ))) := by
        simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hpi_ball (c_seq k) (hR_pos k),
        hpi_ball (c_seq k) (hr'_pos (q_seq k) (by have := hq_ge3 k; omega)),
        ENNReal.ofReal_pow (by positivity : 0 ≤ 1 / (2 * ((2 ^ s : ℕ) : ℝ))),
        hpow_prod, ← Finset.prod_mul_distrib]
      gcongr with i
      have hr'k_pos : 0 < r' (q_seq k) := hr'_pos (q_seq k) (by have := hq_ge3 k; omega)
      have hr'k_lt : r' (q_seq k) < 1 / 2 := by
        refine (hr'_lt_half (q_seq k) (by have := hq_ge3 k; omega)).trans_le ?_
        have hq3 : (3 : ℝ) ≤ (q_seq k : ℝ) := by exact_mod_cast hq_ge3 k
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      have hci : c_seq k i ∈ Set.Icc (0 : ℝ) 1 := by
        have := hc_mem k; rw [prodSet_unitInterval_eq] at this; exact ⟨this.1 i, this.2 i⟩
      have hub_i : ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
          (Metric.ball (c_seq k i) (R_seq k)) ≤ ENNReal.ofReal (2 * R_seq k) := by
        rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet]
        exact (measure_mono Set.inter_subset_left).trans_eq (Real.volume_ball (c_seq k i)
            (R_seq k))
      have hlb_i : ENNReal.ofReal (r' (q_seq k)) ≤
          ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
            (Metric.ball (c_seq k i) (r' (q_seq k))) := by
        rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet]
        by_cases hhalf : c_seq k i ≤ 1 / 2
        · have hsub : Set.Ico (c_seq k i) (c_seq k i + r' (q_seq k)) ⊆
              Metric.ball (c_seq k i) (r' (q_seq k)) ∩ Set.Icc (0 : ℝ) 1 := by
            intro t ⟨ht1, ht2⟩
            refine ⟨Metric.mem_ball.mpr ?_, ⟨hci.1.trans ht1, by linarith⟩⟩
            rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
          refine le_trans ?_ (measure_mono hsub)
          rw [Real.volume_Ico]; simp
        · push Not at hhalf
          have hsub : Set.Ioc (c_seq k i - r' (q_seq k)) (c_seq k i) ⊆
              Metric.ball (c_seq k i) (r' (q_seq k)) ∩ Set.Icc (0 : ℝ) 1 := by
            intro t ⟨ht1, ht2⟩
            refine ⟨Metric.mem_ball.mpr ?_, ⟨by linarith, ht2.trans hci.2⟩⟩
            rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
          refine le_trans ?_ (measure_mono hsub)
          rw [Real.volume_Ioc]; simp
      calc ENNReal.ofReal (1 / (2 * ((2 ^ s : ℕ) : ℝ))) *
            ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
              (Metric.ball (c_seq k i) (R_seq k))
          ≤ ENNReal.ofReal (1 / (2 * ((2 ^ s : ℕ) : ℝ))) * ENNReal.ofReal (2 * R_seq k) :=
            mul_le_mul_of_nonneg_left hub_i zero_le
        _ = ENNReal.ofReal (r' (q_seq k)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; dsimp [R_seq]; field_simp [h2sR.ne']
        _ ≤ ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
              (Metric.ball (c_seq k i) (r' (q_seq k))) := hlb_i
  have hlim_B : Filter.limsup (fun k ↦ Metric.ball (c_seq k) (R_seq k)) Filter.atTop =
      interiorBallLimsup n (fun q ↦ ((2 ^ s : ℕ) : ℝ) * r' q) := by
    ext y
    rw [Filter.mem_limsup_iff_frequently_mem, mem_interiorBallLimsup_iff]
    constructor
    · intro hfreq
      rw [Filter.frequently_atTop] at hfreq ⊢
      intro N
      obtain ⟨K, hK⟩ := hq_bddAbove N
      obtain ⟨k, hkK, hyk⟩ := hfreq (K + 1)
      refine ⟨q_seq k, ?_, p_seq k, hp_bounds k, hyk⟩
      by_contra hlt; push Not at hlt
      have := hK (show k ∈ e_idx ⁻¹' {z : QType | z.1.1 < N} from hlt)
      omega
    · intro hfreq
      rw [Filter.frequently_atTop] at hfreq ⊢
      intro K
      let M : ℕ := (Finset.Icc 0 K).sup q_seq + 3
      obtain ⟨q, hqM, p, hp, hyq⟩ := hfreq M
      have hq3 : 3 ≤ q := by omega
      let z : QType := ⟨⟨q, hq3⟩, ⟨p, hp⟩⟩
      refine ⟨e_idx.symm z, ?_, ?_⟩
      · by_contra hle; push Not at hle
        have hmem : e_idx.symm z ∈ Finset.Icc 0 K := Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
        have hq_le : q_seq (e_idx.symm z) ≤ (Finset.Icc 0 K).sup q_seq := Finset.le_sup hmem
        have hq_eq : q_seq (e_idx.symm z) = q := by simp [q_seq, z]
        omega
      · dsimp [c_seq, R_seq, p_seq, q_seq]; rw [e_idx.apply_symm_apply]; exact hyq
  have hlim_U : Filter.limsup (fun k ↦ Metric.ball (c_seq k) (r' (q_seq k))) Filter.atTop =
      interiorBallLimsup n r' := by
    ext y
    rw [Filter.mem_limsup_iff_frequently_mem, mem_interiorBallLimsup_iff]
    constructor
    · intro hfreq
      rw [Filter.frequently_atTop] at hfreq ⊢
      intro N
      obtain ⟨K, hK⟩ := hq_bddAbove N
      obtain ⟨k, hkK, hyk⟩ := hfreq (K + 1)
      refine ⟨q_seq k, ?_, p_seq k, hp_bounds k, hyk⟩
      by_contra hlt; push Not at hlt
      have := hK (show k ∈ e_idx ⁻¹' {z : QType | z.1.1 < N} from hlt)
      omega
    · intro hfreq
      rw [Filter.frequently_atTop] at hfreq ⊢
      intro K
      let M : ℕ := (Finset.Icc 0 K).sup q_seq + 3
      obtain ⟨q, hqM, p, hp, hyq⟩ := hfreq M
      have hq3 : 3 ≤ q := by omega
      let z : QType := ⟨⟨q, hq3⟩, ⟨p, hp⟩⟩
      refine ⟨e_idx.symm z, ?_, ?_⟩
      · by_contra hle; push Not at hle
        have hmem : e_idx.symm z ∈ Finset.Icc 0 K := Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
        have hq_le : q_seq (e_idx.symm z) ≤ (Finset.Icc 0 K).sup q_seq := Finset.le_sup hmem
        have hq_eq : q_seq (e_idx.symm z) = q := by simp [q_seq, z]
        omega
      · dsimp [c_seq, p_seq, q_seq]; rw [e_idx.apply_symm_apply]; exact hyq
  have hcube_sub : cubeOpen ⊆ Set.Icc (0 : Fin n → ℝ) 1 := fun x hx ↦
    ⟨fun i ↦ (hx i trivial).1.le, fun i ↦ (hx i trivial).2.le⟩
  have hvol_scaled_eq : volume (Set.Icc (0 : Fin n → ℝ) 1 ∩
      interiorBallLimsup n (fun q ↦ ((2 ^ s : ℕ) : ℝ) * r' q)) = volume W := by
    have h1 : μ_cube (Filter.limsup (fun k ↦ Metric.ball (c_seq k) (R_seq k)) Filter.atTop) =
        volume (Set.Icc (0 : Fin n → ℝ) 1 ∩
          interiorBallLimsup n (fun q ↦ ((2 ^ s : ℕ) : ℝ) * r' q)) := by
      dsimp [μ_cube]
      rw [prodMeasure_unitInterval_eq, hlim_B,
        Measure.restrict_apply (measurableSet_interiorBallLimsup n _), Set.inter_comm]
    have h2 : μ_cube (Filter.limsup (fun k ↦ Metric.ball (c_seq k) (r' (q_seq k))) Filter.atTop) =
        volume (Set.Icc (0 : Fin n → ℝ) 1 ∩ interiorBallLimsup n r') := by
      dsimp [μ_cube]
      rw [prodMeasure_unitInterval_eq, hlim_U,
        Measure.restrict_apply (measurableSet_interiorBallLimsup n _), Set.inter_comm]
    have hW_cube : volume (Set.Icc (0 : Fin n → ℝ) 1 ∩ interiorBallLimsup n r') = volume W := by
      refine le_antisymm ?_ (measure_mono (Set.inter_subset_inter_left _ hcube_sub))
      have hcov : Set.Icc (0 : Fin n → ℝ) 1 ∩ interiorBallLimsup n r' ⊆
          W ∪ (Set.Icc (0 : Fin n → ℝ) 1 \ cubeOpen) := by
        intro z ⟨hz_icc, hz_in⟩
        by_cases hz_ioo : z ∈ cubeOpen
        · exact Or.inl ⟨hz_ioo, hz_in⟩
        · exact Or.inr ⟨hz_icc, hz_ioo⟩
      exact (measure_mono hcov).trans ((measure_union_le _ _).trans (by rw [hIcc_diff_Ioo,
          add_zero]))
    rw [← h1, hcassels_eq, h2, hW_cube]
  have hΦ_le_W : volume (Φ '' (W ∩ D_s)) ≤ volume W := by
    refine (measure_mono (Set.subset_inter (hΦ_sub_Ioo.trans hcube_sub)
      hΦ_sub_scaled)).trans_eq hvol_scaled_eq
  have hdens_mul : 1 - ENNReal.ofReal ε ≤ volume (Φ '' (W ∩ D_s)) := by
    rw [hvol_Φ, hW_Ds_eq]
    have hdiv_lt := hs_dens
    rw [hvol_B, ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.mpr (by
        positivity)).ne')
      (Or.inl ENNReal.ofReal_ne_top)] at hdiv_lt
    have hprod_one : ENNReal.ofReal (((2 ^ s : ℕ) : ℝ) ^ n) *
        ENNReal.ofReal ((1 / ((2 ^ s : ℕ) : ℝ)) ^ n) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, mul_one_div_cancel h2sR.ne',
        one_pow, ENNReal.ofReal_one]
    calc 1 - ENNReal.ofReal ε
        = (1 - ENNReal.ofReal ε) * 1 := (mul_one _).symm
      _ = (1 - ENNReal.ofReal ε) *
            (ENNReal.ofReal (((2 ^ s : ℕ) : ℝ) ^ n) *
              ENNReal.ofReal ((1 / ((2 ^ s : ℕ) : ℝ)) ^ n)) := by rw [hprod_one]
      _ = ENNReal.ofReal (((2 ^ s : ℕ) : ℝ) ^ n) *
            ((1 - ENNReal.ofReal ε) * ENNReal.ofReal ((1 / ((2 ^ s : ℕ) : ℝ)) ^ n)) := by ring
      _ ≤ ENNReal.ofReal (((2 ^ s : ℕ) : ℝ) ^ n) *
            volume (W ∩ Metric.closedBall (w_s s) (δ_s s)) :=
          mul_le_mul_of_nonneg_left hdiv_lt.le (by positivity)
  by_cases hε_le1 : ENNReal.ofReal ↑ε ≤ 1
  · have h2 := add_le_add_right (hdens_mul.trans hΦ_le_W) (ENNReal.ofReal ↑ε)
    rwa [add_tsub_cancel_of_le hε_le1, add_comm, ENNReal.ofReal_coe_nnreal] at h2
  · push Not at hε_le1
    rw [ENNReal.ofReal_coe_nnreal] at hε_le1
    exact le_add_left hε_le1.le

/-- **Simultaneous Khintchine full-measure theorem with interior numerators (difference form)**:
for `1 ≤ n` and any sequence `r : ℕ → ℝ` that is nonnegative and antitone on `[1, ∞)` with
`∑ q ^ n * r(q) ^ n = ∞`, the complement in `[0, 1]^n` of
`Papers.arxiv_2502_09807.interiorBallLimsup n r` has Lebesgue measure `0`. -/
theorem volume_Icc_diff_interiorBallLimsup_eq_zero {n : ℕ} (hn : 1 ≤ n) {r : ℕ → ℝ}
    (hr_nonneg : ∀ q, 1 ≤ q → 0 ≤ r q)
    (hr_anti : ∀ ⦃q₁ q₂ : ℕ⦄, 1 ≤ q₁ → q₁ ≤ q₂ → r q₂ ≤ r q₁)
    (hdiv : ¬ Summable (fun q : ℕ ↦ (q : ℝ) ^ n * (r q) ^ n)) :
    volume (Set.Icc (0 : Fin n → ℝ) 1 \ interiorBallLimsup n r) = 0 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let r' : ℕ → ℝ := fun q ↦ min (r q) (1 / (3 * (q : ℝ)))
  have hr'_nonneg : ∀ q, 1 ≤ q → 0 ≤ r' q := fun q hq ↦
    le_min (hr_nonneg q hq) (by positivity)
  have hr'_le_r : ∀ q, 1 ≤ q → r' q ≤ r q := fun q _ ↦ min_le_left _ _
  have hr'_lt_half : ∀ q, 1 ≤ q → r' q < 1 / (2 * (q : ℝ)) := fun q hq ↦ by
    have hqR : (0 : ℝ) < (q : ℝ) := by positivity
    refine (min_le_right _ _).trans_lt ?_
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  have hr'_anti : ∀ ⦃q₁ q₂ : ℕ⦄, 1 ≤ q₁ → q₁ ≤ q₂ → r' q₂ ≤ r' q₁ := fun q₁ q₂ h1 h12 ↦ by
    have hq₁R : (0 : ℝ) < (q₁ : ℝ) := by positivity
    exact min_le_min (hr_anti h1 h12)
      (div_le_div_of_nonneg_left zero_le_one (by positivity) (by gcongr))
  have hdiv' : ¬ Summable (fun q : ℕ ↦ (q : ℝ) ^ n * (r' q) ^ n) := by
    intro hsum'
    by_cases hev_le : ∃ Q₀ : ℕ, ∀ q ≥ Q₀, r q ≤ 1 / (3 * (q : ℝ))
    · obtain ⟨Q₀, hQ₀⟩ := hev_le
      refine hdiv ((summable_nat_add_iff (max Q₀ 1)).mp ?_)
      refine ((summable_nat_add_iff (max Q₀ 1)).mpr hsum').congr fun k ↦ ?_
      have hk_ge : max Q₀ 1 ≤ k + max Q₀ 1 := Nat.le_add_left _ _
      have heq_r : r' (k + max Q₀ 1) = r (k + max Q₀ 1) :=
        min_eq_left (hQ₀ _ ((le_max_left Q₀ 1).trans hk_ge))
      simp [heq_r]
    · push Not at hev_le
      let S : ℝ := ∑' q : ℕ, (q : ℝ) ^ n * (r' q) ^ n
      let N : ℕ := Nat.ceil ((S + 1) * (6 : ℝ) ^ n) + 1
      obtain ⟨q, hq_ge, hq_gt⟩ := hev_le (2 * N + 2)
      let I : Finset ℕ := Finset.Icc ((q + 1) / 2) q
      have hsum_le : ∑ m ∈ I, (m : ℝ) ^ n * (r' m) ^ n ≤ S :=
        hsum'.sum_le_tsum I fun m _ ↦ by
          rcases eq_or_ne m 0 with rfl | hm0
          · have hn0 : n ≠ 0 := by omega
            simp [hn0]
          · exact mul_nonneg (by positivity) (pow_nonneg (hr'_nonneg m (by omega)) n)
      have hterm_ge : ∀ m ∈ I, (1 / 6 : ℝ) ^ n ≤ (m : ℝ) ^ n * (r' m) ^ n := fun m hm ↦ by
        simp only [I, Finset.mem_Icc] at hm
        have hm1 : 1 ≤ m := by omega
        have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
        have hm_ge : (q : ℝ) / 2 ≤ (m : ℝ) := by
          have hnat : q ≤ 2 * m := by omega
          have hcast : (q : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hnat
          linarith
        have hr'm_ge : 1 / (3 * (q : ℝ)) ≤ r' m := by
          refine le_min (hq_gt.le.trans (hr_anti hm1 hm.2)) ?_
          have hmq : (m : ℝ) ≤ (q : ℝ) := by exact_mod_cast hm.2
          exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by gcongr)
        calc (1 / 6 : ℝ) ^ n = ((q : ℝ) / 2 * (1 / (3 * (q : ℝ)))) ^ n := by
              congr 1; field_simp [hqR.ne']; ring
          _ = ((q : ℝ) / 2) ^ n * (1 / (3 * (q : ℝ))) ^ n := mul_pow _ _ n
          _ ≤ (m : ℝ) ^ n * (r' m) ^ n :=
              mul_le_mul (pow_le_pow_left₀ (by positivity) hm_ge n)
                (pow_le_pow_left₀ (by positivity) hr'm_ge n) (by positivity) (by positivity)
      have hcard_ge : (N : ℝ) ≤ (I.card : ℝ) := by
        have hcard_nat : N ≤ I.card := by simp [I]; omega
        exact_mod_cast hcard_nat
      have hbig : S + 1 ≤ ∑ m ∈ I, (m : ℝ) ^ n * (r' m) ^ n := by
        calc S + 1 = ((S + 1) * (6 : ℝ) ^ n) * (1 / 6 : ℝ) ^ n := by
              rw [one_div, inv_pow, mul_inv_cancel_right₀ (by positivity)]
          _ ≤ (N : ℝ) * (1 / 6 : ℝ) ^ n := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              dsimp only [N]
              exact (Nat.le_ceil _).trans
                (by exact_mod_cast Nat.le_succ (Nat.ceil ((S + 1) * (6 : ℝ) ^ n)))
          _ ≤ (I.card : ℝ) * (1 / 6 : ℝ) ^ n :=
              mul_le_mul_of_nonneg_right hcard_ge (by positivity)
          _ = ∑ _m ∈ I, (1 / 6 : ℝ) ^ n := by simp
          _ ≤ ∑ m ∈ I, (m : ℝ) ^ n * (r' m) ^ n := Finset.sum_le_sum hterm_ge
      linarith
  have hsub_r : interiorBallLimsup n r' ⊆ interiorBallLimsup n r := fun x hx ↦ by
    rw [mem_interiorBallLimsup_iff] at hx ⊢
    refine (hx.and_eventually (Filter.eventually_ge_atTop 1)).mono fun q ⟨⟨p, hp, hball⟩, hq1⟩ ↦
      ⟨p, hp, Metric.ball_subset_ball (hr'_le_r q hq1) hball⟩
  suffices hzero' : volume (Set.Icc (0 : Fin n → ℝ) 1 \ interiorBallLimsup n r') = 0 from
    measure_mono_null (Set.sdiff_subset_sdiff_right hsub_r) hzero'
  clear hr_nonneg hr_anti hdiv hsub_r
  have hr'_pow_nn : ∀ q, 1 ≤ q → 0 ≤ (r' q) ^ n := fun q hq ↦
    pow_nonneg (hr'_nonneg q hq) n
  let E : ℕ → Set (Fin n → ℝ) := fun q ↦
    if 3 ≤ q ∧ 0 < r' q then Set.univ.pi fun _ : Fin n ↦ coprimeUnion1D q (r' q) else ∅
  have hE_meas : ∀ q, MeasurableSet (E q) := fun q ↦ by
    dsimp only [E]; split_ifs
    · exact MeasurableSet.univ_pi fun _ ↦ measurableSet_coprimeUnion1D q (r' q)
    · exact MeasurableSet.empty
  have hE_sub_Icc : ∀ q, E q ⊆ Set.Icc (0 : Fin n → ℝ) 1 := fun q x hx ↦ by
    dsimp only [E] at hx; split_ifs at hx with hq
    · have hsub := coprimeUnion1D_subset_Ioo hq.1 (hr'_lt_half q (by omega))
      exact ⟨fun i ↦ (hsub (hx i trivial)).1.le, fun i ↦ (hsub (hx i trivial)).2.le⟩
    · cases hx
  have hE_sub_level : ∀ q, E q ⊆ ⋃ (p : Fin n → ℤ) (_ : ∀ i, 1 ≤ p i ∧ p i ≤ (q : ℤ) - 1),
      Metric.ball (fun i ↦ (p i : ℝ) / (q : ℝ)) (r' q) := fun q x hx ↦ by
    dsimp only [E] at hx; split_ifs at hx with hq
    · have hcoord : ∀ i : Fin n, ∃ k : ℤ,
          (1 ≤ k ∧ k ≤ (q : ℤ) - 1) ∧ |x i - (k : ℝ) / (q : ℝ)| < r' q := fun i ↦ by
        have hxi := hx i trivial
        rw [mem_coprimeUnion1D_iff] at hxi
        obtain ⟨k, ⟨hk1, hkq, _⟩, hdist⟩ := hxi; exact ⟨k, ⟨hk1, hkq⟩, hdist⟩
      choose p hp using hcoord
      refine mem_iUnion₂.mpr ⟨p, fun i ↦ (hp i).1, ?_⟩
      rw [Metric.mem_ball, dist_pi_lt_iff hq.2]
      exact fun i ↦ by simpa [Real.dist_eq] using (hp i).2
    · cases hx
  have hE_vol : ∀ q ≥ 3, volume.real (E q) = (2 : ℝ) ^ n * ((Nat.totient q : ℝ) * r' q) ^ n := by
    intro q hq3
    dsimp only [E]; split_ifs with hq
    · rw [volumeReal_univ_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        volumeReal_coprimeUnion1D hq.1 hq.2 (hr'_lt_half q (by omega))]
      rw [mul_comm (Nat.totient q : ℝ) (2 * r' q), show 2 * r' q * (Nat.totient q : ℝ) =
        2 * ((Nat.totient q : ℝ) * r' q) by ring, mul_pow]
    · have hr0 : r' q = 0 := le_antisymm (not_lt.mp (fun h ↦ hq ⟨hq3, h⟩)) (hr'_nonneg q (by omega))
      simp [hr0, show n ≠ 0 by omega]
  have hE_inter : ∀ {q q' : ℕ}, 3 ≤ q → q < q' →
      volume.real (E q ∩ E q') ≤ (8 : ℝ) ^ n * ((q : ℝ) * r' q) ^ n * ((q' : ℝ) * r' q') ^ n := by
    intro q q' hq3 hqq'
    have hnn_rhs : 0 ≤ (8 : ℝ) ^ n * ((q : ℝ) * r' q) ^ n * ((q' : ℝ) * r' q') ^ n := by
      rw [mul_pow, mul_pow]
      exact mul_nonneg (mul_nonneg (by positivity)
        (mul_nonneg (by positivity) (hr'_pow_nn q (by omega))))
        (mul_nonneg (by positivity) (hr'_pow_nn q' (by omega)))
    dsimp only [E]; split_ifs with hq hq'
    · rw [← Set.pi_inter_distrib, volumeReal_univ_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      calc (volume.real (coprimeUnion1D q (r' q) ∩ coprimeUnion1D q' (r' q'))) ^ n
          ≤ (8 * ((q : ℝ) * r' q) * ((q' : ℝ) * r' q')) ^ n :=
            pow_le_pow_left₀ measureReal_nonneg
              (volumeReal_coprimeUnion1D_inter_le hq.1 hqq' hq.2 hq'.2
                (hr'_anti (by omega) hqq'.le)) n
        _ = (8 : ℝ) ^ n * ((q : ℝ) * r' q) ^ n * ((q' : ℝ) * r' q') ^ n := by
            rw [mul_pow, mul_pow]
    · simpa using hnn_rhs
    · simpa using hnn_rhs
    · simpa using hnn_rhs
  let B : ℕ → Finset ℕ := fun m ↦ Finset.Ico (2 ^ m) (2 ^ (m + 1))
  let S_tot : ℕ → ℝ := fun m ↦ ∑ q ∈ B m, ((Nat.totient q : ℝ) * r' q) ^ n
  let S_full : ℕ → ℝ := fun m ↦ ∑ q ∈ B m, ((q : ℝ) * r' q) ^ n
  have hStot_nn : ∀ m, 0 ≤ S_tot m := fun m ↦
    Finset.sum_nonneg fun q hq ↦ by
      simp only [B, Finset.mem_Ico] at hq
      have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [mul_pow]; exact mul_nonneg (by positivity) (hr'_pow_nn q (by omega))
  have hSfull_nn : ∀ m, 0 ≤ S_full m := fun m ↦
    Finset.sum_nonneg fun q hq ↦ by
      simp only [B, Finset.mem_Ico] at hq
      have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [mul_pow]; exact mul_nonneg (by positivity) (hr'_pow_nn q (by omega))
  obtain ⟨M₀, hM₀3, htot_ge⟩ := dyadic_totient_sum_ge
  have hS_full_le_tot : ∀ m ≥ M₀, S_full (m + 1) ≤ 2 * (8 : ℝ) ^ n * S_tot m := by
    intro m hm
    have h2m_ge1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have h2m1_ge1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
    have hfull_ub : S_full (m + 1) ≤
        2 * (4 : ℝ) ^ n * ((2 ^ m : ℕ) : ℝ) ^ (n + 1) * (r' (2 ^ (m + 1))) ^ n := by
      have hterm : ∀ q ∈ B (m + 1),
          ((q : ℝ) * r' q) ^ n ≤ ((4 * ((2 ^ m : ℕ) : ℝ)) * r' (2 ^ (m + 1))) ^ n := fun q hq ↦ by
        simp only [B, Finset.mem_Ico] at hq
        have hq_le : (q : ℝ) ≤ 4 * ((2 ^ m : ℕ) : ℝ) := by
          have hq_nat : q ≤ 4 * 2 ^ m := by omega
          exact_mod_cast hq_nat
        exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg q) (hr'_nonneg q (by omega)))
          (mul_le_mul hq_le (hr'_anti h2m1_ge1 hq.1) (hr'_nonneg q (by omega)) (by positivity)) n
      calc S_full (m + 1) ≤ ∑ _q ∈ B (m + 1), ((4 * ((2 ^ m : ℕ) : ℝ)) * r' (2 ^ (m + 1))) ^ n :=
            Finset.sum_le_sum hterm
        _ = ((B (m + 1)).card : ℝ) * ((4 * ((2 ^ m : ℕ) : ℝ)) * r' (2 ^ (m + 1))) ^ n := by simp
        _ = (2 * ((2 ^ m : ℕ) : ℝ)) * ((4 : ℝ) ^ n * ((2 ^ m : ℕ) : ℝ) ^ n * (r' (2 ^ (m +
            1))) ^ n) := by
            have hcard : (B (m + 1)).card = 2 * 2 ^ m := by simp [B]; omega
            rw [show ((B (m + 1)).card : ℝ) = 2 * ((2 ^ m : ℕ) : ℝ) by exact_mod_cast hcard,
              mul_pow, mul_pow]
        _ = 2 * (4 : ℝ) ^ n * ((2 ^ m : ℕ) : ℝ) ^ (n + 1) * (r' (2 ^ (m + 1))) ^ n := by
            rw [pow_succ']; ring
    have htot_lb : (1 / 2 : ℝ) ^ n * ((2 ^ m : ℕ) : ℝ) ^ (n + 1) * (r' (2 ^ (m + 1))) ^ n ≤
        S_tot m := by
      have hstep1 : (r' (2 ^ (m + 1))) ^ n * ∑ q ∈ B m, (Nat.totient q : ℝ) ^ n ≤ S_tot m := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun q hq ↦ ?_
        simp only [B, Finset.mem_Ico] at hq
        rw [mul_comm, ← mul_pow]
        exact pow_le_pow_left₀
          (mul_nonneg (Nat.cast_nonneg _) (hr'_nonneg _ h2m1_ge1))
          (mul_le_mul_of_nonneg_left (hr'_anti (by omega) hq.2.le) (Nat.cast_nonneg _)) n
      have hcard_m : ((B m).card : ℝ) = ((2 ^ m : ℕ) : ℝ) := by
        have hc : (B m).card = 2 ^ m := by simp [B]; omega
        exact_mod_cast hc
      have h2mR_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
      have hpow_mean : ((∑ q ∈ B m, (Nat.totient q : ℝ)) / ((B m).card : ℝ)) ^ n ≤
          (∑ q ∈ B m, (Nat.totient q : ℝ) ^ n) / ((B m).card : ℝ) := by
        have hcard_ne : ((B m).card : ℝ) ≠ 0 := by rw [hcard_m]; exact h2mR_pos.ne'
        have hconv := (convexOn_pow n).map_sum_le (t := B m)
          (w := fun _ ↦ (1 / ((B m).card : ℝ))) (p := fun q ↦ (Nat.totient q : ℝ))
          (fun _ _ ↦ by positivity)
          (by simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_ne])
          (fun _ _ ↦ Nat.cast_nonneg _)
        simpa only [one_div, smul_eq_mul, ← div_eq_inv_mul, ← Finset.sum_div] using hconv
      have hsum_phi := htot_ge m hm
      have hmean_ge : (1 / 2 : ℝ) * ((2 ^ m : ℕ) : ℝ) ≤
          (∑ q ∈ B m, (Nat.totient q : ℝ)) / ((B m).card : ℝ) := by
        rw [hcard_m, le_div_iff₀ h2mR_pos]; linarith
      have hphi_pow : (1 / 2 : ℝ) ^ n * ((2 ^ m : ℕ) : ℝ) ^ (n + 1) ≤
          ∑ q ∈ B m, (Nat.totient q : ℝ) ^ n := by
        have h1 := (pow_le_pow_left₀ (by positivity) hmean_ge n).trans hpow_mean
        rw [hcard_m, le_div_iff₀ h2mR_pos, mul_pow] at h1
        calc (1 / 2 : ℝ) ^ n * ((2 ^ m : ℕ) : ℝ) ^ (n + 1)
            = ((1 / 2 : ℝ) ^ n * ((2 ^ m : ℕ) : ℝ) ^ n) *
                ((2 ^ m : ℕ) : ℝ) := by rw [pow_succ']; ring
          _ ≤ ∑ q ∈ B m, (Nat.totient q : ℝ) ^ n := h1
      calc (1 / 2 : ℝ) ^ n * ((2 ^ m : ℕ) : ℝ) ^ (n + 1) * (r' (2 ^ (m + 1))) ^ n
          = (r' (2 ^ (m + 1))) ^ n * ((1 / 2 : ℝ) ^ n * ((2 ^ m : ℕ) : ℝ) ^ (n + 1)) := by ring
        _ ≤ (r' (2 ^ (m + 1))) ^ n * ∑ q ∈ B m, (Nat.totient q : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left hphi_pow (hr'_pow_nn _ h2m1_ge1)
        _ ≤ S_tot m := hstep1
    calc S_full (m + 1) ≤ 2 * (4 : ℝ) ^ n * ((2 ^ m : ℕ) : ℝ) ^ (n + 1) * (r' (2 ^ (m + 1))) ^ n :=
          hfull_ub
      _ = 2 * (8 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n * ((2 ^ m : ℕ) : ℝ) ^ (n + 1) * (r' (2 ^ (m +
          1))) ^ n) := by
          rw [one_div, inv_pow, show (8 : ℝ) ^ n = (4 : ℝ) ^ n *
              (2 : ℝ) ^ n by rw [← mul_pow]; norm_num]
          field_simp
      _ ≤ 2 * (8 : ℝ) ^ n * S_tot m := mul_le_mul_of_nonneg_left htot_lb (by positivity)
  have hS_full_le_prev : ∀ m ≥ M₀ + 1, S_full m ≤ (16 : ℝ) ^ n * S_tot (m - 1) := by
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hk : M₀ ≤ k := by omega
    simp only [Nat.succ_sub_one]
    calc S_full (k + 1) ≤ 2 * (8 : ℝ) ^ n * S_tot k := hS_full_le_tot k hk
      _ ≤ (2 : ℝ) ^ n * (8 : ℝ) ^ n * S_tot k := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ?_ (by positivity)) (hStot_nn k)
          simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
      _ = (16 : ℝ) ^ n * S_tot k := by rw [← mul_pow]; norm_num
  have hS_tot_not_summable : ¬ Summable (fun m : ℕ ↦ S_tot (m + M₀)) := by
    intro hsum_tot
    have hsum_full1 : Summable (fun m : ℕ ↦ S_full (m + (M₀ + 1))) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ hSfull_nn _)
        (fun m ↦ ?_) (hsum_tot.mul_left ((16 : ℝ) ^ n))
      have h1 := hS_full_le_prev (m + (M₀ + 1)) (by omega)
      have hsub : m + (M₀ + 1) - 1 = m + M₀ := by omega
      rwa [hsub] at h1
    have hsum_full0 : Summable S_full :=
      (summable_nat_add_iff (M₀ + 1)).mp hsum_full1
    refine hdiv' ?_
    have hterm_nn : ∀ q : ℕ, 0 ≤ (q : ℝ) ^ n * (r' q) ^ n := fun q ↦ by
      rcases eq_or_ne q 0 with rfl | hq0
      · simp [show n ≠ 0 by omega]
      · exact mul_nonneg (by positivity) (pow_nonneg (hr'_nonneg q (by omega)) n)
    refine Summable.of_nonneg_of_le hterm_nn (fun q ↦ ?_)
      ((summable_nat_add_iff (f := fun q : ℕ ↦ (q : ℝ) ^ n * (r' q) ^ n) 1).mp ?_)
    · exact le_rfl
    · refine summable_of_sum_range_le (c := ∑' m : ℕ, S_full m) (fun k ↦ hterm_nn (k + 1)) ?_
      intro N
      have hsub_union : (Finset.range N).image (· + 1) ⊆
          (Finset.range (N + 1)).biUnion B := by
        intro q hq
        rw [Finset.mem_image] at hq
        obtain ⟨k, hkN, rfl⟩ := hq
        rw [Finset.mem_biUnion]
        refine ⟨Nat.log 2 (k + 1), Finset.mem_range.mpr ?_, ?_⟩
        · have hlog_le : Nat.log 2 (k + 1) ≤ k + 1 := Nat.log_le_self 2 (k + 1)
          rw [Finset.mem_range] at hkN; omega
        · simp only [B, Finset.mem_Ico]
          exact ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) (k + 1)⟩
      calc ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ n * (r' (k + 1)) ^ n
          = ∑ q ∈ (Finset.range N).image (fun k : ℕ ↦ k + 1), (q : ℝ) ^ n * (r' q) ^ n := by
              rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_right_cancel h)]
        _ ≤ ∑ q ∈ (Finset.range (N + 1)).biUnion B, (q : ℝ) ^ n * (r' q) ^ n :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_union fun _ _ _ ↦ hterm_nn _
        _ = ∑ m ∈ Finset.range (N + 1), S_full m := by
              rw [Finset.sum_biUnion]
              · refine Finset.sum_congr rfl fun m _ ↦ ?_
                simp only [S_full, mul_pow]
              · intro m₁ _ m₂ _ hne
                refine Finset.disjoint_left.mpr fun q hq1 hq2 ↦ hne ?_
                simp only [B, Finset.mem_Ico] at hq1 hq2
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · have hpow : 2 ^ (m₁ + 1) ≤ 2 ^ m₂ := Nat.pow_le_pow_right (by norm_num) hlt
                  omega
                · have hpow : 2 ^ (m₂ + 1) ≤ 2 ^ m₁ := Nat.pow_le_pow_right (by norm_num) hgt
                  omega
        _ ≤ ∑' m : ℕ, S_full m :=
              hsum_full0.sum_le_tsum _ fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
                simp only [mul_pow]; exact hterm_nn _
  let A_blk : ℕ → Set (Fin n → ℝ) := fun m ↦ ⋃ q ∈ B m, E q
  have hA_meas : ∀ m, MeasurableSet (A_blk m) := fun m ↦
    (B m).measurableSet_biUnion fun q _ ↦ hE_meas q
  have hA_sub_Icc : ∀ m, A_blk m ⊆ Set.Icc (0 : Fin n → ℝ) 1 := fun m ↦
    iUnion₂_subset fun q _ ↦ hE_sub_Icc q
  have hA_sub_level : ∀ m ≥ M₀ + 1, A_blk m ⊆
      ⋃ (q : ℕ) (_ : 2 ^ m ≤ q ∧ q < 2 ^ (m + 1)),
        ⋃ (p : Fin n → ℤ) (_ : ∀ i, 1 ≤ p i ∧ p i ≤ (q : ℤ) - 1),
          Metric.ball (fun i ↦ (p i : ℝ) / (q : ℝ)) (r' q) := fun m _ x hx ↦ by
    obtain ⟨q, hqB, hxq⟩ := mem_iUnion₂.mp hx
    simp only [B, Finset.mem_Ico] at hqB
    exact mem_iUnion₂.mpr ⟨q, hqB, hE_sub_level q hxq⟩
  let μ : Measure (Fin n → ℝ) := (volume : Measure (Fin n → ℝ)).restrict (Set.Icc 0 1)
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, volume_unitCube_eq_one]⟩
  have hμ_real_eq : ∀ s : Set (Fin n → ℝ), s ⊆ Set.Icc 0 1 → μ.real s = volume.real s :=
    fun s hs ↦ by
      rw [measureReal_def, Measure.restrict_apply' measurableSet_Icc,
        Set.inter_eq_self_of_subset_left hs, ← measureReal_def]
  let K₀ : ℝ := (2 : ℝ) ^ n + 8 * (8 : ℝ) ^ n * (256 : ℝ) ^ n
  have hK₀_pos : 0 < K₀ := by positivity
  let c_blk : ℝ := (4 : ℝ) ^ n / K₀
  have hc_blk_pos : 0 < c_blk := by positivity
  have hA_blk_lb : ∀ m ≥ M₀ + 1, S_tot (m - 1) < 2 * S_tot m →
      c_blk * min 1 (S_tot m) ≤ volume.real (A_blk m) := by
    intro m hm hgood
    have hStot_m1_nn : 0 ≤ S_tot (m - 1) := hStot_nn (m - 1)
    have hStot_pos : 0 < S_tot m := by linarith
    have hsum1_eq : ∑ q ∈ B m, volume.real (E q) = (2 : ℝ) ^ n * S_tot m := by
      have hq3 : ∀ q ∈ B m, 3 ≤ q := fun q hq ↦ by
        simp only [B, Finset.mem_Ico] at hq
        have h2m : 8 ≤ 2 ^ m := by
          calc 8 = 2 ^ 3 := by norm_num
            _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      rw [Finset.sum_congr rfl fun q hq ↦ hE_vol q (hq3 q hq), ← Finset.mul_sum]
    have hsum1_pos : 0 < ∑ q ∈ B m, volume.real (E q) := by rw [hsum1_eq]; positivity
    have hsum1_μ_pos : 0 < ∑ q ∈ B m, μ.real (E q) := by
      rwa [Finset.sum_congr rfl fun q _ ↦ hμ_real_eq _ (hE_sub_Icc q)]
    have hsum2_ub : ∑ q ∈ B m, ∑ q' ∈ B m, volume.real (E q ∩ E q') ≤
        (2 : ℝ) ^ n * S_tot m + 2 * ((8 : ℝ) ^ n * (S_full m) ^ 2) := by
      have hsp := double_sum_split_lt (P := B m) (g := fun q q' ↦ volume.real (E q ∩ E q'))
        fun a b ↦ by rw [Set.inter_comm]
      simp_rw [Set.inter_self] at hsp
      have hq3 : ∀ q ∈ B m, 3 ≤ q := fun q hq ↦ by
        simp only [B, Finset.mem_Ico] at hq
        have h2m : 8 ≤ 2 ^ m := by
          calc 8 = 2 ^ 3 := by norm_num
            _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hoff : ∑ q ∈ B m, ∑ q' ∈ (B m).filter (q < ·), volume.real (E q ∩ E q') ≤
          ∑ q ∈ B m, ∑ q' ∈ (B m).filter (q < ·),
            (8 : ℝ) ^ n * ((q : ℝ) * r' q) ^ n * ((q' : ℝ) * r' q') ^ n :=
        Finset.sum_le_sum fun q hq ↦ Finset.sum_le_sum fun q' hq' ↦
          hE_inter (hq3 q hq) (Finset.mem_filter.mp hq').2
      have hsub_all : ∑ q ∈ B m, ∑ q' ∈ (B m).filter (q < ·),
            (8 : ℝ) ^ n * ((q : ℝ) * r' q) ^ n * ((q' : ℝ) * r' q') ^ n ≤
          (8 : ℝ) ^ n * (S_full m) ^ 2 := by
        have hsq : (8 : ℝ) ^ n * (S_full m) ^ 2 =
            ∑ q ∈ B m, ∑ q' ∈ B m,
              (8 : ℝ) ^ n * ((q : ℝ) * r' q) ^ n * ((q' : ℝ) * r' q') ^ n := by
          dsimp [S_full]; rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsq]
        refine Finset.sum_le_sum fun q hq ↦ Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun q' hq' _ ↦ ?_
        simp only [B, Finset.mem_Ico] at hq hq'
        have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        rw [mul_pow, mul_pow]
        exact mul_nonneg (mul_nonneg (by positivity)
          (mul_nonneg (by positivity) (hr'_pow_nn q (by omega))))
          (mul_nonneg (by positivity) (hr'_pow_nn q' (by omega)))
      calc ∑ q ∈ B m, ∑ q' ∈ B m, volume.real (E q ∩ E q')
          = (∑ q ∈ B m, volume.real (E q)) +
              2 * ∑ q ∈ B m, ∑ q' ∈ (B m).filter (q < ·), volume.real (E q ∩ E q') := hsp
        _ ≤ (2 : ℝ) ^ n * S_tot m + 2 * ((8 : ℝ) ^ n * (S_full m) ^ 2) := by
              rw [hsum1_eq]; gcongr; exact hoff.trans hsub_all
    have hce := ProbabilityTheory.div_le_measureReal_biUnion_of_sum_pos
      μ (B m) E (fun q _ ↦ hE_meas q) hsum1_μ_pos
    rw [hμ_real_eq _ (hA_sub_Icc m)] at hce
    simp_rw [hμ_real_eq _ (hE_sub_Icc _), hμ_real_eq _ (Set.inter_subset_left.trans (hE_sub_Icc
        _))] at hce
    have hSfull_sq : (S_full m) ^ 2 ≤ 4 * (256 : ℝ) ^ n * (S_tot m) ^ 2 := by
      have h1 : S_full m ≤ 2 * (16 : ℝ) ^ n * S_tot m := by
        have hprev := hS_full_le_prev m hm
        nlinarith [show (0 : ℝ) ≤ (16 : ℝ) ^ n by positivity]
      have h2 : (S_full m) ^ 2 ≤ (2 * (16 : ℝ) ^ n * S_tot m) ^ 2 :=
        pow_le_pow_left₀ (hSfull_nn m) h1 2
      calc (S_full m) ^ 2 ≤ (2 * (16 : ℝ) ^ n * S_tot m) ^ 2 := h2
        _ = 4 * ((16 : ℝ) ^ 2) ^ n * (S_tot m) ^ 2 := by
            rw [mul_pow, mul_pow, ← pow_mul, mul_comm n 2, pow_mul]; ring
        _ = 4 * (256 : ℝ) ^ n * (S_tot m) ^ 2 := by norm_num
    have hnum_eq : (∑ q ∈ B m, volume.real (E q)) ^ 2 = (4 : ℝ) ^ n * (S_tot m) ^ 2 := by
      rw [hsum1_eq, mul_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
    have hden_pos : 0 < ∑ q ∈ B m, ∑ q' ∈ B m, volume.real (E q ∩ E q') := by
      refine hsum1_pos.trans_le (Finset.sum_le_sum fun q hq ↦ ?_)
      have hs := Finset.single_le_sum (f := fun q' ↦ volume.real (E q ∩ E q'))
        (fun _ _ ↦ measureReal_nonneg) hq
      rwa [Set.inter_self] at hs
    rcases le_or_gt 1 (S_tot m) with hge1 | hlt1
    · rw [min_eq_left hge1, mul_one]
      have hden_le : ∑ q ∈ B m, ∑ q' ∈ B m, volume.real (E q ∩ E q') ≤ K₀ * (S_tot m) ^ 2 := by
        have hS_le_sq : S_tot m ≤ (S_tot m) ^ 2 := by nlinarith
        have h2n_nn : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
        have h8n_nn : (0 : ℝ) ≤ (8 : ℝ) ^ n := by positivity
        dsimp [K₀]
        nlinarith [mul_le_mul_of_nonneg_left hS_le_sq h2n_nn,
          mul_le_mul_of_nonneg_left hSfull_sq h8n_nn]
      have hfrac : c_blk ≤ (4 : ℝ) ^ n * (S_tot m) ^ 2 /
          (∑ q ∈ B m, ∑ q' ∈ B m, volume.real (E q ∩ E q')) := by
        dsimp [c_blk]
        rw [div_le_div_iff₀ hK₀_pos hden_pos]
        calc (4 : ℝ) ^ n * ∑ q ∈ B m, ∑ q' ∈ B m, volume.real (E q ∩ E q')
            ≤ (4 : ℝ) ^ n * (K₀ * (S_tot m) ^ 2) :=
              mul_le_mul_of_nonneg_left hden_le (by positivity)
          _ = (4 : ℝ) ^ n * (S_tot m) ^ 2 * K₀ := by ring
      exact hfrac.trans (hnum_eq ▸ hce)
    · rw [min_eq_right hlt1.le]
      have hden_le : ∑ q ∈ B m, ∑ q' ∈ B m, volume.real (E q ∩ E q') ≤ K₀ * S_tot m := by
        have hsq_le_S : (S_tot m) ^ 2 ≤ S_tot m := by nlinarith
        have h8n_nn : (0 : ℝ) ≤ (8 : ℝ) ^ n := by positivity
        dsimp [K₀]
        nlinarith [mul_le_mul_of_nonneg_left hSfull_sq h8n_nn,
          mul_le_mul_of_nonneg_left hsq_le_S (show (0 : ℝ) ≤ 8 * (8 : ℝ) ^ n *
              (256 : ℝ) ^ n by positivity)]
      have hfrac : c_blk * S_tot m ≤ (4 : ℝ) ^ n * (S_tot m) ^ 2 /
          (∑ q ∈ B m, ∑ q' ∈ B m, volume.real (E q ∩ E q')) := by
        dsimp [c_blk]
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hK₀_pos hden_pos]
        calc (4 : ℝ) ^ n * S_tot m * ∑ q ∈ B m, ∑ q' ∈ B m, volume.real (E q ∩ E q')
            ≤ (4 : ℝ) ^ n * S_tot m * (K₀ * S_tot m) :=
              mul_le_mul_of_nonneg_left hden_le (by positivity)
          _ = (4 : ℝ) ^ n * (S_tot m) ^ 2 * K₀ := by ring
      exact hfrac.trans (hnum_eq ▸ hce)
  have hlimsupA_pos : 0 < volume (Filter.limsup A_blk Filter.atTop) := by
    by_cases hinf_ge1 : ∃ᶠ m : ℕ in Filter.atTop,
        M₀ + 1 ≤ m ∧ S_tot (m - 1) < 2 * S_tot m ∧ 1 ≤ S_tot m
    · have hfreq_vol : ∃ᶠ m : ℕ in Filter.atTop, ENNReal.ofReal c_blk ≤ volume (A_blk m) := by
        refine hinf_ge1.mono fun m ⟨hm, hgood, hge1⟩ ↦ ?_
        have hfin : volume (A_blk m) ≠ ⊤ :=
          ne_top_of_le_ne_top (by rw [volume_unitCube_eq_one]; exact ENNReal.one_ne_top)
            (measure_mono (hA_sub_Icc m))
        have hlb := hA_blk_lb m hm hgood
        rw [min_eq_left hge1, mul_one] at hlb
        rw [← ofReal_measureReal (h := hfin)]
        exact ENNReal.ofReal_le_ofReal hlb
      have htail : ∀ N : ℕ, ENNReal.ofReal c_blk ≤ volume (⋃ m ≥ N, A_blk m) := fun N ↦ by
        obtain ⟨m, hmN, hm_vol⟩ := Filter.frequently_atTop.mp hfreq_vol N
        exact hm_vol.trans (measure_mono (subset_iUnion₂_of_subset m hmN Subset.rfl))
      have hfin0 : volume (⋃ m ≥ 0, A_blk m) ≠ ⊤ :=
        ne_top_of_le_ne_top (by rw [volume_unitCube_eq_one]; exact ENNReal.one_ne_top)
          (measure_mono (iUnion₂_subset fun m _ ↦ hA_sub_Icc m))
      rw [Filter.limsup_eq_iInf_iSup_of_nat]
      simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion]
      have hanti : Antitone (fun N : ℕ ↦ ⋃ m ≥ N, A_blk m) := fun _ _ hNM ↦
        iUnion₂_mono' fun m hm ↦ ⟨m, hNM.trans hm, Subset.rfl⟩
      rw [Antitone.measure_iInter hanti
        (fun N ↦ (MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion
            fun _ ↦ hA_meas m).nullMeasurableSet)
        ⟨0, hfin0⟩]
      exact (ENNReal.ofReal_pos.mpr hc_blk_pos).trans_le (le_iInf htail)
    · rw [Filter.not_frequently] at hinf_ge1
      obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.mp hinf_ge1
      let N₂ : ℕ := max (M₀ + 1) M₂
      let C_cross : ℝ := 8 * (8 : ℝ) ^ n * (256 : ℝ) ^ n / c_blk ^ 2
      have hC_cross_pos : 0 < C_cross := by positivity
      have htail_ge : ∀ N ≥ N₂, 1 / (1 + C_cross) ≤ volume.real (⋃ m ≥ N, A_blk m) := by
        intro N hN
        have hN_ge1 : M₀ + 1 ≤ N := (le_max_left _ _).trans hN
        have hN_ge2 : M₂ ≤ N := (le_max_right _ _).trans hN
        let Good : ℕ → Finset ℕ := fun M ↦
          (Finset.Icc N M).filter (fun m ↦ S_tot (m - 1) < 2 * S_tot m)
        have hGood_unbdd : ∀ L : ℝ, ∃ M ≥ N, L ≤ ∑ m ∈ Good M, S_tot m := by
          intro L
          have hdiv_N : ¬ Summable (fun k : ℕ ↦ S_tot (k + N)) := fun hs ↦
            hS_tot_not_summable ((summable_nat_add_iff M₀).mpr ((summable_nat_add_iff N).mp hs))
          have hnn_N : ∀ k : ℕ, 0 ≤ S_tot (k + N) := fun k ↦ hStot_nn (k + N)
          have hunbdd := not_summable_iff_tendsto_nat_atTop_of_nonneg hnn_N |>.mp hdiv_N
          obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
            (hunbdd.eventually_ge_atTop (2 * max L 0 + S_tot (N - 1) + 1))
          let M : ℕ := N + K
          refine ⟨M, Nat.le_add_right N K, ?_⟩
          have hsum_Icc : ∑ m ∈ Finset.Icc N M, S_tot m =
              ∑ k ∈ Finset.range (K + 1), S_tot (k + N) := by
            refine Finset.sum_bij (fun m _ ↦ m - N) (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ h ↦ ?_)
              (fun k hk ↦ ⟨k + N, ?_, by omega⟩) (fun m hm ↦ ?_)
            · simp only [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
            · simp only [Finset.mem_Icc] at hm₁ hm₂; omega
            · rw [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
            · simp only [Finset.mem_Icc] at hm; congr 1; omega
          have hsplit_all : ∑ m ∈ Finset.Icc N M, S_tot m ≤
              (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc N M, S_tot (m - 1) + ∑ m ∈ Good M, S_tot m := by
            let Bad := (Finset.Icc N M).filter (fun m ↦ ¬ S_tot (m - 1) < 2 * S_tot m)
            have hpart : Finset.Icc N M = Good M ∪ Bad := by
              ext m; simp only [Good, Bad, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
              tauto
            have hdisj : Disjoint (Good M) Bad :=
              Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
            have hbad_le : ∑ m ∈ Bad, S_tot m ≤
                (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc N M, S_tot (m - 1) := by
              calc ∑ m ∈ Bad, S_tot m
                  ≤ ∑ m ∈ Bad, (1 / 2 : ℝ) * S_tot (m - 1) := by
                    refine Finset.sum_le_sum fun m hm ↦ ?_
                    have hnot := (Finset.mem_filter.mp hm).2
                    linarith
                _ ≤ ∑ m ∈ Finset.Icc N M, (1 / 2 : ℝ) * S_tot (m - 1) :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                      fun _ _ _ ↦ mul_nonneg (by positivity) (hStot_nn _)
                _ = (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc N M, S_tot (m - 1) :=
                    (Finset.mul_sum _ _ _).symm
            rw [hpart, Finset.sum_union hdisj, add_comm]
            rw [← hpart]
            exact add_le_add hbad_le le_rfl
          have hprev_sum : ∑ m ∈ Finset.Icc N M, S_tot (m - 1) ≤
              S_tot (N - 1) + ∑ m ∈ Finset.Icc N M, S_tot m := by
            have hsub : (Finset.Icc N M).image (· - 1) ⊆ insert (N - 1) (Finset.Icc N M) := by
              intro y hy
              rw [Finset.mem_image] at hy
              obtain ⟨m, hm, rfl⟩ := hy
              simp only [Finset.mem_Icc] at hm
              rcases eq_or_ne m N with rfl | hne
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            have hins_le : ∑ y ∈ insert (N - 1) (Finset.Icc N M), S_tot y ≤
                S_tot (N - 1) + ∑ m ∈ Finset.Icc N M, S_tot m := by
              by_cases hmem : N - 1 ∈ Finset.Icc N M
              · rw [Finset.insert_eq_of_mem hmem]; linarith [hStot_nn (N - 1)]
              · rw [Finset.sum_insert hmem]
            calc ∑ m ∈ Finset.Icc N M, S_tot (m - 1)
                = ∑ y ∈ (Finset.Icc N M).image (· - 1), S_tot y := by
                    rw [Finset.sum_image]
                    intro m₁ hm₁ m₂ hm₂ h
                    dsimp only at h
                    simp only [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂; have := hN_ge1; omega
              _ ≤ ∑ y ∈ insert (N - 1) (Finset.Icc N M), S_tot y :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hStot_nn _
              _ ≤ S_tot (N - 1) + ∑ m ∈ Finset.Icc N M, S_tot m := hins_le
          have hbigK := hK (K + 1) (Nat.le_succ K)
          linarith [le_max_left L 0]
        obtain ⟨M, hMN, hsum_M⟩ := hGood_unbdd (1 / c_blk)
        let P : Finset ℕ := Good M
        have hP_props : ∀ m ∈ P, M₀ + 1 ≤ m ∧ S_tot (m - 1) < 2 * S_tot m ∧
            0 < S_tot m ∧ S_tot m < 1 ∧ c_blk * S_tot m ≤ volume.real (A_blk m) := by
          intro m hm
          simp only [P, Good, Finset.mem_filter, Finset.mem_Icc] at hm
          have hm1 : M₀ + 1 ≤ m := hN_ge1.trans hm.1.1
          have hm2 : M₂ ≤ m := hN_ge2.trans hm.1.1
          have hStot_m1_nn : 0 ≤ S_tot (m - 1) := hStot_nn (m - 1)
          have hStot_pos : 0 < S_tot m := by linarith [hm.2]
          have hlt1 : S_tot m < 1 := by
            by_contra hge1; push Not at hge1
            exact hM₂ m hm2 ⟨hm1, hm.2, hge1⟩
          have hlb := hA_blk_lb m hm1 hm.2
          rw [min_eq_right hlt1.le] at hlb
          exact ⟨hm1, hm.2, hStot_pos, hlt1, hlb⟩
        have hsum1_pos : 0 < ∑ m ∈ P, μ.real (A_blk m) := by
          have hge1 : 1 ≤ ∑ m ∈ P, μ.real (A_blk m) := by
            calc (1 : ℝ) = c_blk * (1 / c_blk) := (mul_one_div_cancel hc_blk_pos.ne').symm
              _ ≤ c_blk * ∑ m ∈ P, S_tot m := mul_le_mul_of_nonneg_left hsum_M hc_blk_pos.le
              _ = ∑ m ∈ P, c_blk * S_tot m := Finset.mul_sum _ _ _
              _ ≤ ∑ m ∈ P, volume.real (A_blk m) :=
                  Finset.sum_le_sum fun m hm ↦ (hP_props m hm).2.2.2.2
              _ = ∑ m ∈ P, μ.real (A_blk m) :=
                  Finset.sum_congr rfl fun m _ ↦ (hμ_real_eq _ (hA_sub_Icc m)).symm
          linarith
        have hsum2_ub : ∑ m ∈ P, ∑ m' ∈ P, μ.real (A_blk m ∩ A_blk m') ≤
            (1 + C_cross) * (∑ m ∈ P, μ.real (A_blk m)) ^ 2 := by
          have hsp := double_sum_split_lt (P := P)
            (g := fun m m' ↦ μ.real (A_blk m ∩ A_blk m')) fun a b ↦ by rw [Set.inter_comm]
          simp_rw [Set.inter_self] at hsp
          have hdiag_le : ∑ m ∈ P, μ.real (A_blk m) ≤ (∑ m ∈ P, μ.real (A_blk m)) ^ 2 := by
            have hge1 : 1 ≤ ∑ m ∈ P, μ.real (A_blk m) := by
              calc (1 : ℝ) = c_blk * (1 / c_blk) := (mul_one_div_cancel hc_blk_pos.ne').symm
                _ ≤ c_blk * ∑ m ∈ P, S_tot m := mul_le_mul_of_nonneg_left hsum_M hc_blk_pos.le
                _ = ∑ m ∈ P, c_blk * S_tot m := Finset.mul_sum _ _ _
                _ ≤ ∑ m ∈ P, volume.real (A_blk m) :=
                    Finset.sum_le_sum fun m hm ↦ (hP_props m hm).2.2.2.2
                _ = ∑ m ∈ P, μ.real (A_blk m) :=
                    Finset.sum_congr rfl fun m _ ↦ (hμ_real_eq _ (hA_sub_Icc m)).symm
            nlinarith
          have hoff_pair : ∀ m ∈ P, ∀ m' ∈ P.filter (m < ·),
              μ.real (A_blk m ∩ A_blk m') ≤
                (C_cross / 2) * μ.real (A_blk m) * μ.real (A_blk m') := by
            intro m hm m' hm'
            have hmm' : m < m' := (Finset.mem_filter.mp hm').2
            have hm'_mem : m' ∈ P := (Finset.mem_filter.mp hm').1
            rw [hμ_real_eq _ (Set.inter_subset_left.trans (hA_sub_Icc m)),
              hμ_real_eq _ (hA_sub_Icc m), hμ_real_eq _ (hA_sub_Icc m')]
            have hinter_sub : A_blk m ∩ A_blk m' ⊆
                ⋃ q ∈ B m, ⋃ q' ∈ B m', (E q ∩ E q') := by
              intro x ⟨hx1, hx2⟩
              obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hx1
              obtain ⟨q', hq', hxq'⟩ := mem_iUnion₂.mp hx2
              exact mem_iUnion₂.mpr ⟨q, hq, mem_iUnion₂.mpr ⟨q', hq', ⟨hxq, hxq'⟩⟩⟩
            have hfin_tot : volume (⋃ q ∈ B m, ⋃ q' ∈ B m', (E q ∩ E q')) ≠ ⊤ :=
              ne_top_of_le_ne_top (by rw [volume_unitCube_eq_one]; exact ENNReal.one_ne_top)
                (measure_mono (iUnion₂_subset fun q _ ↦ iUnion₂_subset fun _ _ ↦
                  Set.inter_subset_left.trans (hE_sub_Icc q)))
            have hvol_le : volume.real (A_blk m ∩ A_blk m') ≤
                (8 : ℝ) ^ n * S_full m * S_full m' := by
              calc volume.real (A_blk m ∩ A_blk m')
                  ≤ volume.real (⋃ q ∈ B m, ⋃ q' ∈ B m', (E q ∩ E q')) :=
                    measureReal_mono hinter_sub hfin_tot
                _ ≤ ∑ q ∈ B m, ∑ q' ∈ B m', volume.real (E q ∩ E q') :=
                    (measureReal_biUnion_finset_le (B m) _).trans
                      (Finset.sum_le_sum fun q _ ↦ measureReal_biUnion_finset_le (B m') _)
                _ ≤ ∑ q ∈ B m, ∑ q' ∈ B m',
                      (8 : ℝ) ^ n * ((q : ℝ) * r' q) ^ n * ((q' : ℝ) * r' q') ^ n :=
                    Finset.sum_le_sum fun q hq ↦ Finset.sum_le_sum fun q' hq' ↦ by
                      simp only [B, Finset.mem_Ico] at hq hq'
                      have hm_ge4 : 4 ≤ m := by have := hM₀3; have := (hP_props m hm).1; omega
                      have hq3 : 3 ≤ q := by
                        have h2m : 8 ≤ 2 ^ m := by
                          calc 8 = 2 ^ 3 := by norm_num
                            _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
                        omega
                      have hqq' : q < q' := by
                        have hpow : 2 ^ (m + 1) ≤ 2 ^ m' := Nat.pow_le_pow_right (by norm_num) hmm'
                        omega
                      exact hE_inter hq3 hqq'
                _ = (8 : ℝ) ^ n * S_full m * S_full m' := by
                    dsimp [S_full]; rw [Finset.sum_comm, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun q' _ ↦ ?_
                    rw [Finset.mul_sum, Finset.sum_mul]
            have hSf_m : S_full m ≤ 2 * (16 : ℝ) ^ n * S_tot m := by
              have hp := hP_props m hm
              have h1 := hS_full_le_prev m hp.1
              have h2 : (16 : ℝ) ^ n * S_tot (m - 1) ≤ (16 : ℝ) ^ n * (2 * S_tot m) :=
                mul_le_mul_of_nonneg_left hp.2.1.le (by positivity)
              linarith
            have hSf_m' : S_full m' ≤ 2 * (16 : ℝ) ^ n * S_tot m' := by
              have hp := hP_props m' hm'_mem
              have h1 := hS_full_le_prev m' hp.1
              have h2 : (16 : ℝ) ^ n * S_tot (m' - 1) ≤ (16 : ℝ) ^ n * (2 * S_tot m') :=
                mul_le_mul_of_nonneg_left hp.2.1.le (by positivity)
              linarith
            have hSm_le : S_tot m ≤ volume.real (A_blk m) / c_blk :=
              (le_div_iff₀' hc_blk_pos).mpr (hP_props m hm).2.2.2.2
            have hSm'_le : S_tot m' ≤ volume.real (A_blk m') / c_blk :=
              (le_div_iff₀' hc_blk_pos).mpr (hP_props m' hm'_mem).2.2.2.2
            calc volume.real (A_blk m ∩ A_blk m')
                ≤ (8 : ℝ) ^ n * S_full m * S_full m' := hvol_le
              _ ≤ (8 : ℝ) ^ n * (2 * (16 : ℝ) ^ n * S_tot m) * (2 * (16 : ℝ) ^ n * S_tot m') := by
                  refine mul_le_mul (mul_le_mul_of_nonneg_left hSf_m (by positivity))
                    hSf_m' (hSfull_nn m') ?_
                  exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (hStot_nn m))
              _ = 4 * (8 : ℝ) ^ n * (256 : ℝ) ^ n * S_tot m * S_tot m' := by
                  have h256 : (16 : ℝ) ^ n * (16 : ℝ) ^ n = (256 : ℝ) ^ n := by
                    rw [← mul_pow]; norm_num
                  calc (8 : ℝ) ^ n * (2 * (16 : ℝ) ^ n * S_tot m) * (2 * (16 : ℝ) ^ n * S_tot m')
                      = 4 * (8 : ℝ) ^ n * ((16 : ℝ) ^ n * (16 : ℝ) ^ n) * S_tot m * S_tot m' := by
                          ring
                    _ = 4 * (8 : ℝ) ^ n * (256 : ℝ) ^ n * S_tot m * S_tot m' := by rw [h256]
              _ ≤ 4 * (8 : ℝ) ^ n * (256 : ℝ) ^ n *
                    (volume.real (A_blk m) / c_blk) * (volume.real (A_blk m') / c_blk) := by
                  refine mul_le_mul
                    (mul_le_mul_of_nonneg_left hSm_le (by positivity))
                    hSm'_le (hStot_nn m') ?_
                  exact mul_nonneg (by positivity) (div_nonneg measureReal_nonneg hc_blk_pos.le)
              _ = (C_cross / 2) * volume.real (A_blk m) * volume.real (A_blk m') := by
                  dsimp [C_cross]
                  field_simp [hc_blk_pos.ne']; ring
          have hoff_sum : 2 * ∑ m ∈ P, ∑ m' ∈ P.filter (m < ·), μ.real (A_blk m ∩ A_blk m') ≤
              C_cross * (∑ m ∈ P, μ.real (A_blk m)) ^ 2 := by
            have h1 : ∑ m ∈ P, ∑ m' ∈ P.filter (m < ·), μ.real (A_blk m ∩ A_blk m') ≤
                (C_cross / 2) * (∑ m ∈ P, μ.real (A_blk m)) ^ 2 := by
              calc ∑ m ∈ P, ∑ m' ∈ P.filter (m < ·), μ.real (A_blk m ∩ A_blk m')
                  ≤ ∑ m ∈ P, ∑ m' ∈ P.filter (m < ·),
                      (C_cross / 2) * μ.real (A_blk m) * μ.real (A_blk m') :=
                    Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum
                        fun m' hm' ↦ hoff_pair m hm m' hm'
                _ ≤ ∑ m ∈ P, ∑ m' ∈ P,
                      (C_cross / 2) * μ.real (A_blk m) * μ.real (A_blk m') :=
                    Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
                      (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
                _ = (C_cross / 2) * (∑ m ∈ P, μ.real (A_blk m)) ^ 2 := by
                    rw [sq, Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun i _ ↦ ?_
                    rw [Finset.sum_mul, Finset.mul_sum]
                    exact Finset.sum_congr rfl fun _ _ ↦ by ring
            linarith
          linarith
        have hce := ProbabilityTheory.div_le_measureReal_biUnion_of_sum_pos μ P A_blk
          (fun m _ ↦ hA_meas m) hsum1_pos
        have hden_pos : 0 < ∑ m ∈ P, ∑ m' ∈ P, μ.real (A_blk m ∩ A_blk m') := by
          refine hsum1_pos.trans_le (Finset.sum_le_sum fun m hm ↦ ?_)
          have hs := Finset.single_le_sum (f := fun m' ↦ μ.real (A_blk m ∩ A_blk m'))
            (fun _ _ ↦ measureReal_nonneg) hm
          rwa [Set.inter_self] at hs
        have hmono_tail : μ.real (⋃ m ∈ P, A_blk m) ≤ volume.real (⋃ m ≥ N, A_blk m) := by
          rw [← hμ_real_eq _ (iUnion₂_subset fun m _ ↦ hA_sub_Icc m)]
          exact measureReal_mono
            (iUnion₂_subset fun m hm ↦ subset_iUnion₂_of_subset m
              (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1 Subset.rfl)
            (measure_ne_top μ _)
        have hfrac : 1 / (1 + C_cross) ≤
            (∑ m ∈ P, μ.real (A_blk m)) ^ 2 /
              (∑ m ∈ P, ∑ m' ∈ P, μ.real (A_blk m ∩ A_blk m')) := by
          rw [div_le_div_iff₀ (by positivity) hden_pos]
          linarith
        exact hfrac.trans (hce.trans hmono_tail)
      have hfin0 : volume (⋃ m ≥ 0, A_blk m) ≠ ⊤ :=
        ne_top_of_le_ne_top (by rw [volume_unitCube_eq_one]; exact ENNReal.one_ne_top)
          (measure_mono (iUnion₂_subset fun m _ ↦ hA_sub_Icc m))
      rw [Filter.limsup_eq_iInf_iSup_of_nat]
      simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion]
      have hanti : Antitone (fun N : ℕ ↦ ⋃ m ≥ N, A_blk m) := fun _ _ hNM ↦
        iUnion₂_mono' fun m hm ↦ ⟨m, hNM.trans hm, Subset.rfl⟩
      have hfin_lim : volume (⋂ N : ℕ, ⋃ m ≥ N, A_blk m) ≠ ⊤ :=
        ne_top_of_le_ne_top hfin0 (measure_mono (iInter_subset _ 0))
      have henn_iInter : ENNReal.ofReal (1 / (1 + C_cross)) ≤
          volume (⋂ N : ℕ, ⋃ m ≥ N, A_blk m) := by
        have htend_meas :
            Tendsto (fun N : ℕ ↦ volume (⋃ m ≥ N, A_blk m)) Filter.atTop
              (𝓝 (volume (⋂ N : ℕ, ⋃ m ≥ N, A_blk m))) :=
          tendsto_measure_iInter_atTop
            (fun N ↦ (MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion
                fun _ ↦ hA_meas m).nullMeasurableSet)
            hanti ⟨0, hfin0⟩
        refine ge_of_tendsto htend_meas ?_
        filter_upwards [Filter.eventually_ge_atTop N₂] with N hN
        have hfinN : volume (⋃ m ≥ N, A_blk m) ≠ ⊤ :=
          ne_top_of_le_ne_top hfin0
            (measure_mono
              (iUnion₂_subset fun m _ ↦ subset_iUnion₂_of_subset m (Nat.zero_le _) Subset.rfl))
        rw [← ofReal_measureReal (h := hfinN)]
        exact ENNReal.ofReal_le_ofReal (htail_ge N hN)
      exact (ENNReal.ofReal_pos.mpr (by positivity)).trans_le henn_iInter
  have hlimA_sub : Filter.limsup A_blk Filter.atTop ⊆
      Set.Icc (0 : Fin n → ℝ) 1 ∩ interiorBallLimsup n r' := by
    intro x hx
    rw [Filter.mem_limsup_iff_frequently_mem] at hx
    refine ⟨?_, ?_⟩
    · obtain ⟨m, hxm⟩ := hx.exists
      exact hA_sub_Icc m hxm
    · rw [mem_interiorBallLimsup_iff, Filter.frequently_atTop]
      intro N
      obtain ⟨m, hmN, hxm⟩ := Filter.frequently_atTop.mp hx (max N (M₀ + 1))
      have hm1 : M₀ + 1 ≤ m := (le_max_right N (M₀ + 1)).trans hmN
      have hsub_m := hA_sub_level m hm1 hxm
      simp only [mem_iUnion, exists_prop] at hsub_m
      obtain ⟨q, hqB, p, hp, hball⟩ := hsub_m
      have hqN : N ≤ q := by
        have hN_le_m : N ≤ m := (le_max_left N (M₀ + 1)).trans hmN
        have hm_le_2m : m ≤ 2 ^ m := Nat.le_of_lt (Nat.lt_two_pow_self)
        omega
      exact ⟨q, hqN, p, hp, hball⟩
  let cubeOpen : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1
  let W : Set (Fin n → ℝ) := cubeOpen ∩ interiorBallLimsup n r'
  have hIoo_meas : MeasurableSet cubeOpen :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hW_meas : MeasurableSet W :=
    hIoo_meas.inter (measurableSet_interiorBallLimsup n r')
  have hIcc_diff_Ioo : volume (Set.Icc (0 : Fin n → ℝ) 1 \ cubeOpen) = 0 := by
    have hsub_faces : Set.Icc (0 : Fin n → ℝ) 1 \ cubeOpen ⊆
        ⋃ i : Fin n, ({x : Fin n → ℝ | x i = 0} ∪ {x : Fin n → ℝ | x i = 1}) := by
      intro x ⟨hx_icc, hx_not⟩
      simp only [cubeOpen, Set.mem_pi, Set.mem_univ, Set.mem_Ioo, forall_true_left,
        not_forall, not_and_or, not_lt] at hx_not
      obtain ⟨i, hi⟩ := hx_not
      rcases hi with h0 | h1
      · refine mem_iUnion.mpr ⟨i, Or.inl ?_⟩
        exact le_antisymm h0 (hx_icc.1 i)
      · refine mem_iUnion.mpr ⟨i, Or.inr ?_⟩
        exact le_antisymm (hx_icc.2 i) h1
    refine measure_mono_null hsub_faces (measure_iUnion_null fun i ↦ ?_)
    have hface : ∀ (c : ℝ), volume {x : Fin n → ℝ | x i = c} = 0 := fun c ↦ by
      have heq : {x : Fin n → ℝ | x i = c} =
          Set.univ.pi (fun j : Fin n ↦ if j = i then {c} else Set.univ) := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
        refine ⟨fun h j ↦ ?_, fun h ↦ by simpa using h i⟩
        split_ifs with hji
        · subst hji; exact Set.mem_singleton_iff.mpr h
        · trivial
      rw [heq, MeasureTheory.volume_pi_pi]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    exact measure_union_null (hface 0) (hface 1)
  have hW_pos : volume W ≠ 0 := by
    intro hW0
    have hsub_null : volume (Set.Icc (0 : Fin n → ℝ) 1 ∩ interiorBallLimsup n r') = 0 := by
      have hcov : Set.Icc (0 : Fin n → ℝ) 1 ∩ interiorBallLimsup n r' ⊆
          W ∪ (Set.Icc (0 : Fin n → ℝ) 1 \ cubeOpen) := by
        intro x ⟨hx_icc, hx_in⟩
        by_cases hx_ioo : x ∈ cubeOpen
        · exact Or.inl ⟨hx_ioo, hx_in⟩
        · exact Or.inr ⟨hx_icc, hx_ioo⟩
      exact measure_mono_null hcov (measure_union_null hW0 hIcc_diff_Ioo)
    exact hlimsupA_pos.ne' (measure_mono_null hlimA_sub hsub_null)
  have hvol_W_eq_one : volume W = 1 :=
    volume_openCube_inter_interiorBallLimsup_eq_one hn hr'_nonneg hr'_lt_half hr'_anti hdiv'
      hIcc_diff_Ioo hW_pos
  have hinter_eq1 : volume (Set.Icc (0 : Fin n → ℝ) 1 ∩ interiorBallLimsup n r') = 1 := by
    refine le_antisymm ((measure_mono Set.inter_subset_left).trans_eq (volume_unitCube_eq_one n)) ?_
    rw [← hvol_W_eq_one]
    have hcube_sub : cubeOpen ⊆ Set.Icc (0 : Fin n → ℝ) 1 := fun x hx ↦
      ⟨fun i ↦ (hx i trivial).1.le, fun i ↦ (hx i trivial).2.le⟩
    exact measure_mono (Set.inter_subset_inter_left _ hcube_sub)
  have hadd := measure_inter_add_sdiff (μ := volume) (s := Set.Icc (0 : Fin n → ℝ) 1)
    (measurableSet_interiorBallLimsup n r')
  rw [hinter_eq1, volume_unitCube_eq_one] at hadd
  exact ENNReal.add_right_inj ENNReal.one_ne_top |>.mp (by simpa using hadd)

/-- **Simultaneous Khintchine full-measure theorem with interior numerators (intersection form)**:
for `1 ≤ n` and any sequence `r : ℕ → ℝ` that is nonnegative and antitone on `[1, ∞)` with
`∑ q ^ n * r(q) ^ n = ∞`, the intersection of `[0, 1]^n` with
`Papers.arxiv_2502_09807.interiorBallLimsup n r` has Lebesgue measure `1`. -/
theorem volume_Icc_inter_interiorBallLimsup_eq_one {n : ℕ} (hn : 1 ≤ n) {r : ℕ → ℝ}
    (hr_nonneg : ∀ q, 1 ≤ q → 0 ≤ r q)
    (hr_anti : ∀ ⦃q₁ q₂ : ℕ⦄, 1 ≤ q₁ → q₁ ≤ q₂ → r q₂ ≤ r q₁)
    (hdiv : ¬ Summable (fun q : ℕ ↦ (q : ℝ) ^ n * (r q) ^ n)) :
    volume (Set.Icc (0 : Fin n → ℝ) 1 ∩ interiorBallLimsup n r) = 1 :=
  volume_Icc_inter_eq_one_of_diff_eq_zero
    (measurableSet_interiorBallLimsup n r)
    (volume_Icc_diff_interiorBallLimsup_eq_zero hn hr_nonneg hr_anti hdiv)

/-- Local ball full-measure identity on `[0, 1]^n` for
`Papers.arxiv_2502_09807.interiorBallLimsup` (`1 ≤ n`). -/
theorem volume_restrict_ball_inter_interiorBallLimsup_eq {n : ℕ} (hn : 1 ≤ n) {r : ℕ → ℝ}
    (hr_nonneg : ∀ q, 1 ≤ q → 0 ≤ r q)
    (hr_anti : ∀ ⦃q₁ q₂ : ℕ⦄, 1 ≤ q₁ → q₁ ≤ q₂ → r q₂ ≤ r q₁)
    (hdiv : ¬ Summable (fun q : ℕ ↦ (q : ℝ) ^ n * (r q) ^ n))
    (z : Fin n → ℝ) (ρ : ℝ) :
    ((volume : Measure (Fin n → ℝ)).restrict (Set.Icc 0 1))
        (Metric.ball z ρ ∩ interiorBallLimsup n r) =
      ((volume : Measure (Fin n → ℝ)).restrict (Set.Icc 0 1)) (Metric.ball z ρ) := by
  have hnull : ((volume : Measure (Fin n → ℝ)).restrict (Set.Icc 0 1))
      (Metric.ball z ρ \ interiorBallLimsup n r) = 0 := by
    rw [Measure.restrict_apply' measurableSet_Icc]
    refine measure_mono_null ?_
      (volume_Icc_diff_interiorBallLimsup_eq_zero hn hr_nonneg hr_anti hdiv)
    intro x ⟨⟨_, hxW⟩, hxI⟩; exact ⟨hxI, hxW⟩
  have hadd := measure_inter_add_sdiff (μ := (volume : Measure (Fin n → ℝ)).restrict (Set.Icc 0 1))
    (s := Metric.ball z ρ) (measurableSet_interiorBallLimsup n r)
  rwa [hnull, add_zero] at hadd

end Papers.arxiv_2502_09807
