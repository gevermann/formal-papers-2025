module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Alberto Cabada and Paula Cambeses-Franco, "Reflection equation with piecewise constant
   arguments", arXiv:2501.11652 (v2), https://arxiv.org/abs/2501.11652. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_11652.Defs

import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Matrix Reduction and Explicit Combined Green's Function

This module formalizes Section 3 of `arXiv:2501.11652v2`: the reduction of the Fredholm-type
integral equation with piecewise constant argument `v([s])` to a finite linear system `A c = b`,
the explicit combined Green's kernel `H_{m, M}`, and the specialization to `T ∈ (0, 1]`.

## Main declarations

- `Papers.arxiv_2501_11652.pieceInterval_line308_discrepancy`: counterexample documenting the
  Section 3 (line 308) integration-domain discrepancy for positive `k`.
- `Papers.arxiv_2501_11652.pieceMatrix`, `alphaWeight`, `combinedKernel`: the matrix `A`,
  weights `α_{ij}`, and combined kernel `H_{m, M}` constructed from an underlying kernel `G`.
- `Papers.arxiv_2501_11652.combinedKernel_eq_sum_pieceInterval`,
  `combinedKernel_apply_index`: simplified representation and grid-point inversion identity.
- `Papers.arxiv_2501_11652.pieceMatrix_mulVec_of_integralEq`,
  `integralEq_of_pieceMatrix_mulVec`, `integralEq_iff_pieceMatrix`,
  `combinedKernel_integral_eq`: finite-dimensional equivalence and unique solution representation.
- `Papers.arxiv_2501_11652.det_pieceMatrix_of_le_one`,
  `combinedKernel_of_le_one`: specialization to `T ∈ (0, 1]`.

## Source correspondence

Formalized from `arXiv:2501.11652v2` (`Artigo-reflection-piecewise-periodico-v2.tex`), Section 3
(compiled lines 249–487): `\label{ex1}`, and
`\label{final2}`.

## Formalization Notes

In Section 3 (line 308), `a_{l, k}` for `k ∈ {[-T] + 1, ..., [T] - 1} \ {0}` is printed as
`∫_{k-1}^k G_m(l, s) ds`, which disagrees with `[s] = k` on `[k, k + 1)` for `k > 0`. This
module uses `pieceInterval T k = {s ∈ [-T, T] | [s] = k}` and documents the discrepancy in
`pieceInterval_line308_discrepancy`.
-/

open MeasureTheory Set Filter Topology
open scoped Matrix Function

namespace Papers.arxiv_2501_11652

public section

/-- Counterexample witnessing the integration-domain discrepancy in `pieceMatrix` for `k > 0`:
for `T = 5 / 2` and `k = 1`, `3 / 2 ∈ pieceInterval (5 / 2) 1` lies outside `(0, 1)`, whereas
`1 / 2 ∈ (0, 1)` satisfies `truncZero (1 / 2) = 0 ≠ 1`. -/
theorem pieceInterval_line308_discrepancy :
    (3 / 2 : ℝ) ∈ pieceInterval (5 / 2) 1 ∧
    (3 / 2 : ℝ) ∉ Ioo (0 : ℝ) 1 ∧
    (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧
    truncZero (1 / 2 : ℝ) ≠ 1 := by
  refine ⟨?_, ?_, ⟨by norm_num, by norm_num⟩, ?_⟩
  · rw [pieceInterval_pos_eq (5 / 2) (by norm_num : (0 : ℤ) < 1)]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  · simp only [mem_Ioo, not_and_or, not_lt]; right; norm_num
  · have h : truncZero (1 / 2 : ℝ) = 0 :=
      truncZero_eq_zero_of_abs_lt_one (by rw [abs_of_pos (by norm_num)]; norm_num)
    omega

/-- The finite matrix `A = I + M (a_{l, k})_{l, k}` associated to the piecewise constant term
`M v([t])`, where `a_{l, k} = ∫_{pieceInterval T k} G(l, s) ds`. -/
@[expose] noncomputable def pieceMatrix (T M : ℝ) (G : ℝ → ℝ → ℝ) :
    Matrix (PieceIndex T) (PieceIndex T) ℝ :=
  (1 : Matrix (PieceIndex T) (PieceIndex T) ℝ) +
    M • Matrix.of (fun l k ↦ ∫ s in pieceInterval T k.1, G l.1 s)

/-- Definitional unfolding of `pieceMatrix`. -/
theorem pieceMatrix_def (T M : ℝ) (G : ℝ → ℝ → ℝ) : pieceMatrix T M G =
    (1 : Matrix (PieceIndex T) (PieceIndex T) ℝ) +
      M • Matrix.of (fun l k ↦ ∫ s in pieceInterval T k.1, G l.1 s) := rfl

@[simp] theorem pieceMatrix_apply (T M : ℝ) (G : ℝ → ℝ → ℝ) (l k : PieceIndex T) :
    pieceMatrix T M G l k =
      (if l = k then (1 : ℝ) else 0) + M * ∫ s in pieceInterval T k.1, G l.1 s := by
  simp [pieceMatrix_def, Matrix.one_apply]

/-- The piecewise-constant indicator weight
`α_{i, j}(r) = (A⁻¹)_{i, j} χ_{pieceInterval T i}(r)`. -/
@[expose] noncomputable def alphaWeight (T M : ℝ) (G : ℝ → ℝ → ℝ)
    (i j : PieceIndex T) (r : ℝ) : ℝ :=
  (pieceMatrix T M G)⁻¹ i j * (pieceInterval T i.1).indicator (fun _ ↦ (1 : ℝ)) r

/-- Definitional unfolding of `alphaWeight`. -/
theorem alphaWeight_def (T M : ℝ) (G : ℝ → ℝ → ℝ) (i j : PieceIndex T) (r : ℝ) :
    alphaWeight T M G i j r =
      (pieceMatrix T M G)⁻¹ i j * (pieceInterval T i.1).indicator (fun _ ↦ (1 : ℝ)) r := rfl

/-- The explicit Green's kernel `H_{m, M}` constructed from `G`:
`H_{m, M}(t, s) = G(t, s) - M ∑_j ∑_i G(j, s) ∫_{-T}^T G(t, r) α_{i, j}(r) dr`. -/
@[expose] noncomputable def combinedKernel (T M : ℝ) (G : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  G t s - M * ∑ j : PieceIndex T, ∑ i : PieceIndex T,
    G j.1 s * ∫ r in (-T)..T, G t r * alphaWeight T M G i j r

/-- Definitional unfolding of `combinedKernel`. -/
theorem combinedKernel_def (T M : ℝ) (G : ℝ → ℝ → ℝ) (t s : ℝ) :
    combinedKernel T M G t s = G t s - M * ∑ j : PieceIndex T, ∑ i : PieceIndex T,
      G j.1 s * ∫ r in (-T)..T, G t r * alphaWeight T M G i j r := rfl

private theorem intervalIntegral_mul_alphaWeight {T M : ℝ} (hT : 0 ≤ T) {G : ℝ → ℝ → ℝ}
    {t : ℝ} (i j : PieceIndex T) :
    ∫ r in (-T)..T, G t r * alphaWeight T M G i j r =
      (pieceMatrix T M G)⁻¹ i j * ∫ r in pieceInterval T i.1, G t r := by
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
  have hfun : (fun r ↦ G t r * alphaWeight T M G i j r) =
      fun r ↦ (pieceMatrix T M G)⁻¹ i j * (pieceInterval T i.1).indicator (fun r ↦ G t r) r := by
    ext r; by_cases hr : r ∈ pieceInterval T i.1 <;> simp [alphaWeight_def, hr, mul_comm]
  rw [hfun, integral_const_mul, setIntegral_indicator (measurableSet_pieceInterval T i.1),
    inter_eq_right.mpr (pieceInterval_subset_Icc T i.1)]

/-- Simplified formula for `combinedKernel` in terms of set integrals over `pieceInterval T i`. -/
theorem combinedKernel_eq_sum_pieceInterval {T M : ℝ} (hT : 0 ≤ T) (G : ℝ → ℝ → ℝ) (t s : ℝ) :
    combinedKernel T M G t s = G t s - M * ∑ j : PieceIndex T, ∑ i : PieceIndex T,
      G j.1 s * (pieceMatrix T M G)⁻¹ i j * ∫ r in pieceInterval T i.1, G t r := by
  rw [combinedKernel_def]; congr 2
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral_mul_alphaWeight hT i j, mul_assoc]

/-- Key column identity: when `A = pieceMatrix T M G` is invertible, evaluating `combinedKernel`
at an integer grid point `t = l` recovers `(A⁻¹ · G(·, s))_l = ∑_j (A⁻¹)_{l, j} G(j, s)`. -/
theorem combinedKernel_apply_index {T M : ℝ} (hT : 0 ≤ T) {G : ℝ → ℝ → ℝ}
    (hdet : IsUnit (pieceMatrix T M G).det) (l : PieceIndex T) (s : ℝ) :
    combinedKernel T M G l.1 s = ∑ j : PieceIndex T, (pieceMatrix T M G)⁻¹ l j * G j.1 s := by
  rw [combinedKernel_eq_sum_pieceInterval hT]
  have hinv : pieceMatrix T M G * (pieceMatrix T M G)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (pieceMatrix T M G) hdet
  have hinner : ∀ j : PieceIndex T,
      M * ∑ i : PieceIndex T, (pieceMatrix T M G)⁻¹ i j * ∫ r in pieceInterval T i.1, G l.1 r =
        (if l = j then (1 : ℝ) else 0) - (pieceMatrix T M G)⁻¹ l j := fun j ↦ by
    have hmul_entry : (pieceMatrix T M G * (pieceMatrix T M G)⁻¹) l j =
        if l = j then (1 : ℝ) else 0 := by rw [hinv, Matrix.one_apply]
    rw [Matrix.mul_apply] at hmul_entry
    have hexpand : ∑ i : PieceIndex T, pieceMatrix T M G l i * (pieceMatrix T M G)⁻¹ i j =
        (pieceMatrix T M G)⁻¹ l j + M * ∑ i : PieceIndex T,
          (pieceMatrix T M G)⁻¹ i j * ∫ r in pieceInterval T i.1, G l.1 r := by
      simp_rw [pieceMatrix_apply, add_mul, Finset.sum_add_distrib]
      congr 1; · simp [ite_mul]
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hsum : M * ∑ j : PieceIndex T, ∑ i : PieceIndex T,
        G j.1 s * (pieceMatrix T M G)⁻¹ i j * ∫ r in pieceInterval T i.1, G l.1 r =
      G l.1 s - ∑ j : PieceIndex T, (pieceMatrix T M G)⁻¹ l j * G j.1 s := by
    rw [Finset.mul_sum]
    calc
      ∑ j : PieceIndex T, M * ∑ i : PieceIndex T,
          G j.1 s * (pieceMatrix T M G)⁻¹ i j * ∫ r in pieceInterval T i.1, G l.1 r
        = ∑ j : PieceIndex T, G j.1 s * (M * ∑ i : PieceIndex T,
            (pieceMatrix T M G)⁻¹ i j * ∫ r in pieceInterval T i.1, G l.1 r) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ j : PieceIndex T,
            G j.1 s * ((if l = j then (1 : ℝ) else 0) - (pieceMatrix T M G)⁻¹ l j) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hinner j]
      _ = ∑ j : PieceIndex T,
            (G j.1 s * (if l = j then (1 : ℝ) else 0) - (pieceMatrix T M G)⁻¹ l j * G j.1 s) :=
          Finset.sum_congr rfl fun j _ ↦ by ring
      _ = G l.1 s - ∑ j : PieceIndex T, (pieceMatrix T M G)⁻¹ l j * G j.1 s := by
          rw [Finset.sum_sub_distrib]; simp [mul_ite]
  linarith

private theorem integrableOn_slice_of_bdd {T : ℝ} {G : ℝ → ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc (-T) T)
    (hG_bdd : ∃ C : ℝ, ∀ u ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, |G u s| ≤ C)
    (hG_meas : ∀ u ∈ Icc (-T) T, AEStronglyMeasurable (G u) (volume.restrict (Icc (-T) T))) :
    IntegrableOn (G t) (Icc (-T) T) := by
  rcases hG_bdd with ⟨C, hC⟩
  have hc_int : IntegrableOn (fun _ : ℝ ↦ max C 0) (Icc (-T) T) :=
    integrableOn_const measure_Icc_lt_top.ne
  refine Integrable.mono' hc_int (hG_meas t ht) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [Real.norm_eq_abs]; exact (hC t ht s hs).trans (le_max_left C 0)

private theorem integrableOn_mul_of_bdd {T : ℝ} {G : ℝ → ℝ → ℝ} {σ : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ Icc (-T) T)
    (hG_bdd : ∃ C : ℝ, ∀ u ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, |G u s| ≤ C)
    (hG_meas : ∀ u ∈ Icc (-T) T, AEStronglyMeasurable (G u) (volume.restrict (Icc (-T) T)))
    (hσ : IntegrableOn σ (Icc (-T) T)) :
    IntegrableOn (fun s ↦ G t s * σ s) (Icc (-T) T) := by
  rcases hG_bdd with ⟨C, hC⟩
  refine Integrable.mono' (hσ.norm.const_mul (max C 0)) ((hG_meas t ht).mul hσ.1) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right ((hC t ht s hs).trans (le_max_left C 0)) (abs_nonneg _)

private theorem intervalIntegrable_of_integrableOn_Icc {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc (-T) T)) : IntervalIntegrable f volume (-T) T :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr hf

private theorem integrableOn_mul_piecewise {T M : ℝ} {g : ℝ → ℝ} (w : ℤ → ℝ)
    (hg : IntegrableOn g (Icc (-T) T)) :
    IntegrableOn (fun s ↦ g s * (M * w (truncZero s))) (Icc (-T) T) := by
  rw [← iUnion_pieceInterval_eq_Icc T, integrableOn_finite_iUnion]; intro k
  have hbase := (hg.mono_set (pieceInterval_subset_Icc T k.1)).mul_const (M * w k.1)
  exact IntegrableOn.congr_fun hbase (fun s hs ↦ by simp [hs.2]) (measurableSet_pieceInterval T k.1)

private theorem integral_sub_mul_piecewise {T M : ℝ} (hT : 0 ≤ T) {g σ : ℝ → ℝ} (w : ℤ → ℝ)
    (hg : IntegrableOn g (Icc (-T) T))
    (hgσ : IntegrableOn (fun s ↦ g s * σ s) (Icc (-T) T)) :
    ∫ s in (-T)..T, g s * (σ s - M * w (truncZero s)) = (∫ s in (-T)..T, g s * σ s) -
      M * ∑ k : PieceIndex T, w k.1 * ∫ s in pieceInterval T k.1, g s := by
  have hsub : (fun s ↦ g s * (σ s - M * w (truncZero s))) =
      fun s ↦ g s * σ s - g s * (M * w (truncZero s)) := by ext s; ring
  rw [hsub, intervalIntegral.integral_sub (intervalIntegrable_of_integrableOn_Icc hT hgσ)
    (intervalIntegrable_of_integrableOn_Icc hT (integrableOn_mul_piecewise (M := M) w hg))]
  have hpull : (fun s ↦ g s * (M * w (truncZero s))) =
      fun s ↦ M * (g s * w (truncZero s)) := by ext s; ring
  rw [hpull, intervalIntegral.integral_const_mul, intervalIntegral_mul_truncZero hT hg]

/-- Forward Fredholm-type integral-equation reduction: any solution `v` of
`v(t) = ∫_{-T}^T G(t, s) (σ(s) - M v([s])) ds` on `[-T, T]` satisfies the finite linear system
`A · (v ∘ coe) = (∫_{-T}^T G(l, s) σ(s) ds)_l`. -/
theorem pieceMatrix_mulVec_of_integralEq {T M : ℝ} (hT : 0 < T) {G : ℝ → ℝ → ℝ}
    (hG_bdd : ∃ C : ℝ, ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, |G t s| ≤ C)
    (hG_meas : ∀ t ∈ Icc (-T) T, AEStronglyMeasurable (G t) (volume.restrict (Icc (-T) T)))
    {σ : ℝ → ℝ} (hσ : IntegrableOn σ (Icc (-T) T)) {v : ℝ → ℝ}
    (hv : ∀ t ∈ Icc (-T) T, v t = ∫ s in (-T)..T, G t s * (σ s - M * v (truncZero s))) :
    pieceMatrix T M G *ᵥ (fun k : PieceIndex T ↦ v k.1) =
      fun l ↦ ∫ s in (-T)..T, G l.1 s * σ s := by
  ext l
  have hl : (l.1 : ℝ) ∈ Icc (-T) T := pieceIndex_coe_mem_Icc l
  have hvl := hv l.1 hl
  rw [integral_sub_mul_piecewise hT.le (fun k : ℤ ↦ v k)
    (integrableOn_slice_of_bdd hl hG_bdd hG_meas)
    (integrableOn_mul_of_bdd hl hG_bdd hG_meas hσ)] at hvl
  simp only [Matrix.mulVec, dotProduct, pieceMatrix_apply, add_mul, Finset.sum_add_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.mul_sum] at hvl
  have hsum_eq : ∑ k : PieceIndex T, M * (∫ s in pieceInterval T k.1, G l.1 s) * v k.1 =
      ∑ k : PieceIndex T, M * (v k.1 * ∫ s in pieceInterval T k.1, G l.1 s) :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

/-- Converse Fredholm-type integral-equation reduction: any vector `c` solving
`A · c = (∫_{-T}^T G(l, s) σ(s) ds)_l` yields a solution
`v(t) = ∫_{-T}^T G(t, s) (σ(s) - M c([s])) ds` on `[-T, T]` with `v(k) = c(k)` for
`k : PieceIndex T`. -/
theorem integralEq_of_pieceMatrix_mulVec {T M : ℝ} (hT : 0 < T) {G : ℝ → ℝ → ℝ}
    (hG_bdd : ∃ C : ℝ, ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, |G t s| ≤ C)
    (hG_meas : ∀ t ∈ Icc (-T) T, AEStronglyMeasurable (G t) (volume.restrict (Icc (-T) T)))
    {σ : ℝ → ℝ} (hσ : IntegrableOn σ (Icc (-T) T)) {c : PieceIndex T → ℝ}
    (hc : pieceMatrix T M G *ᵥ c = fun l ↦ ∫ s in (-T)..T, G l.1 s * σ s) :
    let v : ℝ → ℝ := fun t ↦ ∫ s in (-T)..T, G t s *
      (σ s - M * if hs : s ∈ Icc (-T) T then c ⟨truncZero s, truncZero_mem_Icc hs⟩ else 0)
    (∀ k : PieceIndex T, v k.1 = c k) ∧
    (∀ t ∈ Icc (-T) T, v t = ∫ s in (-T)..T, G t s * (σ s - M * v (truncZero s))) := by
  intro v
  let cExt : ℤ → ℝ := fun k ↦ if hk : k ∈ Icc (-⌊T⌋) ⌊T⌋ then c ⟨k, hk⟩ else 0
  have hcExt : ∀ (k : ℤ) (hk : k ∈ Icc (-⌊T⌋) ⌊T⌋), cExt k = c ⟨k, hk⟩ := fun k hk ↦ by
    dsimp [cExt]; split_ifs; rfl
  have hv_eq : ∀ t : ℝ, v t = ∫ s in (-T)..T, G t s * (σ s - M * cExt (truncZero s)) := fun t ↦ by
    dsimp [v]; rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith),
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    have htr := truncZero_mem_Icc hs
    split_ifs <;> [rw [hcExt (truncZero s) htr]; contradiction]
  have hvk : ∀ k : PieceIndex T, v k.1 = c k := fun k ↦ by
    have hk_mem : (k.1 : ℝ) ∈ Icc (-T) T := pieceIndex_coe_mem_Icc k
    rw [hv_eq k.1, integral_sub_mul_piecewise hT.le cExt
      (integrableOn_slice_of_bdd hk_mem hG_bdd hG_meas)
      (integrableOn_mul_of_bdd hk_mem hG_bdd hG_meas hσ)]
    have hck := congr_fun hc k
    simp only [Matrix.mulVec, dotProduct, pieceMatrix_apply, add_mul, Finset.sum_add_distrib,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hck
    rw [Finset.mul_sum]
    have hsum : ∑ j : PieceIndex T, M * (cExt j.1 * ∫ s in pieceInterval T j.1, G k.1 s) =
        ∑ j : PieceIndex T, M * (∫ s in pieceInterval T j.1, G k.1 s) * c j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hcExt j.1 j.2]; ring
    linarith
  refine ⟨hvk, fun t _ ↦ ?_⟩
  rw [hv_eq t, intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_of_le (by linarith),
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
  have hmem := truncZero_mem_Icc hs
  rw [hcExt (truncZero s) hmem, hvk ⟨truncZero s, hmem⟩]

/-- Equivalence between solving the integral equation on `[-T, T]` and solving the finite linear
system `pieceMatrix T M G *ᵥ c = (∫_{-T}^T G(l, s) σ(s) ds)_l`. -/
theorem integralEq_iff_pieceMatrix {T M : ℝ} (hT : 0 < T) {G : ℝ → ℝ → ℝ}
    (hG_bdd : ∃ C : ℝ, ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, |G t s| ≤ C)
    (hG_meas : ∀ t ∈ Icc (-T) T, AEStronglyMeasurable (G t) (volume.restrict (Icc (-T) T)))
    {σ : ℝ → ℝ} (hσ : IntegrableOn σ (Icc (-T) T)) :
    (∃ v : ℝ → ℝ, ∀ t ∈ Icc (-T) T,
      v t = ∫ s in (-T)..T, G t s * (σ s - M * v (truncZero s))) ↔
    (∃ c : PieceIndex T → ℝ,
      pieceMatrix T M G *ᵥ c = fun l ↦ ∫ s in (-T)..T, G l.1 s * σ s) :=
  ⟨fun ⟨v, hv⟩ ↦ ⟨fun k ↦ v k.1, pieceMatrix_mulVec_of_integralEq hT hG_bdd hG_meas hσ hv⟩,
    fun ⟨_, hc⟩ ↦ ⟨_, (integralEq_of_pieceMatrix_mulVec hT hG_bdd hG_meas hσ hc).2⟩⟩

/-- Explicit representation and uniqueness: when `pieceMatrix T M G` is invertible, the integral
equation `v(t) = ∫_{-T}^T G(t, s) (σ(s) - M v([s])) ds` has a unique solution on `[-T, T]`, given
explicitly by `v(t) = ∫_{-T}^T combinedKernel T M G t s * σ s ds`. -/
theorem combinedKernel_integral_eq {T M : ℝ} (hT : 0 < T) {G : ℝ → ℝ → ℝ}
    (hG_bdd : ∃ C : ℝ, ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, |G t s| ≤ C)
    (hG_meas : ∀ t ∈ Icc (-T) T, AEStronglyMeasurable (G t) (volume.restrict (Icc (-T) T)))
    {σ : ℝ → ℝ} (hσ : IntegrableOn σ (Icc (-T) T))
    (hdet : IsUnit (pieceMatrix T M G).det) :
    (∀ t ∈ Icc (-T) T,
      (fun u ↦ ∫ s in (-T)..T, combinedKernel T M G u s * σ s) t =
        ∫ s in (-T)..T, G t s *
          (σ s - M * (∫ r in (-T)..T, combinedKernel T M G (truncZero s) r * σ r))) ∧
    (∀ v : ℝ → ℝ,
      (∀ t ∈ Icc (-T) T, v t = ∫ s in (-T)..T, G t s * (σ s - M * v (truncZero s))) →
      ∀ t ∈ Icc (-T) T, v t = ∫ s in (-T)..T, combinedKernel T M G t s * σ s) := by
  let b : PieceIndex T → ℝ := fun l ↦ ∫ s in (-T)..T, G l.1 s * σ s
  let c : PieceIndex T → ℝ := (pieceMatrix T M G)⁻¹ *ᵥ b
  have hc : pieceMatrix T M G *ᵥ c = b := by
    simp only [c, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hformula : ∀ t ∈ Icc (-T) T,
      ∫ s in (-T)..T, combinedKernel T M G t s * σ s =
        ∫ s in (-T)..T, G t s * (σ s - M *
          if hs : s ∈ Icc (-T) T then c ⟨truncZero s, truncZero_mem_Icc hs⟩ else 0) := by
    intro t ht
    have hG_int := integrableOn_slice_of_bdd ht hG_bdd hG_meas
    have hGσ_int := integrableOn_mul_of_bdd ht hG_bdd hG_meas hσ
    have hGjσ_int : ∀ j : PieceIndex T, IntegrableOn (fun s ↦ G j.1 s * σ s) (Icc (-T) T) :=
      fun j ↦ integrableOn_mul_of_bdd (pieceIndex_coe_mem_Icc j) hG_bdd hG_meas hσ
    have hLHS : ∫ s in (-T)..T, combinedKernel T M G t s * σ s =
        (∫ s in (-T)..T, G t s * σ s) -
          M * ∑ j : PieceIndex T, ∑ i : PieceIndex T,
            (pieceMatrix T M G)⁻¹ i j * (∫ r in pieceInterval T i.1, G t r) * b j := by
      let F : PieceIndex T → PieceIndex T → ℝ → ℝ := fun j i s ↦
        ((pieceMatrix T M G)⁻¹ i j * ∫ r in pieceInterval T i.1, G t r) * (G j.1 s * σ s)
      have hfun : (fun s ↦ combinedKernel T M G t s * σ s) =
          fun s ↦ G t s * σ s - M * ∑ j : PieceIndex T, ∑ i : PieceIndex T, F j i s := by
        ext s; rw [combinedKernel_eq_sum_pieceInterval hT.le, sub_mul, mul_assoc, Finset.sum_mul]
        congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp [F]; ring
      have hint_term : ∀ j i : PieceIndex T, IntervalIntegrable (F j i) volume (-T) T := fun j i ↦
        intervalIntegrable_of_integrableOn_Icc hT.le ((hGjσ_int j).const_mul _)
      have hint_inner : ∀ j : PieceIndex T,
          IntervalIntegrable (fun s ↦ ∑ i : PieceIndex T, F j i s) volume (-T) T := fun j ↦
        ⟨integrable_finsetSum Finset.univ fun i _ ↦ (hint_term j i).1,
         integrable_finsetSum Finset.univ fun i _ ↦ (hint_term j i).2⟩
      have hint_sum : IntervalIntegrable
          (fun s ↦ M * ∑ j : PieceIndex T, ∑ i : PieceIndex T, F j i s) volume (-T) T :=
        IntervalIntegrable.const_mul
          ⟨integrable_finsetSum Finset.univ fun j _ ↦ (hint_inner j).1,
           integrable_finsetSum Finset.univ fun j _ ↦ (hint_inner j).2⟩ M
      rw [hfun, intervalIntegral.integral_sub (intervalIntegrable_of_integrableOn_Icc hT.le hGσ_int)
        hint_sum, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum (fun j _ ↦ hint_inner j)]
      congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum (fun i _ ↦ hint_term j i)]
      exact Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_const_mul _ _
    have hRHS : ∫ s in (-T)..T, G t s * (σ s - M *
          if hs : s ∈ Icc (-T) T then c ⟨truncZero s, truncZero_mem_Icc hs⟩ else 0) =
        (∫ s in (-T)..T, G t s * σ s) -
          M * ∑ i : PieceIndex T, c i * ∫ r in pieceInterval T i.1, G t r := by
      let cExt : ℤ → ℝ := fun k ↦ if hk : k ∈ Icc (-⌊T⌋) ⌊T⌋ then c ⟨k, hk⟩ else 0
      have hcExt : ∀ (k : ℤ) (hk : k ∈ Icc (-⌊T⌋) ⌊T⌋), cExt k = c ⟨k, hk⟩ := fun k hk ↦ by
        dsimp [cExt]; split_ifs; rfl
      have hcongr_eq : ∫ s in (-T)..T, G t s * (σ s - M *
            if hs : s ∈ Icc (-T) T then c ⟨truncZero s, truncZero_mem_Icc hs⟩ else 0) =
          ∫ s in (-T)..T, G t s * (σ s - M * cExt (truncZero s)) := by
        rw [intervalIntegral.integral_of_le (by linarith),
          intervalIntegral.integral_of_le (by linarith),
          ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
        refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
        have htr := truncZero_mem_Icc hs
        split_ifs <;> [rw [hcExt (truncZero s) htr]; contradiction]
      rw [hcongr_eq, integral_sub_mul_piecewise hT.le cExt hG_int hGσ_int]
      congr 2; exact Finset.sum_congr rfl fun i _ ↦ by rw [hcExt i.1 i.2]
    rw [hLHS, hRHS]; congr 2; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [c, Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsol := integralEq_of_pieceMatrix_mulVec hT hG_bdd hG_meas hσ hc
  refine ⟨fun t ht ↦ ?_, fun v hv t ht ↦ ?_⟩
  · change ∫ s in (-T)..T, combinedKernel T M G t s * σ s = _
    rw [hformula t ht, intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith),
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    have htr : (truncZero s : ℝ) ∈ Icc (-T) T :=
      pieceIndex_coe_mem_Icc ⟨truncZero s, truncZero_mem_Icc hs⟩
    have hsub_eq : ∫ r in (-T)..T, combinedKernel T M G (truncZero s) r * σ r =
        c ⟨truncZero s, truncZero_mem_Icc hs⟩ := by
      rw [hformula (truncZero s) htr]; exact hsol.1 ⟨truncZero s, truncZero_mem_Icc hs⟩
    rw [hsub_eq]; split_ifs with hhs
    · rfl
    · exact absurd hs hhs
  · have hv_sys := pieceMatrix_mulVec_of_integralEq hT hG_bdd hG_meas hσ hv
    have hv_eq_c : (fun k : PieceIndex T ↦ v k.1) = c := by
      have := congr_arg ((pieceMatrix T M G)⁻¹ *ᵥ ·) hv_sys
      simpa only [c, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
        using this
    rw [hv t ht, hformula t ht, intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith),
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    split_ifs with hhs
    · rw [congr_fun hv_eq_c ⟨truncZero s, truncZero_mem_Icc hs⟩]
    · exact absurd hs hhs

/-! ### Section 3.2: Specialization to `T ∈ (0, 1]` (eq. `\label{final2}`) -/

private theorem setIntegral_pieceInterval_zero_of_le_one {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (f : ℝ → ℝ) :
    ∫ r in pieceInterval T 0, f r = ∫ r in (-T)..T, f r := by
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_congr_set (pieceInterval_zero_ae_eq_Icc hT1)

private theorem setIntegral_pieceInterval_ne_zero_of_le_one {T : ℝ} (hT1 : T ≤ 1)
    {k : ℤ} (hk : k ≠ 0) (f : ℝ → ℝ) :
    ∫ r in pieceInterval T k, f r = 0 :=
  setIntegral_measure_zero f (volume_pieceInterval_eq_zero_of_le_one hT1 hk)

/-- For `T ∈ (0, 1]`, the determinant of `pieceMatrix T M G` collapses to
`1 + M ∫_{-T}^T G(0, r) dr`. -/
theorem det_pieceMatrix_of_le_one {T M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) (G : ℝ → ℝ → ℝ) :
    (pieceMatrix T M G).det = 1 + M * ∫ r in (-T)..T, G 0 r := by
  let z0 : PieceIndex T := zeroPieceIndex hT.le
  rw [Matrix.det_apply']
  have hterm : ∀ σ : Equiv.Perm (PieceIndex T),
      (Equiv.Perm.sign σ : ℝ) * ∏ i : PieceIndex T, pieceMatrix T M G (σ i) i =
        if σ = 1 then 1 + M * ∫ r in (-T)..T, G 0 r else 0 := by
    intro σ; by_cases hσ : σ = 1
    · subst hσ; simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul,
        Equiv.Perm.one_apply, ↓reduceIte]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ z0)]
      have hother : ∏ x ∈ Finset.univ.erase z0, pieceMatrix T M G x x = 1 :=
        Finset.prod_eq_one fun x hx ↦ by
          have hx0 : x.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext h0)
          simp [pieceMatrix_apply, setIntegral_pieceInterval_ne_zero_of_le_one hT1 hx0]
      rw [hother, mul_one, pieceMatrix_apply]
      simp [z0, setIntegral_pieceInterval_zero_of_le_one hT hT1]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hσ h).elim)]
      obtain ⟨i, hi⟩ : ∃ i : PieceIndex T, σ i ≠ i := by
        by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
      obtain ⟨j, hjz, hσj⟩ : ∃ j : PieceIndex T, j ≠ z0 ∧ σ j ≠ j := by
        by_cases hiz : i = z0
        · exact ⟨σ i, by rwa [← hiz], fun hfix ↦ hi (σ.injective hfix)⟩
        · exact ⟨i, hiz, hi⟩
      have hzero : pieceMatrix T M G (σ j) j = 0 := by
        simp [pieceMatrix_apply, hσj,
          setIntegral_pieceInterval_ne_zero_of_le_one hT1 (fun h0 ↦ hjz (Subtype.ext h0))]
      have hprod : ∏ i : PieceIndex T, pieceMatrix T M G (σ i) i = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) hzero
      rw [hprod, mul_zero]
  simp_rw [hterm]; simp

/-- Explicit Green's function formula for `T ∈ (0, 1]`: provided `1 + M ∫_{-T}^T G(0, r) dr ≠ 0`,
`H_{m, M}(t, s) = G(t, s) - M * ((∫_{-T}^T G(t, r) dr) / (1 + M ∫_{-T}^T G(0, r) dr)) * G(0, s)`. -/
theorem combinedKernel_of_le_one {T M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) (G : ℝ → ℝ → ℝ)
    (hdenom : 1 + M * ∫ r in (-T)..T, G 0 r ≠ 0) (t s : ℝ) :
    combinedKernel T M G t s =
      G t s - M * ((∫ r in (-T)..T, G t r) / (1 + M * ∫ r in (-T)..T, G 0 r)) * G 0 s := by
  let z0 : PieceIndex T := zeroPieceIndex hT.le
  have hdet : IsUnit (pieceMatrix T M G).det := by
    rw [det_pieceMatrix_of_le_one hT hT1]; exact isUnit_iff_ne_zero.mpr hdenom
  have hinv_row : ∀ j : PieceIndex T,
      (pieceMatrix T M G)⁻¹ z0 j =
        if j = z0 then (1 + M * ∫ r in (-T)..T, G 0 r)⁻¹ else 0 := fun j ↦ by
    have hmul : (pieceMatrix T M G * (pieceMatrix T M G)⁻¹) z0 j =
        if z0 = j then (1 : ℝ) else 0 := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_apply]
    rw [Matrix.mul_apply] at hmul
    have hcollapse : ∑ k : PieceIndex T, pieceMatrix T M G z0 k * (pieceMatrix T M G)⁻¹ k j =
        (1 + M * ∫ r in (-T)..T, G 0 r) * (pieceMatrix T M G)⁻¹ z0 j := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z0)]
      have hrest : ∑ k ∈ Finset.univ.erase z0,
          pieceMatrix T M G z0 k * (pieceMatrix T M G)⁻¹ k j = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hk_ne : k ≠ z0 := (Finset.mem_erase.mp hk).1
          simp [pieceMatrix_apply, hk_ne.symm,
            setIntegral_pieceInterval_ne_zero_of_le_one hT1 (fun h0 ↦ hk_ne (Subtype.ext h0))]
      rw [hrest, add_zero, pieceMatrix_apply]
      simp [z0, setIntegral_pieceInterval_zero_of_le_one hT hT1]
    rw [hcollapse] at hmul
    by_cases hj : j = z0
    · subst hj; simp only [↓reduceIte] at hmul ⊢; exact eq_inv_of_mul_eq_one_right hmul
    · simp only [hj, ↓reduceIte, Ne.symm hj] at hmul ⊢
      exact (mul_eq_zero.mp hmul).resolve_left hdenom
  rw [combinedKernel_eq_sum_pieceInterval hT.le]
  have hsum_i : ∀ j : PieceIndex T,
      ∑ i : PieceIndex T, G j.1 s * (pieceMatrix T M G)⁻¹ i j *
        ∫ r in pieceInterval T i.1, G t r =
      G j.1 s * (pieceMatrix T M G)⁻¹ z0 j * ∫ r in (-T)..T, G t r := fun j ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z0)]
    have hrest : ∑ i ∈ Finset.univ.erase z0,
        G j.1 s * (pieceMatrix T M G)⁻¹ i j * ∫ r in pieceInterval T i.1, G t r = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hi0 : i.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hi).1 (Subtype.ext h0)
        rw [setIntegral_pieceInterval_ne_zero_of_le_one hT1 hi0, mul_zero]
    rw [hrest, add_zero]; simp [z0, setIntegral_pieceInterval_zero_of_le_one hT hT1]
  simp_rw [hsum_i, hinv_row]
  simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    z0, zeroPieceIndex_val, Int.cast_zero]
  ring

end

end Papers.arxiv_2501_11652
