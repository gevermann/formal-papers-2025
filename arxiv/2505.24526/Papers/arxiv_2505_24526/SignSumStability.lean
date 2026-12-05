module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kobos, "Spaces with the maximal
   projection constant revisited", arXiv:2505.24526 (v2), https://arxiv.org/abs/2505.24526v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_24526.FrameStability

import Papers.arxiv_2505_24526.ZonotopeInclusion

/-!
# Stability of the Sign-Sum Representation for Nearly Extremal Tight Frames (Lemma 4.3)

This module formalizes Lemma 4.3 from Section 4 of Tomasz Kobos,
*Spaces with the maximal projection constant revisited* (`arXiv:2505.24526v2`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_24526.exists_subseq_tendsto_sum_norm_sub_signSum_sq_zero`: stability
  version of Lemma 3.3, showing that for a sequence of finite `1`-tight frames
  with nonnegative `ℓ₂`-unit weights whose weighted coherence approaches `konigTomczakBound 𝕜 n`,
  there is a strictly increasing subsequence along which the squared `ℓ₂`-defect of the sign-sum
  representation tends to `0`.

## Source correspondence

Corresponds to Lemma 4.3 (`\label{lemtiuistab}`, lines 788–891) of
`MaxProjConstRevised.tex` (`arXiv:2505.24526v2`).

## Formalization notes

None in this module (see `Papers/arxiv_2505_24526/README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2505_24526

open Filter
open scoped InnerProductSpace ComplexConjugate Topology

section AlgebraicBounds

private lemma norm_sub_sq_le_two {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h1 : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), norm_nonneg (x - y)]

private lemma norm_add_sq_le_two {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h1 : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), norm_nonneg (x + y)]

private lemma norm_add3_sq_le_three {E : Type*} [SeminormedAddCommGroup E] (x y z : E) :
    ‖x + y + z‖ ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  have h1 : ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ :=
    (norm_add_le _ _).trans (by gcongr; exact norm_add_le x y)
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖y‖ - ‖z‖), sq_nonneg (‖z‖ - ‖x‖),
    norm_nonneg (x + y + z)]

private lemma sum_mul_sum_eq {α β : Type*} (s : Finset α) (t : Finset β)
    (f : α → ℝ) (g : β → ℝ) :
    (∑ i ∈ s, f i) * (∑ j ∈ t, g j) = ∑ i ∈ s, ∑ j ∈ t, f i * g j := by
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _

private lemma sum_mul_norm_le_sqrt {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    {u : Fin N → EuclideanSpace 𝕜 (Fin n)} (hu : HasTightFrameConstant 𝕜 1 u)
    {t : Fin N → ℝ} (ht1 : ∑ i : Fin N, (t i) ^ 2 = 1) :
    ∑ i : Fin N, t i * ‖u i‖ ≤ √(n : ℝ) := by
  have hcs := sum_mul_le_sqrt_mul_sqrt t (fun i ↦ ‖u i‖)
  rwa [ht1, hu.sum_norm_sq, Real.sqrt_one, one_mul] at hcs

private lemma sum_A0_defect_le {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    {u : Fin N → EuclideanSpace 𝕜 (Fin n)} (hu : HasTightFrameConstant 𝕜 1 u)
    {t : Fin N → ℝ} (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∑ i : Fin N, (t i) ^ 2 = 1)
    (A₀ : Finset (Fin N)) :
    ∑ j ∈ A₀,
      ‖u j - ((((n : ℝ) * t j / konigTomczakBound 𝕜 n : ℝ) : 𝕜)) •
        ∑ i : Fin N, (t i : 𝕜) • scalarSign ⟪u j, u i⟫_𝕜 • u i‖ ^ 2 ≤
      2 * (∑ j ∈ A₀, ‖u j‖ ^ 2) +
        2 * ((n : ℝ) ^ 3 / konigTomczakBound 𝕜 n ^ 2) * (∑ j ∈ A₀, (t j) ^ 2) := by
  let δ := konigTomczakBound 𝕜 n
  have hpt (j : Fin N) :
      ‖u j - ((((n : ℝ) * t j / δ : ℝ) : 𝕜)) •
        ∑ i : Fin N, (t i : 𝕜) • scalarSign ⟪u j, u i⟫_𝕜 • u i‖ ^ 2 ≤
      2 * ‖u j‖ ^ 2 + 2 * ((n : ℝ) ^ 3 / δ ^ 2) * (t j) ^ 2 := by
    let v : EuclideanSpace 𝕜 (Fin n) := ∑ i : Fin N, (t i : 𝕜) • scalarSign ⟪u j, u i⟫_𝕜 • u i
    have hv : ‖v‖ ≤ √(n : ℝ) :=
      (norm_sum_le _ _).trans <| (le_of_eq <| Finset.sum_congr rfl fun i _ ↦ by
        rw [norm_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (ht0 i),
          norm_scalarSign, one_mul]).trans (sum_mul_norm_le_sqrt hu ht1)
    have hv_sq : ‖v‖ ^ 2 ≤ (n : ℝ) :=
      (pow_le_pow_left₀ (norm_nonneg v) hv 2).trans_eq (Real.sq_sqrt (Nat.cast_nonneg n))
    have hcoeff : ‖((((n : ℝ) * t j / δ : ℝ) : 𝕜)) • v‖ ^ 2 ≤
        ((n : ℝ) ^ 3 / δ ^ 2) * (t j) ^ 2 := by
      rw [norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs]
      exact (mul_le_mul_of_nonneg_left hv_sq (sq_nonneg _)).trans_eq (by ring)
    change ‖u j - ((((n : ℝ) * t j / δ : ℝ) : 𝕜)) • v‖ ^ 2 ≤ _
    linarith [norm_sub_sq_le_two (u j) (((((n : ℝ) * t j / δ : ℝ) : 𝕜)) • v), hcoeff]
  calc _ ≤ ∑ j ∈ A₀, (2 * ‖u j‖ ^ 2 + 2 * ((n : ℝ) ^ 3 / δ ^ 2) * (t j) ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ hpt j
    _ = 2 * (∑ j ∈ A₀, ‖u j‖ ^ 2) + 2 * ((n : ℝ) ^ 3 / δ ^ 2) * (∑ j ∈ A₀, (t j) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private lemma norm_sub_uTilde_sq_le {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {u w : EuclideanSpace 𝕜 (Fin n)} (hu : u ≠ 0) {t : ℝ} {α : 𝕜} :
    ‖u - ((√(n : ℝ) * t : ℝ) : 𝕜) • (α • w)‖ ^ 2 ≤
      2 * (‖u‖ - √(n : ℝ) * t) ^ 2 +
        2 * (n : ℝ) * t ^ 2 * ‖(‖u‖⁻¹ : ℝ) • u - α • w‖ ^ 2 := by
  let uHat : EuclideanSpace 𝕜 (Fin n) := (‖u‖⁻¹ : ℝ) • u
  have hu_ne : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have huHat_norm : ‖uHat‖ = 1 := by
    dsimp [uHat]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg u), inv_mul_cancel₀ hu_ne]
  have hdecomp : u - ((√(n : ℝ) * t : ℝ) : 𝕜) • (α • w) =
      ((‖u‖ - √(n : ℝ) * t : ℝ) : 𝕜) • uHat + ((√(n : ℝ) * t : ℝ) : 𝕜) • (uHat - α • w) := by
    have hu_eq : ((‖u‖ : ℝ) : 𝕜) • uHat = u := by
      dsimp [uHat]
      rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul, mul_inv_cancel₀ hu_ne, one_smul]
    rw [RCLike.ofReal_sub, sub_smul, smul_sub, hu_eq]; abel
  rw [hdecomp]
  have h1 := norm_add_sq_le_two
    (((‖u‖ - √(n : ℝ) * t : ℝ) : 𝕜) • uHat) (((√(n : ℝ) * t : ℝ) : 𝕜) • (uHat - α • w))
  have ht1 : ‖((‖u‖ - √(n : ℝ) * t : ℝ) : 𝕜) • uHat‖ ^ 2 = (‖u‖ - √(n : ℝ) * t) ^ 2 := by
    rw [norm_smul, RCLike.norm_ofReal, huHat_norm, mul_one, sq_abs]
  have ht2 : ‖((√(n : ℝ) * t : ℝ) : 𝕜) • (uHat - α • w)‖ ^ 2 =
      (n : ℝ) * t ^ 2 * ‖uHat - α • w‖ ^ 2 := by
    rw [norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  linarith [h1, ht1, ht2]

private lemma vTilde_eq_main_add_rem {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ} (hn : 2 ≤ n)
    {w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n)} (hw : IsMaximalETF 𝕜 w)
    {t : Fin N → ℝ}
    {A : Fin (Matrix.gerzonBound 𝕜 n) → Finset (Fin N)}
    (hpair : Pairwise (fun k₁ k₂ ↦ Disjoint (A k₁) (A k₂)))
    {s : Fin N → Fin (Matrix.gerzonBound 𝕜 n)} (hs : ∀ k, ∀ i ∈ A k, s i = k)
    {α : Fin N → 𝕜} (hα : ∀ i, ‖α i‖ = 1) (j : Fin N) :
    let d := Matrix.gerzonBound 𝕜 n
    let δ := konigTomczakBound 𝕜 n
    ∑ i ∈ Finset.univ.biUnion A,
        (t i : 𝕜) • (star (α i) * α j * scalarSign ⟪w (s j), w (s i)⟫_𝕜) •
          (((√(n : ℝ) * t i : ℝ) : 𝕜) • (α i • w (s i))) =
      ((δ / √(n : ℝ) : ℝ) : 𝕜) • (α j • w (s j)) +
        ((√(n : ℝ) : ℝ) : 𝕜) • (α j • ∑ k : Fin d,
          ((((∑ i ∈ A k, (t i) ^ 2) - 1 / (d : ℝ)) : ℝ) : 𝕜) •
            scalarSign ⟪w (s j), w k⟫_𝕜 • w k) := by
  intro d δ
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hd_gt : 1 < d := Matrix.one_lt_gerzonBound 𝕜 (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hδ_pos : 0 < δ := konigTomczakBound_pos 𝕜 (by omega)
  have hinner (k : Fin d) :
      ∑ i ∈ A k, (t i : 𝕜) • (star (α i) * α j * scalarSign ⟪w (s j), w (s i)⟫_𝕜) •
          (((√(n : ℝ) * t i : ℝ) : 𝕜) • (α i • w (s i))) =
        ((√(n : ℝ) : ℝ) : 𝕜) • (α j •
          ((((∑ i ∈ A k, (t i) ^ 2) : ℝ) : 𝕜) • scalarSign ⟪w (s j), w k⟫_𝕜 • w k)) := by
    have hterm (i : Fin N) (hi : i ∈ A k) :
        (t i : 𝕜) • (star (α i) * α j * scalarSign ⟪w (s j), w (s i)⟫_𝕜) •
            (((√(n : ℝ) * t i : ℝ) : 𝕜) • (α i • w (s i))) =
          (((t i) ^ 2 : ℝ) : 𝕜) •
            (((√(n : ℝ) : ℝ) : 𝕜) • (α j • scalarSign ⟪w (s j), w k⟫_𝕜 • w k)) := by
      rw [hs k i hi]
      simp only [smul_smul]
      congr 1
      have hunit : star (α i) * α i = 1 := by
        rw [RCLike.star_def, RCLike.conj_mul, hα i, RCLike.ofReal_one, one_pow]
      rw [RCLike.ofReal_mul, RCLike.ofReal_pow]
      linear_combination
        ((t i : 𝕜) ^ 2 * (√(n : ℝ) : 𝕜) * α j * scalarSign ⟪w (s j), w k⟫_𝕜) * hunit
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul]
    have hcast : (∑ i ∈ A k, (((t i) ^ 2 : ℝ) : 𝕜)) = (((∑ i ∈ A k, (t i) ^ 2) : ℝ) : 𝕜) := by
      push_cast; rfl
    rw [hcast]
    simp only [smul_smul]
    congr 1; ring
  rw [Finset.sum_biUnion fun _ _ _ _ hne ↦ hpair hne,
    Finset.sum_congr rfl fun k _ ↦ hinner k, ← Finset.smul_sum, ← Finset.smul_sum]
  have hsplit : ∑ k : Fin d,
        ((((∑ i ∈ A k, (t i) ^ 2) : ℝ) : 𝕜) • scalarSign ⟪w (s j), w k⟫_𝕜 • w k) =
      ((1 / (d : ℝ) : ℝ) : 𝕜) • (∑ k : Fin d, scalarSign ⟪w (s j), w k⟫_𝕜 • w k) +
        ∑ k : Fin d, ((((∑ i ∈ A k, (t i) ^ 2) - 1 / (d : ℝ)) : ℝ) : 𝕜) •
          scalarSign ⟪w (s j), w k⟫_𝕜 • w k := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← add_smul, ← RCLike.ofReal_add]; congr 2; ring
  have hetf : ((√(n : ℝ) : ℝ) : 𝕜) • (((1 / (d : ℝ) : ℝ) : 𝕜) •
      ∑ k : Fin d, scalarSign ⟪w (s j), w k⟫_𝕜 • w k) =
      ((δ / √(n : ℝ) : ℝ) : 𝕜) • w (s j) := by
    conv_rhs => rw [hw.eq_smul_sum_scalarSign hn (s j)]
    rw [smul_smul, smul_smul, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul]
    congr 2
    have hsq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    change √(n : ℝ) * (1 / (d : ℝ)) = (δ / √(n : ℝ)) * ((n : ℝ) / ((d : ℝ) * δ))
    field_simp [hd_pos.ne', hδ_pos.ne', hsn_pos.ne']; rw [hsq]
  rw [hsplit, smul_add, smul_add]
  congr 1
  rw [smul_comm ((√(n : ℝ) : ℝ) : 𝕜) (α j), hetf, smul_comm]

private lemma vTilde_sub_bound {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ} (hn : 2 ≤ n)
    {w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n)} (hw : IsMaximalETF 𝕜 w)
    {t : Fin N → ℝ} (ht1 : ∑ i : Fin N, (t i) ^ 2 = 1)
    {A : Fin (Matrix.gerzonBound 𝕜 n) → Finset (Fin N)}
    (hpair : Pairwise (fun k₁ k₂ ↦ Disjoint (A k₁) (A k₂)))
    {s : Fin N → Fin (Matrix.gerzonBound 𝕜 n)} (hs : ∀ k, ∀ i ∈ A k, s i = k)
    {α : Fin N → 𝕜} (hα : ∀ i, ‖α i‖ = 1) :
    let d := Matrix.gerzonBound 𝕜 n
    let δ := konigTomczakBound 𝕜 n
    let I := Finset.univ.biUnion A
    ∑ j ∈ I,
      ‖((√(n : ℝ) * t j : ℝ) : 𝕜) • (α j • w (s j)) -
        ((((n : ℝ) * t j / δ : ℝ) : 𝕜)) •
          ∑ i ∈ I, (t i : 𝕜) • (star (α i) * α j * scalarSign ⟪w (s j), w (s i)⟫_𝕜) •
            (((√(n : ℝ) * t i : ℝ) : 𝕜) • (α i • w (s i)))‖ ^ 2 ≤
      ((n : ℝ) ^ 3 / δ ^ 2) *
        (∑ k : Fin d, |(∑ i ∈ A k, (t i) ^ 2) - 1 / (d : ℝ)|) ^ 2 := by
  intro d δ I
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hδ_pos : 0 < δ := konigTomczakBound_pos 𝕜 (by omega)
  let γ : Fin d → ℝ := fun k ↦ (∑ i ∈ A k, (t i) ^ 2) - 1 / (d : ℝ)
  let R : Fin N → EuclideanSpace 𝕜 (Fin n) := fun j ↦
    ((√(n : ℝ) : ℝ) : 𝕜) • (α j • ∑ k : Fin d, ((γ k : ℝ) : 𝕜) • scalarSign ⟪w (s j), w k⟫_𝕜 • w k)
  have hR_bound (j : Fin N) : ‖R j‖ ≤ √(n : ℝ) * ∑ k : Fin d, |γ k| := by
    dsimp [R]
    rw [norm_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos hsn_pos, hα j, one_mul]
    exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq <| Finset.sum_congr rfl fun k _ ↦ by
      rw [norm_smul, norm_smul, RCLike.norm_ofReal, norm_scalarSign, hw.norm_eq_one k,
        mul_one, mul_one]) hsn_pos.le
  have hpt (j : Fin N) :
      ‖((√(n : ℝ) * t j : ℝ) : 𝕜) • (α j • w (s j)) -
        ((((n : ℝ) * t j / δ : ℝ) : 𝕜)) •
          ∑ i ∈ I, (t i : 𝕜) • (star (α i) * α j * scalarSign ⟪w (s j), w (s i)⟫_𝕜) •
            (((√(n : ℝ) * t i : ℝ) : 𝕜) • (α i • w (s i)))‖ ^ 2 ≤
        ((n : ℝ) ^ 3 / δ ^ 2) * (t j) ^ 2 * (∑ k : Fin d, |γ k|) ^ 2 := by
    have hdiff : ((√(n : ℝ) * t j : ℝ) : 𝕜) • (α j • w (s j)) -
        ((((n : ℝ) * t j / δ : ℝ) : 𝕜)) •
          ∑ i ∈ I, (t i : 𝕜) • (star (α i) * α j * scalarSign ⟪w (s j), w (s i)⟫_𝕜) •
            (((√(n : ℝ) * t i : ℝ) : 𝕜) • (α i • w (s i))) =
        -((((n : ℝ) * t j / δ : ℝ) : 𝕜)) • R j := by
      rw [vTilde_eq_main_add_rem hn hw hpair hs hα j, smul_add]
      have hmain : ((((n : ℝ) * t j / δ : ℝ) : 𝕜)) •
          (((δ / √(n : ℝ) : ℝ) : 𝕜) • (α j • w (s j))) =
          ((√(n : ℝ) * t j : ℝ) : 𝕜) • (α j • w (s j)) := by
        rw [smul_smul, ← RCLike.ofReal_mul]
        congr 2
        have hsq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
        field_simp [hδ_pos.ne', hsn_pos.ne']; rw [hsq]; ring
      change ((√(n : ℝ) * t j : ℝ) : 𝕜) • (α j • w (s j)) -
          (((((n : ℝ) * t j / δ : ℝ) : 𝕜)) • (((δ / √(n : ℝ) : ℝ) : 𝕜) • (α j • w (s j))) +
            ((((n : ℝ) * t j / δ : ℝ) : 𝕜)) • R j) =
        -((((n : ℝ) * t j / δ : ℝ) : 𝕜)) • R j
      rw [hmain, sub_add_cancel_left, neg_smul]
    rw [hdiff, neg_smul, norm_neg, norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs]
    have hR_sq : ‖R j‖ ^ 2 ≤ (n : ℝ) * (∑ k : Fin d, |γ k|) ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (hR_bound j) 2).trans_eq <| by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    exact (mul_le_mul_of_nonneg_left hR_sq (sq_nonneg _)).trans_eq (by ring)
  have htI_le : ∑ j ∈ I, (t j) ^ 2 ≤ 1 :=
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans_eq ht1
  calc _ ≤ ∑ j ∈ I, ((n : ℝ) ^ 3 / δ ^ 2) * (t j) ^ 2 * (∑ k : Fin d, |γ k|) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ hpt j
    _ = ((n : ℝ) ^ 3 / δ ^ 2) * (∑ k : Fin d, |γ k|) ^ 2 * (∑ j ∈ I, (t j) ^ 2) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ((n : ℝ) ^ 3 / δ ^ 2) * (∑ k : Fin d, |γ k|) ^ 2 :=
        (mul_le_mul_of_nonneg_left htI_le (by positivity)).trans_eq (mul_one _)

private lemma inner_uTilde_eq {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    {w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n)}
    {t : Fin N → ℝ} {s : Fin N → Fin (Matrix.gerzonBound 𝕜 n)} {α : Fin N → 𝕜} (i j : Fin N) :
    ⟪((√(n : ℝ) * t j : ℝ) : 𝕜) • (α j • w (s j)),
      ((√(n : ℝ) * t i : ℝ) : 𝕜) • (α i • w (s i))⟫_𝕜 =
      (((n : ℝ) * t i * t j : ℝ) : 𝕜) * (star (α j) * α i * ⟪w (s j), w (s i)⟫_𝕜) := by
  rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    RCLike.conj_ofReal, ← RCLike.star_def, RCLike.ofReal_mul, RCLike.ofReal_mul,
    RCLike.ofReal_mul, RCLike.ofReal_mul]
  have hsq : ((√(n : ℝ) : ℝ) : 𝕜) * ((√(n : ℝ) : ℝ) : 𝕜) = ((n : ℝ) : 𝕜) := by
    rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  calc ((√(n : ℝ) : 𝕜) * (t j : 𝕜)) *
        ((√(n : ℝ) : 𝕜) * (t i : 𝕜) * (star (α j) * (α i * ⟪w (s j), w (s i)⟫_𝕜)))
      = (((√(n : ℝ) : 𝕜) * (√(n : ℝ) : 𝕜)) * (t i : 𝕜) * (t j : 𝕜)) *
          (star (α j) * α i * ⟪w (s j), w (s i)⟫_𝕜) := by ring
    _ = ((n : ℝ) : 𝕜) * (t i : 𝕜) * (t j : 𝕜) *
          (star (α j) * α i * ⟪w (s j), w (s i)⟫_𝕜) := by rw [hsq]

private lemma norm_inner_w_ge {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    {w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n)} (hw : IsMaximalETF 𝕜 w)
    (k l : Fin (Matrix.gerzonBound 𝕜 n)) :
    Matrix.welchMaxCoherence 𝕜 n ≤ ‖⟪w l, w k⟫_𝕜‖ := by
  by_cases hlk : l = k
  · subst hlk
    rw [inner_self_eq_norm_sq_to_K, hw.norm_eq_one l, RCLike.ofReal_one, one_pow, norm_one]
    exact (Matrix.welchMaxCoherence_lt_one 𝕜 (by omega)).le
  · rw [hw.norm_inner_of_ne hlk]

private lemma polarization_uTilde {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ} (hn : 2 ≤ n)
    {w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n)} (hw : IsMaximalETF 𝕜 w)
    {t : Fin N → ℝ} (ht0 : ∀ i, 0 ≤ t i)
    {s : Fin N → Fin (Matrix.gerzonBound 𝕜 n)} {α : Fin N → 𝕜} (hα : ∀ i, ‖α i‖ = 1)
    {z : 𝕜} (hz : ‖z‖ = 1) (i j : Fin N) :
    let uTilde : Fin N → EuclideanSpace 𝕜 (Fin n) :=
      fun r ↦ ((√(n : ℝ) * t r : ℝ) : 𝕜) • (α r • w (s r))
    ‖⟪uTilde j, uTilde i⟫_𝕜‖ - RCLike.re (⟪uTilde j, uTilde i⟫_𝕜 * z) =
      (1 / 2 : ℝ) * ‖⟪uTilde j, uTilde i⟫_𝕜‖ *
        ‖z - star (α i) * α j * scalarSign ⟪w (s j), w (s i)⟫_𝕜‖ ^ 2 := by
  intro uTilde
  by_cases ht : t i * t j = 0
  · have h0 : ⟪uTilde j, uTilde i⟫_𝕜 = 0 := by
      dsimp [uTilde]; rw [inner_uTilde_eq, mul_assoc, ht, mul_zero, RCLike.ofReal_zero, zero_mul]
    simp [h0]
  · have ht_pos : 0 < (n : ℝ) * t i * t j := by
      rw [mul_assoc]
      exact mul_pos (Nat.cast_pos.mpr (by omega))
        (lt_of_le_of_ne (mul_nonneg (ht0 i) (ht0 j)) (Ne.symm ht))
    have hw_ne : ⟪w (s j), w (s i)⟫_𝕜 ≠ 0 :=
      norm_ne_zero_iff.mp ((Matrix.welchMaxCoherence_pos 𝕜 n).trans_le
        (norm_inner_w_ge hn hw (s i) (s j))).ne'
    have hη : ‖star (α j) * α i‖ = 1 := by rw [norm_mul, norm_star, hα j, hα i, mul_one]
    have hsgn : scalarSign ⟪uTilde j, uTilde i⟫_𝕜 =
        star (α i) * α j * scalarSign ⟪w (s j), w (s i)⟫_𝕜 := by
      dsimp [uTilde]
      rw [inner_uTilde_eq, scalarSign_mul_ofReal_pos ht_pos,
        scalarSign_mul_of_norm_eq_one hη hw_ne, star_mul, star_star, RCLike.star_def]
    have hpol := norm_sub_re_mul_eq_half_norm_mul_sq ⟪uTilde j, uTilde i⟫_𝕜 hz
    rwa [hsgn, norm_sub_rev] at hpol

private lemma sum_uTilde_inner_eq {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    {w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n)}
    {t : Fin N → ℝ} (ht0 : ∀ i, 0 ≤ t i)
    {A : Fin (Matrix.gerzonBound 𝕜 n) → Finset (Fin N)}
    (hpair : Pairwise (fun k₁ k₂ ↦ Disjoint (A k₁) (A k₂)))
    {s : Fin N → Fin (Matrix.gerzonBound 𝕜 n)} (hs : ∀ k, ∀ i ∈ A k, s i = k)
    {α : Fin N → 𝕜} (hα : ∀ i, ‖α i‖ = 1) :
    let I := Finset.univ.biUnion A
    let uTilde : Fin N → EuclideanSpace 𝕜 (Fin n) :=
      fun r ↦ ((√(n : ℝ) * t r : ℝ) : 𝕜) • (α r • w (s r))
    ∑ i ∈ I, ∑ j ∈ I, t i * t j * ‖⟪uTilde j, uTilde i⟫_𝕜‖ =
      (n : ℝ) * ∑ k : Fin (Matrix.gerzonBound 𝕜 n), ∑ l : Fin (Matrix.gerzonBound 𝕜 n),
        (∑ i ∈ A k, (t i) ^ 2) * (∑ j ∈ A l, (t j) ^ 2) * ‖⟪w l, w k⟫_𝕜‖ := by
  intro I uTilde
  have hnorm (i j : Fin N) :
      ‖⟪uTilde j, uTilde i⟫_𝕜‖ = (n : ℝ) * t i * t j * ‖⟪w (s j), w (s i)⟫_𝕜‖ := by
    dsimp [uTilde]
    rw [inner_uTilde_eq, norm_mul, norm_mul, norm_mul, RCLike.norm_ofReal,
      abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (ht0 i)) (ht0 j)),
      norm_star, hα j, hα i, mul_one, one_mul]
  have hbi (f : Fin N → ℝ) :
      ∑ i ∈ I, f i = ∑ k : Fin (Matrix.gerzonBound 𝕜 n), ∑ i ∈ A k, f i :=
    Finset.sum_biUnion fun _ _ _ _ hne ↦ hpair hne
  rw [hbi]; simp_rw [hbi]; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  calc ∑ i ∈ A k, ∑ j ∈ A l, t i * t j * ‖⟪uTilde j, uTilde i⟫_𝕜‖
      = ((n : ℝ) * ‖⟪w l, w k⟫_𝕜‖) * ∑ i ∈ A k, ∑ j ∈ A l, (t i) ^ 2 * (t j) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hnorm i j, hs k i hi, hs l j hj]; ring
    _ = (n : ℝ) * ((∑ i ∈ A k, (t i) ^ 2) * (∑ j ∈ A l, (t j) ^ 2) * ‖⟪w l, w k⟫_𝕜‖) := by
        rw [← sum_mul_sum_eq]; ring

private lemma etf_double_sum_eq_konigTomczakBound {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    {w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n)} (hw : IsMaximalETF 𝕜 w) :
    let d := Matrix.gerzonBound 𝕜 n
    (n : ℝ) * ∑ k : Fin d, ∑ l : Fin d,
      (1 / (d : ℝ)) * (1 / (d : ℝ)) * ‖⟪w l, w k⟫_𝕜‖ = konigTomczakBound 𝕜 n := by
  intro d
  have hd_gt : 1 < d := Matrix.one_lt_gerzonBound 𝕜 (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hrow (k : Fin d) :
      ∑ l : Fin d, ‖⟪w l, w k⟫_𝕜‖ = ((d : ℝ) - 1) * Matrix.welchMaxCoherence 𝕜 n + 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have hdiag : ‖⟪w k, w k⟫_𝕜‖ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hw.norm_eq_one k, RCLike.ofReal_one, one_pow, norm_one]
    have hoff : ∑ l ∈ Finset.univ.erase k, ‖⟪w l, w k⟫_𝕜‖ =
        ((d : ℝ) - 1) * Matrix.welchMaxCoherence 𝕜 n := by
      rw [Finset.sum_congr rfl fun l hl ↦ hw.norm_inner_of_ne (Finset.ne_of_mem_erase hl),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    rw [hdiag, hoff]; ring
  calc (n : ℝ) * ∑ k : Fin d, ∑ l : Fin d, (1 / (d : ℝ)) * (1 / (d : ℝ)) * ‖⟪w l, w k⟫_𝕜‖
      = (n : ℝ) * ∑ _k : Fin d,
          (1 / (d : ℝ)) * (1 / (d : ℝ)) * (((d : ℝ) - 1) * Matrix.welchMaxCoherence 𝕜 n + 1) := by
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.mul_sum, hrow k]
    _ = ((n : ℝ) / d) * (((d : ℝ) - 1) * Matrix.welchMaxCoherence 𝕜 n + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hd_pos.ne']
    _ = konigTomczakBound 𝕜 n := (konigTomczakBound_eq_etf_formula 𝕜 hn).symm

private lemma sum_prod_inner_le {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    {u : Fin N → EuclideanSpace 𝕜 (Fin n)} {t : Fin N → ℝ} (ht0 : ∀ i, 0 ≤ t i)
    (S T : Finset (Fin N)) :
    ∑ i ∈ S, ∑ j ∈ T, t i * t j * ‖⟪u j, u i⟫_𝕜‖ ≤
      (∑ i ∈ S, t i * ‖u i‖) * (∑ j ∈ T, t j * ‖u j‖) := by
  calc ∑ i ∈ S, ∑ j ∈ T, t i * t j * ‖⟪u j, u i⟫_𝕜‖
      ≤ ∑ i ∈ S, ∑ j ∈ T, (t i * ‖u i‖) * (t j * ‖u j‖) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          (mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜 := 𝕜) (u j) (u i))
            (mul_nonneg (ht0 i) (ht0 j))).trans_eq (by ring)
    _ = (∑ i ∈ S, t i * ‖u i‖) * (∑ j ∈ T, t j * ‖u j‖) := (sum_mul_sum_eq _ _ _ _).symm

private lemma delta_sub_deltaPrime_le {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    {u : Fin N → EuclideanSpace 𝕜 (Fin n)} (hu : HasTightFrameConstant 𝕜 1 u)
    {t : Fin N → ℝ} (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∑ i : Fin N, (t i) ^ 2 = 1)
    {A₀ I : Finset (Fin N)} (hdisj : Disjoint A₀ I) (hcov : A₀ ∪ I = Finset.univ) :
    0 ≤ (∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖⟪u j, u i⟫_𝕜‖) -
          (∑ i ∈ I, ∑ j ∈ I, t i * t j * ‖⟪u j, u i⟫_𝕜‖) ∧
      (∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖⟪u j, u i⟫_𝕜‖) -
          (∑ i ∈ I, ∑ j ∈ I, t i * t j * ‖⟪u j, u i⟫_𝕜‖) ≤
        2 * √(n : ℝ) * √(∑ i ∈ A₀, (t i) ^ 2) * √(∑ i ∈ A₀, ‖u i‖ ^ 2) := by
  have hsplit :
      (∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖⟪u j, u i⟫_𝕜‖) -
          (∑ i ∈ I, ∑ j ∈ I, t i * t j * ‖⟪u j, u i⟫_𝕜‖) =
        (∑ i ∈ A₀, ∑ j : Fin N, t i * t j * ‖⟪u j, u i⟫_𝕜‖) +
          (∑ i ∈ I, ∑ j ∈ A₀, t i * t j * ‖⟪u j, u i⟫_𝕜‖) := by
    have h1 : ∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖⟪u j, u i⟫_𝕜‖ =
        (∑ i ∈ A₀, ∑ j : Fin N, t i * t j * ‖⟪u j, u i⟫_𝕜‖) +
          (∑ i ∈ I, ∑ j : Fin N, t i * t j * ‖⟪u j, u i⟫_𝕜‖) := by
      rw [← Finset.sum_union hdisj, hcov]
    have h2 : ∑ i ∈ I, ∑ j : Fin N, t i * t j * ‖⟪u j, u i⟫_𝕜‖ =
        (∑ i ∈ I, ∑ j ∈ A₀, t i * t j * ‖⟪u j, u i⟫_𝕜‖) +
          (∑ i ∈ I, ∑ j ∈ I, t i * t j * ‖⟪u j, u i⟫_𝕜‖) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_union hdisj, hcov]
    linarith
  rw [hsplit]
  refine ⟨add_nonneg
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (ht0 i) (ht0 j)) (norm_nonneg _))
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (ht0 i) (ht0 j)) (norm_nonneg _)), ?_⟩
  have hA0_cs : ∑ i ∈ A₀, t i * ‖u i‖ ≤ √(∑ i ∈ A₀, (t i) ^ 2) * √(∑ i ∈ A₀, ‖u i‖ ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq A₀ t (fun i ↦ ‖u i‖))
  have hall : ∑ i : Fin N, t i * ‖u i‖ ≤ √(n : ℝ) := sum_mul_norm_le_sqrt hu ht1
  have hI_le : ∑ i ∈ I, t i * ‖u i‖ ≤ √(n : ℝ) :=
    (Finset.sum_le_univ_sum_of_nonneg fun i ↦ mul_nonneg (ht0 i) (norm_nonneg _)).trans hall
  have hnn (S : Finset (Fin N)) : 0 ≤ ∑ i ∈ S, t i * ‖u i‖ :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (ht0 i) (norm_nonneg _)
  have hp1 := (sum_prod_inner_le ht0 A₀ Finset.univ).trans
    (mul_le_mul hA0_cs hall (hnn _) (by positivity))
  have hp2 := (sum_prod_inner_le ht0 I A₀).trans
    (mul_le_mul hI_le hA0_cs (hnn _) (Real.sqrt_nonneg _))
  linarith

private lemma sum_inner_diff_le {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    {u uTilde : Fin N → EuclideanSpace 𝕜 (Fin n)} (hu : HasTightFrameConstant 𝕜 1 u)
    {t : Fin N → ℝ} (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∑ i : Fin N, (t i) ^ 2 = 1)
    (huTilde_norm : ∀ i, ‖uTilde i‖ = √(n : ℝ) * t i) (I : Finset (Fin N)) :
    ∑ i ∈ I, ∑ j ∈ I, t i * t j * ‖⟪u j, u i⟫_𝕜 - ⟪uTilde j, uTilde i⟫_𝕜‖ ≤
      2 * √(n : ℝ) * √(∑ i ∈ I, ‖u i - uTilde i‖ ^ 2) := by
  have hdiff_le (i j : Fin N) :
      ‖⟪u j, u i⟫_𝕜 - ⟪uTilde j, uTilde i⟫_𝕜‖ ≤
        ‖u i - uTilde i‖ * ‖u j‖ + ‖uTilde i‖ * ‖u j - uTilde j‖ := by
    have hsp : ⟪u j, u i⟫_𝕜 - ⟪uTilde j, uTilde i⟫_𝕜 =
        ⟪u j, u i - uTilde i⟫_𝕜 + ⟪u j - uTilde j, uTilde i⟫_𝕜 := by
      rw [inner_sub_right, inner_sub_left]; ring
    rw [hsp]
    exact (norm_add_le _ _).trans <|
      (add_le_add (norm_inner_le_norm (𝕜 := 𝕜) _ _)
        (norm_inner_le_norm (𝕜 := 𝕜) _ _)).trans_eq (by ring)
  have htI_le : ∑ i ∈ I, (t i) ^ 2 ≤ 1 :=
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans_eq ht1
  have hcs_diff : ∑ i ∈ I, t i * ‖u i - uTilde i‖ ≤ √(∑ i ∈ I, ‖u i - uTilde i‖ ^ 2) := by
    have h1 : (∑ i ∈ I, t i * ‖u i - uTilde i‖) ^ 2 ≤ ∑ i ∈ I, ‖u i - uTilde i‖ ^ 2 :=
      (Finset.sum_mul_sq_le_sq_mul_sq I t (fun i ↦ ‖u i - uTilde i‖)).trans <|
        (mul_le_mul_of_nonneg_right htI_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq
          (one_mul _)
    exact Real.le_sqrt_of_sq_le h1
  have huI : ∑ j ∈ I, t j * ‖u j‖ ≤ √(n : ℝ) :=
    (Finset.sum_le_univ_sum_of_nonneg fun j ↦ mul_nonneg (ht0 j) (norm_nonneg _)).trans
      (sum_mul_norm_le_sqrt hu ht1)
  have huTildeI : ∑ i ∈ I, t i * ‖uTilde i‖ ≤ √(n : ℝ) := by
    have heq : ∑ i ∈ I, t i * ‖uTilde i‖ = √(n : ℝ) * ∑ i ∈ I, (t i) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [huTilde_norm i]; ring
    rw [heq]; exact (mul_le_mul_of_nonneg_left htI_le (Real.sqrt_nonneg _)).trans_eq (mul_one _)
  have hp1 := mul_le_mul hcs_diff huI
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (ht0 j) (norm_nonneg _)) (Real.sqrt_nonneg _)
  have hp2 := mul_le_mul huTildeI hcs_diff
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (ht0 j) (norm_nonneg _)) (Real.sqrt_nonneg _)
  calc ∑ i ∈ I, ∑ j ∈ I, t i * t j * ‖⟪u j, u i⟫_𝕜 - ⟪uTilde j, uTilde i⟫_𝕜‖
      ≤ ∑ i ∈ I, ∑ j ∈ I,
          ((t i * ‖u i - uTilde i‖) * (t j * ‖u j‖) +
            (t i * ‖uTilde i‖) * (t j * ‖u j - uTilde j‖)) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          (mul_le_mul_of_nonneg_left (hdiff_le i j) (mul_nonneg (ht0 i) (ht0 j))).trans_eq (by ring)
    _ = (∑ i ∈ I, t i * ‖u i - uTilde i‖) * (∑ j ∈ I, t j * ‖u j‖) +
          (∑ i ∈ I, t i * ‖uTilde i‖) * (∑ j ∈ I, t j * ‖u j - uTilde j‖) := by
        simp_rw [Finset.sum_add_distrib, ← sum_mul_sum_eq]
    _ ≤ 2 * √(n : ℝ) * √(∑ i ∈ I, ‖u i - uTilde i‖ ^ 2) := by linarith

private lemma sum_weighted_signSum_sq_le {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    {t : Fin N → ℝ} (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∑ i : Fin N, (t i) ^ 2 = 1)
    {H : Fin N → Fin N → 𝕜} (hH : ∀ i j, ‖H i j‖ = 1)
    (y : Fin N → EuclideanSpace 𝕜 (Fin n)) (S I : Finset (Fin N)) :
    ∑ j ∈ I, ‖∑ i ∈ S, ((t i * t j : ℝ) : 𝕜) • H i j • y i‖ ^ 2 ≤ ∑ i ∈ S, ‖y i‖ ^ 2 := by
  have ht_le (T : Finset (Fin N)) : ∑ i ∈ T, (t i) ^ 2 ≤ 1 :=
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans_eq ht1
  have hpt (j : Fin N) :
      ‖∑ i ∈ S, ((t i * t j : ℝ) : 𝕜) • H i j • y i‖ ^ 2 ≤
        (t j) ^ 2 * ∑ i ∈ S, ‖y i‖ ^ 2 := by
    have h1 : ‖∑ i ∈ S, ((t i * t j : ℝ) : 𝕜) • H i j • y i‖ ≤ t j * ∑ i ∈ S, t i * ‖y i‖ :=
      (norm_sum_le _ _).trans_eq <| by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_smul, norm_smul, RCLike.norm_ofReal,
          abs_of_nonneg (mul_nonneg (ht0 i) (ht0 j)), hH i j, one_mul]; ring
    have hsq : ‖∑ i ∈ S, ((t i * t j : ℝ) : 𝕜) • H i j • y i‖ ^ 2 ≤
        (t j) ^ 2 * (∑ i ∈ S, t i * ‖y i‖) ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (mul_pow _ _ _)
    have hcs : (∑ i ∈ S, t i * ‖y i‖) ^ 2 ≤ ∑ i ∈ S, ‖y i‖ ^ 2 :=
      (Finset.sum_mul_sq_le_sq_mul_sq S t (fun i ↦ ‖y i‖)).trans <|
        (mul_le_mul_of_nonneg_right (ht_le S)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq (one_mul _)
    exact hsq.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg _))
  calc ∑ j ∈ I, ‖∑ i ∈ S, ((t i * t j : ℝ) : 𝕜) • H i j • y i‖ ^ 2
      ≤ (∑ j ∈ I, (t j) ^ 2) * ∑ i ∈ S, ‖y i‖ ^ 2 := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j _ ↦ hpt j
    _ ≤ ∑ i ∈ S, ‖y i‖ ^ 2 :=
        (mul_le_mul_of_nonneg_right (ht_le I)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq (one_mul _)

private lemma sum_I_xDiff_sq_le {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    {u uTilde : Fin N → EuclideanSpace 𝕜 (Fin n)}
    {t : Fin N → ℝ} (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∑ i : Fin N, (t i) ^ 2 = 1)
    (huTilde_norm : ∀ i, ‖uTilde i‖ = √(n : ℝ) * t i)
    {H HTilde : Fin N → Fin N → 𝕜} (hH : ∀ i j, ‖H i j‖ = 1)
    {A₀ I : Finset (Fin N)} (hdisj : Disjoint A₀ I) (hcov : A₀ ∪ I = Finset.univ) :
    ∑ j ∈ I,
      ‖(t j : 𝕜) • (∑ i : Fin N, (t i : 𝕜) • H i j • u i) -
        (t j : 𝕜) • (∑ i ∈ I, (t i : 𝕜) • HTilde i j • uTilde i)‖ ^ 2 ≤
      3 * (∑ i ∈ I, ‖u i - uTilde i‖ ^ 2) +
        3 * (n : ℝ) * (∑ i ∈ I, ∑ j ∈ I, (t i) ^ 2 * (t j) ^ 2 * ‖H i j - HTilde i j‖ ^ 2) +
        3 * (∑ i ∈ A₀, ‖u i‖ ^ 2) := by
  let Aj : Fin N → EuclideanSpace 𝕜 (Fin n) :=
    fun j ↦ ∑ i ∈ I, ((t i * t j : ℝ) : 𝕜) • H i j • (u i - uTilde i)
  let Bj : Fin N → EuclideanSpace 𝕜 (Fin n) :=
    fun j ↦ ∑ i ∈ I, ((t i * t j : ℝ) : 𝕜) • (H i j - HTilde i j) • uTilde i
  let Cj : Fin N → EuclideanSpace 𝕜 (Fin n) :=
    fun j ↦ ∑ i ∈ A₀, ((t i * t j : ℝ) : 𝕜) • H i j • u i
  have hdecomp (j : Fin N) :
      (t j : 𝕜) • (∑ i : Fin N, (t i : 𝕜) • H i j • u i) -
        (t j : 𝕜) • (∑ i ∈ I, (t i : 𝕜) • HTilde i j • uTilde i) = Aj j + Bj j + Cj j := by
    rw [Finset.smul_sum, Finset.smul_sum, ← hcov, Finset.sum_union hdisj, add_sub_assoc,
      ← Finset.sum_sub_distrib]
    have hC : ∑ i ∈ A₀, (t j : 𝕜) • (t i : 𝕜) • H i j • u i = Cj j :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [smul_smul, RCLike.ofReal_mul, mul_comm (t i : 𝕜) (t j : 𝕜)]
    have hAB : ∑ i ∈ I,
        ((t j : 𝕜) • (t i : 𝕜) • H i j • u i - (t j : 𝕜) • (t i : 𝕜) • HTilde i j • uTilde i) =
        Aj j + Bj j := by
      dsimp [Aj, Bj]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← smul_sub, ← smul_sub, smul_smul, ← RCLike.ofReal_mul, mul_comm (t j) (t i),
        ← smul_add]
      congr 1; rw [smul_sub, sub_smul]; abel
    rw [hC, hAB, add_comm]
  have hA := sum_weighted_signSum_sq_le ht0 ht1 hH (fun i ↦ u i - uTilde i) I I
  have hC := sum_weighted_signSum_sq_le ht0 ht1 hH u A₀ I
  have hB : ∑ j ∈ I, ‖Bj j‖ ^ 2 ≤
      (n : ℝ) * ∑ i ∈ I, ∑ j ∈ I, (t i) ^ 2 * (t j) ^ 2 * ‖H i j - HTilde i j‖ ^ 2 := by
    have huT_sq : ∑ i ∈ I, ‖uTilde i‖ ^ 2 ≤ (n : ℝ) := by
      have heq : ∑ i ∈ I, ‖uTilde i‖ ^ 2 = (n : ℝ) * ∑ i ∈ I, (t i) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [huTilde_norm i, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      rw [heq]
      exact (mul_le_mul_of_nonneg_left
        ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans_eq ht1)
        (Nat.cast_nonneg n)).trans_eq (mul_one _)
    have hpt (j : Fin N) :
        ‖Bj j‖ ^ 2 ≤ (n : ℝ) * ∑ i ∈ I, (t i) ^ 2 * (t j) ^ 2 * ‖H i j - HTilde i j‖ ^ 2 := by
      have h1 : ‖Bj j‖ ≤ ∑ i ∈ I, ‖uTilde i‖ * (t i * t j * ‖H i j - HTilde i j‖) :=
        (norm_sum_le _ _).trans_eq <| Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, norm_smul, RCLike.norm_ofReal,
            abs_of_nonneg (mul_nonneg (ht0 i) (ht0 j))]; ring
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq I (fun i ↦ ‖uTilde i‖)
        (fun i ↦ t i * t j * ‖H i j - HTilde i j‖)
      have hrew : ∑ i ∈ I, (t i * t j * ‖H i j - HTilde i j‖) ^ 2 =
          ∑ i ∈ I, (t i) ^ 2 * (t j) ^ 2 * ‖H i j - HTilde i j‖ ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hrew] at hcs
      exact ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs).trans
        (mul_le_mul_of_nonneg_right huT_sq (Finset.sum_nonneg fun _ _ ↦ by positivity))
    calc ∑ j ∈ I, ‖Bj j‖ ^ 2
        ≤ ∑ j ∈ I, (n : ℝ) * ∑ i ∈ I, (t i) ^ 2 * (t j) ^ 2 * ‖H i j - HTilde i j‖ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ hpt j
      _ = (n : ℝ) * ∑ i ∈ I, ∑ j ∈ I, (t i) ^ 2 * (t j) ^ 2 * ‖H i j - HTilde i j‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
  have htot : ∑ j ∈ I,
        ‖(t j : 𝕜) • (∑ i : Fin N, (t i : 𝕜) • H i j • u i) -
          (t j : 𝕜) • (∑ i ∈ I, (t i : 𝕜) • HTilde i j • uTilde i)‖ ^ 2 ≤
      3 * (∑ j ∈ I, ‖Aj j‖ ^ 2 + ∑ j ∈ I, ‖Bj j‖ ^ 2 + ∑ j ∈ I, ‖Cj j‖ ^ 2) := by
    calc _ ≤ ∑ j ∈ I, 3 * (‖Aj j‖ ^ 2 + ‖Bj j‖ ^ 2 + ‖Cj j‖ ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ by rw [hdecomp j]; exact norm_add3_sq_le_three _ _ _
      _ = 3 * (∑ j ∈ I, ‖Aj j‖ ^ 2 + ∑ j ∈ I, ‖Bj j‖ ^ 2 + ∑ j ∈ I, ‖Cj j‖ ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  linarith [htot, hA, hB, hC]

private lemma sum_signDiff_weighted_le {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ} (hn : 2 ≤ n)
    {w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n)} (hw : IsMaximalETF 𝕜 w)
    {u : Fin N → EuclideanSpace 𝕜 (Fin n)} {t : Fin N → ℝ} (ht0 : ∀ i, 0 ≤ t i)
    {s : Fin N → Fin (Matrix.gerzonBound 𝕜 n)} {α : Fin N → 𝕜} (hα : ∀ i, ‖α i‖ = 1)
    (I : Finset (Fin N)) :
    let uTilde : Fin N → EuclideanSpace 𝕜 (Fin n) :=
      fun r ↦ ((√(n : ℝ) * t r : ℝ) : 𝕜) • (α r • w (s r))
    (1 / 2 : ℝ) * (n : ℝ) * Matrix.welchMaxCoherence 𝕜 n *
        (∑ i ∈ I, ∑ j ∈ I, (t i) ^ 2 * (t j) ^ 2 *
          ‖scalarSign ⟪u j, u i⟫_𝕜 - star (α i) * α j * scalarSign ⟪w (s j), w (s i)⟫_𝕜‖ ^ 2) ≤
      (∑ i ∈ I, ∑ j ∈ I, t i * t j * ‖⟪uTilde j, uTilde i⟫_𝕜‖) -
        (∑ i ∈ I, ∑ j ∈ I, t i * t j * ‖⟪u j, u i⟫_𝕜‖) +
        ∑ i ∈ I, ∑ j ∈ I, t i * t j * ‖⟪u j, u i⟫_𝕜 - ⟪uTilde j, uTilde i⟫_𝕜‖ := by
  intro uTilde
  let φ := Matrix.welchMaxCoherence 𝕜 n
  have hterm (i j : Fin N) :
      (1 / 2 : ℝ) * (n : ℝ) * φ * ((t i) ^ 2 * (t j) ^ 2 *
        ‖scalarSign ⟪u j, u i⟫_𝕜 - star (α i) * α j * scalarSign ⟪w (s j), w (s i)⟫_𝕜‖ ^ 2) ≤
        t i * t j * ‖⟪uTilde j, uTilde i⟫_𝕜‖ - t i * t j * ‖⟪u j, u i⟫_𝕜‖ +
          t i * t j * ‖⟪u j, u i⟫_𝕜 - ⟪uTilde j, uTilde i⟫_𝕜‖ := by
    let Hij := scalarSign ⟪u j, u i⟫_𝕜
    let Δ := ‖Hij - star (α i) * α j * scalarSign ⟪w (s j), w (s i)⟫_𝕜‖ ^ 2
    have hnorm_uT : (n : ℝ) * φ * t i * t j ≤ ‖⟪uTilde j, uTilde i⟫_𝕜‖ := by
      dsimp [uTilde]
      rw [inner_uTilde_eq, norm_mul, norm_mul, norm_mul, RCLike.norm_ofReal,
        abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (ht0 i)) (ht0 j)),
        norm_star, hα j, hα i, mul_one, one_mul]
      exact (by ring : (n : ℝ) * φ * t i * t j = (n : ℝ) * t i * t j * φ).trans_le
        (mul_le_mul_of_nonneg_left (norm_inner_w_ge hn hw (s i) (s j))
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (ht0 i)) (ht0 j)))
    have hpol := polarization_uTilde hn hw ht0 (s := s) hα (norm_scalarSign ⟪u j, u i⟫_𝕜) i j
    have hre_split : RCLike.re (⟪uTilde j, uTilde i⟫_𝕜 * Hij) =
        ‖⟪u j, u i⟫_𝕜‖ - RCLike.re ((⟪u j, u i⟫_𝕜 - ⟪uTilde j, uTilde i⟫_𝕜) * Hij) := by
      have heq : ⟪uTilde j, uTilde i⟫_𝕜 * Hij =
          ⟪u j, u i⟫_𝕜 * Hij - (⟪u j, u i⟫_𝕜 - ⟪uTilde j, uTilde i⟫_𝕜) * Hij := by ring
      rw [heq, map_sub]; dsimp [Hij]; rw [mul_scalarSign, RCLike.ofReal_re]
    have hre_le : RCLike.re ((⟪u j, u i⟫_𝕜 - ⟪uTilde j, uTilde i⟫_𝕜) * Hij) ≤
        ‖⟪u j, u i⟫_𝕜 - ⟪uTilde j, uTilde i⟫_𝕜‖ :=
      (RCLike.re_le_norm _).trans_eq (by dsimp [Hij]; rw [norm_mul, norm_scalarSign, mul_one])
    have hpol_le : (1 / 2 : ℝ) * ‖⟪uTilde j, uTilde i⟫_𝕜‖ * Δ ≤
        ‖⟪uTilde j, uTilde i⟫_𝕜‖ - ‖⟪u j, u i⟫_𝕜‖ + ‖⟪u j, u i⟫_𝕜 - ⟪uTilde j, uTilde i⟫_𝕜‖ := by
      dsimp [uTilde, Hij, Δ] at hpol hre_split hre_le ⊢; linarith
    have hlow : (1 / 2 : ℝ) * (n : ℝ) * φ * ((t i) ^ 2 * (t j) ^ 2 * Δ) ≤
        t i * t j * ((1 / 2 : ℝ) * ‖⟪uTilde j, uTilde i⟫_𝕜‖ * Δ) := by
      have hΔ : 0 ≤ Δ := sq_nonneg _
      have hmul := mul_le_mul_of_nonneg_right hnorm_uT
        (mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)
          (mul_nonneg (ht0 i) (ht0 j))) hΔ)
      calc (1 / 2 : ℝ) * (n : ℝ) * φ * ((t i) ^ 2 * (t j) ^ 2 * Δ)
          = (n : ℝ) * φ * t i * t j * ((1 / 2 : ℝ) * (t i * t j) * Δ) := by ring
        _ ≤ ‖⟪uTilde j, uTilde i⟫_𝕜‖ * ((1 / 2 : ℝ) * (t i * t j) * Δ) := hmul
        _ = t i * t j * ((1 / 2 : ℝ) * ‖⟪uTilde j, uTilde i⟫_𝕜‖ * Δ) := by ring
    have hup := mul_le_mul_of_nonneg_left hpol_le (mul_nonneg (ht0 i) (ht0 j))
    linarith [hlow, hup]
  calc _ = ∑ i ∈ I, ∑ j ∈ I, (1 / 2 : ℝ) * (n : ℝ) * φ * ((t i) ^ 2 * (t j) ^ 2 *
          ‖scalarSign ⟪u j, u i⟫_𝕜 - star (α i) * α j * scalarSign ⟪w (s j), w (s i)⟫_𝕜‖ ^ 2) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    _ ≤ ∑ i ∈ I, ∑ j ∈ I,
          (t i * t j * ‖⟪uTilde j, uTilde i⟫_𝕜‖ - t i * t j * ‖⟪u j, u i⟫_𝕜‖ +
            t i * t j * ‖⟪u j, u i⟫_𝕜 - ⟪uTilde j, uTilde i⟫_𝕜‖) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = _ := by simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]

private lemma sum_I_defect_le {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    (u uTilde v vTilde : Fin N → EuclideanSpace 𝕜 (Fin n)) (t : Fin N → ℝ) (I : Finset (Fin N)) :
    let δ := konigTomczakBound 𝕜 n
    ∑ j ∈ I, ‖u j - ((((n : ℝ) * t j / δ : ℝ) : 𝕜)) • v j‖ ^ 2 ≤
      3 * (∑ j ∈ I, ‖u j - uTilde j‖ ^ 2 +
        ∑ j ∈ I, ‖uTilde j - ((((n : ℝ) * t j / δ : ℝ) : 𝕜)) • vTilde j‖ ^ 2 +
        ((n : ℝ) / δ) ^ 2 * ∑ j ∈ I, ‖(t j : 𝕜) • v j - (t j : 𝕜) • vTilde j‖ ^ 2) := by
  intro δ
  have hpt (j : Fin N) :
      ‖u j - ((((n : ℝ) * t j / δ : ℝ) : 𝕜)) • v j‖ ^ 2 ≤
        3 * (‖u j - uTilde j‖ ^ 2 +
          ‖uTilde j - ((((n : ℝ) * t j / δ : ℝ) : 𝕜)) • vTilde j‖ ^ 2 +
          ((n : ℝ) / δ) ^ 2 * ‖(t j : 𝕜) • v j - (t j : 𝕜) • vTilde j‖ ^ 2) := by
    have hdecomp : u j - ((((n : ℝ) * t j / δ : ℝ) : 𝕜)) • v j =
        (u j - uTilde j) + (uTilde j - ((((n : ℝ) * t j / δ : ℝ) : 𝕜)) • vTilde j) +
          (((n : ℝ) / δ : ℝ) : 𝕜) • ((t j : 𝕜) • vTilde j - (t j : 𝕜) • v j) := by
      rw [smul_sub, smul_smul, smul_smul, ← RCLike.ofReal_mul]
      have hmul : ((n : ℝ) / δ) * t j = (n : ℝ) * t j / δ := by ring
      rw [hmul]; abel
    rw [hdecomp]
    have h3 := norm_add3_sq_le_three (u j - uTilde j)
      (uTilde j - ((((n : ℝ) * t j / δ : ℝ) : 𝕜)) • vTilde j)
      ((((n : ℝ) / δ : ℝ) : 𝕜) • ((t j : 𝕜) • vTilde j - (t j : 𝕜) • v j))
    have hlast : ‖(((n : ℝ) / δ : ℝ) : 𝕜) • ((t j : 𝕜) • vTilde j - (t j : 𝕜) • v j)‖ ^ 2 =
        ((n : ℝ) / δ) ^ 2 * ‖(t j : 𝕜) • v j - (t j : 𝕜) • vTilde j‖ ^ 2 := by
      rw [norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs, norm_sub_rev]
    linarith [h3, hlast]
  calc ∑ j ∈ I, ‖u j - ((((n : ℝ) * t j / δ : ℝ) : 𝕜)) • v j‖ ^ 2
      ≤ ∑ j ∈ I, 3 * (‖u j - uTilde j‖ ^ 2 +
          ‖uTilde j - ((((n : ℝ) * t j / δ : ℝ) : 𝕜)) • vTilde j‖ ^ 2 +
          ((n : ℝ) / δ) ^ 2 * ‖(t j : 𝕜) • v j - (t j : 𝕜) • vTilde j‖ ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ hpt j
    _ = 3 * (∑ j ∈ I, ‖u j - uTilde j‖ ^ 2 +
          ∑ j ∈ I, ‖uTilde j - ((((n : ℝ) * t j / δ : ℝ) : 𝕜)) • vTilde j‖ ^ 2 +
          ((n : ℝ) / δ) ^ 2 * ∑ j ∈ I, ‖(t j : 𝕜) • v j - (t j : 𝕜) • vTilde j‖ ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun m ↦ ∑ i ∈ s, f i m) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k t hk ih =>
    have h1 := hf k (Finset.mem_insert_self k t)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert hk] using h1.add h2

end AlgebraicBounds

/-- Stability version of the tight-frame sign-sum identity: for `2 ≤ n` and a sequence of finite
`1`-tight frames `u m` in `EuclideanSpace 𝕜 (Fin n)` with nonnegative `ℓ₂`-unit weights `t m`
whose weighted coherence converges to `konigTomczakBound 𝕜 n`, there exists a strictly increasing
subsequence `φ : ℕ → ℕ` along which the squared `ℓ₂`-defect of the sign-sum representation tends
to `0`. (In the first-linear inner-product convention, `⟨u_i, u_j⟩ = ⟪u j, u i⟫_𝕜`.) -/
theorem exists_subseq_tendsto_sum_norm_sub_signSum_sq_zero {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (hn : 2 ≤ n) {N : ℕ → ℕ}
    {u : ∀ m, Fin (N m) → EuclideanSpace 𝕜 (Fin n)}
    (hu : ∀ m, HasTightFrameConstant 𝕜 1 (u m))
    {t : ∀ m, Fin (N m) → ℝ} (ht0 : ∀ m i, 0 ≤ t m i)
    (ht1 : ∀ m, ∑ i : Fin (N m), (t m i) ^ 2 = 1)
    (hlim : Tendsto (fun m ↦ ∑ i : Fin (N m), ∑ j : Fin (N m),
        t m i * t m j * ‖⟪u m j, u m i⟫_𝕜‖) atTop (𝓝 (konigTomczakBound 𝕜 n))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun m ↦ ∑ j : Fin (N (φ m)),
        ‖u (φ m) j -
          ((((n : ℝ) * t (φ m) j / konigTomczakBound 𝕜 n : ℝ) : 𝕜)) •
            ∑ i : Fin (N (φ m)),
              (t (φ m) i : 𝕜) • scalarSign ⟪u (φ m) j, u (φ m) i⟫_𝕜 • u (φ m) i‖ ^ 2)
        atTop (𝓝 0) := by
  classical
  obtain ⟨w, ψ, A₀, A, hw, hψ, hpart, ⟨hA0_t, hA0_u, hzero⟩, hcond2, hcond3, hcond4⟩ :=
    exists_subseq_partition_of_tendsto_konigTomczakBound hn hu ht0 ht1 hlim
  refine ⟨ψ, hψ, ?_⟩
  let d : ℕ := Matrix.gerzonBound 𝕜 n
  let φ : ℝ := Matrix.welchMaxCoherence 𝕜 n
  let δ : ℝ := konigTomczakBound 𝕜 n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hd_gt : 1 < d := Matrix.one_lt_gerzonBound 𝕜 (by omega)
  have hφ_pos : 0 < φ := Matrix.welchMaxCoherence_pos 𝕜 n
  let u' : ∀ m, Fin (N (ψ m)) → EuclideanSpace 𝕜 (Fin n) := fun m ↦ u (ψ m)
  let t' : ∀ m, Fin (N (ψ m)) → ℝ := fun m ↦ t (ψ m)
  let I : ∀ m, Finset (Fin (N (ψ m))) := fun m ↦ Finset.univ.biUnion (A m)
  have hdisj (m : ℕ) : Disjoint (A₀ m) (I m) :=
    Finset.disjoint_right.mpr fun i hiI hiA₀ ↦ by
      obtain ⟨k, _, hik⟩ := Finset.mem_biUnion.mp hiI
      exact Finset.disjoint_left.mp ((hpart m).1 k) hiA₀ hik
  have hcov (m : ℕ) : A₀ m ∪ I m = Finset.univ := (hpart m).2.2
  have hpair (m : ℕ) : Pairwise (fun k₁ k₂ ↦ Disjoint (A m k₁) (A m k₂)) := (hpart m).2.1
  let s : ∀ m, Fin (N (ψ m)) → Fin d := fun m i ↦
    if h : ∃ k : Fin d, i ∈ A m k then Classical.choose h else ⟨0, by omega⟩
  have hs_mem (m : ℕ) (k : Fin d) {i : Fin (N (ψ m))} (hi : i ∈ A m k) : s m i = k := by
    have hex : ∃ k' : Fin d, i ∈ A m k' := ⟨k, hi⟩
    have hmem : i ∈ A m (s m i) := by
      dsimp [s]; split_ifs; exact Classical.choose_spec hex
    by_contra hne; exact Finset.disjoint_left.mp (hpair m hne) hmem hi
  have hu_ne (m : ℕ) {i : Fin (N (ψ m))} (hi : i ∈ I m) : u' m i ≠ 0 := fun h0 ↦
    Finset.disjoint_left.mp (hdisj m) (hzero m i h0) hi
  have hα_ex (m : ℕ) (i : Fin (N (ψ m))) :
      ∃ a : 𝕜, ‖a‖ = 1 ∧ (u' m i ≠ 0 →
        ‖(‖u' m i‖⁻¹ : ℝ) • u' m i - a • w (s m i)‖ =
          ⨅ β : {β : 𝕜 // ‖β‖ = 1}, ‖(‖u' m i‖⁻¹ : ℝ) • u' m i - β.1 • w (s m i)‖) := by
    by_cases h0 : u' m i = 0
    · exact ⟨1, norm_one, fun hne ↦ absurd h0 hne⟩
    · have huHat : ‖(‖u' m i‖⁻¹ : ℝ) • u' m i‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
      obtain ⟨a, ha1, hadist⟩ :=
        exists_norm_eq_one_norm_sub_eq_ciInf huHat (hw.norm_eq_one (s m i))
      exact ⟨a, ha1, fun _ ↦ hadist⟩
  let α : ∀ m, Fin (N (ψ m)) → 𝕜 := fun m i ↦ Classical.choose (hα_ex m i)
  have hα_norm (m : ℕ) (i : Fin (N (ψ m))) : ‖α m i‖ = 1 := (Classical.choose_spec (hα_ex m i)).1
  have hα_dist (m : ℕ) {i : Fin (N (ψ m))} (hi : i ∈ I m) :
      ‖(‖u' m i‖⁻¹ : ℝ) • u' m i - α m i • w (s m i)‖ =
        ⨅ β : {β : 𝕜 // ‖β‖ = 1}, ‖(‖u' m i‖⁻¹ : ℝ) • u' m i - β.1 • w (s m i)‖ :=
    (Classical.choose_spec (hα_ex m i)).2 (hu_ne m hi)
  let uTilde : ∀ m, Fin (N (ψ m)) → EuclideanSpace 𝕜 (Fin n) :=
    fun m i ↦ ((√(n : ℝ) * t' m i : ℝ) : 𝕜) • (α m i • w (s m i))
  let H : ∀ m, Fin (N (ψ m)) → Fin (N (ψ m)) → 𝕜 :=
    fun m i j ↦ scalarSign ⟪u' m j, u' m i⟫_𝕜
  let HTilde : ∀ m, Fin (N (ψ m)) → Fin (N (ψ m)) → 𝕜 :=
    fun m i j ↦ star (α m i) * α m j * scalarSign ⟪w (s m j), w (s m i)⟫_𝕜
  let v : ∀ m, Fin (N (ψ m)) → EuclideanSpace 𝕜 (Fin n) :=
    fun m j ↦ ∑ i : Fin (N (ψ m)), (t' m i : 𝕜) • H m i j • u' m i
  let vTilde : ∀ m, Fin (N (ψ m)) → EuclideanSpace 𝕜 (Fin n) :=
    fun m j ↦ ∑ i ∈ I m, (t' m i : 𝕜) • HTilde m i j • uTilde m i
  have huT_norm (m : ℕ) (i : Fin (N (ψ m))) : ‖uTilde m i‖ = √(n : ℝ) * t' m i := by
    dsimp [uTilde]
    rw [norm_smul, norm_smul, RCLike.norm_ofReal,
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (ht0 (ψ m) i)),
      hα_norm m i, hw.norm_eq_one (s m i), one_mul, mul_one]
  have hlim_A0 : Tendsto (fun m ↦ ∑ j ∈ A₀ m,
      ‖u' m j - ((((n : ℝ) * t' m j / δ : ℝ) : 𝕜)) • v m j‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (fun m ↦ sum_A0_defect_le (hu (ψ m)) (ht0 (ψ m)) (ht1 (ψ m)) (A₀ m)) ?_
    simpa using (hA0_u.const_mul 2).add (hA0_t.const_mul (2 * ((n : ℝ) ^ 3 / δ ^ 2)))
  have hlim_uDiff : Tendsto (fun m ↦ ∑ i ∈ I m, ‖u' m i - uTilde m i‖ ^ 2) atTop (𝓝 0) := by
    have hbound (m : ℕ) : ∑ i ∈ I m, ‖u' m i - uTilde m i‖ ^ 2 ≤
        2 * (∑ i : Fin (N (ψ m)), (‖u' m i‖ - √(n : ℝ) * t' m i) ^ 2) +
          2 * (n : ℝ) * ∑ k : Fin d, ∑ i ∈ A m k, (t' m i) ^ 2 *
            (⨅ β : {β : 𝕜 // ‖β‖ = 1},
              ‖(‖u' m i‖⁻¹ : ℝ) • u' m i - β.1 • w k‖) ^ 2 := by
      calc ∑ i ∈ I m, ‖u' m i - uTilde m i‖ ^ 2
          ≤ ∑ i ∈ I m, (2 * (‖u' m i‖ - √(n : ℝ) * t' m i) ^ 2 +
              2 * (n : ℝ) * (t' m i) ^ 2 *
                ‖(‖u' m i‖⁻¹ : ℝ) • u' m i - α m i • w (s m i)‖ ^ 2) :=
            Finset.sum_le_sum fun i hi ↦ norm_sub_uTilde_sq_le (hu_ne m hi)
        _ = 2 * (∑ i ∈ I m, (‖u' m i‖ - √(n : ℝ) * t' m i) ^ 2) +
              2 * (n : ℝ) * ∑ i ∈ I m, (t' m i) ^ 2 *
                ‖(‖u' m i‖⁻¹ : ℝ) • u' m i - α m i • w (s m i)‖ ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ 2 * (∑ i : Fin (N (ψ m)), (‖u' m i‖ - √(n : ℝ) * t' m i) ^ 2) +
              2 * (n : ℝ) * ∑ k : Fin d, ∑ i ∈ A m k, (t' m i) ^ 2 *
                (⨅ β : {β : 𝕜 // ‖β‖ = 1},
                  ‖(‖u' m i‖⁻¹ : ℝ) • u' m i - β.1 • w k‖) ^ 2 := by
            gcongr
            · exact Finset.subset_univ _
            · dsimp [I]; rw [Finset.sum_biUnion fun _ _ _ _ hne ↦ hpair m hne]
              refine le_of_eq (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_)
              rw [hα_dist m (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hi⟩), hs_mem m k hi]
    refine squeeze_zero (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hbound ?_
    simpa using (hcond4.const_mul 2).add
      ((tendsto_sum_finset Finset.univ fun k _ ↦ hcond2 k).const_mul (2 * (n : ℝ)))
  have hlim_vTilde : Tendsto (fun m ↦ ∑ j ∈ I m,
      ‖uTilde m j - ((((n : ℝ) * t' m j / δ : ℝ) : 𝕜)) • vTilde m j‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (fun m ↦ vTilde_sub_bound hn hw (ht1 (ψ m)) (hpair m)
        (fun k i hi ↦ hs_mem m k hi) (hα_norm m)) ?_
    have hγ (k : Fin d) :
        Tendsto (fun m ↦ |(∑ i ∈ A m k, (t' m i) ^ 2) - 1 / (d : ℝ)|) atTop (𝓝 0) := by
      have h1 := ((hcond3 k).sub (tendsto_const_nhds (x := 1 / (d : ℝ)))).abs
      simpa [d] using h1
    have hsum_γ : Tendsto (fun m ↦ ∑ k : Fin d, |(∑ i ∈ A m k, (t' m i) ^ 2) - 1 / (d : ℝ)|)
        atTop (𝓝 0) := by
      simpa using tendsto_sum_finset Finset.univ fun k _ ↦ hγ k
    simpa using (hsum_γ.pow 2).const_mul ((n : ℝ) ^ 3 / δ ^ 2)
  have hlim_δTilde : Tendsto (fun m ↦
      ∑ i ∈ I m, ∑ j ∈ I m, t' m i * t' m j * ‖⟪uTilde m j, uTilde m i⟫_𝕜‖) atTop (𝓝 δ) := by
    refine Tendsto.congr
      (fun m ↦ (sum_uTilde_inner_eq (ht0 (ψ m)) (hpair m)
        (fun k i hi ↦ hs_mem m k hi) (hα_norm m)).symm) ?_
    dsimp only [δ]
    rw [← etf_double_sum_eq_konigTomczakBound hn hw]
    refine (tendsto_sum_finset Finset.univ fun k _ ↦
      tendsto_sum_finset Finset.univ fun l _ ↦ ?_).const_mul (n : ℝ)
    exact ((hcond3 k).mul (hcond3 l)).mul_const ‖⟪w l, w k⟫_𝕜‖
  have hlim_δPrime : Tendsto (fun m ↦
      ∑ i ∈ I m, ∑ j ∈ I m, t' m i * t' m j * ‖⟪u' m j, u' m i⟫_𝕜‖) atTop (𝓝 δ) := by
    have hdiff : Tendsto (fun m ↦
        (∑ i : Fin (N (ψ m)), ∑ j : Fin (N (ψ m)), t' m i * t' m j * ‖⟪u' m j, u' m i⟫_𝕜‖) -
          (∑ i ∈ I m, ∑ j ∈ I m, t' m i * t' m j * ‖⟪u' m j, u' m i⟫_𝕜‖)) atTop (𝓝 0) := by
      refine squeeze_zero
        (fun m ↦ (delta_sub_deltaPrime_le (hu (ψ m)) (ht0 (ψ m)) (ht1 (ψ m))
          (hdisj m) (hcov m)).1)
        (fun m ↦ (delta_sub_deltaPrime_le (hu (ψ m)) (ht0 (ψ m)) (ht1 (ψ m))
          (hdisj m) (hcov m)).2) ?_
      simpa [mul_assoc] using (hA0_t.sqrt.mul hA0_u.sqrt).const_mul (2 * √(n : ℝ))
    have hsub := (hlim.comp hψ.tendsto_atTop).sub hdiff
    simp only [sub_zero] at hsub
    exact hsub.congr fun m ↦ by dsimp [u', t']; ring
  have hlim_E : Tendsto (fun m ↦
      ∑ i ∈ I m, ∑ j ∈ I m, t' m i * t' m j * ‖⟪u' m j, u' m i⟫_𝕜 - ⟪uTilde m j, uTilde m i⟫_𝕜‖)
      atTop (𝓝 0) := by
    refine squeeze_zero
      (fun m ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (mul_nonneg (ht0 (ψ m) i) (ht0 (ψ m) j)) (norm_nonneg _))
      (fun m ↦ sum_inner_diff_le (hu (ψ m)) (ht0 (ψ m)) (ht1 (ψ m)) (huT_norm m) (I m)) ?_
    simpa using hlim_uDiff.sqrt.const_mul (2 * √(n : ℝ))
  have hlim_signDiff : Tendsto (fun m ↦
      ∑ i ∈ I m, ∑ j ∈ I m, (t' m i) ^ 2 * (t' m j) ^ 2 * ‖H m i j - HTilde m i j‖ ^ 2)
      atTop (𝓝 0) := by
    have hc_pos : 0 < (1 / 2 : ℝ) * (n : ℝ) * φ := by positivity
    have hscaled : Tendsto (fun m ↦
        (1 / 2 : ℝ) * (n : ℝ) * φ *
          ∑ i ∈ I m, ∑ j ∈ I m, (t' m i) ^ 2 * (t' m j) ^ 2 * ‖H m i j - HTilde m i j‖ ^ 2)
        atTop (𝓝 0) := by
      refine squeeze_zero
        (fun _ ↦ mul_nonneg hc_pos.le (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          by positivity))
        (fun m ↦ sum_signDiff_weighted_le hn hw (ht0 (ψ m)) (hα_norm m) (I m)) ?_
      have h0 := (hlim_δTilde.sub hlim_δPrime).add hlim_E
      simp only [sub_self, zero_add] at h0
      exact h0
    have hdiv := hscaled.const_mul (((1 / 2 : ℝ) * (n : ℝ) * φ)⁻¹)
    simp only [mul_zero] at hdiv
    exact hdiv.congr fun m ↦ by rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
  have hlim_xDiff : Tendsto (fun m ↦
      ∑ j ∈ I m, ‖(t' m j : 𝕜) • v m j - (t' m j : 𝕜) • vTilde m j‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (fun m ↦ sum_I_xDiff_sq_le (ht0 (ψ m)) (ht1 (ψ m)) (huT_norm m)
        (fun _ _ ↦ norm_scalarSign _) (hdisj m) (hcov m)) ?_
    simpa using ((hlim_uDiff.const_mul 3).add (hlim_signDiff.const_mul (3 * (n : ℝ)))).add
      (hA0_u.const_mul 3)
  have hlim_I : Tendsto (fun m ↦ ∑ j ∈ I m,
      ‖u' m j - ((((n : ℝ) * t' m j / δ : ℝ) : 𝕜)) • v m j‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (fun m ↦ sum_I_defect_le (u' m) (uTilde m) (v m) (vTilde m) (t' m) (I m)) ?_
    simpa using ((hlim_uDiff.add hlim_vTilde).add
      (hlim_xDiff.const_mul (((n : ℝ) / δ) ^ 2))).const_mul 3
  have hsum := hlim_A0.add hlim_I
  simp only [add_zero] at hsum
  refine hsum.congr fun m ↦ ?_
  rw [← Finset.sum_union (hdisj m), hcov m]

end Papers.arxiv_2505_24526
