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

public import Papers.arxiv_2505_24526.DualBallSandwich
public import Papers.arxiv_2505_24526.NormInterpolation

/-!
# Continuum Non-Uniqueness of Maximal Projection Constant Spaces (Corollary 5.2)

This module proves the continuum non-uniqueness half of Corollary 5.2 from
Tomasz Kobos, *Spaces with the maximal projection constant revisited* (`arXiv:2505.24526v2`),
under standard Lean axioms:

Whenever `2 ≤ n`, `ExistsMaximalETF 𝕜 n`, and `¬ (n = 2 ∧ (RCLike.I : 𝕜) = 0)`:
1. Every vector `w j` of a maximal ETF is exposed in the rescaled balanced zonotope
   `L = (n / (d * δ_𝕜(n))) • balancedZonotope 𝕜 w`, so the normed spaces with closed unit balls
   `K = absconv(w)` and `L` are non-isometric.
2. Applying Lemma 5.1 (`exists_continuum_pairwise_nonisometric_interpNorm`) and taking strong
   duals yields a family of cardinality `Cardinal.continuum` of pairwise non-isometric
   `n`-dimensional subspaces of `lp (fun _ : ℕ ↦ 𝕜) ∞` attaining `maxProjectionConstant 𝕜 n`.

## Main declarations

- `Papers.arxiv_2505_24526.exists_continuum_pairwise_nonisometric_maxProjectionConstant`:
  continuum-sized family (`Cardinal.continuum`) of pairwise non-isometric `n`-dimensional subspaces
  of `lp (fun _ : ℕ ↦ 𝕜) ∞` attaining `maxProjectionConstant 𝕜 n` outside `(n = 2, ℝ)`.
- `Papers.arxiv_2505_24526.exists_seq_pairwise_nonisometric_maxProjectionConstant`: countable
  sequence corollary derived via `Cardinal.aleph0_le_continuum`.

## Source correspondence

Corresponds to the non-uniqueness half of Corollary 5.2 (`\label{coruniq}`, lines 1181–1198) of
`MaxProjConstRevised.tex` (`arXiv:2505.24526v2`).

## Formalization notes

None in this module (see `Papers/arxiv_2505_24526/README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2505_24526

open scoped InnerProductSpace ComplexConjugate ENNReal NNReal Pointwise

universe u

section ContinuumNonUniqueness

private lemma ball_subset_convexHull_balancedHull_maximalETF {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (hn : 2 ≤ n) {w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n)}
    (hw : IsMaximalETF 𝕜 w) :
    Metric.ball (0 : EuclideanSpace 𝕜 (Fin n)) (1 / (n : ℝ)) ⊆
      convexHull ℝ (balancedHull 𝕜 (Set.range w)) := by
  let d : ℕ := Matrix.gerzonBound 𝕜 n
  have hd_gt : 1 < d := Matrix.one_lt_gerzonBound 𝕜 (by omega)
  have _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  intro x hx
  have hx_lt : ‖x‖ < 1 / (n : ℝ) := by simpa using hx
  rw [mem_convexHull_balancedHull_fintype_iff]
  refine ⟨fun j ↦ (((n : ℝ) / d : ℝ) : 𝕜) * ⟪w j, x⟫_𝕜, ?_, ?_⟩
  · calc ∑ j : Fin d, ‖(((n : ℝ) / d : ℝ) : 𝕜) * ⟪w j, x⟫_𝕜‖
        ≤ ∑ _j : Fin d, ((n : ℝ) / d) * (1 / (n : ℝ)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (div_pos hn_pos hd_pos)]
          refine mul_le_mul_of_nonneg_left ?_ (div_pos hn_pos hd_pos).le
          exact (norm_inner_le_norm (w j) x).trans
            (by rw [hw.norm_eq_one j, one_mul]; exact hx_lt.le)
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hn_pos.ne', hd_pos.ne']
  · simp_rw [mul_smul]
    exact (hasTightFrameConstant_fintype_iff.mp (hw.hasTightFrameConstant (by omega))) x

private lemma balanced_real_smul_balancedZonotope' {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] {ι : Type*} [Fintype ι]
    (c : ℝ) (x : ι → E) : Balanced 𝕜 (c • balancedZonotope 𝕜 x) := by
  rintro a ha _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; dsimp only
  have hcomm : a • (c • z) = c • (a • z) := by
    rw [← algebraMap_smul 𝕜 c z, ← algebraMap_smul 𝕜 c (a • z), RCLike.algebraMap_eq_ofReal,
      smul_smul, smul_smul, mul_comm]
  rw [hcomm]
  exact Set.smul_mem_smul_set (balanced_balancedZonotope x a ha (Set.smul_mem_smul_set hz))

/-- Exposure of maximal ETF vectors in the rescaled balanced zonotope `L`: for every `j` and every
`x ∈ L`, `‖⟪w j, x⟫_𝕜‖ ≤ 1`, with equality only when `x = η • w j` for a unimodular `η : 𝕜`. -/
private lemma norm_inner_le_one_and_exposed_of_mem_scaled_balancedZonotope {𝕜 : Type*} [RCLike 𝕜]
    {n : ℕ} (hn : 2 ≤ n) {w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n)}
    (hw : IsMaximalETF 𝕜 w) (j : Fin (Matrix.gerzonBound 𝕜 n)) {x : EuclideanSpace 𝕜 (Fin n)}
    (hx : x ∈ ((n : ℝ) / ((Matrix.gerzonBound 𝕜 n : ℝ) * konigTomczakBound 𝕜 n)) •
      balancedZonotope 𝕜 w) :
    ‖⟪w j, x⟫_𝕜‖ ≤ 1 ∧ (‖⟪w j, x⟫_𝕜‖ = 1 → ∃ η : 𝕜, ‖η‖ = 1 ∧ x = η • w j) := by
  classical
  let d : ℕ := Matrix.gerzonBound 𝕜 n
  let φ : ℝ := Matrix.welchMaxCoherence 𝕜 n
  let δ : ℝ := konigTomczakBound 𝕜 n
  let C₀ : ℝ := (n : ℝ) / ((d : ℝ) * δ)
  have hd_gt : 1 < d := Matrix.one_lt_gerzonBound 𝕜 (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hφ_pos : 0 < φ := Matrix.welchMaxCoherence_pos 𝕜 n
  have hδ_pos : 0 < δ := konigTomczakBound_pos 𝕜 (by omega)
  have hC₀_pos : 0 < C₀ := div_pos hn_pos (mul_pos hd_pos hδ_pos)
  have hC₀_sum : C₀ * (1 + ((d : ℝ) - 1) * φ) = 1 := by
    have hδ_eq : δ = ((n : ℝ) / (d : ℝ)) * (((d : ℝ) - 1) * φ + 1) :=
      konigTomczakBound_eq_etf_formula 𝕜 hn
    dsimp [C₀]
    rw [hδ_eq]
    have hpos : (0 : ℝ) < ((d : ℝ) - 1) * φ + 1 := by
      have : (1 : ℝ) < d := by exact_mod_cast hd_gt
      nlinarith
    field_simp [hn_pos.ne', hd_pos.ne', hpos.ne']
    ring
  have hsum_norm : ∑ i : Fin d, ‖⟪w j, w i⟫_𝕜‖ = 1 + ((d : ℝ) - 1) * φ := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    have hdiag : ‖⟪w j, w j⟫_𝕜‖ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hw.norm_eq_one j, RCLike.ofReal_one, one_pow, norm_one]
    have hoff : ∑ i ∈ Finset.univ.erase j, ‖⟪w j, w i⟫_𝕜‖ = ((d : ℝ) - 1) * φ := by
      have hcongr : ∑ i ∈ Finset.univ.erase j, ‖⟪w j, w i⟫_𝕜‖ =
          ∑ _i ∈ Finset.univ.erase j, φ :=
        Finset.sum_congr rfl fun i hi ↦ hw.norm_inner_of_ne (Finset.ne_of_mem_erase hi).symm
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    rw [hdiag, hoff]
  rcases hx with ⟨z, hz, rfl⟩
  obtain ⟨a, ha_le, rfl⟩ := mem_balancedZonotope_iff.mp hz
  have hinner_eq : ⟪w j, C₀ • ∑ i : Fin d, a i • w i⟫_𝕜 =
      (C₀ : 𝕜) * ∑ i : Fin d, a i * ⟪w j, w i⟫_𝕜 := by
    rw [← algebraMap_smul 𝕜 C₀, RCLike.algebraMap_eq_ofReal, inner_smul_right, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right]
  have hle : ‖⟪w j, C₀ • ∑ i : Fin d, a i • w i⟫_𝕜‖ ≤ 1 := by
    rw [hinner_eq, norm_mul, RCLike.norm_ofReal, abs_of_pos hC₀_pos]
    calc C₀ * ‖∑ i : Fin d, a i * ⟪w j, w i⟫_𝕜‖
        ≤ C₀ * ∑ i : Fin d, ‖a i * ⟪w j, w i⟫_𝕜‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) hC₀_pos.le
      _ ≤ C₀ * ∑ i : Fin d, ‖⟪w j, w i⟫_𝕜‖ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hC₀_pos.le
          rw [norm_mul]
          exact (mul_le_mul_of_nonneg_right (ha_le i) (norm_nonneg _)).trans_eq (one_mul _)
      _ = 1 := by rw [hsum_norm, hC₀_sum]
  refine ⟨hle, fun heq ↦ ?_⟩
  let t : 𝕜 := scalarSign ⟪w j, C₀ • ∑ i : Fin d, a i • w i⟫_𝕜
  have ht_norm : ‖t‖ = 1 := norm_scalarSign _
  have hre_one : C₀ * ∑ i : Fin d, RCLike.re (t * a i * ⟪w j, w i⟫_𝕜) = 1 := by
    have h1 : t * ⟪w j, C₀ • ∑ i : Fin d, a i • w i⟫_𝕜 = 1 := by
      dsimp [t]
      rw [scalarSign_mul_self, heq, RCLike.ofReal_one]
    have h2 : RCLike.re (t * ⟪w j, C₀ • ∑ i : Fin d, a i • w i⟫_𝕜) = 1 := by
      rw [h1, RCLike.one_re]
    rw [hinner_eq, ← mul_assoc, mul_comm t (C₀ : 𝕜), mul_assoc, RCLike.re_ofReal_mul,
      Finset.mul_sum, map_sum] at h2
    simpa [mul_assoc] using h2
  have hterm_le : ∀ i : Fin d, RCLike.re (t * a i * ⟪w j, w i⟫_𝕜) ≤ ‖⟪w j, w i⟫_𝕜‖ := fun i ↦
    (RCLike.re_le_norm _).trans <| by
      rw [norm_mul, norm_mul, ht_norm, one_mul]
      exact (mul_le_mul_of_nonneg_right (ha_le i) (norm_nonneg _)).trans_eq (one_mul _)
  have hsum_eq : ∑ i : Fin d, RCLike.re (t * a i * ⟪w j, w i⟫_𝕜) =
      ∑ i : Fin d, ‖⟪w j, w i⟫_𝕜‖ := by
    have hmul : C₀ * ∑ i : Fin d, RCLike.re (t * a i * ⟪w j, w i⟫_𝕜) =
        C₀ * ∑ i : Fin d, ‖⟪w j, w i⟫_𝕜‖ := by
      rw [hre_one, hsum_norm, hC₀_sum]
    exact mul_left_cancel₀ hC₀_pos.ne' hmul
  have hterm_eq : ∀ i : Fin d, RCLike.re (t * a i * ⟪w j, w i⟫_𝕜) = ‖⟪w j, w i⟫_𝕜‖ := fun i ↦
    (Finset.sum_eq_sum_iff_of_le (fun k _ ↦ hterm_le k)).mp hsum_eq i (Finset.mem_univ i)
  have ha_eq : ∀ i : Fin d, a i = star t * scalarSign ⟪w j, w i⟫_𝕜 := fun i ↦ by
    have hip_pos : 0 < ‖⟪w j, w i⟫_𝕜‖ := by
      by_cases hij : j = i
      · subst hij
        rw [inner_self_eq_norm_sq_to_K, hw.norm_eq_one j, RCLike.ofReal_one, one_pow, norm_one]
        exact zero_lt_one
      · rw [hw.norm_inner_of_ne hij]
        exact hφ_pos
    have hta_le : ‖t * a i‖ ≤ 1 := by
      rw [norm_mul, ht_norm, one_mul]; exact ha_le i
    have hta_ge : 1 ≤ ‖t * a i‖ := by
      have h1 : ‖⟪w j, w i⟫_𝕜‖ ≤ ‖t * a i‖ * ‖⟪w j, w i⟫_𝕜‖ := by
        calc ‖⟪w j, w i⟫_𝕜‖ = RCLike.re (t * a i * ⟪w j, w i⟫_𝕜) := (hterm_eq i).symm
          _ ≤ ‖t * a i * ⟪w j, w i⟫_𝕜‖ := RCLike.re_le_norm _
          _ = ‖t * a i‖ * ‖⟪w j, w i⟫_𝕜‖ := norm_mul _ _
      exact le_of_mul_le_mul_right (by simpa using h1) hip_pos
    have hta_norm : ‖t * a i‖ = 1 := le_antisymm hta_le hta_ge
    have hpol := norm_sub_re_mul_eq_half_norm_mul_sq ⟪w j, w i⟫_𝕜 hta_norm
    rw [mul_comm ⟪w j, w i⟫_𝕜 (t * a i), hterm_eq i, sub_self] at hpol
    have hsq0 : ‖scalarSign ⟪w j, w i⟫_𝕜 - t * a i‖ ^ 2 = 0 := by
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) * ‖⟪w j, w i⟫_𝕜‖ := by positivity
      exact (mul_eq_zero.mp hpol.symm).resolve_left hpos.ne'
    have hta_eq : t * a i = scalarSign ⟪w j, w i⟫_𝕜 :=
      (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))).symm
    have hst : star t * t = 1 := by
      rw [mul_comm, RCLike.star_def, RCLike.mul_conj, ht_norm, RCLike.ofReal_one, one_pow]
    calc a i = (star t * t) * a i := by rw [hst, one_mul]
      _ = star t * (t * a i) := by rw [mul_assoc]
      _ = star t * scalarSign ⟪w j, w i⟫_𝕜 := by rw [hta_eq]
  refine ⟨star t, by rw [norm_star, ht_norm], ?_⟩
  have hsum_w : ∑ i : Fin d, a i • w i =
      star t • ∑ i : Fin d, scalarSign ⟪w j, w i⟫_𝕜 • w i := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ha_eq i, mul_smul]
  rw [hsum_w]
  change C₀ • (star t • ∑ i : Fin d, scalarSign ⟪w j, w i⟫_𝕜 • w i) = star t • w j
  rw [← algebraMap_smul 𝕜 C₀, RCLike.algebraMap_eq_ofReal, smul_comm (C₀ : 𝕜) (star t)]
  dsimp only [C₀, d, δ]
  rw [← hw.eq_smul_sum_scalarSign hn j]

/-- For a maximal ETF `w` outside `(n = 2, ℝ)`, the normed spaces `X₀` and `X₁` whose closed unit
balls are `K = absconv(w)` and `L = (n / (d δ)) • balancedZonotope 𝕜 w` are non-isometric. -/
private lemma isEmpty_linearIsometryEquiv_absconv_zonotope {𝕜 : Type u} [RCLike 𝕜] {n : ℕ}
    (hn : 2 ≤ n) (hnot : ¬ (n = 2 ∧ (RCLike.I : 𝕜) = 0))
    {w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n)} (hw : IsMaximalETF 𝕜 w)
    {ν₀ ν₁ : VectorSpaceNorm 𝕜 (EuclideanSpace 𝕜 (Fin n))}
    (hB₀ : ∀ x, ν₀.toNorm x ≤ 1 ↔ x ∈ convexHull ℝ (balancedHull 𝕜 (Set.range w)))
    (hB₁ : ∀ x, ν₁.toNorm x ≤ 1 ↔
      x ∈ ((n : ℝ) / ((Matrix.gerzonBound 𝕜 n : ℝ) * konigTomczakBound 𝕜 n)) •
        balancedZonotope 𝕜 w) :
    IsEmpty (WithNorm ν₀ ≃ₗᵢ[𝕜] WithNorm ν₁) := by
  classical
  let E₀ := EuclideanSpace 𝕜 (Fin n)
  let d : ℕ := Matrix.gerzonBound 𝕜 n
  let C₀ : ℝ := (n : ℝ) / ((d : ℝ) * konigTomczakBound 𝕜 n)
  let K : Set E₀ := convexHull ℝ (balancedHull 𝕜 (Set.range w))
  let L : Set E₀ := C₀ • balancedZonotope 𝕜 w
  have hd_gt : 1 < d := Matrix.one_lt_gerzonBound 𝕜 (by omega)
  have _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hsub : K ⊆ L := hw.convexHull_balancedHull_subset_scaled_balancedZonotope hn
  have hne : K ≠ L := fun heq ↦
    hnot ((hw.convexHull_balancedHull_eq_scaled_balancedZonotope_iff hn).mp heq)
  refine ⟨fun U ↦ ?_⟩
  let B : E₀ ≃ₗ[𝕜] E₀ := (WithNorm.linearEquiv ν₀).symm.trans
    (U.toLinearEquiv.trans (WithNorm.linearEquiv ν₁))
  have hB_img : B '' K = L := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h0 : ‖(WithNorm.linearEquiv ν₀).symm x‖ ≤ 1 := by
        rw [WithNorm.norm_eq, WithNorm.linearEquiv_symm_apply]
        exact (hB₀ x).mpr hx
      have h1 : ‖U ((WithNorm.linearEquiv ν₀).symm x)‖ ≤ 1 := by rwa [U.norm_map]
      rw [WithNorm.norm_eq] at h1
      exact (hB₁ (B x)).mp h1
    · intro hy
      let x₀ : E₀ := WithNorm.linearEquiv ν₀ (U.symm ((WithNorm.linearEquiv ν₁).symm y))
      refine ⟨x₀, ?_, ?_⟩
      · have h1 : ‖(WithNorm.linearEquiv ν₁).symm y‖ ≤ 1 := by
          rw [WithNorm.norm_eq, WithNorm.linearEquiv_symm_apply]
          exact (hB₁ y).mpr hy
        have h0 : ‖U.symm ((WithNorm.linearEquiv ν₁).symm y)‖ ≤ 1 := by rwa [U.symm.norm_map]
        rw [WithNorm.norm_eq] at h0
        exact (hB₀ x₀).mp h0
      · change (U (U.symm ((WithNorm.linearEquiv ν₁).symm y))).val = y
        rw [U.apply_symm_apply]
        rfl
  have hL_eq : L = convexHull ℝ (balancedHull 𝕜 (Set.range (B ∘ w))) := by
    rw [← hB_img]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨α, hα, rfl⟩ := mem_convexHull_balancedHull_fintype_iff.mp hx
      exact mem_convexHull_balancedHull_fintype_iff.mpr ⟨α, hα, by simp [map_sum]⟩
    · intro hy
      obtain ⟨α, hα, rfl⟩ := mem_convexHull_balancedHull_fintype_iff.mp hy
      refine ⟨∑ i : Fin d, α i • w i,
        mem_convexHull_balancedHull_fintype_iff.mpr ⟨α, hα, rfl⟩, ?_⟩
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, Function.comp_apply]
  have hBw_L : ∀ k : Fin d, B (w k) ∈ L := fun k ↦ by
    rw [hL_eq]; exact subset_convexHull ℝ _ (subset_balancedHull 𝕜 ⟨k, rfl⟩)
  have hex_k : ∀ j : Fin d, ∃ k : Fin d, ∃ η : 𝕜, ‖η‖ = 1 ∧ B (w k) = η • w j := fun j ↦ by
    have hwj_L : w j ∈ convexHull ℝ (balancedHull 𝕜 (Set.range (B ∘ w))) := by
      rw [← hL_eq]
      exact hsub (subset_convexHull ℝ _ (subset_balancedHull 𝕜 ⟨j, rfl⟩))
    obtain ⟨α, hα_le, hα_eq⟩ := mem_convexHull_balancedHull_fintype_iff.mp hwj_L
    have hα_eq' : ∑ k : Fin d, α k • B (w k) = w j := hα_eq
    have hdiag : ‖⟪w j, w j⟫_𝕜‖ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hw.norm_eq_one j, RCLike.ofReal_one, one_pow, norm_one]
    have hle_sum : 1 ≤ ∑ k : Fin d, ‖α k‖ * ‖⟪w j, B (w k)⟫_𝕜‖ := by
      calc (1 : ℝ) = ‖⟪w j, w j⟫_𝕜‖ := hdiag.symm
        _ = ‖⟪w j, ∑ k : Fin d, α k • B (w k)⟫_𝕜‖ := by rw [hα_eq']
        _ ≤ ∑ k : Fin d, ‖α k‖ * ‖⟪w j, B (w k)⟫_𝕜‖ := by
            rw [inner_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
            rw [inner_smul_right, norm_mul]
    have hterm_le : ∀ k : Fin d, ‖α k‖ * ‖⟪w j, B (w k)⟫_𝕜‖ ≤ ‖α k‖ := fun k ↦
      (mul_le_mul_of_nonneg_left
        (norm_inner_le_one_and_exposed_of_mem_scaled_balancedZonotope hn hw j (hBw_L k)).1
        (norm_nonneg _)).trans_eq (mul_one _)
    have hsum_le : ∑ k : Fin d, ‖α k‖ * ‖⟪w j, B (w k)⟫_𝕜‖ ≤ ∑ k : Fin d, ‖α k‖ :=
      Finset.sum_le_sum fun k _ ↦ hterm_le k
    have hsum_eq1 : ∑ k : Fin d, ‖α k‖ = 1 := le_antisymm hα_le (hle_sum.trans hsum_le)
    have hsum_eq : ∑ k : Fin d, ‖α k‖ * ‖⟪w j, B (w k)⟫_𝕜‖ = ∑ k : Fin d, ‖α k‖ :=
      le_antisymm hsum_le (hsum_eq1.symm ▸ hle_sum)
    obtain ⟨k, _, hk_pos⟩ : ∃ k ∈ (Finset.univ : Finset (Fin d)), 0 < ‖α k‖ := by
      by_contra hnone
      push Not at hnone
      have h0 : ∑ k : Fin d, ‖α k‖ = 0 :=
        Finset.sum_eq_zero fun k hk ↦ le_antisymm (hnone k hk) (norm_nonneg _)
      linarith
    have hk_eq : ‖α k‖ * ‖⟪w j, B (w k)⟫_𝕜‖ = ‖α k‖ :=
      (Finset.sum_eq_sum_iff_of_le (fun r _ ↦ hterm_le r)).mp hsum_eq k (Finset.mem_univ k)
    have hnorm1 : ‖⟪w j, B (w k)⟫_𝕜‖ = 1 :=
      mul_left_cancel₀ hk_pos.ne' (hk_eq.trans (mul_one _).symm)
    obtain ⟨η, hη_norm, hη_eq⟩ :=
      (norm_inner_le_one_and_exposed_of_mem_scaled_balancedZonotope hn hw j (hBw_L k)).2 hnorm1
    exact ⟨k, η, hη_norm, hη_eq⟩
  choose k_of η_of hη_norm hBw_eq using hex_k
  have hinj : Function.Injective k_of := fun j₁ j₂ h12 ↦ by
    by_contra hne_j
    have heq_vec : η_of j₁ • w j₁ = η_of j₂ • w j₂ := by
      rw [← hBw_eq j₁, ← hBw_eq j₂, h12]
    have hnorm_ip : ‖⟪w j₁, η_of j₁ • w j₁⟫_𝕜‖ = ‖⟪w j₁, η_of j₂ • w j₂⟫_𝕜‖ :=
      congrArg (fun z ↦ ‖⟪w j₁, z⟫_𝕜‖) heq_vec
    rw [inner_smul_right, inner_smul_right, norm_mul, norm_mul, hη_norm j₁, hη_norm j₂,
      one_mul, one_mul, inner_self_eq_norm_sq_to_K, hw.norm_eq_one j₁, RCLike.ofReal_one, one_pow,
      norm_one, hw.norm_inner_of_ne hne_j] at hnorm_ip
    linarith [Matrix.welchMaxCoherence_lt_one 𝕜 (d := n) (by omega)]
  have hsurj : Function.Surjective k_of := Finite.injective_iff_surjective.mp hinj
  have hL_sub_K : L ⊆ K := by
    rw [hL_eq]
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    refine (balanced_convexHull_balancedHull (𝕜 := 𝕜) (Set.range w)).balancedHull_subset_of_subset
      ?_
    rintro _ ⟨k, rfl⟩
    obtain ⟨j, rfl⟩ := hsurj k
    rw [Function.comp_apply, hBw_eq j]
    refine subset_convexHull ℝ _ ?_
    rw [balancedHull_eq_iUnion]
    exact Set.mem_iUnion₂.mpr ⟨η_of j, (hη_norm j).le, w j, ⟨j, rfl⟩, rfl⟩
  exact hne (Set.Subset.antisymm hsub hL_sub_K)

/-- **Corollary 5.2 (continuum non-uniqueness part)**: assuming `2 ≤ n`,
`ExistsMaximalETF 𝕜 n`, and `¬ (n = 2 ∧ (RCLike.I : 𝕜) = 0)`, there exists a family `S` of
cardinality `Cardinal.continuum` of pairwise non-isometric `n`-dimensional subspaces of
`lp (fun _ : ℕ ↦ 𝕜) ∞` attaining `maxProjectionConstant 𝕜 n`. -/
theorem exists_continuum_pairwise_nonisometric_maxProjectionConstant
    {𝕜 : Type u} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n) (hex : ExistsMaximalETF 𝕜 n)
    (hnot : ¬ (n = 2 ∧ (RCLike.I : 𝕜) = 0)) :
    ∃ S : Set (Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)),
      Cardinal.mk S = Cardinal.continuum ∧
      (∀ X ∈ S, FiniteDimensional 𝕜 X ∧ Module.finrank 𝕜 X = n ∧
        (NormedSpace.projectionConstant 𝕜 X).toReal = maxProjectionConstant 𝕜 n) ∧
      S.Pairwise fun X Y ↦ IsEmpty (X ≃ₗᵢ[𝕜] Y) := by
  classical
  obtain ⟨w, hw⟩ := existsMaximalETF_iff.mp hex
  let E₀ := EuclideanSpace 𝕜 (Fin n)
  let d : ℕ := Matrix.gerzonBound 𝕜 n
  let C₀ : ℝ := (n : ℝ) / ((d : ℝ) * konigTomczakBound 𝕜 n)
  let K : Set E₀ := convexHull ℝ (balancedHull 𝕜 (Set.range w))
  let L : Set E₀ := C₀ • balancedZonotope 𝕜 w
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hr : (0 : ℝ) < 1 / (n : ℝ) := one_div_pos.mpr hn_pos
  have hK_comp : IsCompact K := isCompact_convexHull_balancedHull_range w
  have hK_conv : Convex ℝ K := convex_convexHull ℝ _
  have hK_bal : Balanced 𝕜 K := balanced_convexHull_balancedHull (𝕜 := 𝕜) (Set.range w)
  have hK_ball : Metric.ball (0 : E₀) (1 / (n : ℝ)) ⊆ K :=
    ball_subset_convexHull_balancedHull_maximalETF hn hw
  have hsub : K ⊆ L := hw.convexHull_balancedHull_subset_scaled_balancedZonotope hn
  have hL_comp : IsCompact L := (isCompact_balancedZonotope w).smul C₀
  have hL_conv : Convex ℝ L := (convex_balancedZonotope w).smul C₀
  have hL_bal : Balanced 𝕜 L := balanced_real_smul_balancedZonotope' C₀ w
  let ν₀ : VectorSpaceNorm 𝕜 E₀ :=
    VectorSpaceNorm.ofCompactConvexBalanced hK_comp hK_conv hK_bal hr hK_ball
  let ν₁ : VectorSpaceNorm 𝕜 E₀ :=
    VectorSpaceNorm.ofCompactConvexBalanced hL_comp hL_conv hL_bal hr (hK_ball.trans hsub)
  have hB₀ : ∀ x : E₀, ν₀.toNorm x ≤ 1 ↔ x ∈ K :=
    VectorSpaceNorm.toNorm_ofCompactConvexBalanced_le_one_iff hK_comp hK_conv hK_bal hr hK_ball
  have hB₁ : ∀ x : E₀, ν₁.toNorm x ≤ 1 ↔ x ∈ L :=
    VectorSpaceNorm.toNorm_ofCompactConvexBalanced_le_one_iff hL_comp hL_conv hL_bal hr
      (hK_ball.trans hsub)
  have hν₁_le_ν₀ : ∀ x : E₀, ν₁.toNorm x ≤ ν₀.toNorm x := fun x ↦ by
    by_cases hx0 : x = 0
    · simp [hx0]
    · have h0_pos : 0 < ν₀.toNorm x :=
        lt_of_le_of_ne (ν₀.norm_nonneg x) (Ne.symm fun h ↦ hx0 (ν₀.norm_eq_zero x h))
      have hunit_K : (((ν₀.toNorm x)⁻¹ : ℝ) : 𝕜) • x ∈ K := by
        rw [← hB₀, ν₀.norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr h0_pos),
          inv_mul_cancel₀ h0_pos.ne']
      have hunit_L : ν₁.toNorm ((((ν₀.toNorm x)⁻¹ : ℝ) : 𝕜) • x) ≤ 1 := (hB₁ _).mpr (hsub hunit_K)
      rw [ν₁.norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr h0_pos),
        inv_mul_le_iff₀ h0_pos, mul_one] at hunit_L
      exact hunit_L
  have hnoniso₀₁ : IsEmpty (WithNorm ν₀ ≃ₗᵢ[𝕜] WithNorm ν₁) :=
    isEmpty_linearIsometryEquiv_absconv_zonotope hn hnot hw hB₀ hB₁
  have _ : Nontrivial E₀ :=
    nontrivial_of_ne 0 (PiLp.single 2 ⟨0, by omega⟩ (1 : 𝕜)) fun h ↦ by
      have := congrArg (fun u : E₀ ↦ u ⟨0, by omega⟩) h
      simp at this
  obtain ⟨T_set, hT_card, hT_pair⟩ :=
    exists_continuum_pairwise_nonisometric_interpNorm ν₀ ν₁ hnoniso₀₁
  let Z (t : Set.Icc (0 : ℝ) 1) := StrongDual 𝕜 (WithNorm (ν₀.interp ν₁ t))
  have hZ_fd (t : Set.Icc (0 : ℝ) 1) : FiniteDimensional 𝕜 (Z t) :=
    Module.Finite.equiv (strongDualEquivEuclidean (WithNorm.linearEquiv (ν₀.interp ν₁ t))).symm
  let emb (t : Set.Icc (0 : ℝ) 1) :=
    let _ : FiniteDimensional 𝕜 (Z t) := hZ_fd t
    NormedSpace.toLpNatTopLinearIsometry 𝕜 (Z t)
  let X_of (t : Set.Icc (0 : ℝ) 1) : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) :=
    LinearMap.range (emb t).toLinearMap
  have hZ_spec (t : Set.Icc (0 : ℝ) 1) :
      FiniteDimensional 𝕜 (Z t) ∧ Module.finrank 𝕜 (Z t) = n ∧
        (NormedSpace.projectionConstant 𝕜 (Z t)).toReal = maxProjectionConstant 𝕜 n := by
    let _ : FiniteDimensional 𝕜 (Z t) := hZ_fd t
    let e_sd : Z t ≃ₗ[𝕜] E₀ := strongDualEquivEuclidean (WithNorm.linearEquiv (ν₀.interp ν₁ t))
    have hdim : Module.finrank 𝕜 (Z t) = n := e_sd.finrank_eq.trans finrank_euclideanSpace_fin
    let e_dd : WithNorm (ν₀.interp ν₁ t) ≃ₗᵢ[𝕜] StrongDual 𝕜 (Z t) :=
      doubleDualLinearIsometryEquiv 𝕜 (WithNorm (ν₀.interp ν₁ t))
    let T_lin : StrongDual 𝕜 (Z t) →ₗ[𝕜] E₀ :=
      (WithNorm.linearEquiv (ν₀.interp ν₁ t)).toLinearMap.comp e_dd.symm.toLinearMap
    have hT_low : K ⊆ T_lin '' Metric.closedBall (0 : StrongDual 𝕜 (Z t)) 1 := by
      intro x hx
      let y : WithNorm (ν₀.interp ν₁ t) := ⟨x⟩
      refine ⟨e_dd y, ?_, ?_⟩
      · have hy_le : ‖e_dd y‖ ≤ 1 := by
          rw [e_dd.norm_map, WithNorm.norm_eq, VectorSpaceNorm.toNorm_interp]
          have h0x : ν₀.toNorm x ≤ 1 := (hB₀ x).mpr hx
          have h1x : ν₁.toNorm x ≤ 1 := (hB₁ x).mpr (hsub hx)
          have ht0 : 0 ≤ t.1 := t.2.1
          have ht1 : 0 ≤ 1 - t.1 := sub_nonneg.mpr t.2.2
          nlinarith
        exact Metric.mem_closedBall.mpr
          ((dist_zero_right (a := e_dd y)).trans_le hy_le)
      · change (e_dd.symm (e_dd y)).val = x
        rw [e_dd.symm_apply_apply]
    have hT_high : T_lin '' Metric.closedBall (0 : StrongDual 𝕜 (Z t)) 1 ⊆ L := by
      rintro _ ⟨ψ, hψ, rfl⟩
      have hψ_norm : ‖ψ‖ ≤ 1 := (dist_zero_right (a :=
        ψ)).symm.trans_le (Metric.mem_closedBall.mp hψ)
      have hnorm_le : (ν₀.interp ν₁ t).toNorm (T_lin ψ) ≤ 1 := by
        have h1 : ‖e_dd.symm ψ‖ ≤ 1 := by
          rw [e_dd.symm.norm_map]
          exact hψ_norm
        rw [WithNorm.norm_eq] at h1
        exact h1
      rw [← hB₁]
      have hle_interp : ν₁.toNorm (T_lin ψ) ≤ (ν₀.interp ν₁ t).toNorm (T_lin ψ) := by
        rw [VectorSpaceNorm.toNorm_interp]
        have ht1 : 0 ≤ 1 - t.1 := sub_nonneg.mpr t.2.2
        nlinarith [hν₁_le_ν₀ (T_lin ψ)]
      exact hle_interp.trans hnorm_le
    exact ⟨hZ_fd t, hdim,
      projectionConstant_eq_maxProjectionConstant_of_strongDual_sandwich hn (Z t) hdim hw
        hT_low hT_high⟩
  have hX_spec (t : Set.Icc (0 : ℝ) 1) :
      FiniteDimensional 𝕜 (X_of t) ∧ Module.finrank 𝕜 (X_of t) = n ∧
        (NormedSpace.projectionConstant 𝕜 (X_of t)).toReal = maxProjectionConstant 𝕜 n := by
    let _ : FiniteDimensional 𝕜 (Z t) := hZ_fd t
    obtain ⟨_, hdimZ, hlamZ⟩ := hZ_spec t
    let e_emb : Z t ≃ₗᵢ[𝕜] X_of t := (emb t).equivRange
    have hfdX : FiniteDimensional 𝕜 (X_of t) := Module.Finite.equiv e_emb.toLinearEquiv
    have hdimX : Module.finrank 𝕜 (X_of t) = n := e_emb.toLinearEquiv.finrank_eq.symm.trans hdimZ
    have hlamX : (NormedSpace.projectionConstant 𝕜 (X_of t)).toReal =
        maxProjectionConstant 𝕜 n := by
      rw [← e_emb.projectionConstant_eq, hlamZ]
    exact ⟨hfdX, hdimX, hlamX⟩
  have hX_noniso : ∀ {t₁ t₂ : Set.Icc (0 : ℝ) 1}, t₁ ∈ T_set → t₂ ∈ T_set → t₁ ≠ t₂ →
      IsEmpty (X_of t₁ ≃ₗᵢ[𝕜] X_of t₂) := fun {t₁ t₂} ht₁ ht₂ hne ↦ by
    have hZ_noniso : IsEmpty (Z t₁ ≃ₗᵢ[𝕜] Z t₂) :=
      isEmpty_strongDual_linearIsometryEquiv_of_isEmpty (hT_pair ht₁ ht₂ hne)
    refine ⟨fun U ↦ hZ_noniso.false ?_⟩
    exact ((emb t₁).equivRange.trans U).trans (emb t₂).equivRange.symm
  have hX_inj : Function.Injective (fun t : T_set ↦ X_of t.1) := fun t₁ t₂ heq ↦ by
    by_contra hne
    have hne_val : t₁.1 ≠ t₂.1 := fun h ↦ hne (Subtype.ext h)
    have hnon := hX_noniso t₁.2 t₂.2 hne_val
    exact hnon.false (LinearIsometryEquiv.ofEq _ _ heq)
  refine ⟨Set.range (fun t : T_set ↦ X_of t.1), ?_, ?_, ?_⟩
  · have hcard_lift := Cardinal.mk_range_eq_of_injective hX_inj
    rw [Cardinal.lift_uzero, hT_card, Cardinal.lift_continuum] at hcard_lift
    exact hcard_lift
  · rintro _ ⟨t, rfl⟩
    exact hX_spec t.1
  · rintro _ ⟨t₁, rfl⟩ _ ⟨t₂, rfl⟩ hne
    have hne_val : t₁.1 ≠ t₂.1 := fun h ↦ hne (congrArg X_of h)
    exact hX_noniso t₁.2 t₂.2 hne_val

/-- **Corollary 5.2 (countable sequence corollary)**: assuming `2 ≤ n`,
`ExistsMaximalETF 𝕜 n`, and `¬ (n = 2 ∧ (RCLike.I : 𝕜) = 0)`, there exists an infinite sequence
of `n`-dimensional subspaces `X_seq : ℕ → Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)` attaining
`maxProjectionConstant 𝕜 n` that are pairwise non-isometric. -/
theorem exists_seq_pairwise_nonisometric_maxProjectionConstant {𝕜 : Type u} [RCLike 𝕜] {n : ℕ}
    (hn : 2 ≤ n) (hex : ExistsMaximalETF 𝕜 n) (hnot : ¬ (n = 2 ∧ (RCLike.I : 𝕜) = 0)) :
    ∃ X_seq : ℕ → Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞),
      (∀ m : ℕ, FiniteDimensional 𝕜 (X_seq m) ∧ Module.finrank 𝕜 (X_seq m) = n ∧
        (NormedSpace.projectionConstant 𝕜 (X_seq m)).toReal = maxProjectionConstant 𝕜 n) ∧
      Pairwise fun i j ↦ IsEmpty (X_seq i ≃ₗᵢ[𝕜] X_seq j) := by
  obtain ⟨S, hS_card, hS_spec, hS_pair⟩ :=
    exists_continuum_pairwise_nonisometric_maxProjectionConstant hn hex hnot
  have hle : Cardinal.lift.{u} (Cardinal.mk ℕ) ≤ Cardinal.lift.{0} (Cardinal.mk S) := by
    rw [Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_uzero, hS_card]
    exact Cardinal.aleph0_le_continuum
  obtain ⟨f⟩ := Cardinal.lift_mk_le'.mp hle
  refine ⟨fun m ↦ (f m).1, fun m ↦ hS_spec _ (f m).2, fun i j hij ↦ ?_⟩
  exact hS_pair (f i).2 (f j).2 (fun h ↦ hij (f.injective (Subtype.ext h)))

end ContinuumNonUniqueness

end Papers.arxiv_2505_24526
