module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ki Young Lee, Stephan Wong, Sachin Vaidya,
   Terry A. Loring, Alexander Cerjan, "Classification of Fragile Topology Enabled by Matrix
   Homotopy", arXiv:2503.03948 (v1), https://arxiv.org/abs/2503.03948, DOI:
   https://doi.org/10.1103/5rqd-bp11. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_03948.PhysicalModelHomotopy
public import Papers.arxiv_2503_03948.SpectralFlattening
import Papers.arxiv_2503_03948.AtomicHomotopy
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Conditional Path to Atomic Limits Under Conjecture SI.13 (Section SI.F)

This module formalizes the conditional path to an exact commuting spherical atomic limit in
$\mathcal{M}_0(\mathcal{R}, 2m)$ from Supplementary Section SI.F (Conjecture SI.13 and the
two-stage homotopy combining spectral flattening and straight-line interpolation) of Lee, Wong,
Vaidya, Loring, and Cerjan, *Classification of Fragile Topology Enabled by Matrix Homotopy*
(`arXiv:2503.03948v1`).

## Source correspondence

* Section SI.F: `fragileIndex_origin_eq_of_path`, `exists_atomicLimit_linearInterp_of_gap`,
  `exists_atomicLimit_linearInterp_of_sphericalAlmostCommutingC2TConjecture`,
  `exists_atomicLimit_spectralFlatten_concat_linearInterp`,
  `exists_atomicLimit_spectralFlatten_concat_linearInterp_of_gap`.
-/

namespace Papers.arxiv_2503_03948

open scoped Kronecker Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

public section

/-! ### Conditional straight-line path to an atomic limit (Section SI.F) -/

private lemma linearInterp_commutator_bound {n : Type*} [Fintype n] [DecidableEq n]
    (A₁ B₁ A₂ B₂ : Matrix n n ℂ) {η : ℝ} (hη : 0 ≤ η)
    (hA : ‖A₂ - A₁‖ ≤ η) (hB : ‖B₂ - B₁‖ ≤ η) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖((1 - (t : ℂ)) • A₁ + (t : ℂ) • A₂) * ((1 - (t : ℂ)) • B₁ + (t : ℂ) • B₂) -
        ((1 - (t : ℂ)) • B₁ + (t : ℂ) • B₂) * ((1 - (t : ℂ)) • A₁ + (t : ℂ) • A₂)‖ ≤
      ‖A₁ * B₁ - B₁ * A₁‖ + 2 * (‖B₁‖ + ‖A₁‖ + η) * η := by
  let dA := A₂ - A₁
  let dB := B₂ - B₁
  have hAt : (1 - (t : ℂ)) • A₁ + (t : ℂ) • A₂ = A₁ + (t : ℂ) • dA := by
    ext i j; simp [dA]; ring
  have hBt : (1 - (t : ℂ)) • B₁ + (t : ℂ) • B₂ = B₁ + (t : ℂ) • dB := by
    ext i j; simp [dB]; ring
  have hexp : (A₁ + (t : ℂ) • dA) * (B₁ + (t : ℂ) • dB) -
        (B₁ + (t : ℂ) • dB) * (A₁ + (t : ℂ) • dA) =
      (A₁ * B₁ - B₁ * A₁) + (t : ℂ) • (dA * B₁ - B₁ * dA + A₁ * dB - dB * A₁) +
        ((t : ℂ) * (t : ℂ)) • (dA * dB - dB * dA) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      smul_add, smul_sub]
    abel
  have ht_norm : ‖(t : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2
  have htsq_norm : ‖(t : ℂ) * (t : ℂ)‖ ≤ 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ht_norm).trans ht_norm
  have h1 : ‖(t : ℂ) • (dA * B₁ - B₁ * dA + A₁ * dB - dB * A₁)‖ ≤
      2 * (‖B₁‖ + ‖A₁‖) * η := by
    rw [norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ht_norm).trans ?_
    have htri : ‖dA * B₁ - B₁ * dA + A₁ * dB - dB * A₁‖ ≤
        ‖dA‖ * ‖B₁‖ + ‖B₁‖ * ‖dA‖ + ‖A₁‖ * ‖dB‖ + ‖dB‖ * ‖A₁‖ := by
      have ha := norm_sub_le (dA * B₁ - B₁ * dA + A₁ * dB) (dB * A₁)
      have hb := norm_add_le (dA * B₁ - B₁ * dA) (A₁ * dB)
      have hc := norm_sub_le (dA * B₁) (B₁ * dA)
      linarith [norm_mul_le dA B₁, norm_mul_le B₁ dA, norm_mul_le A₁ dB, norm_mul_le dB A₁]
    nlinarith [norm_nonneg A₁, norm_nonneg B₁]
  have h2 : ‖((t : ℂ) * (t : ℂ)) • (dA * dB - dB * dA)‖ ≤ 2 * η * η := by
    rw [norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) htsq_norm).trans ?_
    have htri : ‖dA * dB - dB * dA‖ ≤ ‖dA‖ * ‖dB‖ + ‖dB‖ * ‖dA‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    nlinarith [norm_nonneg dA, norm_nonneg dB]
  rw [hAt, hBt, hexp]
  calc
    ‖(A₁ * B₁ - B₁ * A₁) + (t : ℂ) • (dA * B₁ - B₁ * dA + A₁ * dB - dB * A₁) +
        ((t : ℂ) * (t : ℂ)) • (dA * dB - dB * dA)‖
        ≤ ‖(A₁ * B₁ - B₁ * A₁) + (t : ℂ) • (dA * B₁ - B₁ * dA + A₁ * dB - dB * A₁)‖ +
            ‖((t : ℂ) * (t : ℂ)) • (dA * dB - dB * dA)‖ := norm_add_le _ _
    _ ≤ ‖A₁ * B₁ - B₁ * A₁‖ + ‖(t : ℂ) • (dA * B₁ - B₁ * dA + A₁ * dB - dB * A₁)‖ +
            ‖((t : ℂ) * (t : ℂ)) • (dA * dB - dB * dA)‖ := by
          linarith [norm_add_le (A₁ * B₁ - B₁ * A₁)
            ((t : ℂ) • (dA * B₁ - B₁ * dA + A₁ * dB - dB * A₁))]
    _ ≤ ‖A₁ * B₁ - B₁ * A₁‖ + 2 * (‖B₁‖ + ‖A₁‖ + η) * η := by linarith

/-- Along any continuous path `(X, Y, H)` of $C_2\mathcal{T}$-symmetric triples on $[0, 1]$
whose origin spectral localizer stays invertible, the $\mathbb{Z}_2$ fragile marker $\zeta_0$ is
invariant: $\zeta_0(X(0), Y(0), H(0)) = \zeta_0(X(1), Y(1), H(1))$. -/
theorem fragileIndex_origin_eq_of_path {m : ℕ}
    {C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ} (hC₂ : IsRealInvolutiveUnitary C₂)
    {X Y H : ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ}
    (hXc : ∀ i j, Continuous fun t ↦ X t i j)
    (hYc : ∀ i j, Continuous fun t ↦ Y t i j)
    (hHc : ∀ i j, Continuous fun t ↦ H t i j)
    (hSymm : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsC2TSymmetricTriple C₂ (X t) (Y t) (H t))
    (hUnit : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (spectralLocalizer 0 0 0 (X t) (Y t) (H t))) :
    fragileIndex C₂ hC₂ 0 (X 0) (Y 0) (H 0) (hSymm 0 ⟨le_rfl, zero_le_one⟩) =
      fragileIndex C₂ hC₂ 0 (X 1) (Y 1) (H 1) (hSymm 1 ⟨zero_le_one, le_rfl⟩) := by
  let W := basisChangeW C₂
  let c : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
  have hc_mem : ∀ t : ℝ, c t ∈ Set.Icc (0 : ℝ) 1 := fun t ↦
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩
  have hc_cont : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  let M : ℝ → Matrix (Fin (2 * (2 * m))) (Fin (2 * (2 * m))) ℂ := fun t ↦
    (spectralLocalizerScaled 1 0 0 0
      (W * X (c t) * Wᴴ) (W * Y (c t) * Wᴴ) (W * H (c t) * Wᴴ)).reindex
      (pauliBlockEquiv m) (pauliBlockEquiv m)
  have hHermM : ∀ t ∈ Set.Icc (0 : ℝ) 1, (M t).IsHermitian := by
    intro t _
    obtain ⟨hX, hY, hH, _⟩ :=
      (isConjSymmetricTriple_iff _ _ _).mp
        (hC₂.isConjSymmetricTriple_conj_basisChangeW (hSymm (c t) (hc_mem t)))
    exact isHermitian_reindex (spectralLocalizerScaled_isHermitian 1 0 0 0 hX hY hH) _
  have hAltM : ∀ t, (M t).IsAlternating := by
    intro t
    obtain ⟨_, _, _, hXT, hYT, hHT⟩ :=
      (isConjSymmetricTriple_iff _ _ _).mp
        (hC₂.isConjSymmetricTriple_conj_basisChangeW (hSymm (c t) (hc_mem t)))
    exact (spectralLocalizerScaled_isAlternating_at_origin 1 0 hXT hYT hHT).reindex _
  have hContM : ∀ i j, Continuous fun t ↦ M t i j := by
    intro i j
    let p := (pauliBlockEquiv m).symm i
    let q := (pauliBlockEquiv m).symm j
    have h_entry : ∀ A B C : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ,
        (spectralLocalizerScaled 1 0 0 0 A B C) p q =
          ((((1 : ℂ) • (A - (0 : ℂ) • 1)) ⊗ₖ sigmaX +
            ((1 : ℂ) • (B - (0 : ℂ) • 1)) ⊗ₖ sigmaZ +
            (C - (0 : ℂ) • 1) ⊗ₖ sigmaY :
              Matrix (Fin (2 * m) × Fin 2) (Fin (2 * m) × Fin 2) ℂ)) p q := by
      intro A B C; rw [spectralLocalizerScaled_def]
      simp only [Complex.ofReal_one, Complex.ofReal_zero]
    change Continuous fun t ↦
      (spectralLocalizerScaled 1 0 0 0
        (W * X (c t) * Wᴴ) (W * Y (c t) * Wᴴ) (W * H (c t) * Wᴴ)) p q
    simp_rw [h_entry]
    simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_apply]
    have hXc' : ∀ a b, Continuous fun t ↦ X (c t) a b := fun a b ↦ (hXc a b).comp hc_cont
    have hYc' : ∀ a b, Continuous fun t ↦ Y (c t) a b := fun a b ↦ (hYc a b).comp hc_cont
    have hHc' : ∀ a b, Continuous fun t ↦ H (c t) a b := fun a b ↦ (hHc a b).comp hc_cont
    fun_prop
  have hUnitM : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (M t) := by
    intro t _
    have hUt := hUnit (c t) (hc_mem t)
    rw [← spectralLocalizerOrigin_eq_localizer] at hUt
    have hUW :=
      (isUnit_spectralLocalizerOrigin_unitary_conj hC₂.basisChangeW_mem_unitaryGroup
        (X (c t)) (Y (c t)) (H (c t))).mpr hUt
    rw [spectralLocalizerOrigin_eq_localizer, spectralLocalizer_eq_scaled] at hUW
    exact isUnit_reindex hUW _
  have hsign := realSignInt_pfaffian_eq_of_isHermitian_isAlternating M hHermM hAltM hContM hUnitM
  have h0 : (hAltM 0).pfaffian =
      pfaffianR C₂ hC₂ 0 (X 0) (Y 0) (H 0) (hSymm 0 ⟨le_rfl, zero_le_one⟩) := by
    rw [pfaffianR_def]
    refine Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun p q ↦ ?_
    have hc0 : c 0 = 0 := by simp [c]
    simp [M, W, hc0]
  have h1 : (hAltM 1).pfaffian =
      pfaffianR C₂ hC₂ 0 (X 1) (Y 1) (H 1) (hSymm 1 ⟨zero_le_one, le_rfl⟩) := by
    rw [pfaffianR_def]
    refine Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun p q ↦ ?_
    have hc1 : c 1 = 1 := by simp [c]
    simp [M, W, hc1]
  rw [fragileIndex_def, fragileIndex_def, ← h0, ← h1]
  exact hsign

private lemma linearInterp_path_properties {m : ℕ}
    {C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ} (hC₂ : IsRealInvolutiveUnitary C₂)
    {X₁ Y₁ H₁ X₂ Y₂ H₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ}
    (hSymm₁ : IsC2TSymmetricTriple C₂ X₁ Y₁ H₁) (hSymm₂ : IsC2TSymmetricTriple C₂ X₂ Y₂ H₂)
    (hXY₂ : Commute X₂ Y₂) (hHX₂ : Commute H₂ X₂) (hHY₂ : Commute H₂ Y₂)
    (hdist : ∀ [Nonempty (Fin (2 * m))]
      (hHerm₁ : (spectralLocalizer 0 0 0 X₁ Y₁ H₁).IsHermitian),
      ‖X₂ - X₁‖ + ‖Y₂ - Y₁‖ + ‖H₂ - H₁‖ < localCliffordGap 0 0 0 hHerm₁) :
    ∃ T₂ : ModelTripleR C₂ 0,
      T₂.X = X₂ ∧ T₂.Y = Y₂ ∧ T₂.H = H₂ ∧
      let X : ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := fun t ↦ (1 - (t : ℂ)) • X₁ + (t : ℂ) • X₂
      let Y : ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := fun t ↦ (1 - (t : ℂ)) • Y₁ + (t : ℂ) • Y₂
      let H : ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := fun t ↦ (1 - (t : ℂ)) • H₁ + (t : ℂ) • H₂
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        IsC2TSymmetricTriple C₂ (X t) (Y t) (H t) ∧
        IsUnit (spectralLocalizer 0 0 0 (X t) (Y t) (H t))) ∧
      (∀ [Nonempty (Fin (2 * m))], ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∀ (hHerm_t : (spectralLocalizer 0 0 0 (X t) (Y t) (H t)).IsHermitian),
        0 < localCliffordGap 0 0 0 hHerm_t) ∧
      fragileIndex C₂ hC₂ 0 X₁ Y₁ H₁ hSymm₁ = fragileIndex C₂ hC₂ 0 T₂.X T₂.Y T₂.H T₂.symm := by
  let X : ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := fun t ↦ (1 - (t : ℂ)) • X₁ + (t : ℂ) • X₂
  let Y : ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := fun t ↦ (1 - (t : ℂ)) • Y₁ + (t : ℂ) • Y₂
  let H : ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := fun t ↦ (1 - (t : ℂ)) • H₁ + (t : ℂ) • H₂
  have hSymm_t : ∀ t : ℝ, IsC2TSymmetricTriple C₂ (X t) (Y t) (H t) :=
    fun t ↦ isC2TSymmetricTriple_linearInterp hSymm₁ hSymm₂ t
  have hgap_t : ∀ [Nonempty (Fin (2 * m))], ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ (hHerm_t : (spectralLocalizer 0 0 0 (X t) (Y t) (H t)).IsHermitian),
      0 < localCliffordGap 0 0 0 hHerm_t := by
    intro _ t ht hHerm_t
    have ⟨hX₁, hY₁, hH₁, _⟩ := (isC2TSymmetricTriple_iff _ _ _ _).mp hSymm₁
    have hHerm₁ : (spectralLocalizer 0 0 0 X₁ Y₁ H₁).IsHermitian :=
      spectralLocalizer_isHermitian 0 0 0 hX₁ hY₁ hH₁
    exact localCliffordGap_linearInterp_pos hHerm₁ ht hHerm_t (hdist hHerm₁)
  have hunit_t : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsUnit (spectralLocalizer 0 0 0 (X t) (Y t) (H t)) := by
    intro t ht
    cases m with
    | zero =>
      rw [Matrix.isUnit_iff_isUnit_det]
      have hdet : (spectralLocalizer 0 0 0 (X t) (Y t) (H t)).det = 1 :=
        Matrix.det_eq_one_of_card_eq_zero (by simp)
      rw [hdet]
      exact isUnit_one
    | succ m =>
      have : Nonempty (Fin (2 * (m + 1))) := ⟨0⟩
      have ⟨hXt, hYt, hHt, _⟩ := (isC2TSymmetricTriple_iff _ _ _ _).mp (hSymm_t t)
      have hHerm_t : (spectralLocalizer 0 0 0 (X t) (Y t) (H t)).IsHermitian :=
        spectralLocalizer_isHermitian 0 0 0 hXt hYt hHt
      have hp := hgap_t t ht hHerm_t
      rw [localCliffordGap_def, Finset.lt_inf'_iff] at hp
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hHerm_t.det_eq_prod_eigenvalues,
        Finset.prod_ne_zero_iff]
      intro idx _
      let e := Fintype.equivOfCardEq
        (Fintype.card_fin (Fintype.card (Fin (2 * (m + 1)) × Fin 2)))
      have heq : hHerm_t.eigenvalues idx = hHerm_t.eigenvalues₀ (e.symm idx) := by
        simpa [e] using hHerm_t.eigenvalues_apply_equivOfCardEq (e.symm idx)
      rw [heq]
      exact Complex.ofReal_ne_zero.mpr (abs_pos.mp (hp (e.symm idx) (Finset.mem_univ _)))
  have hunit₂ : IsUnit (spectralLocalizerOrigin X₂ Y₂ H₂) := by
    have h1 := hunit_t 1 ⟨zero_le_one, le_rfl⟩
    simpa [X, Y, H, spectralLocalizerOrigin_eq_localizer] using h1
  let T₂ : ModelTripleR C₂ 0 :=
    { X := X₂, Y := Y₂, H := H₂, symm := hSymm₂, comm_X_Y := hXY₂,
      comm_H_X := by rw [sub_eq_zero.mpr hHX₂.eq, norm_zero]
      comm_H_Y := by rw [sub_eq_zero.mpr hHY₂.eq, norm_zero]
      invertible := hunit₂ }
  refine ⟨T₂, rfl, rfl, rfl, fun t ht ↦ ⟨hSymm_t t, hunit_t t ht⟩, hgap_t, ?_⟩
  have hXc : ∀ i j, Continuous fun t ↦ X t i j := by
    intro i j; simp only [X, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop
  have hYc : ∀ i j, Continuous fun t ↦ Y t i j := by
    intro i j; simp only [Y, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop
  have hHc : ∀ i j, Continuous fun t ↦ H t i j := by
    intro i j; simp only [H, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop
  have hidx := fragileIndex_origin_eq_of_path hC₂ hXc hYc hHc (fun t _ ↦ hSymm_t t) hunit_t
  have h0 : X 0 = X₁ ∧ Y 0 = Y₁ ∧ H 0 = H₁ := by simp [X, Y, H]
  have h1 : X 1 = T₂.X ∧ Y 1 = T₂.Y ∧ H 1 = T₂.H := by simp [X, Y, H, T₂]
  simpa [h0.1, h0.2.1, h0.2.2, h1.1, h1.2.1, h1.2.2] using hidx

/-- **Section SI.F (Gap-explicit conditional straight-line homotopy to an atomic limit)**:
assuming `SphericalAlmostCommutingC2TConjecture`, for any target gap `g > 0` and approximation
tolerance `η > 0` with `3 * η < g`, there exists `δ > 0` such that any $C_2\mathcal{T}$-symmetric
triple `(X₁, Y₁, H₁)` with commutators and spherical error `‖Q₁ - I‖` at most `δ`, and local
Clifford gap at least `g`, admits a straight-line homotopy to a commuting spherical atomic limit
`T₂ : ModelTripleR C₂ 0` preserving $C_2\mathcal{T}$-symmetry, strict positivity of the local
Clifford gap, limited commutator growth, and the $\mathbb{Z}_2$ fragile marker $\zeta_0$. -/
theorem exists_atomicLimit_linearInterp_of_gap
    (hConj : SphericalAlmostCommutingC2TConjecture)
    {g η : ℝ} (hη : 0 < η) (hηg : 3 * η < g) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {m : ℕ} {C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ},
      (hC₂ : IsRealInvolutiveUnitary C₂) →
      ∀ {X₁ Y₁ H₁ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ},
      IsC2TSymmetricTriple C₂ X₁ Y₁ H₁ →
      ‖X₁ * Y₁ - Y₁ * X₁‖ ≤ δ →
      (∀ [Nonempty (Fin (2 * m))] (hHerm₁ : (spectralLocalizer 0 0 0 X₁ Y₁ H₁).IsHermitian),
        g ≤ localCliffordGap 0 0 0 hHerm₁) →
      ‖H₁ * X₁ - X₁ * H₁‖ ≤ δ →
      ‖H₁ * Y₁ - Y₁ * H₁‖ ≤ δ →
      ‖quadraticOperator X₁ Y₁ H₁ - 1‖ ≤ δ →
      ∃ T₂ : ModelTripleR C₂ 0,
        quadraticOperator T₂.X T₂.Y T₂.H = 1 ∧
        ‖T₂.X - X₁‖ ≤ η ∧ ‖T₂.Y - Y₁‖ ≤ η ∧ ‖T₂.H - H₁‖ ≤ η ∧
        let X : ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
          fun t ↦ (1 - (t : ℂ)) • X₁ + (t : ℂ) • T₂.X
        let Y : ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
          fun t ↦ (1 - (t : ℂ)) • Y₁ + (t : ℂ) • T₂.Y
        let H : ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
          fun t ↦ (1 - (t : ℂ)) • H₁ + (t : ℂ) • T₂.H
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          IsC2TSymmetricTriple C₂ (X t) (Y t) (H t) ∧
          IsUnit (spectralLocalizer 0 0 0 (X t) (Y t) (H t)) ∧
          ‖H t * X t - X t * H t‖ ≤ ‖H₁ * X₁ - X₁ * H₁‖ + 2 * (‖X₁‖ + ‖H₁‖ + η) * η ∧
          ‖H t * Y t - Y t * H t‖ ≤ ‖H₁ * Y₁ - Y₁ * H₁‖ + 2 * (‖Y₁‖ + ‖H₁‖ + η) * η ∧
          ‖X t * Y t - Y t * X t‖ ≤ ‖X₁ * Y₁ - Y₁ * X₁‖ + 2 * (‖X₁‖ + ‖Y₁‖ + η) * η) ∧
        (∀ [Nonempty (Fin (2 * m))], ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ∀ (hHerm_t : (spectralLocalizer 0 0 0 (X t) (Y t) (H t)).IsHermitian),
          0 < localCliffordGap 0 0 0 hHerm_t) ∧
        ∀ (hSymm₁ : IsC2TSymmetricTriple C₂ X₁ Y₁ H₁),
          fragileIndex C₂ hC₂ 0 X₁ Y₁ H₁ hSymm₁ =
            fragileIndex C₂ hC₂ 0 T₂.X T₂.Y T₂.H T₂.symm := by
  obtain ⟨δ, hδ, hmain⟩ := (sphericalAlmostCommutingC2TConjecture_iff.mp hConj) η hη
  refine ⟨δ, hδ, fun {m} {C₂} hC₂ {X₁} {Y₁} {H₁} hSymm₁ hXY₁ hgap₁ hHX₁ hHY₁ hQ₁ ↦ ?_⟩
  obtain ⟨X₂, Y₂, H₂, hSymm₂, hXY₂, hHX₂, hHY₂, hQ₂, hdX, hdY, hdH⟩ :=
    hmain m C₂ hC₂ X₁ Y₁ H₁ hSymm₁ hXY₁ hHX₁ hHY₁ hQ₁
  obtain ⟨T₂, hTX, hTY, hTH, hpath, hgap_t, hidx⟩ :=
    linearInterp_path_properties hC₂ hSymm₁ hSymm₂ hXY₂ hHX₂ hHY₂
      (fun hHerm₁ ↦ by linarith [lt_of_lt_of_le hηg (hgap₁ hHerm₁)])
  refine ⟨T₂, by rw [hTX, hTY, hTH, hQ₂], by rw [hTX]; exact hdX, by rw [hTY]; exact hdY,
    by rw [hTH]; exact hdH, fun t ht ↦ ?_, ?_, fun _ ↦ hidx⟩
  · obtain ⟨hS, hU⟩ := hpath t ht
    rw [← hTX, ← hTY, ← hTH] at hS hU
    refine ⟨hS, hU, ?_, ?_, ?_⟩
    · exact linearInterp_commutator_bound H₁ X₁ T₂.H T₂.X (le_of_lt hη)
        (by rw [hTH]; exact hdH) (by rw [hTX]; exact hdX) ht
    · exact linearInterp_commutator_bound H₁ Y₁ T₂.H T₂.Y (le_of_lt hη)
        (by rw [hTH]; exact hdH) (by rw [hTY]; exact hdY) ht
    · rw [add_comm ‖X₁‖ ‖Y₁‖]
      exact linearInterp_commutator_bound X₁ Y₁ T₂.X T₂.Y (le_of_lt hη)
        (by rw [hTX]; exact hdX) (by rw [hTY]; exact hdY) ht
  · intro _ t ht hHerm_t; revert hHerm_t; rw [hTX, hTY, hTH]; exact hgap_t t ht

private lemma localCliffordGap_gt_half_of_sq_sub_one_le {m : ℕ} [Nonempty (Fin (2 * m))]
    {X₁ Y₁ H₁ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ}
    (hHerm₁ : (spectralLocalizer 0 0 0 X₁ Y₁ H₁).IsHermitian)
    (hsq : ‖(spectralLocalizerOrigin X₁ Y₁ H₁) ^ 2 - 1‖ ≤ 1 / 2) :
    1 / 2 < localCliffordGap 0 0 0 hHerm₁ := by
  let L₁ := spectralLocalizer 0 0 0 X₁ Y₁ H₁
  rw [spectralLocalizerOrigin_eq_localizer] at hsq
  rw [localCliffordGap_def, Finset.lt_inf'_iff]
  intro i _
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (2 * m) × Fin 2)))
  let j := e i
  let u : EuclideanSpace ℂ (Fin (2 * m) × Fin 2) := hHerm₁.eigenvectorBasis j
  have hu_norm : ‖u‖ = 1 := hHerm₁.eigenvectorBasis.orthonormal.1 j
  have hmul₁ : L₁ *ᵥ u.ofLp = (hHerm₁.eigenvalues j : ℂ) • u.ofLp := by
    simpa [L₁, RCLike.real_smul_eq_coe_smul] using hHerm₁.mulVec_eigenvectorBasis j
  have hmul₂ : (L₁ ^ 2) *ᵥ u.ofLp = ((hHerm₁.eigenvalues j ^ 2 : ℝ) : ℂ) • u.ofLp := by
    rw [sq, ← Matrix.mulVec_mulVec, hmul₁, Matrix.mulVec_smul, hmul₁, smul_smul]
    congr 1; push_cast; ring
  have hsub : (L₁ ^ 2 - 1) *ᵥ u.ofLp = ((hHerm₁.eigenvalues j ^ 2 - 1 : ℝ) : ℂ) • u.ofLp := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hmul₂]
    nth_rw 2 [← one_smul ℂ u.ofLp]
    rw [← sub_smul]
    congr 1; push_cast; ring
  have hCLM : Matrix.toEuclideanCLM (n := Fin (2 * m) × Fin 2) (𝕜 := ℂ) (L₁ ^ 2 - 1) u =
      ((hHerm₁.eigenvalues j ^ 2 - 1 : ℝ) : ℂ) • u := by
    ext p
    exact congrFun hsub p
  have hnorm_eq :
      ‖Matrix.toEuclideanCLM (n := Fin (2 * m) × Fin 2) (𝕜 := ℂ) (L₁ ^ 2 - 1) u‖ =
        |hHerm₁.eigenvalues j ^ 2 - 1| := by
    rw [hCLM, norm_smul, Complex.norm_real, Real.norm_eq_abs, hu_norm, mul_one]
  have hnorm_le : |hHerm₁.eigenvalues j ^ 2 - 1| ≤ 1 / 2 := by
    calc
      |hHerm₁.eigenvalues j ^ 2 - 1|
          = ‖Matrix.toEuclideanCLM (n := Fin (2 * m) × Fin 2) (𝕜 := ℂ) (L₁ ^ 2 - 1) u‖ :=
            hnorm_eq.symm
      _ ≤ ‖Matrix.toEuclideanCLM (n := Fin (2 * m) × Fin 2) (𝕜 := ℂ) (L₁ ^ 2 - 1)‖ * ‖u‖ :=
            (Matrix.toEuclideanCLM (n := Fin (2 * m) × Fin 2) (𝕜 := ℂ) (L₁ ^ 2 - 1)).le_opNorm u
      _ = ‖L₁ ^ 2 - 1‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM, hu_norm, mul_one]
      _ ≤ 1 / 2 := hsq
  have heig : hHerm₁.eigenvalues j = hHerm₁.eigenvalues₀ i :=
    hHerm₁.eigenvalues_apply_equivOfCardEq i
  rw [← heig]
  have hsq_ge : 1 / 2 ≤ hHerm₁.eigenvalues j ^ 2 := by linarith [(abs_le.mp hnorm_le).1]
  have habs_sq : (1 / 2 : ℝ) ^ 2 < |hHerm₁.eigenvalues j| ^ 2 := by
    rw [sq_abs]; linarith
  nlinarith [abs_nonneg (hHerm₁.eigenvalues j)]

/-- **Section SI.F (Conditional straight-line homotopy to an atomic limit under
`SphericalAlmostCommutingC2TConjecture`)**: assuming `SphericalAlmostCommutingC2TConjecture`,
for any tolerance `η > 0` there exists `δ > 0` (uniform in the system size `m`) such that every
flattened $C_2\mathcal{T}$-symmetric triple `(X₁, Y₁, H₁)` with `‖[X₁, Y₁]‖ ≤ δ`,
`‖[H₁, X₁]‖ ≤ δ`, `‖[H₁, Y₁]‖ ≤ δ`, and `‖Q(X₁, Y₁, H₁) - I‖ ≤ δ` admits a straight-line
homotopy `t ↦ (1 - t)(X₁, Y₁, H₁) + t(X₂, Y₂, H₂)` to an exact commuting spherical atomic limit
`T₂ : ModelTripleR C₂ 0` (`Q(T₂) = I`) within distance `η`, maintaining $C_2\mathcal{T}$-symmetry,
invertibility and strictly positive local Clifford gap of $L_{(0,0,0)}$, limited commutator growth
for `‖[H t, X t]‖`, `‖[H t, Y t]‖`, `‖[X t, Y t]‖`, and invariance of the $\mathbb{Z}_2$ fragile
marker $\zeta_0$. -/
theorem exists_atomicLimit_linearInterp_of_sphericalAlmostCommutingC2TConjecture
    (hConj : SphericalAlmostCommutingC2TConjecture)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {m : ℕ} {C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ},
      (hC₂ : IsRealInvolutiveUnitary C₂) →
      ∀ {X₁ Y₁ H₁ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ},
      IsC2TSymmetricTriple C₂ X₁ Y₁ H₁ →
      ‖X₁ * Y₁ - Y₁ * X₁‖ ≤ δ →
      ‖H₁ * X₁ - X₁ * H₁‖ ≤ δ →
      ‖H₁ * Y₁ - Y₁ * H₁‖ ≤ δ →
      ‖quadraticOperator X₁ Y₁ H₁ - 1‖ ≤ δ →
      ∃ T₂ : ModelTripleR C₂ 0,
        quadraticOperator T₂.X T₂.Y T₂.H = 1 ∧
        ‖T₂.X - X₁‖ ≤ η ∧ ‖T₂.Y - Y₁‖ ≤ η ∧ ‖T₂.H - H₁‖ ≤ η ∧
        let X : ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
          fun t ↦ (1 - (t : ℂ)) • X₁ + (t : ℂ) • T₂.X
        let Y : ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
          fun t ↦ (1 - (t : ℂ)) • Y₁ + (t : ℂ) • T₂.Y
        let H : ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
          fun t ↦ (1 - (t : ℂ)) • H₁ + (t : ℂ) • T₂.H
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          IsC2TSymmetricTriple C₂ (X t) (Y t) (H t) ∧
          IsUnit (spectralLocalizer 0 0 0 (X t) (Y t) (H t)) ∧
          ‖H t * X t - X t * H t‖ ≤ ‖H₁ * X₁ - X₁ * H₁‖ + 2 * (‖X₁‖ + ‖H₁‖ + η) * η ∧
          ‖H t * Y t - Y t * H t‖ ≤ ‖H₁ * Y₁ - Y₁ * H₁‖ + 2 * (‖Y₁‖ + ‖H₁‖ + η) * η ∧
          ‖X t * Y t - Y t * X t‖ ≤ ‖X₁ * Y₁ - Y₁ * X₁‖ + 2 * (‖X₁‖ + ‖Y₁‖ + η) * η) ∧
        (∀ [Nonempty (Fin (2 * m))], ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ∀ (hHerm_t : (spectralLocalizer 0 0 0 (X t) (Y t) (H t)).IsHermitian),
          0 < localCliffordGap 0 0 0 hHerm_t) ∧
        ∀ (hSymm₁ : IsC2TSymmetricTriple C₂ X₁ Y₁ H₁),
          fragileIndex C₂ hC₂ 0 X₁ Y₁ H₁ hSymm₁ =
            fragileIndex C₂ hC₂ 0 T₂.X T₂.Y T₂.H T₂.symm := by
  let η' : ℝ := min η (1 / 7)
  have hη' : 0 < η' := lt_min hη (by norm_num)
  have hη'_le : η' ≤ η := min_le_left _ _
  have hη'_gap : 3 * η' < 1 / 2 := by
    have : η' ≤ 1 / 7 := min_le_right _ _
    linarith
  obtain ⟨δ₀, hδ₀, hmain⟩ :=
    exists_atomicLimit_linearInterp_of_gap hConj hη' hη'_gap
  refine ⟨min δ₀ (1 / 12), lt_min hδ₀ (by norm_num),
    fun {m} {C₂} hC₂ {X₁} {Y₁} {H₁} hSymm₁ hXY₁ hHX₁ hHY₁ hQ₁ ↦ ?_⟩
  have hδ₀_XY : ‖X₁ * Y₁ - Y₁ * X₁‖ ≤ δ₀ := hXY₁.trans (min_le_left _ _)
  have hδ₀_HX : ‖H₁ * X₁ - X₁ * H₁‖ ≤ δ₀ := hHX₁.trans (min_le_left _ _)
  have hδ₀_HY : ‖H₁ * Y₁ - Y₁ * H₁‖ ≤ δ₀ := hHY₁.trans (min_le_left _ _)
  have hδ₀_Q : ‖quadraticOperator X₁ Y₁ H₁ - 1‖ ≤ δ₀ := hQ₁.trans (min_le_left _ _)
  have h12_XY : ‖X₁ * Y₁ - Y₁ * X₁‖ ≤ 1 / 12 := hXY₁.trans (min_le_right _ _)
  have h12_HX : ‖H₁ * X₁ - X₁ * H₁‖ ≤ 1 / 12 := hHX₁.trans (min_le_right _ _)
  have h12_HY : ‖H₁ * Y₁ - Y₁ * H₁‖ ≤ 1 / 12 := hHY₁.trans (min_le_right _ _)
  have h12_Q : ‖quadraticOperator X₁ Y₁ H₁ - 1‖ ≤ 1 / 12 := hQ₁.trans (min_le_right _ _)
  have hgap₁ : ∀ [Nonempty (Fin (2 * m))]
      (hHerm₁ : (spectralLocalizer 0 0 0 X₁ Y₁ H₁).IsHermitian),
      1 / 2 ≤ localCliffordGap 0 0 0 hHerm₁ := by
    intro _ hHerm₁
    have h1 := norm_spectralLocalizerOrigin_sq_sub_quadratic_le_of_commutators h12_XY h12_HX h12_HY
    have h2 : ‖quadraticOperator X₁ Y₁ H₁ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ 1 / 12 := by
      have heq : quadraticOperator X₁ Y₁ H₁ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) - 1 =
          (quadraticOperator X₁ Y₁ H₁ - 1) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
        by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;>
          simp [Matrix.kroneckerMap_apply, h1, h2]
      rw [heq]
      exact (l2_opNorm_kronecker_one_le _).trans h12_Q
    have hsq : ‖(spectralLocalizerOrigin X₁ Y₁ H₁) ^ 2 - 1‖ ≤ 1 / 2 := by
      have hsplit : (spectralLocalizerOrigin X₁ Y₁ H₁) ^ 2 - 1 =
          ((spectralLocalizerOrigin X₁ Y₁ H₁) ^ 2 -
            quadraticOperator X₁ Y₁ H₁ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
          (quadraticOperator X₁ Y₁ H₁ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) - 1) := by abel
      rw [hsplit]
      exact (norm_add_le _ _).trans (by linarith)
    exact le_of_lt (localCliffordGap_gt_half_of_sq_sub_one_le hHerm₁ hsq)
  obtain ⟨T₂, hQ₂, hdX, hdY, hdH, hpath, hgap_t, hidx⟩ :=
    hmain hC₂ hSymm₁ hδ₀_XY hgap₁ hδ₀_HX hδ₀_HY hδ₀_Q
  refine ⟨T₂, hQ₂, hdX.trans hη'_le, hdY.trans hη'_le, hdH.trans hη'_le, fun t ht ↦ ?_,
    hgap_t, hidx⟩
  obtain ⟨hS, hU, hHX, hHY, hXY⟩ := hpath t ht
  exact ⟨hS, hU, hHX.trans (by nlinarith [norm_nonneg X₁, norm_nonneg H₁]),
    hHY.trans (by nlinarith [norm_nonneg Y₁, norm_nonneg H₁]),
    hXY.trans (by nlinarith [norm_nonneg X₁, norm_nonneg Y₁])⟩

/-! ### Full two-stage Section SI.F homotopy: spectral flattening + linear interpolation -/

private lemma rpow_neg_le_max_one_inv {c t : ℝ} (hc : 0 < c) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    c ^ (-t) ≤ max 1 c⁻¹ := by
  by_cases hc1 : 1 ≤ c
  · have hle : c ^ (-t) ≤ c ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hc1 (by linarith [ht.1])
    rw [Real.rpow_zero] at hle
    exact hle.trans (le_max_left 1 c⁻¹)
  · have hc_lt : c ≤ 1 := (not_le.mp hc1).le
    have hle : c ^ (-t) ≤ c ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hc hc_lt (by linarith [ht.2])
    rw [Real.rpow_neg_one] at hle
    exact hle.trans (le_max_right 1 c⁻¹)

/-- **Section SI.F (Full two-stage conditional homotopy to an atomic limit under
`SphericalAlmostCommutingC2TConjecture`)**: assuming `SphericalAlmostCommutingC2TConjecture`,
for any initial localizer lower bound $g > 0$ ($g^2 I \le L_{(0,0,0)}(X, Y, H)^2$) and
approximation tolerance $\eta > 0$, there exists $\epsilon_0 > 0$ (depending only on $g$ and
$\eta$, independent of the system size $m$) such that for any $m \in \mathbb{N}$, real involutive
unitary $C_2$, and $C_2\mathcal{T}$-symmetric triple $(X, Y, H)$ with $[X, Y] = 0$,
$\lVert [H, X] \rVert \le \epsilon$, $\lVert [H, Y] \rVert \le \epsilon$ ($\epsilon \le
\epsilon_0$), and $g^2 I \le L_{(0,0,0)}(X, Y, H)^2$, there exists a commuting spherical atomic
limit $T_2 \in \mathcal{M}_0(\mathcal{R}, 2m)$ ($Q(T_2) = I$) within distance $\eta$ of the
flattened triple $(X_1, Y_1, H_1)$ such that the glued path $(X_t, Y_t, H_t)$ on $[0, 1]$
(`gluePath` of `spectralFlattenTriple` followed by straight-line interpolation to $T_2$) is
continuous, joins $(X, Y, H)$ to $(T_2.X, T_2.Y, T_2.H)$, preserves $C_2\mathcal{T}$-symmetry,
invertibility and strict positivity of the local Clifford gap of $L_{(0,0,0)}$, explicit
dimension-independent commutator bounds with $c = g^2 / 2$, and the $\mathbb{Z}_2$ fragile
marker $\zeta_0$. -/
theorem exists_atomicLimit_spectralFlatten_concat_linearInterp
    (hConj : SphericalAlmostCommutingC2TConjecture)
    {g η : ℝ} (hg : 0 < g) (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {m : ℕ} {C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ},
      (hC₂ : IsRealInvolutiveUnitary C₂) →
      ∀ {ε : ℝ} {X Y H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ},
      ε ≤ ε₀ →
      IsC2TSymmetricTriple C₂ X Y H →
      Commute X Y →
      ‖H * X - X * H‖ ≤ ε →
      ‖H * Y - Y * H‖ ≤ ε →
      ((g ^ 2 : ℝ) : ℂ) • 1 ≤ (spectralLocalizerOrigin X Y H) ^ 2 →
      ∃ T₂ : ModelTripleR C₂ 0,
        quadraticOperator T₂.X T₂.Y T₂.H = 1 ∧
        let X₁ := (spectralFlattenTriple X Y H 1).1
        let Y₁ := (spectralFlattenTriple X Y H 1).2.1
        let H₁ := (spectralFlattenTriple X Y H 1).2.2
        ‖T₂.X - X₁‖ ≤ η ∧ ‖T₂.Y - Y₁‖ ≤ η ∧ ‖T₂.H - H₁‖ ≤ η ∧
        let X_t : ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
          gluePath (fun s ↦ (spectralFlattenTriple X Y H s).1)
            (fun s ↦ (1 - (s : ℂ)) • X₁ + (s : ℂ) • T₂.X)
        let Y_t : ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
          gluePath (fun s ↦ (spectralFlattenTriple X Y H s).2.1)
            (fun s ↦ (1 - (s : ℂ)) • Y₁ + (s : ℂ) • T₂.Y)
        let H_t : ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
          gluePath (fun s ↦ (spectralFlattenTriple X Y H s).2.2)
            (fun s ↦ (1 - (s : ℂ)) • H₁ + (s : ℂ) • T₂.H)
        let c : ℝ := g ^ 2 / 2
        (∀ i j, Continuous fun t ↦ X_t t i j) ∧
        (∀ i j, Continuous fun t ↦ Y_t t i j) ∧
        (∀ i j, Continuous fun t ↦ H_t t i j) ∧
        X_t 0 = X ∧ Y_t 0 = Y ∧ H_t 0 = H ∧
        X_t 1 = T₂.X ∧ Y_t 1 = T₂.Y ∧ H_t 1 = T₂.H ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          IsC2TSymmetricTriple C₂ (X_t t) (Y_t t) (H_t t) ∧
          IsUnit (spectralLocalizer 0 0 0 (X_t t) (Y_t t) (H_t t)) ∧
          ‖H_t t * X_t t - X_t t * H_t t‖ ≤ 7 * max 1 c⁻¹ * ε + 2 * (3 + η) * η ∧
          ‖H_t t * Y_t t - Y_t t * H_t t‖ ≤ 7 * max 1 c⁻¹ * ε + 2 * (3 + η) * η ∧
          ‖X_t t * Y_t t - Y_t t * X_t t‖ ≤ 4 * max 1 c⁻¹ * ε + 2 * (3 + η) * η) ∧
        (∀ [Nonempty (Fin (2 * m))], ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ∀ (hHerm_t : (spectralLocalizer 0 0 0 (X_t t) (Y_t t) (H_t t)).IsHermitian),
          0 < localCliffordGap 0 0 0 hHerm_t) ∧
        ∀ (hSymm : IsC2TSymmetricTriple C₂ X Y H),
          fragileIndex C₂ hC₂ 0 X Y H hSymm =
            fragileIndex C₂ hC₂ 0 T₂.X T₂.Y T₂.H T₂.symm := by
  let c : ℝ := g ^ 2 / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hmax_pos : 0 < 8 * max 1 c⁻¹ := by linarith [le_max_left (1 : ℝ) c⁻¹]
  obtain ⟨δ, hδ, hlin⟩ :=
    exists_atomicLimit_linearInterp_of_sphericalAlmostCommutingC2TConjecture hConj hη
  let ε₀ : ℝ := min (g ^ 2 / 56) (min (δ / (8 * max 1 c⁻¹)) (1 / (8 * max 1 c⁻¹)))
  have hε₀ : 0 < ε₀ :=
    lt_min (by positivity) (lt_min (div_pos hδ hmax_pos) (div_pos one_pos hmax_pos))
  refine ⟨ε₀, hε₀, fun {m} {C₂} hC₂ {ε} {X} {Y} {H} hε₀_le hSymm hXY hHX hHY hsq ↦ ?_⟩
  have hε_nonneg : 0 ≤ ε := le_trans (norm_nonneg _) hHX
  have hε_gap : ε ≤ g ^ 2 / 56 := hε₀_le.trans (min_le_left _ _)
  have hε_δ : ε ≤ δ / (8 * max 1 c⁻¹) :=
    hε₀_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_one : ε ≤ 1 / (8 * max 1 c⁻¹) :=
    hε₀_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hc_le : c ≤ g ^ 2 - 2 * ε := by dsimp [c]; linarith
  have h26c : 26 * ε < c := by dsimp [c]; linarith [sq_pos_of_pos hg]
  obtain ⟨hX, hY, hH, _⟩ := (isC2TSymmetricTriple_iff C₂ X Y H).mp hSymm
  have hlow : ((c : ℝ) : ℂ) • 1 ≤ quadraticOperator X Y H :=
    (real_smul_one_le_real_smul_one hc_le).trans
      (le_quadraticOperator_of_le_spectralLocalizerOrigin_sq hX hY hH hXY hHX hHY hsq)
  have hQ_pd : (quadraticOperator X Y H).PosDef :=
    quadraticOperator_posDef_of_loewner_bound hX hY hH hc hlow
  let X₁ := (spectralFlattenTriple X Y H 1).1
  let Y₁ := (spectralFlattenTriple X Y H 1).2.1
  let H₁ := (spectralFlattenTriple X Y H 1).2.2
  have hSymm₁ : IsC2TSymmetricTriple C₂ X₁ Y₁ H₁ :=
    isC2TSymmetricTriple_spectralFlattenTriple hC₂ hSymm 1
  obtain ⟨hX₁, hY₁, hH₁, _⟩ := (isC2TSymmetricTriple_iff C₂ X₁ Y₁ H₁).mp hSymm₁
  have h8_le_δ : 8 * max 1 c⁻¹ * ε ≤ δ := by linarith [(le_div_iff₀ hmax_pos).mp hε_δ]
  have h8_le_one : 8 * max 1 c⁻¹ * ε ≤ 1 := by linarith [(le_div_iff₀ hmax_pos).mp hε_one]
  have hc_inv_le : c⁻¹ ≤ max 1 c⁻¹ := le_max_right 1 c⁻¹
  have hmax_ε_nonneg : 0 ≤ max 1 c⁻¹ * ε :=
    mul_nonneg (le_trans zero_le_one (le_max_left 1 c⁻¹)) hε_nonneg
  have h8c_le : 8 * c⁻¹ * ε ≤ 8 * max 1 c⁻¹ * ε :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_inv_le (by norm_num)) hε_nonneg
  have hHX₁' : ‖H₁ * X₁ - X₁ * H₁‖ ≤ 7 * max 1 c⁻¹ * ε :=
    (l2_opNorm_spectralFlatten_commutator_uniform_le hX hY hH hXY hHX hHY hc hlow
      ⟨zero_le_one, le_rfl⟩).2.1
  have hHY₁' : ‖H₁ * Y₁ - Y₁ * H₁‖ ≤ 7 * max 1 c⁻¹ * ε :=
    (l2_opNorm_spectralFlatten_commutator_uniform_le hX hY hH hXY hHX hHY hc hlow
      ⟨zero_le_one, le_rfl⟩).2.2
  have hXY₁' : ‖X₁ * Y₁ - Y₁ * X₁‖ ≤ 4 * max 1 c⁻¹ * ε := by
    have h1 := l2_opNorm_spectralFlatten_commutator_X_Y_le hX hY hH hXY hHX hHY hc hlow
      ⟨zero_le_one, le_rfl⟩
    dsimp only at h1; rw [Real.rpow_neg_one] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc_inv_le (by norm_num)) hε_nonneg)
  have h4_le_8 : 4 * max 1 c⁻¹ * ε ≤ 8 * max 1 c⁻¹ * ε := by linarith [hmax_ε_nonneg]
  have h7_le_8 : 7 * max 1 c⁻¹ * ε ≤ 8 * max 1 c⁻¹ * ε := by linarith [hmax_ε_nonneg]
  have hX₁Y₁ : ‖X₁ * Y₁ - Y₁ * X₁‖ ≤ δ := hXY₁'.trans (h4_le_8.trans h8_le_δ)
  have hH₁X₁ : ‖H₁ * X₁ - X₁ * H₁‖ ≤ δ := hHX₁'.trans (h7_le_8.trans h8_le_δ)
  have hH₁Y₁ : ‖H₁ * Y₁ - Y₁ * H₁‖ ≤ δ := hHY₁'.trans (h7_le_8.trans h8_le_δ)
  have hQ₁_norm := l2_opNorm_quadraticOperator_spectralFlatten_one_sub_one_le
    hX hY hH hXY hHX hHY hc hlow
  have hQ₁_le_one : ‖quadraticOperator X₁ Y₁ H₁ - 1‖ ≤ 1 := hQ₁_norm.trans (h8c_le.trans h8_le_one)
  have hQ₁_le_δ : ‖quadraticOperator X₁ Y₁ H₁ - 1‖ ≤ δ := hQ₁_norm.trans (h8c_le.trans h8_le_δ)
  have hQ₁_le_2 : quadraticOperator X₁ Y₁ H₁ ≤ ((2 : ℝ) : ℂ) • 1 := by
    have hQ₁_herm : (quadraticOperator X₁ Y₁ H₁ - 1).IsHermitian :=
      (quadraticOperator_isHermitian hX₁ hY₁ hH₁).sub Matrix.isHermitian_one
    have hdiff_le : quadraticOperator X₁ Y₁ H₁ - 1 ≤ ((1 : ℝ) : ℂ) • 1 :=
      (isHermitian_le_l2_opNorm_smul_one hQ₁_herm).trans (real_smul_one_le_real_smul_one hQ₁_le_one)
    rw [Matrix.le_iff] at hdiff_le ⊢
    have heq : ((2 : ℝ) : ℂ) • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) -
          quadraticOperator X₁ Y₁ H₁ =
        ((1 : ℝ) : ℂ) • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) -
          (quadraticOperator X₁ Y₁ H₁ - 1) := by
      simp only [Complex.ofReal_one, one_smul, Complex.ofReal_ofNat, two_smul]; abel
    rw [heq]; exact hdiff_le
  obtain ⟨_, hX₁_norm, hY₁_norm, hH₁_norm⟩ :=
    l2_opNorm_quadraticOperator_and_components_le hX₁ hY₁ hH₁ (by norm_num) hQ₁_le_2
  have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_iff]; norm_num
  have hX₁H₁ : ‖X₁‖ + ‖H₁‖ ≤ 3 := by linarith only [hX₁_norm, hH₁_norm, hsqrt2]
  have hY₁H₁ : ‖Y₁‖ + ‖H₁‖ ≤ 3 := by linarith only [hY₁_norm, hH₁_norm, hsqrt2]
  have hX₁Y₁_norm : ‖X₁‖ + ‖Y₁‖ ≤ 3 := by linarith only [hX₁_norm, hY₁_norm, hsqrt2]
  obtain ⟨T₂, hQ₂, hdX, hdY, hdH, hpath₂, hgap₂, _⟩ :=
    hlin hC₂ hSymm₁ hX₁Y₁ hH₁X₁ hH₁Y₁ hQ₁_le_δ
  let X_1s := fun s ↦ (spectralFlattenTriple X Y H s).1
  let Y_1s := fun s ↦ (spectralFlattenTriple X Y H s).2.1
  let H_1s := fun s ↦ (spectralFlattenTriple X Y H s).2.2
  let X_2s := fun s : ℝ ↦ (1 - (s : ℂ)) • X₁ + (s : ℂ) • T₂.X
  let Y_2s := fun s : ℝ ↦ (1 - (s : ℂ)) • Y₁ + (s : ℂ) • T₂.Y
  let H_2s := fun s : ℝ ↦ (1 - (s : ℂ)) • H₁ + (s : ℂ) • T₂.H
  let X_t := gluePath X_1s X_2s
  let Y_t := gluePath Y_1s Y_2s
  let H_t := gluePath H_1s H_2s
  have hflat := continuous_spectralFlattenTriple hQ_pd
  have hXc : ∀ i j, Continuous fun t ↦ X_t t i j := continuous_gluePath_matrix
    (fun i j ↦ (continuous_apply j).comp ((continuous_apply i).comp (continuous_fst.comp hflat)))
    (fun i j ↦ by simp only [X_2s, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop)
    (by simp [X_1s, X_2s, X₁])
  have hYc : ∀ i j, Continuous fun t ↦ Y_t t i j := continuous_gluePath_matrix
    (fun i j ↦ (continuous_apply j).comp ((continuous_apply i).comp
      (continuous_fst.comp (continuous_snd.comp hflat))))
    (fun i j ↦ by simp only [Y_2s, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop)
    (by simp [Y_1s, Y_2s, Y₁])
  have hHc : ∀ i j, Continuous fun t ↦ H_t t i j := continuous_gluePath_matrix
    (fun i j ↦ (continuous_apply j).comp ((continuous_apply i).comp
      (continuous_snd.comp (continuous_snd.comp hflat))))
    (fun i j ↦ by simp only [H_2s, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop)
    (by simp [H_1s, H_2s, H₁])
  have hsz := spectralFlattenTriple_zero hX hY hH
  have h0_eq : X_t 0 = X ∧ Y_t 0 = Y ∧ H_t 0 = H :=
    ⟨by simp [X_t, X_1s, hsz], by simp [Y_t, Y_1s, hsz], by simp [H_t, H_1s, hsz]⟩
  have h1_eq : X_t 1 = T₂.X ∧ Y_t 1 = T₂.Y ∧ H_t 1 = T₂.H :=
    ⟨by simp [X_t, X_2s], by simp [Y_t, Y_2s], by simp [H_t, H_2s]⟩
  have hpath_t : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsC2TSymmetricTriple C₂ (X_t t) (Y_t t) (H_t t) ∧
      IsUnit (spectralLocalizer 0 0 0 (X_t t) (Y_t t) (H_t t)) ∧
      ‖H_t t * X_t t - X_t t * H_t t‖ ≤ 7 * max 1 c⁻¹ * ε + 2 * (3 + η) * η ∧
      ‖H_t t * Y_t t - Y_t t * H_t t‖ ≤ 7 * max 1 c⁻¹ * ε + 2 * (3 + η) * η ∧
      ‖X_t t * Y_t t - Y_t t * X_t t‖ ≤ 4 * max 1 c⁻¹ * ε + 2 * (3 + η) * η := by
    intro t ht
    by_cases hle : t ≤ 1 / 2
    · have hs : 2 * t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
      rw [show X_t t = X_1s (2 * t) from gluePath_of_le _ _ hle,
        show Y_t t = Y_1s (2 * t) from gluePath_of_le _ _ hle,
        show H_t t = H_1s (2 * t) from gluePath_of_le _ _ hle]
      dsimp only [X_1s, Y_1s, H_1s]
      have hSymm_s := isC2TSymmetricTriple_spectralFlattenTriple hC₂ hSymm (2 * t)
      have hUnit_s := isUnit_spectralLocalizerOrigin_spectralFlatten hX hY hH hXY hHX hHY hc hlow
        h26c hs
      dsimp only at hUnit_s
      rw [spectralLocalizerOrigin_eq_localizer] at hUnit_s
      obtain ⟨_, hHX_s, hHY_s⟩ :=
        l2_opNorm_spectralFlatten_commutator_uniform_le hX hY hH hXY hHX hHY hc hlow hs
      have hXY_s :=
        l2_opNorm_spectralFlatten_commutator_X_Y_le hX hY hH hXY hHX hHY hc hlow hs
      dsimp only at hXY_s
      have hpow_le : c ^ (-(2 * t)) ≤ max 1 c⁻¹ := rpow_neg_le_max_one_inv hc hs
      have h4pow : 4 * c ^ (-(2 * t)) * ε ≤ 4 * max 1 c⁻¹ * ε :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) hε_nonneg
      have hη_nonneg : 0 ≤ 2 * (3 + η) * η := by nlinarith only [hη]
      exact ⟨hSymm_s, hUnit_s,
        hHX_s.trans (le_add_of_nonneg_right hη_nonneg),
        hHY_s.trans (le_add_of_nonneg_right hη_nonneg),
        (hXY_s.trans h4pow).trans (le_add_of_nonneg_right hη_nonneg)⟩
    · have hs : 2 * t - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
      rw [show X_t t = X_2s (2 * t - 1) from gluePath_of_not_le _ _ hle,
        show Y_t t = Y_2s (2 * t - 1) from gluePath_of_not_le _ _ hle,
        show H_t t = H_2s (2 * t - 1) from gluePath_of_not_le _ _ hle]
      dsimp only [X_2s, Y_2s, H_2s]
      obtain ⟨hSymm_s, hUnit_s, hHX_s, hHY_s, hXY_s⟩ := hpath₂ (2 * t - 1) hs
      dsimp only at hSymm_s hUnit_s hHX_s hHY_s hXY_s
      have hHX_b : 2 * (‖X₁‖ + ‖H₁‖ + η) * η ≤ 2 * (3 + η) * η :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add hX₁H₁ le_rfl) (by norm_num)) hη.le
      have hHY_b : 2 * (‖Y₁‖ + ‖H₁‖ + η) * η ≤ 2 * (3 + η) * η :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add hY₁H₁ le_rfl) (by norm_num)) hη.le
      have hXY_b : 2 * (‖X₁‖ + ‖Y₁‖ + η) * η ≤ 2 * (3 + η) * η :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add hX₁Y₁_norm le_rfl) (by norm_num)) hη.le
      exact ⟨hSymm_s, hUnit_s,
        hHX_s.trans (add_le_add hHX₁' hHX_b),
        hHY_s.trans (add_le_add hHY₁' hHY_b),
        hXY_s.trans (add_le_add hXY₁' hXY_b)⟩
  have hgap_t : ∀ [Nonempty (Fin (2 * m))] (t : ℝ) (_ht : t ∈ Set.Icc (0 : ℝ) 1)
      (hHerm_t : (spectralLocalizer 0 0 0 (X_t t) (Y_t t) (H_t t)).IsHermitian),
      0 < localCliffordGap 0 0 0 hHerm_t := by
    intro _ t ht hHerm_t
    by_cases hle : t ≤ 1 / 2
    · have hs : 2 * t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
      have hXt : X_t t = X_1s (2 * t) := gluePath_of_le _ _ hle
      have hYt : Y_t t = Y_1s (2 * t) := gluePath_of_le _ _ hle
      have hHt : H_t t = H_1s (2 * t) := gluePath_of_le _ _ hle
      revert hHerm_t; rw [hXt, hYt, hHt]; dsimp only [X_1s, Y_1s, H_1s]; intro _
      exact (localCliffordGap_spectralFlatten_pos hX hY hH hXY hHX hHY hc hlow h26c hs).2
    · have hs : 2 * t - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
      have hXt : X_t t = X_2s (2 * t - 1) := gluePath_of_not_le _ _ hle
      have hYt : Y_t t = Y_2s (2 * t - 1) := gluePath_of_not_le _ _ hle
      have hHt : H_t t = H_2s (2 * t - 1) := gluePath_of_not_le _ _ hle
      revert hHerm_t; rw [hXt, hYt, hHt]; dsimp only [X_2s, Y_2s, H_2s]; intro hHerm_s
      have hgap_s := hgap₂ (2 * t - 1) hs hHerm_s
      dsimp only at hgap_s
      exact hgap_s
  have hidx_eq : ∀ (hSymm0 : IsC2TSymmetricTriple C₂ X Y H),
      fragileIndex C₂ hC₂ 0 X Y H hSymm0 = fragileIndex C₂ hC₂ 0 T₂.X T₂.Y T₂.H T₂.symm := by
    intro hSymm0
    have hidx := fragileIndex_origin_eq_of_path hC₂ hXc hYc hHc
      (fun t ht ↦ (hpath_t t ht).1) (fun t ht ↦ (hpath_t t ht).2.1)
    simpa [h0_eq.1, h0_eq.2.1, h0_eq.2.2, h1_eq.1, h1_eq.2.1, h1_eq.2.2] using hidx
  exact ⟨T₂, hQ₂, hdX, hdY, hdH, hXc, hYc, hHc,
    h0_eq.1, h0_eq.2.1, h0_eq.2.2, h1_eq.1, h1_eq.2.1, h1_eq.2.2,
    hpath_t, hgap_t, hidx_eq⟩

/-- **Section SI.F (Gap-based full two-stage conditional homotopy to an atomic limit)**:
specialization of `exists_atomicLimit_spectralFlatten_concat_linearInterp` replacing the
Loewner lower bound $g^2 I \le L_{(0,0,0)}(X, Y, H)^2$ with the local Clifford gap assumption
$g \le \mu_{(0,0,0)}(X, Y, H)$ on nonempty Hilbert spaces. -/
theorem exists_atomicLimit_spectralFlatten_concat_linearInterp_of_gap
    (hConj : SphericalAlmostCommutingC2TConjecture)
    {g η : ℝ} (hg : 0 < g) (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {m : ℕ} {C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ},
      (hC₂ : IsRealInvolutiveUnitary C₂) →
      ∀ {ε : ℝ} {X Y H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ},
      ε ≤ ε₀ →
      IsC2TSymmetricTriple C₂ X Y H →
      Commute X Y →
      ‖H * X - X * H‖ ≤ ε →
      ‖H * Y - Y * H‖ ≤ ε →
      (∀ [Nonempty (Fin (2 * m))] (hHerm : (spectralLocalizer 0 0 0 X Y H).IsHermitian),
        g ≤ localCliffordGap 0 0 0 hHerm) →
      ∃ T₂ : ModelTripleR C₂ 0,
        quadraticOperator T₂.X T₂.Y T₂.H = 1 ∧
        let X₁ := (spectralFlattenTriple X Y H 1).1
        let Y₁ := (spectralFlattenTriple X Y H 1).2.1
        let H₁ := (spectralFlattenTriple X Y H 1).2.2
        ‖T₂.X - X₁‖ ≤ η ∧ ‖T₂.Y - Y₁‖ ≤ η ∧ ‖T₂.H - H₁‖ ≤ η ∧
        let X_t : ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
          gluePath (fun s ↦ (spectralFlattenTriple X Y H s).1)
            (fun s ↦ (1 - (s : ℂ)) • X₁ + (s : ℂ) • T₂.X)
        let Y_t : ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
          gluePath (fun s ↦ (spectralFlattenTriple X Y H s).2.1)
            (fun s ↦ (1 - (s : ℂ)) • Y₁ + (s : ℂ) • T₂.Y)
        let H_t : ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
          gluePath (fun s ↦ (spectralFlattenTriple X Y H s).2.2)
            (fun s ↦ (1 - (s : ℂ)) • H₁ + (s : ℂ) • T₂.H)
        let c : ℝ := g ^ 2 / 2
        (∀ i j, Continuous fun t ↦ X_t t i j) ∧
        (∀ i j, Continuous fun t ↦ Y_t t i j) ∧
        (∀ i j, Continuous fun t ↦ H_t t i j) ∧
        X_t 0 = X ∧ Y_t 0 = Y ∧ H_t 0 = H ∧
        X_t 1 = T₂.X ∧ Y_t 1 = T₂.Y ∧ H_t 1 = T₂.H ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          IsC2TSymmetricTriple C₂ (X_t t) (Y_t t) (H_t t) ∧
          IsUnit (spectralLocalizer 0 0 0 (X_t t) (Y_t t) (H_t t)) ∧
          ‖H_t t * X_t t - X_t t * H_t t‖ ≤ 7 * max 1 c⁻¹ * ε + 2 * (3 + η) * η ∧
          ‖H_t t * Y_t t - Y_t t * H_t t‖ ≤ 7 * max 1 c⁻¹ * ε + 2 * (3 + η) * η ∧
          ‖X_t t * Y_t t - Y_t t * X_t t‖ ≤ 4 * max 1 c⁻¹ * ε + 2 * (3 + η) * η) ∧
        (∀ [Nonempty (Fin (2 * m))], ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ∀ (hHerm_t : (spectralLocalizer 0 0 0 (X_t t) (Y_t t) (H_t t)).IsHermitian),
          0 < localCliffordGap 0 0 0 hHerm_t) ∧
        ∀ (hSymm : IsC2TSymmetricTriple C₂ X Y H),
          fragileIndex C₂ hC₂ 0 X Y H hSymm =
            fragileIndex C₂ hC₂ 0 T₂.X T₂.Y T₂.H T₂.symm := by
  obtain ⟨ε₀, hε₀, hmain⟩ :=
    exists_atomicLimit_spectralFlatten_concat_linearInterp hConj hg hη
  refine ⟨ε₀, hε₀, fun {m} {C₂} hC₂ {ε} {X} {Y} {H} hε₀_le hSymm hXY hHX hHY hgap ↦ ?_⟩
  have hsq : ((g ^ 2 : ℝ) : ℂ) • 1 ≤ (spectralLocalizerOrigin X Y H) ^ 2 := by
    cases m with
    | zero =>
      have heq : ((g ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin (2 * 0) × Fin 2) (Fin (2 * 0) × Fin 2) ℂ) =
          (spectralLocalizerOrigin X Y H) ^ 2 := by
        ext ⟨i, _⟩; exact Fin.elim0 i
      rw [heq]
    | succ m =>
      have : Nonempty (Fin (2 * (m + 1))) := ⟨0⟩
      obtain ⟨hX, hY, hH, _⟩ := (isC2TSymmetricTriple_iff C₂ X Y H).mp hSymm
      have hHerm : (spectralLocalizer 0 0 0 X Y H).IsHermitian :=
        spectralLocalizer_isHermitian 0 0 0 hX hY hH
      have hle : g ^ 2 ≤ localCliffordGap 0 0 0 hHerm ^ 2 :=
        pow_le_pow_left₀ hg.le (hgap hHerm) 2
      exact (real_smul_one_le_real_smul_one hle).trans
        (localCliffordGap_sq_smul_one_le_spectralLocalizerOrigin_sq hHerm)
  exact hmain hC₂ hε₀_le hSymm hXY hHX hHY hsq

end

end Papers.arxiv_2503_03948
