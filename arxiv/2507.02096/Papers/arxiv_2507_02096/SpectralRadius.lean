module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Clemens
   Thalhammer, Alexander Uhlmann, "Competing edge and bulk localisation in non-reciprocal
   disordered systems", arXiv:2507.02096 (v2), https://arxiv.org/abs/2507.02096v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02096.Lyapunov
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Block Spectral Radii and Lyapunov Exponent Estimates

Formalization of the Gelfand spectral radius $\rho(\tilde{P}_B(\lambda))$ of symmetrised block
propagation matrices (`main.tex:588`), submultiplicative finite-sequence Lyapunov bounds
(`\label{eq:symmlyapunovestimate}`, `main.tex:583-600`), periodic Lyapunov limits, and almost sure
convergence of the block-norm upper bound along truncated i.i.d. sequences from Section 5.2 of
Ammari, Barandun, Thalhammer, and Uhlmann, *Competing edge and bulk localisation in non-reciprocal
disordered systems* (`arXiv:2507.02096v2`), proved under standard Lean axioms.

## Main declarations

- `blockSymmSpectralRadius`, `one_le_blockSymmSpectralRadius`,
  `blockSymmSpectralRadius_eq_one_of_inBlockPassBand`,
  `blockSymmSpectralRadius_eq_abs_sinkEigenvalue`, `tendsto_symmLyapunovExponent_periodic`:
  Gelfand spectral radius $\rho(\tilde{P}_B(\lambda))$ and periodic $\tilde{L}(\lambda)$ limit.
- `symmLyapunovExponent_unrollFiniteBlocks_le`, `lyapunovExponent_unrollFiniteBlocks_le`,
  `tendsto_lyapunovExponent_periodic`, `ae_tendsto_lyapunovEstimate_truncateBlockSeq`:
  submultiplicative bounds, periodic $L(\lambda)$ limit, and
  ergodic upper-bound convergence.
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2507_02096

/-! ### Block Spectral Radius via Gelfand's Formula -/

private lemma two_step_ind {P : ℕ → Prop} (h0 : P 0) (h1 : P 1)
    (hstep : ∀ n : ℕ, P n → P (n + 1) → P (n + 2)) : ∀ n : ℕ, P n := by
  intro n; suffices h : P n ∧ P (n + 1) from h.1
  induction n with
  | zero => exact ⟨h0, h1⟩
  | succ k ih => exact ⟨ih.2, hstep k ih.1 ih.2⟩

private noncomputable def chebU (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => t * chebU t (n + 1) - chebU t n

private lemma pow_succ_eq_chebU {A : Matrix (Fin 2) (Fin 2) ℝ} (hdet : A.det = 1) :
    ∀ n : ℕ, A ^ (n + 1) = chebU A.trace (n + 1) • A - chebU A.trace n • 1 := by
  intro n
  induction n with
  | zero => simp [chebU]
  | succ k ih =>
    rw [pow_succ, ih, sub_mul, smul_mul_assoc, smul_mul_assoc, ← sq, one_mul,
      sq_eq_trace_smul_sub_one hdet, smul_sub, smul_smul]
    change _ = (A.trace * chebU A.trace (k + 1) - chebU A.trace k) • A -
      chebU A.trace (k + 1) • 1
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma abs_sin_nat_mul_le (n : ℕ) {θ : ℝ} (hsin : 0 ≤ Real.sin θ) :
    |Real.sin ((n : ℝ) * θ)| ≤ (n : ℝ) * Real.sin θ := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show (((k + 1 : ℕ) : ℝ)) * θ = (k : ℝ) * θ + θ by push_cast; ring, Real.sin_add]
    have hbd : |Real.sin ((k : ℝ) * θ) * Real.cos θ + Real.cos ((k : ℝ) * θ) * Real.sin θ| ≤
        |Real.sin ((k : ℝ) * θ)| * 1 + 1 * Real.sin θ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hsin]; gcongr <;> exact Real.abs_cos_le_one _
    push_cast; linarith

private lemma abs_chebU_le {t : ℝ} (ht : |t| ≤ 2) (n : ℕ) : |chebU t n| ≤ (n : ℝ) := by
  rcases eq_or_lt_of_le ht with heq | hlt
  · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 2) |>.mp heq with rfl | rfl
    · have h2 : ∀ k : ℕ, chebU 2 k = (k : ℝ) :=
        two_step_ind (by simp [chebU]) (by simp [chebU]) fun k hk0 hk1 ↦ by
          change 2 * chebU 2 (k + 1) - chebU 2 k = _; rw [hk0, hk1]; push_cast; ring
      simp [h2 n]
    · have hn2 : ∀ k : ℕ, chebU (-2) k = (-1 : ℝ) ^ (k + 1) * (k : ℝ) :=
        two_step_ind (by simp [chebU]) (by norm_num [chebU]) fun k hk0 hk1 ↦ by
          change -2 * chebU (-2) (k + 1) - chebU (-2) k = _
          rw [hk0, hk1, pow_succ (-1 : ℝ) (k + 2), pow_succ (-1 : ℝ) (k + 1)]; push_cast; ring
      simp [hn2 n]
  · obtain ⟨ht_gt, ht_lt⟩ := abs_lt.mp hlt
    let θ : ℝ := Real.arccos (t / 2)
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi
      (Real.arccos_pos.mpr (by linarith)) (Real.arccos_lt_pi.mpr (by linarith))
    have hcos : Real.cos θ = t / 2 := Real.cos_arccos (by linarith) (by linarith)
    have hcheb : ∀ k : ℕ, chebU t k * Real.sin θ = Real.sin ((k : ℝ) * θ) :=
      two_step_ind (by simp [chebU]) (by simp [chebU]) fun k hk0 hk1 ↦ by
        change (t * chebU t (k + 1) - chebU t k) * Real.sin θ = _
        rw [sub_mul, mul_assoc, hk1, hk0,
          show (((k + 2 : ℕ) : ℝ)) * θ = (((k + 1 : ℕ) : ℝ)) * θ + θ by push_cast; ring,
          show (k : ℝ) * θ = (((k + 1 : ℕ) : ℝ)) * θ - θ by push_cast; ring,
          Real.sin_add, Real.sin_sub, hcos]; ring
    have habs : |chebU t n * Real.sin θ| ≤ (n : ℝ) * Real.sin θ := by
      rw [hcheb n]; exact abs_sin_nat_mul_le n hsin_pos.le
    rw [abs_mul, abs_of_pos hsin_pos] at habs
    exact le_of_mul_le_mul_right habs hsin_pos

section SpectralRadius

open scoped Matrix.Norms.L2Operator

/-- Spectral radius $\rho(\tilde{P}_B(\lambda))$ of the symmetrised block propagation matrix,
defined via Gelfand's formula under the Euclidean ($L^2$-operator) norm. -/
def blockSymmSpectralRadius (B : ResonatorBlock) (lam : ℝ) : ℝ :=
  gelfandRadius (blockSymmPropMat B lam)

lemma blockSymmSpectralRadius_eq_gelfandRadius (B : ResonatorBlock) (lam : ℝ) :
    blockSymmSpectralRadius B lam = gelfandRadius (blockSymmPropMat B lam) := by rfl

lemma blockSymmSpectralRadius_nonneg (B : ResonatorBlock) (lam : ℝ) :
    0 ≤ blockSymmSpectralRadius B lam :=
  gelfandRadius_nonneg _

/-- Unimodularity $\det \tilde{P}_B(\lambda) = 1$ forces $\rho(\tilde{P}_B(\lambda)) \ge 1$. -/
theorem one_le_blockSymmSpectralRadius (B : ResonatorBlock) (lam : ℝ) :
    1 ≤ blockSymmSpectralRadius B lam := by
  let A := blockSymmPropMat B lam
  refine ge_of_tendsto (tendsto_gelfandRadius A) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k _
  have hnorm1 : 1 ≤ ‖A ^ k‖ := by
    rw [← matNorm2_eq_l2_opNorm]
    exact one_le_matNorm2_of_det_eq_one (by rw [Matrix.det_pow, det_blockSymmPropMat, one_pow])
  calc (1 : ℝ) = (1 : ℝ) ^ (k : ℝ)⁻¹ := (Real.one_rpow _).symm
    _ ≤ ‖A ^ k‖ ^ (k : ℝ)⁻¹ :=
        Real.rpow_le_rpow zero_le_one hnorm1 (inv_nonneg.mpr (Nat.cast_nonneg k))

/-- In any block pass band ($|\mathrm{tr}\,\tilde{P}_B(\lambda)| \le 2$), the spectral radius
equals `1`. -/
theorem blockSymmSpectralRadius_eq_one_of_inBlockPassBand {B : ResonatorBlock} {lam : ℝ}
    (hpass : InBlockPassBand B lam) :
    blockSymmSpectralRadius B lam = 1 := by
  refine le_antisymm ?_ (one_le_blockSymmSpectralRadius B lam)
  let A := blockSymmPropMat B lam
  have hdet : A.det = 1 := det_blockSymmPropMat B lam
  have hnorm1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
    rw [← matNorm2_eq_l2_opNorm, matNorm2_one_fin_two]
  have hpoly : ∀ n : ℕ, ‖A ^ n‖ ≤ ((n : ℝ) + 1) * (‖A‖ + 1) := fun n ↦ by
    cases n with
    | zero => rw [pow_zero, hnorm1, Nat.cast_zero, zero_add, one_mul]; linarith [norm_nonneg A]
    | succ k =>
      rw [pow_succ_eq_chebU hdet k]
      calc ‖chebU A.trace (k + 1) • A - chebU A.trace k • 1‖
          ≤ ‖chebU A.trace (k + 1) • A‖ +
              ‖chebU A.trace k • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ := norm_sub_le _ _
        _ = |chebU A.trace (k + 1)| * ‖A‖ +
              |chebU A.trace k| * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ := by
            simp only [norm_smul, Real.norm_eq_abs]
        _ ≤ ((k + 1 : ℕ) : ℝ) * ‖A‖ + (k : ℝ) * 1 := by
            rw [hnorm1]; gcongr <;> exact abs_chebU_le hpass _
        _ ≤ (((k + 1 : ℕ) : ℝ) + 1) * (‖A‖ + 1) := by push_cast; nlinarith [norm_nonneg A]
  have hle_r : ∀ r : ℝ, 1 < r → blockSymmSpectralRadius B lam ≤ r := fun r hr ↦ by
    let δ : ℝ := r - 1
    have hδ_pos : 0 < δ := sub_pos.mpr hr
    rw [blockSymmSpectralRadius_eq_gelfandRadius]
    refine gelfandRadius_le_of_bound (C := (‖A‖ + 1) * (r / δ)) (by positivity) fun n ↦ ?_
    have hbern := one_add_mul_le_pow (by linarith : -2 ≤ δ) (n + 1)
    rw [show 1 + δ = r by dsimp [δ]; ring, pow_succ',
      show (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 by push_cast; ring] at hbern
    have hlin' : (n : ℝ) + 1 ≤ (r / δ) * r ^ n := by
      rw [mul_comm (r / δ), ← mul_div_assoc, le_div_iff₀ hδ_pos]; linarith
    calc ‖A ^ n‖ ≤ ((n : ℝ) + 1) * (‖A‖ + 1) := hpoly n
      _ ≤ ((r / δ) * r ^ n) * (‖A‖ + 1) := mul_le_mul_of_nonneg_right hlin' (by positivity)
      _ = ((‖A‖ + 1) * (r / δ)) * r ^ n := by ring
  by_contra! hgt
  linarith [hle_r ((1 + blockSymmSpectralRadius B lam) / 2) (by linarith)]

/-- In a block bandgap ($|\mathrm{tr}\,\tilde{P}_B(\lambda)| > 2$), the spectral radius equals
the magnitude $|\xi_2| > 1$ of the expanding sink eigenvalue. -/
theorem blockSymmSpectralRadius_eq_abs_sinkEigenvalue {B : ResonatorBlock} {lam : ℝ}
    (hgap : InBlockBandgap B lam) :
    blockSymmSpectralRadius B lam = |sinkEigenvalue B lam| := by
  let A := blockSymmPropMat B lam
  let ξ₁ := sourceEigenvalue B lam
  let ξ₂ := sinkEigenvalue B lam
  have hξ₁_abs : |ξ₁| < 1 := abs_sourceEigenvalue_lt_one hgap
  have hξ₂_abs : 1 < |ξ₂| := one_lt_abs_sinkEigenvalue hgap
  obtain ⟨v₁, hv₁, _, hmul₁⟩ := exists_rep_sourceFixedPoint B lam hgap
  obtain ⟨v₂, hv₂, _, hmul₂⟩ := exists_rep_sinkFixedPoint B lam hgap
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![v₁ 0, v₂ 0], ![v₁ 1, v₂ 1]]
  have hG_det : G.det ≠ 0 := by
    intro h0; rw [Matrix.det_fin_two] at h0
    simp only [G, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h0
    have hcol : ∀ j : Fin 2, v₂ j • v₁ = v₁ j • v₂ := fun j ↦ sub_eq_zero.mp <| by
      ext i; fin_cases i <;> fin_cases j <;> simp <;> linarith
    have hzero : ∀ j : Fin 2, ((ξ₁ - ξ₂) * v₂ j) • v₁ = 0 := fun j ↦ by
      have h1 : A.mulVec (v₂ j • v₁) = (ξ₁ * v₂ j) • v₁ := by
        rw [Matrix.mulVec_smul, hmul₁, smul_smul, mul_comm]
      have h2 : A.mulVec (v₁ j • v₂) = (ξ₂ * v₂ j) • v₁ := by
        rw [Matrix.mulVec_smul, hmul₂, smul_smul, mul_comm (v₁ j) ξ₂, ← smul_smul, ← hcol j,
          smul_smul, mul_comm]
      rw [sub_mul, sub_smul, ← h1, ← h2, hcol j, sub_self]
    apply hv₂; ext j
    rcases smul_eq_zero.mp (hzero j) with hc | hv10
    · exact (mul_eq_zero.mp hc).resolve_left
        (sub_ne_zero.mpr (sourceEigenvalue_ne_sinkEigenvalue hgap))
    · exact absurd hv10 hv₁
  have hG_unit : IsUnit G.det := IsUnit.mk0 _ hG_det
  have hAG : A * G = G * Matrix.diagonal ![ξ₁, ξ₂] := by
    have h10 := congrFun hmul₁ 0; have h11 := congrFun hmul₁ 1
    have h20 := congrFun hmul₂ 0; have h21 := congrFun hmul₂ 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
      at h10 h11 h20 h21
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, G] <;>
      [simpa [mul_comm] using h10; simpa [mul_comm] using h20;
       simpa [mul_comm] using h11; simpa [mul_comm] using h21]
  have hAG_pow : ∀ n : ℕ, A ^ n * G = G * Matrix.diagonal ![ξ₁ ^ n, ξ₂ ^ n] := fun n ↦ by
    induction n with
    | zero =>
      rw [pow_zero, Matrix.one_mul, show Matrix.diagonal ![ξ₁ ^ 0, ξ₂ ^ 0] =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) by ext i j; fin_cases i <;> fin_cases j <;> simp,
        Matrix.mul_one]
    | succ k ih =>
      have hdm : Matrix.diagonal ![ξ₁ ^ k, ξ₂ ^ k] * Matrix.diagonal ![ξ₁, ξ₂] =
          Matrix.diagonal ![ξ₁ ^ (k + 1), ξ₂ ^ (k + 1)] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [pow_succ]
      rw [pow_succ, Matrix.mul_assoc, hAG, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hdm]
  have hupper : blockSymmSpectralRadius B lam ≤ |ξ₂| := by
    rw [blockSymmSpectralRadius_eq_gelfandRadius]
    refine gelfandRadius_le_of_bound (C := ‖G‖ * ‖G⁻¹‖) (abs_nonneg _) fun n ↦ ?_
    have hApow : A ^ n = G * Matrix.diagonal ![ξ₁ ^ n, ξ₂ ^ n] * G⁻¹ := by
      rw [← hAG_pow n, Matrix.mul_assoc, Matrix.mul_nonsing_inv G hG_unit, Matrix.mul_one]
    have hdiag_le : ‖Matrix.diagonal ![ξ₁ ^ n, ξ₂ ^ n]‖ ≤ |ξ₂| ^ n := by
      rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (pow_nonneg (abs_nonneg _) n)]
      intro i; fin_cases i
      · rw [Real.norm_eq_abs]; change |ξ₁ ^ n| ≤ |ξ₂| ^ n; rw [abs_pow]
        exact (pow_le_pow_left₀ (abs_nonneg _) hξ₁_abs.le n).trans
          (pow_le_pow_left₀ zero_le_one hξ₂_abs.le n)
      · rw [Real.norm_eq_abs]; change |ξ₂ ^ n| ≤ |ξ₂| ^ n; rw [abs_pow]
    calc ‖A ^ n‖ = ‖G * Matrix.diagonal ![ξ₁ ^ n, ξ₂ ^ n] * G⁻¹‖ := by rw [hApow]
      _ ≤ ‖G * Matrix.diagonal ![ξ₁ ^ n, ξ₂ ^ n]‖ * ‖G⁻¹‖ := norm_mul_le _ _
      _ ≤ (‖G‖ * ‖Matrix.diagonal ![ξ₁ ^ n, ξ₂ ^ n]‖) * ‖G⁻¹‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (‖G‖ * |ξ₂| ^ n) * ‖G⁻¹‖ := by gcongr
      _ = (‖G‖ * ‖G⁻¹‖) * |ξ₂| ^ n := by ring
  have hmul_pow : ∀ n : ℕ, (A ^ n).mulVec v₂ = (ξ₂ ^ n) • v₂ := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hmul₂, smul_smul]
      change (ξ₂ ^ k * ξ₂) • v₂ = ξ₂ ^ (k + 1) • v₂; rw [← pow_succ]
  have hlower : |ξ₂| ≤ blockSymmSpectralRadius B lam := by
    rw [blockSymmSpectralRadius_eq_gelfandRadius]
    refine ge_of_tendsto (tendsto_gelfandRadius A) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hpow : |ξ₂| ^ n ≤ ‖A ^ n‖ := by
      rw [← abs_pow, ← matNorm2_eq_l2_opNorm]
      exact le_matNorm2_of_mulVec_smul (A ^ n) hv₂ (hmul_pow n)
    calc |ξ₂| = (|ξ₂| ^ n) ^ (n : ℝ)⁻¹ :=
          (Real.pow_rpow_inv_natCast (abs_nonneg _) (by omega)).symm
      _ ≤ ‖A ^ n‖ ^ (n : ℝ)⁻¹ := Real.rpow_le_rpow
          (pow_nonneg (abs_nonneg _) n) hpow (inv_nonneg.mpr (Nat.cast_nonneg n))
  exact le_antisymm hupper hlower

/-- Convergence of the symmetrised Lyapunov exponent of an $M$-fold periodic block chain to
$\frac{1}{\mathrm{len}(B)}\ln \rho(\tilde{P}_B(\lambda))$. -/
theorem tendsto_symmLyapunovExponent_periodic (B : ResonatorBlock) (lam : ℝ) :
    Filter.Tendsto
      (fun M : ℕ ↦
        symmLyapunovExponent (unrollFiniteBlocks (fun _ : Fin 1 ↦ B) (fun _ : Fin M ↦ 0)) lam)
      Filter.atTop
      (nhds ((1 / (B.len : ℝ)) * Real.log (blockSymmSpectralRadius B lam))) := by
  let A := blockSymmPropMat B lam
  have hrad_pos : 0 < blockSymmSpectralRadius B lam :=
    lt_of_lt_of_le zero_lt_one (one_le_blockSymmSpectralRadius B lam)
  have htend_log := (Real.continuousAt_log hrad_pos.ne').tendsto.comp (tendsto_gelfandRadius A)
  refine ((tendsto_const_nhds (x := (1 / (B.len : ℝ)))).mul htend_log).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  have hnorm_pos : 0 < ‖A ^ M‖ := by
    rw [← matNorm2_eq_l2_opNorm]
    exact lt_of_lt_of_le zero_lt_one (one_le_matNorm2_of_det_eq_one
      (by rw [Matrix.det_pow, det_blockSymmPropMat, one_pow]))
  rw [symmLyapunovExponent_def, totalSymmPropMat_periodic, totalResonators_periodic,
    matNorm2_eq_l2_opNorm, Nat.cast_mul]
  dsimp only [Function.comp_apply]
  rw [Real.log_rpow hnorm_pos]
  change (1 / (B.len : ℝ)) * ((M : ℝ)⁻¹ * Real.log ‖A ^ M‖) =
    (1 / ((M : ℝ) * (B.len : ℝ))) * Real.log ‖A ^ M‖
  field_simp [Nat.cast_ne_zero.mpr (by omega : M ≠ 0), Nat.cast_ne_zero.mpr B.len_pos.ne']

end SpectralRadius

/-! ### Finite, Periodic, and Ergodic Lyapunov Exponent Bounds -/

private lemma det_blockSymmPropPrefix {D M : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : FiniteBlockSeq D M) (lam : ℝ) (m : ℕ) :
    (blockSymmPropPrefix blocks chi lam m).det = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [blockSymmPropPrefix_succ]; split_ifs
    · rw [Matrix.det_mul, det_blockSymmPropMat, ih, one_mul]
    · exact ih

private lemma log_matNorm2_blockSymmPropPrefix_le {D M : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : FiniteBlockSeq D M) (lam : ℝ) :
    ∀ m : ℕ, m ≤ M →
      Real.log (matNorm2 (blockSymmPropPrefix blocks chi lam m)) ≤
        ∑ j ∈ Finset.filter (fun j : Fin M ↦ (j : ℕ) < m) Finset.univ,
          Real.log (matNorm2 (blockSymmPropMat (blocks (chi j)) lam)) := by
  intro m hm
  induction m with
  | zero => simp [Real.log_one]
  | succ m ih =>
    have hmM : m < M := Nat.lt_of_succ_le hm
    let jm : Fin M := ⟨m, hmM⟩
    have hsplit : Finset.filter (fun j : Fin M ↦ (j : ℕ) < m + 1) Finset.univ =
        insert jm (Finset.filter (fun j : Fin M ↦ (j : ℕ) < m) Finset.univ) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, jm]; omega
    rw [hsplit, Finset.sum_insert (by simp [jm]), blockSymmPropPrefix_succ]
    simp only [hmM, ↓reduceDIte]
    let P := blockSymmPropMat (blocks (chi jm)) lam
    let Q := blockSymmPropPrefix blocks chi lam m
    have hpos {M : Matrix (Fin 2) (Fin 2) ℝ} (h : M.det = 1) : 0 < matNorm2 M :=
      zero_lt_one.trans_le (one_le_matNorm2_of_det_eq_one h)
    have hP := hpos (det_blockSymmPropMat (blocks (chi jm)) lam)
    have hQ := hpos (det_blockSymmPropPrefix blocks chi lam m)
    have hPQ := hpos (by rw [Matrix.det_mul, det_blockSymmPropMat, det_blockSymmPropPrefix,
      one_mul] : (P * Q).det = 1)
    have hlog_sub : Real.log (matNorm2 (P * Q)) ≤
        Real.log (matNorm2 P) + Real.log (matNorm2 Q) :=
      (Real.log_mul hP.ne' hQ.ne') ▸ Real.log_le_log hPQ (matNorm2_mul_le P Q)
    change Real.log (matNorm2 (P * Q)) ≤ _
    linarith [ih hmM.le]

/-- Submultiplicative upper bound for `symmLyapunovExponent`
along an unrolled finite block sequence. -/
theorem symmLyapunovExponent_unrollFiniteBlocks_le {D M : ℕ} (hM : 0 < M)
    (blocks : Fin D → ResonatorBlock) (chi : FiniteBlockSeq D M) (lam : ℝ) :
    symmLyapunovExponent (unrollFiniteBlocks blocks chi) lam ≤
      (1 / (totalResonators blocks chi : ℝ)) *
        ∑ j : Fin M, Real.log (matNorm2 (blockSymmPropMat (blocks (chi j)) lam)) := by
  have hlog := log_matNorm2_blockSymmPropPrefix_le blocks chi lam M le_rfl
  have hfilt : Finset.filter (fun j : Fin M ↦ (j : ℕ) < M) Finset.univ = Finset.univ := by
    ext j; simp
  rw [hfilt, ← totalBlockSymmPropMat_def, ← totalSymmPropMat_unrollFiniteBlocks] at hlog
  rw [symmLyapunovExponent_def]
  exact mul_le_mul_of_nonneg_left hlog <|
    (div_pos zero_lt_one (Nat.cast_pos.mpr (hM.trans_le (le_totalResonators blocks chi)))).le

/-- Combined submultiplicative upper bound for the total Lyapunov exponent $L(\lambda)$ along
an unrolled finite block sequence. -/
theorem lyapunovExponent_unrollFiniteBlocks_le {D M : ℕ} (hM : 0 < M)
    (blocks : Fin D → ResonatorBlock) (chi : FiniteBlockSeq D M) (lam : ℝ) :
    lyapunovExponent (unrollFiniteBlocks blocks chi) lam ≤
      (∑ j : Fin M,
        (Real.log (matNorm2 (blockSymmPropMat (blocks (chi j)) lam)) -
          blockPhase (blocks (chi j)) / 2)) /
        (totalResonators blocks chi : ℝ) := by
  have hN_pos : 0 < totalResonators blocks chi :=
    lt_of_lt_of_le hM (le_totalResonators blocks chi)
  rw [lyapunovExponent_eq_symm_sub_nonreciprocalDecayAvg hN_pos,
    nonreciprocalDecayAvg_unrollFiniteBlocks]
  refine (sub_le_sub_right (symmLyapunovExponent_unrollFiniteBlocks_le hM blocks chi lam)
    _).trans_eq ?_
  rw [Finset.sum_sub_distrib, ← Finset.sum_div]; field_simp [Nat.cast_ne_zero.mpr hN_pos.ne']

/-- Periodic convergence of the total Lyapunov exponent $L(\lambda)$ of an $M$-fold repetition of
$B$ to $\frac{1}{\mathrm{len}(B)}\ln\rho(\tilde{P}_B(\lambda)) -
\frac{\mathrm{blockPhase}(B)}{2\,\mathrm{len}(B)}$. -/
theorem tendsto_lyapunovExponent_periodic (B : ResonatorBlock) (lam : ℝ) :
    Filter.Tendsto
      (fun M : ℕ ↦
        lyapunovExponent
          (unrollFiniteBlocks (fun _ : Fin 1 ↦ B) (fun _ : Fin M ↦ 0)) lam)
      Filter.atTop
      (nhds ((1 / (B.len : ℝ)) * Real.log (blockSymmSpectralRadius B lam) -
        blockPhase B / (2 * (B.len : ℝ)))) := by
  have htend := (tendsto_symmLyapunovExponent_periodic B lam).sub
    (tendsto_const_nhds (x := blockPhase B / (2 * (B.len : ℝ))))
  refine htend.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  have hN_pos : 0 < totalResonators (fun _ : Fin 1 ↦ B) (fun _ : Fin M ↦ 0) := by
    rw [totalResonators_periodic]; exact mul_pos hM B.len_pos
  rw [lyapunovExponent_eq_symm_sub_nonreciprocalDecayAvg hN_pos,
    nonreciprocalDecayAvg_periodic B hM]

/-- Almost sure convergence of the block-norm upper bound in
`lyapunovExponent_unrollFiniteBlocks_le` along truncated i.i.d. block sequences. -/
theorem ae_tendsto_lyapunovEstimate_truncateBlockSeq {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {D : ℕ} (blocks : Fin D → ResonatorBlock) {p : Fin D → ℝ}
    (hp_nonneg : ∀ d, 0 ≤ p d) (hp_sum : ∑ d, p d = 1)
    {chi : Ω → BiInfiniteBlockSeq D}
    (hmeas : ∀ m : ℤ, Measurable fun ω ↦ chi ω m)
    (hindep : ProbabilityTheory.iIndepFun (fun m ω ↦ chi ω m) μ)
    (hlaw : ∀ (m : ℤ) (d : Fin D), μ {ω | chi ω m = d} = ENNReal.ofReal (p d))
    (lam : ℝ) :
    ∀ᵐ ω ∂μ, Filter.Tendsto
      (fun M : ℕ ↦
        (∑ j : Fin (2 * M + 1),
          (Real.log (matNorm2 (blockSymmPropMat (blocks (truncateBlockSeq M (chi ω) j)) lam)) -
            blockPhase (blocks (truncateBlockSeq M (chi ω) j)) / 2)) /
          (totalResonators blocks (truncateBlockSeq M (chi ω)) : ℝ))
      Filter.atTop
      (nhds ((∑ d : Fin D, p d *
        (Real.log (matNorm2 (blockSymmPropMat (blocks d) lam)) - blockPhase (blocks d) / 2)) /
        (∑ d : Fin D, p d * ((blocks d).len : ℝ)))) := by
  have hnum := ae_tendsto_truncateBlockSeq_avg μ hp_nonneg hmeas hindep hlaw
    (fun d ↦ Real.log (matNorm2 (blockSymmPropMat (blocks d) lam)) - blockPhase (blocks d) / 2)
  have hden := ae_tendsto_truncateBlockSeq_avg μ hp_nonneg hmeas hindep hlaw
    (fun d ↦ ((blocks d).len : ℝ))
  have hden_ge : 1 ≤ ∑ d : Fin D, p d * ((blocks d).len : ℝ) := by
    calc (1 : ℝ) = ∑ d : Fin D, p d * 1 := by simp [hp_sum]
      _ ≤ ∑ d : Fin D, p d * ((blocks d).len : ℝ) :=
          Finset.sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_left
            (Nat.one_le_cast.mpr (blocks d).len_pos) (hp_nonneg d)
  filter_upwards [hnum, hden] with ω hω_num hω_den
  refine (hω_num.div hω_den (by linarith)).congr' (Filter.Eventually.of_forall fun M ↦ ?_)
  dsimp only [Pi.div_apply]
  rw [totalResonators_def, Nat.cast_sum]
  exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) _ _

end Papers.arxiv_2507_02096
