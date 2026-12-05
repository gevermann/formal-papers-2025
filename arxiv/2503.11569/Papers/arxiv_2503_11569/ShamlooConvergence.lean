module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoaki Okayama, "Improvement of
   Sinc-collocation methods for Volterra-Fredholm integral equations of the second kind and
   their theoretical analysis", arXiv:2503.11569 (v3), https://arxiv.org/abs/2503.11569v3, DOI:
   https://doi.org/10.1016/j.cam.2025.117055. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11569.ShamlooSpace
public import Papers.arxiv_2503_11569.SincProjectors
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2503_11569.SincQuadIndefErrors

/-!
# Conditional Convergence Theorem of Shamloo et al. (Theorem 3.1)

This module formalizes Theorem 3.1 (`thm:Shamloo`) of Okayama (`arXiv:2503.11569v3`), proving the
conditional root-exponential error estimate
$$\|u - u_N^{\mathrm{SE}}\|_{C([a,b])} \le C \mu_N \sqrt{N} e^{-\sqrt{\pi d \alpha N}}$$
in terms of $\mu_N = \|(\tilde{E}_n^{\mathrm{SE}} - \tilde{V}_n^{\mathrm{SE}} -
\tilde{K}_n^{\mathrm{SE}})^{-1}\|_2$, whenever the true solution $u$ lies in
$\mathbf{L}_\alpha(\psi^{\mathrm{SE}}(\mathscr{D}_d))$ and the kernel-basis products satisfy
the uniform $\mathbf{L}_\alpha$ assumptions.

## Main declarations

* `Papers.arxiv_2503_11569.shamloo_error_le`: Theorem 3.1 conditional convergence estimate for
  the Shamloo et al. SE-Sinc collocation method.
* `Papers.arxiv_2503_11569.shamloo_uniform_lAlpha_forces_kernel_zero`: proof that the
  uniform-in-$N$ $\mathbf{L}_\alpha$ hypothesis of Theorem 3.1 forces continuous kernels to vanish
  identically on `Sinc.seDomain a b d`.
* `Papers.arxiv_2503_11569.shamloo_uniform_lAlpha_forces_kernel_zero_Ioo`: restriction of the
  vanishing conclusion to `(a, b)`.
* `Papers.arxiv_2503_11569.shamloo_error_le_inhabited_zero_kernel`: non-vacuity witness for
  `shamloo_error_le` with zero kernels and nontrivial $u \in \mathbf{L}_\alpha$.

## Source correspondence

`VolterraFredholm.tex` (`arXiv:2503.11569v3`):
* Section 1 (`\label{eq:Shamloo-error-analysis}`, lines 233–236) and Section 3.1, Theorem 3.1
  (`Shamloo et al. [Theorem 4.1]`, lines 727–748): `shamloo_error_le`.

## Formalization notes

In `VolterraFredholm.tex` (`arXiv:2503.11569v3`), Section 3.1, Theorem 3.1 (`thm:Shamloo`)
assumes that the kernel-basis products
$k_i(t, \cdot)\,S(j, h)(\{\psi^{\mathrm{SE}}\}^{-1}(\cdot)) /
\{\{\psi^{\mathrm{SE}}\}^{-1}\}'(\cdot)$
satisfy a uniform-in-$N$ $\mathbf{L}_\alpha(\psi^{\mathrm{SE}}(\mathscr{D}_d))$ bound for all
$N \ge 1$ and $j \in \{-N, \dots, N\}$ (`hL₁`, `hL₂`). Because $|S(0, h)(\zeta)|$ blows up as
$h = \sqrt{\pi d / (\alpha N)} \to 0^+$ at any non-real point $\zeta \in \mathscr{D}_d$, this
uniform hypothesis forces $k_1(t, \cdot) = 0$ and $k_2(t, \cdot) = 0$ identically on
`Sinc.seDomain a b d` (`shamloo_uniform_lAlpha_forces_kernel_zero`). Thus `shamloo_error_le`
faithfully captures Theorem 3.1 and is non-vacuous for nontrivial $u \in \mathbf{L}_\alpha$ with
zero kernels (`shamloo_error_le_inhabited_zero_kernel`), while being vacuously satisfied for any
nonzero continuous kernel.
-/

public section

namespace Papers.arxiv_2503_11569

open Filter Set Topology
open scoped Matrix

private lemma shamloo_endpt_weights_of_basis {a b α d : ℝ} (k : ℂ → ℂ → ℂ)
    (hL : ∃ L : ℝ, ∀ t ∈ Set.Icc a b, ∀ N : ℕ, 1 ≤ N →
      let h := seStepSize d α N
      ∀ j : Finset.Icc (-(N : ℤ)) N,
        DifferentiableOn ℂ (fun z ↦ k (t : ℂ) z * shamlooComplexBasis a b N h j z *
          ((z - a) * ((b : ℂ) - z) / ((b : ℂ) - a))) (Sinc.seDomain a b d) ∧
        ∀ z ∈ Sinc.seDomain a b d,
          ‖k (t : ℂ) z * shamlooComplexBasis a b N h j z *
            ((z - a) * ((b : ℂ) - z) / ((b : ℂ) - a))‖ ≤
          L * ‖(z - a) / ((b : ℂ) - z)‖ ^ α /
            (1 + ‖(z - a) / ((b : ℂ) - z)‖) ^ (2 * α)) :
    ∃ L ≥ 0, ∀ t ∈ Set.Icc a b,
      (DifferentiableOn ℂ (fun z ↦ k (t : ℂ) z * Sinc.complexEndptWeightLeft a b z *
          ((z - a) * ((b : ℂ) - z) / ((b : ℂ) - a))) (Sinc.seDomain a b d) ∧
        ∀ z ∈ Sinc.seDomain a b d,
          ‖k (t : ℂ) z * Sinc.complexEndptWeightLeft a b z *
            ((z - a) * ((b : ℂ) - z) / ((b : ℂ) - a))‖ ≤
          L * ‖(z - a) / ((b : ℂ) - z)‖ ^ α / (1 + ‖(z - a) / ((b : ℂ) - z)‖) ^ (2 * α)) ∧
      (DifferentiableOn ℂ (fun z ↦ k (t : ℂ) z * Sinc.complexEndptWeightRight a b z *
          ((z - a) * ((b : ℂ) - z) / ((b : ℂ) - a))) (Sinc.seDomain a b d) ∧
        ∀ z ∈ Sinc.seDomain a b d,
          ‖k (t : ℂ) z * Sinc.complexEndptWeightRight a b z *
            ((z - a) * ((b : ℂ) - z) / ((b : ℂ) - a))‖ ≤
          L * ‖(z - a) / ((b : ℂ) - z)‖ ^ α / (1 + ‖(z - a) / ((b : ℂ) - z)‖) ^ (2 * α)) := by
  obtain ⟨L_raw, hL_raw⟩ := hL
  refine ⟨max L_raw 0, le_max_right _ _, fun t ht ↦ ?_⟩
  have hLeft := hL_raw t ht 1 le_rfl ⟨-(1 : ℤ), by simp⟩
  have hRight := hL_raw t ht 1 le_rfl ⟨(1 : ℤ), by simp⟩
  have heqL : ∀ z, shamlooComplexBasis a b 1 (seStepSize d α 1) ⟨-(1 : ℤ), by simp⟩ z =
      Sinc.complexEndptWeightLeft a b z := fun z ↦ by simp [shamlooComplexBasis_def]
  have heqR : ∀ z, shamlooComplexBasis a b 1 (seStepSize d α 1) ⟨(1 : ℤ), by simp⟩ z =
      Sinc.complexEndptWeightRight a b z := fun z ↦ by
    rw [shamlooComplexBasis_def]; simp
  simp_rw [heqL] at hLeft; simp_rw [heqR] at hRight
  refine ⟨⟨hLeft.1, fun z hz ↦ (hLeft.2 z hz).trans ?_⟩,
    ⟨hRight.1, fun z hz ↦ (hRight.2 z hz).trans ?_⟩⟩ <;>
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (norm_nonneg _) _)) (Real.rpow_nonneg (by positivity) _)

private lemma shamloo_mu_lower_bound {a b α d K₁ K₂ : ℝ} (hab : a < b) (hα0 : 0 < α)
    (hd0 : 0 < d) (hK₁0 : 0 ≤ K₁) (hK₂0 : 0 ≤ K₂) {k₁ k₂ : ℂ → ℂ → ℂ}
    (hk₁ : ContinuousOn (Function.uncurry k₁)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (hk₂ : ContinuousOn (Function.uncurry k₂)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (hK₁ : ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b, ‖k₁ (t : ℂ) (s : ℂ)‖ ≤ K₁)
    (hK₂ : ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b, ‖k₂ (t : ℂ) (s : ℂ)‖ ≤ K₂)
    {N : ℕ} (hN : 1 ≤ N) (hh : 0 < seStepSize d α N)
    (hM : IsUnit (shamlooSEEMatrix a b N (seStepSize d α N) - shamlooSEVMatrix hab k₁ hk₁ N hh -
      shamlooSEKMatrix hab k₂ hk₂ N hh)) :
    1 ≤ (1 + ((11 / 10 * K₁ + K₂) * (b - a) / 4) * Real.sqrt (3 * Real.pi * d / α)) *
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
        (shamlooSEEMatrix a b N (seStepSize d α N) - shamlooSEVMatrix hab k₁ hk₁ N hh -
          shamlooSEKMatrix hab k₂ hk₂ N hh)⁻¹‖ := by
  set h := seStepSize d α N
  set M := shamlooSEEMatrix a b N h - shamlooSEVMatrix hab k₁ hk₁ N hh -
    shamlooSEKMatrix hab k₂ hk₂ N hh
  set B₀ : ℝ := (11 / 10 * K₁ + K₂) * (b - a) / 4
  set C₀ : ℝ := 1 + B₀ * Real.sqrt (3 * Real.pi * d / α)
  set μ_N := ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M⁻¹‖
  have hba : 0 < b - a := sub_pos.mpr hab
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hcard : (Fintype.card (Finset.Icc (-(N : ℤ)) N) : ℝ) = 2 * (N : ℝ) + 1 := by
    rw [Fintype.card_coe, Int.card_Icc]
    have : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
    rw [this]; push_cast; ring
  have hh_sq : h ^ 2 = Real.pi * d / (α * (N : ℝ)) := by
    dsimp [h]; rw [seStepSize_def, Real.sq_sqrt (by positivity)]
  have hM_inv_mul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  let j0 : Finset.Icc (-(N : ℤ)) N := ⟨0, by simp⟩
  let e0 : EuclideanSpace ℂ (Finset.Icc (-(N : ℤ)) N) := EuclideanSpace.single j0 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have hinv_id : Matrix.toEuclideanCLM (𝕜 := ℂ) M⁻¹ (Matrix.toEuclideanCLM (𝕜 := ℂ) M e0) = e0 := by
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul, hM_inv_mul,
      map_one]; rfl
  have h1 : 1 ≤ μ_N * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M e0‖ := by
    calc (1 : ℝ) = ‖e0‖ := he0_norm.symm
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M⁻¹ (Matrix.toEuclideanCLM (𝕜 := ℂ) M e0)‖ := by
          rw [hinv_id]
      _ ≤ μ_N * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M e0‖ := ContinuousLinearMap.le_opNorm _ _
  have hj0L : (j0 : ℤ) ≠ -(N : ℤ) := by dsimp [j0]; omega
  have hj0R : (j0 : ℤ) ≠ (N : ℤ) := by dsimp [j0]; omega
  let w : EuclideanSpace ℂ (Finset.Icc (-(N : ℤ)) N) :=
    WithLp.toLp 2 fun i ↦ -(shamlooSEVMatrix hab k₁ hk₁ N hh i j0 +
      shamlooSEKMatrix hab k₂ hk₂ N hh i j0)
  have hMe0_eq : Matrix.toEuclideanCLM (𝕜 := ℂ) M e0 = e0 + w := by
    ext i
    rw [Matrix.toEuclideanCLM_apply_apply, PiLp.add_apply]
    have hsum : ∑ j : Finset.Icc (-(N : ℤ)) N, M i j * e0 j = M i j0 := by
      have hterm : ∀ j : Finset.Icc (-(N : ℤ)) N,
          M i j * e0 j = if j = j0 then M i j0 else 0 := fun j ↦ by
        by_cases hjj : j = j0
        · subst hjj; simp [e0]
        · simp [e0, hjj]
      simp_rw [hterm]; simp
    rw [hsum]
    have hE : shamlooSEEMatrix a b N h i j0 = e0 i := by
      rw [shamlooSEEMatrix_apply]
      simp only [hj0L, hj0R, ↓reduceIte, e0, PiLp.single_apply]
    have hw_eval : w i = -(shamlooSEVMatrix hab k₁ hk₁ N hh i j0 +
        shamlooSEKMatrix hab k₂ hk₂ N hh i j0) := rfl
    dsimp only [M]; rw [Matrix.sub_apply, Matrix.sub_apply, hE, hw_eval]; ring
  have hw_entry : ∀ i : Finset.Icc (-(N : ℤ)) N, ‖w i‖ ≤ B₀ * h := fun i ↦ by
    change ‖-(shamlooSEVMatrix hab k₁ hk₁ N hh i j0 + shamlooSEKMatrix hab k₂ hk₂ N hh i j0)‖ ≤
      B₀ * h
    rw [norm_neg, shamlooSEVMatrix_entry, shamlooSEKMatrix_entry]
    simp only [hj0L, hj0R, ↓reduceIte, volterraSEMatrix_apply, fredholmSEMatrix_apply]
    have hse0 : Sinc.seDeriv a b ((j0 : ℤ) * h) = (b - a) / 4 := by simp [j0, Sinc.seDeriv_def]
    have hV_bd : ‖k₁ (Sinc.seReal a b ((i : ℤ) * h)) (Sinc.seReal a b ((j0 : ℤ) * h)) *
        (Sinc.seDeriv a b ((j0 : ℤ) * h) : ℂ) *
        (Sinc.indefBasis (j0 : ℤ) h ((i : ℤ) * h) : ℂ)‖ ≤ K₁ * ((b - a) / 4) * ((11 / 10) * h) := by
      rw [hse0, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
      exact mul_le_mul (mul_le_mul
        (hK₁ _ ⟨(Sinc.seReal_mem_Ioo hab _).1.le, (Sinc.seReal_mem_Ioo hab _).2.le⟩
          _ ⟨(Sinc.seReal_mem_Ioo hab _).1.le, (Sinc.seReal_mem_Ioo hab _).2.le⟩)
        le_rfl (by positivity) hK₁0) (Sinc.abs_indefBasis_le hh.le _ _) (abs_nonneg _)
        (by positivity)
    have hK_bd : ‖k₂ (Sinc.seReal a b ((i : ℤ) * h)) (Sinc.seReal a b ((j0 : ℤ) * h)) *
        (Sinc.seDeriv a b ((j0 : ℤ) * h) : ℂ) * (h : ℂ)‖ ≤ K₂ * ((b - a) / 4) * h := by
      rw [hse0, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hh.le]
      exact mul_le_mul (mul_le_mul
        (hK₂ _ ⟨(Sinc.seReal_mem_Ioo hab _).1.le, (Sinc.seReal_mem_Ioo hab _).2.le⟩
          _ ⟨(Sinc.seReal_mem_Ioo hab _).1.le, (Sinc.seReal_mem_Ioo hab _).2.le⟩)
        le_rfl (by positivity) hK₂0) le_rfl hh.le (by positivity)
    refine (norm_add_le _ _).trans ((add_le_add hV_bd hK_bd).trans_eq ?_)
    dsimp [B₀]; ring
  have hw_norm : ‖w‖ ≤ B₀ * Real.sqrt (3 * Real.pi * d / α) := by
    rw [EuclideanSpace.norm_eq]
    have hsum_le : ∑ i : Finset.Icc (-(N : ℤ)) N, ‖w i‖ ^ 2 ≤ B₀ ^ 2 * (3 * Real.pi * d / α) := by
      have h1' : ∑ i : Finset.Icc (-(N : ℤ)) N, ‖w i‖ ^ 2 ≤
          ∑ _i : Finset.Icc (-(N : ℤ)) N, (B₀ * h) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ by nlinarith [hw_entry i, norm_nonneg (w i)]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at h1'
      have h2' : (2 * (N : ℝ) + 1) * h ^ 2 ≤ 3 * Real.pi * d / α := by
        rw [hh_sq]
        have h2N : 2 * (N : ℝ) + 1 ≤ 3 * (N : ℝ) := by linarith
        calc (2 * (N : ℝ) + 1) * (Real.pi * d / (α * (N : ℝ)))
            ≤ (3 * (N : ℝ)) * (Real.pi * d / (α * (N : ℝ))) :=
              mul_le_mul_of_nonneg_right h2N (by positivity)
          _ = 3 * Real.pi * d / α := by field_simp [hNpos.ne', hα0.ne']
      refine h1'.trans ?_
      calc (2 * (N : ℝ) + 1) * (B₀ * h) ^ 2 = B₀ ^ 2 * ((2 * (N : ℝ) + 1) * h ^ 2) := by ring
        _ ≤ B₀ ^ 2 * (3 * Real.pi * d / α) := mul_le_mul_of_nonneg_left h2' (sq_nonneg _)
    calc Real.sqrt (∑ i, ‖w i‖ ^ 2) ≤ Real.sqrt (B₀ ^ 2 * (3 * Real.pi * d / α)) :=
          Real.sqrt_le_sqrt hsum_le
      _ = B₀ * Real.sqrt (3 * Real.pi * d / α) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by dsimp [B₀]; positivity)]
  have hMe0_le : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M e0‖ ≤ C₀ := by
    rw [hMe0_eq]
    exact (norm_add_le e0 w).trans (by rw [he0_norm]; dsimp [C₀]; linarith)
  calc (1 : ℝ) ≤ μ_N * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M e0‖ := h1
    _ ≤ μ_N * C₀ := mul_le_mul_of_nonneg_left hMe0_le (norm_nonneg _)
    _ = C₀ * μ_N := mul_comm _ _

private lemma shamloo_volterra_disc_err {a b α d L₁ L_u C_V : ℝ} (hab : a < b) (hα0 : 0 < α)
    (hd0 : 0 < d) (hdπ : d ≤ Real.pi / 2) (hL₁0 : 0 ≤ L₁) (hLu0 : 0 ≤ L_u)
    {k₁ : ℂ → ℂ → ℂ}
    (hk₁ : ContinuousOn (Function.uncurry k₁)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    {u : C(Set.Icc a b, ℂ)} {uℂ : ℂ → ℂ} (hu_diff : DifferentiableOn ℂ uℂ (Sinc.seDomain a b d))
    (hu_bd : ∀ z ∈ Sinc.seDomain a b d,
      ‖uℂ z‖ ≤ L_u * ‖(z - a) / ((b : ℂ) - z)‖ ^ α /
        (1 + ‖(z - a) / ((b : ℂ) - z)‖) ^ (2 * α))
    (hu_eq : ∀ t (ht : t ∈ Set.Ioo a b), u ⟨t, ht.1.le, ht.2.le⟩ = uℂ (t : ℂ))
    (hL₁_end : ∀ t ∈ Set.Icc a b,
      (DifferentiableOn ℂ (fun z ↦ k₁ (t : ℂ) z * Sinc.complexEndptWeightLeft a b z *
          ((z - a) * ((b : ℂ) - z) / ((b : ℂ) - a))) (Sinc.seDomain a b d) ∧
        ∀ z ∈ Sinc.seDomain a b d,
          ‖k₁ (t : ℂ) z * Sinc.complexEndptWeightLeft a b z *
            ((z - a) * ((b : ℂ) - z) / ((b : ℂ) - a))‖ ≤
          L₁ * ‖(z - a) / ((b : ℂ) - z)‖ ^ α / (1 + ‖(z - a) / ((b : ℂ) - z)‖) ^ (2 * α)) ∧
      (DifferentiableOn ℂ (fun z ↦ k₁ (t : ℂ) z * Sinc.complexEndptWeightRight a b z *
          ((z - a) * ((b : ℂ) - z) / ((b : ℂ) - a))) (Sinc.seDomain a b d) ∧
        ∀ z ∈ Sinc.seDomain a b d,
          ‖k₁ (t : ℂ) z * Sinc.complexEndptWeightRight a b z *
            ((z - a) * ((b : ℂ) - z) / ((b : ℂ) - a))‖ ≤
          L₁ * ‖(z - a) / ((b : ℂ) - z)‖ ^ α / (1 + ‖(z - a) / ((b : ℂ) - z)‖) ^ (2 * α)))
    (hV_err : ∀ {L : ℝ} {f : ℂ → ℂ}, 0 ≤ L →
      DifferentiableOn ℂ f (Sinc.seDomain a b d) →
      (∀ z ∈ Sinc.seDomain a b d, ‖f z‖ ≤ L * ‖z - a‖ ^ (α - 1) * ‖(b : ℂ) - z‖ ^ (α - 1)) →
      ∀ N : ℕ, 1 ≤ N → let h := seStepSize d α N; ∀ hh : 0 < h, ∀ t : Set.Icc a b,
        ‖(∫ s in a..(t : ℝ), f (s : ℂ)) -
            ∑ j ∈ Finset.Icc (-(N : ℤ)) N, f (Sinc.seReal a b (j * h) : ℂ) *
              (Sinc.seDeriv a b (j * h) : ℂ) *
              Sinc.pulledIndefSincC ℂ hab (Sinc.continuous_seReal a b) (Sinc.seReal_mem_Ioo hab)
                (fun _ ht' ↦ Sinc.seReal_seInv hab ht') (Sinc.seInv_seReal hab)
                (Sinc.tendsto_seInv_nhdsGT hab) (Sinc.tendsto_seInv_nhdsLT hab) j hh t‖ ≤
          L * (b - a) ^ (2 * α - 1) * C_V * Real.exp (-Real.sqrt (Real.pi * d * α * N)))
    {N : ℕ} (hN : 1 ≤ N) (hh : 0 < seStepSize d α N) (ti : Set.Icc a b) :
    ‖volterraSECLM hab k₁ hk₁ N hh u ti - volterraOpIcc a b hab.le k₁ hk₁ u ti‖ ≤
      2 * L₁ * L_u * C_V * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  set h := seStepSize d α N
  obtain ⟨hdiff₁, hbd₁⟩ := shamloo_kernel_mul_u_rpow hab hα0 hd0 hdπ hL₁0 hLu0
    hu_diff hu_bd (fun s hs ↦ (hL₁_end s hs).1) (fun s hs ↦ (hL₁_end s hs).2) ti.2
  have hv_eq : volterraOpIcc a b hab.le k₁ hk₁ u ti =
      ∫ s in a..(ti : ℝ), k₁ (ti : ℝ) (s : ℂ) * uℂ (s : ℂ) := by
    rw [volterraOpIcc_apply]
    refine intervalIntegral.integral_congr_ae ?_
    have hne_a : ∀ᵐ s ∂MeasureTheory.volume, s ≠ a := by rw [MeasureTheory.ae_iff]; simp
    have hne_b : ∀ᵐ s ∂MeasureTheory.volume, s ≠ b := by rw [MeasureTheory.ae_iff]; simp
    filter_upwards [hne_a, hne_b] with s hsa hsb hs
    have hsIoc : s ∈ Set.Ioc a (ti : ℝ) := by rwa [Set.uIoc_of_le ti.2.1] at hs
    have hsIoo : s ∈ Set.Ioo a b := ⟨hsIoc.1, lt_of_le_of_ne (hsIoc.2.trans ti.2.2) hsb⟩
    rw [Set.projIcc_of_mem hab.le ⟨hsIoo.1.le, hsIoo.2.le⟩, hu_eq s hsIoo]
  have hdisc_eq : volterraSECLM hab k₁ hk₁ N hh u ti =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        (k₁ (ti : ℝ) (Sinc.seReal a b (j * h) : ℂ) * uℂ (Sinc.seReal a b (j * h) : ℂ)) *
          (Sinc.seDeriv a b (j * h) : ℂ) *
          Sinc.pulledIndefSincC ℂ hab (Sinc.continuous_seReal a b) (Sinc.seReal_mem_Ioo hab)
            (fun _ ht' ↦ Sinc.seReal_seInv hab ht') (Sinc.seInv_seReal hab)
            (Sinc.tendsto_seInv_nhdsGT hab) (Sinc.tendsto_seInv_nhdsLT hab) j hh ti := by
    rw [volterraSECLM_apply, discreteVolterraCLM_def, ← Finset.sum_attach (Finset.Icc (-(N : ℤ)) N)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hu_node : u (Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h j) =
        uℂ (Sinc.seReal a b ((j : ℤ) * h)) := by
      simpa [Sinc.genSincNode_def] using hu_eq _ (Sinc.seReal_mem_Ioo hab ((j : ℤ) * h))
    rw [hu_node]
  rw [norm_sub_rev, hv_eq, hdisc_eq]
  refine (hV_err (by positivity) hdiff₁ hbd₁ N hN hh ti).trans_eq ?_
  have hcancel : (b - a) ^ (1 - 2 * α) * (b - a) ^ (2 * α - 1) = 1 := by
    rw [← Real.rpow_add hba, show (1 - 2 * α) + (2 * α - 1) = 0 by ring, Real.rpow_zero]
  calc 2 * L₁ * L_u * (b - a) ^ (1 - 2 * α) * (b - a) ^ (2 * α - 1) * C_V *
          Real.exp (-Real.sqrt (Real.pi * d * α * N))
      = 2 * L₁ * L_u * ((b - a) ^ (1 - 2 * α) * (b - a) ^ (2 * α - 1)) * C_V *
          Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by ring
    _ = 2 * L₁ * L_u * C_V * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by
        rw [hcancel, mul_one]

private lemma shamloo_fredholm_disc_err {a b α d L₂ L_u C_K : ℝ} (hab : a < b) (hα0 : 0 < α)
    (hd0 : 0 < d) (hdπ : d ≤ Real.pi / 2) (hL₂0 : 0 ≤ L₂) (hLu0 : 0 ≤ L_u)
    {k₂ : ℂ → ℂ → ℂ}
    (hk₂ : ContinuousOn (Function.uncurry k₂)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    {u : C(Set.Icc a b, ℂ)} {uℂ : ℂ → ℂ} (hu_diff : DifferentiableOn ℂ uℂ (Sinc.seDomain a b d))
    (hu_bd : ∀ z ∈ Sinc.seDomain a b d,
      ‖uℂ z‖ ≤ L_u * ‖(z - a) / ((b : ℂ) - z)‖ ^ α /
        (1 + ‖(z - a) / ((b : ℂ) - z)‖) ^ (2 * α))
    (hu_eq : ∀ t (ht : t ∈ Set.Ioo a b), u ⟨t, ht.1.le, ht.2.le⟩ = uℂ (t : ℂ))
    (hL₂_end : ∀ t ∈ Set.Icc a b,
      (DifferentiableOn ℂ (fun z ↦ k₂ (t : ℂ) z * Sinc.complexEndptWeightLeft a b z *
          ((z - a) * ((b : ℂ) - z) / ((b : ℂ) - a))) (Sinc.seDomain a b d) ∧
        ∀ z ∈ Sinc.seDomain a b d,
          ‖k₂ (t : ℂ) z * Sinc.complexEndptWeightLeft a b z *
            ((z - a) * ((b : ℂ) - z) / ((b : ℂ) - a))‖ ≤
          L₂ * ‖(z - a) / ((b : ℂ) - z)‖ ^ α / (1 + ‖(z - a) / ((b : ℂ) - z)‖) ^ (2 * α)) ∧
      (DifferentiableOn ℂ (fun z ↦ k₂ (t : ℂ) z * Sinc.complexEndptWeightRight a b z *
          ((z - a) * ((b : ℂ) - z) / ((b : ℂ) - a))) (Sinc.seDomain a b d) ∧
        ∀ z ∈ Sinc.seDomain a b d,
          ‖k₂ (t : ℂ) z * Sinc.complexEndptWeightRight a b z *
            ((z - a) * ((b : ℂ) - z) / ((b : ℂ) - a))‖ ≤
          L₂ * ‖(z - a) / ((b : ℂ) - z)‖ ^ α / (1 + ‖(z - a) / ((b : ℂ) - z)‖) ^ (2 * α)))
    (hK_err : ∀ {L : ℝ} {f : ℂ → ℂ}, 0 ≤ L →
      DifferentiableOn ℂ f (Sinc.seDomain a b d) →
      (∀ z ∈ Sinc.seDomain a b d, ‖f z‖ ≤ L * ‖z - a‖ ^ (α - 1) * ‖(b : ℂ) - z‖ ^ (α - 1)) →
      ∀ N : ℕ, 1 ≤ N → let h := seStepSize d α N
        ‖(∫ s in a..b, f (s : ℂ)) - (h : ℂ) * ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
            f (Sinc.seReal a b (j * h) : ℂ) * (Sinc.seDeriv a b (j * h) : ℂ)‖ ≤
          L * (b - a) ^ (2 * α - 1) * C_K * Real.exp (-Real.sqrt (Real.pi * d * α * N)))
    {N : ℕ} (hN : 1 ≤ N) (ti : Set.Icc a b) :
    ‖fredholmSECLM hab k₂ hk₂ N (seStepSize d α N) u ti -
        fredholmOpIcc a b hab.le k₂ hk₂ u ti‖ ≤
      2 * L₂ * L_u * C_K * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  set h := seStepSize d α N
  obtain ⟨hdiff₂, hbd₂⟩ := shamloo_kernel_mul_u_rpow hab hα0 hd0 hdπ hL₂0 hLu0
    hu_diff hu_bd (fun s hs ↦ (hL₂_end s hs).1) (fun s hs ↦ (hL₂_end s hs).2) ti.2
  have hf_eq : fredholmOpIcc a b hab.le k₂ hk₂ u ti =
      ∫ s in a..b, k₂ (ti : ℝ) (s : ℂ) * uℂ (s : ℂ) := by
    rw [fredholmOpIcc_apply]
    refine intervalIntegral.integral_congr_ae ?_
    have hne_b : ∀ᵐ s ∂MeasureTheory.volume, s ≠ b := by rw [MeasureTheory.ae_iff]; simp
    filter_upwards [hne_b] with s hsb hs
    have hsIoc : s ∈ Set.Ioc a b := by rwa [Set.uIoc_of_le hab.le] at hs
    have hsIoo : s ∈ Set.Ioo a b := ⟨hsIoc.1, lt_of_le_of_ne hsIoc.2 hsb⟩
    rw [Set.projIcc_of_mem hab.le ⟨hsIoo.1.le, hsIoo.2.le⟩, hu_eq s hsIoo]
  have hdisc_eq : fredholmSECLM hab k₂ hk₂ N h u ti =
      (h : ℂ) * ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        (k₂ (ti : ℝ) (Sinc.seReal a b (j * h) : ℂ) * uℂ (Sinc.seReal a b (j * h) : ℂ)) *
          (Sinc.seDeriv a b (j * h) : ℂ) := by
    rw [fredholmSECLM_apply, ← Finset.sum_attach (Finset.Icc (-(N : ℤ)) N)]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hu_node : u (Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h j) =
        uℂ (Sinc.seReal a b ((j : ℤ) * h)) := by
      simpa [Sinc.genSincNode_def] using hu_eq _ (Sinc.seReal_mem_Ioo hab ((j : ℤ) * h))
    rw [hu_node]
  rw [norm_sub_rev, hf_eq, hdisc_eq]
  refine (hK_err (by positivity) hdiff₂ hbd₂ N hN).trans_eq ?_
  have hcancel : (b - a) ^ (1 - 2 * α) * (b - a) ^ (2 * α - 1) = 1 := by
    rw [← Real.rpow_add hba, show (1 - 2 * α) + (2 * α - 1) = 0 by ring, Real.rpow_zero]
  calc 2 * L₂ * L_u * (b - a) ^ (1 - 2 * α) * (b - a) ^ (2 * α - 1) * C_K *
          Real.exp (-Real.sqrt (Real.pi * d * α * N))
      = 2 * L₂ * L_u * ((b - a) ^ (1 - 2 * α) * (b - a) ^ (2 * α - 1)) * C_K *
          Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by ring
    _ = 2 * L₂ * L_u * C_K * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by
        rw [hcancel, mul_one]

private lemma shamloo_interpolation_error {a b α d L_u : ℝ} (hab : a < b) (hα0 : 0 < α)
    (hd0 : 0 < d) (hdπ : d ≤ Real.pi / 2) (hLu0 : 0 ≤ L_u)
    {u : C(Set.Icc a b, ℂ)} {uℂ : ℂ → ℂ} (huL : IsMemLAlpha a b α d uℂ)
    (hu_strip : ∀ ζ ∈ Quadrature.openStrip d,
      ‖uℂ (Sinc.seTransform a b ζ)‖ ≤ L_u * Real.exp (-α * |ζ.re|))
    (hu_eq : ∀ t (ht : t ∈ Set.Ioo a b), u ⟨t, ht.1.le, ht.2.le⟩ = uℂ (t : ℂ))
    {N : ℕ} (hN : 1 ≤ N) (hh : 0 < seStepSize d α N) (t : Set.Icc a b) :
    let h := seStepSize d α N
    let cHat : Finset.Icc (-(N : ℤ)) N → ℂ := fun j ↦
      if (j : ℤ) = -(N : ℤ) ∨ (j : ℤ) = (N : ℤ) then 0 else uℂ (Sinc.seReal a b ((j : ℤ) * h))
    ‖u t - shamlooSEApprox hab N hh cHat t‖ ≤
      (4 * L_u / (Real.pi * d * α) + 2 * L_u / α * Real.sqrt (α / (Real.pi * d)) + 2 * L_u) *
        Real.sqrt N * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by
  intro h cHat
  have hdπ' : d < Real.pi := by linarith [Real.pi_pos]
  have hu_end := huL.eq_zero_endpoints hab hu_eq
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsqrtN1 : (1 : ℝ) ≤ Real.sqrt N := by simpa using Real.sqrt_le_sqrt hN1
  obtain ⟨hπdh, hαNh, hinv_h⟩ := seStepIds hd0 hα0 hN
  set C₁ : ℝ := 4 * L_u / (Real.pi * d * α) + 2 * L_u / α * Real.sqrt (α / (Real.pi * d)) + 2 * L_u
  rcases eq_or_lt_of_le t.2.1 with hta | hta
  · have hsub : t = ⟨a, le_rfl, hab.le⟩ := Subtype.ext hta.symm
    rw [hsub, hu_end.1, shamlooSEApprox_apply_left]
    simp only [cHat, true_or, ↓reduceIte, sub_self, norm_zero]
    dsimp [C₁]; positivity
  rcases eq_or_lt_of_le t.2.2 with htb | htb
  · have hsub : t = ⟨b, hab.le, le_rfl⟩ := Subtype.ext htb
    rw [hsub, hu_end.2, shamlooSEApprox_apply_right hab hN]
    simp only [cHat, or_true, ↓reduceIte, sub_self, norm_zero]
    dsimp [C₁]; positivity
  have hteq : t = ⟨t.1, hta.le, htb.le⟩ := Subtype.ext rfl
  rw [hteq, hu_eq t.1 ⟨hta, htb⟩, shamlooSEApprox_apply_Ioo hab hN hh cHat ⟨hta, htb⟩]
  have hcL : cHat ⟨-(N : ℤ), by simp⟩ = 0 := by simp [cHat]
  have hcR : cHat ⟨(N : ℤ), by simp⟩ = 0 := by simp [cHat]
  rw [hcL, hcR, zero_mul, zero_mul, zero_add, add_zero]
  let g_u : ℂ → ℂ := fun ζ ↦ uℂ (Sinc.seTransform a b ζ)
  have hgu_diff : DifferentiableOn ℂ g_u (Quadrature.openStrip d) :=
    (isMemLAlpha_iff.mp huL).2.2.2.2.1.comp (Sinc.differentiableOn_seTransform a b hd0 hdπ')
      fun ζ hζ ↦ by rw [Sinc.seDomain_def]; exact Set.mem_image_of_mem _ hζ
  have hgu_neg : ∀ ζ ∈ Quadrature.openStrip d, ζ.re ≤ 0 → ‖g_u ζ‖ ≤ L_u * Real.exp (α * ζ.re) :=
    fun ζ hζ hre ↦ by simpa [abs_of_nonpos hre] using hu_strip ζ hζ
  have hgu_pos : ∀ ζ ∈ Quadrature.openStrip d, 0 ≤ ζ.re → ‖g_u ζ‖ ≤ L_u * Real.exp (-α * ζ.re) :=
    fun ζ hζ hre ↦ by simpa [abs_of_nonneg hre] using hu_strip ζ hζ
  have hM_strip : ∀ y ∈ Set.Ioo 0 d, Quadrature.stripBoundaryL1 g_u y ≤ 4 * L_u / α :=
    fun y hy ↦ ((Sinc.hasBiExpStripDecay_of_openStrip hgu_diff hgu_neg hgu_pos
      hy.2).stripBoundaryL1_le hy.1.le hα0 hα0).trans_eq (by ring)
  have hcard_err := Sinc.norm_sub_sum_sinc_cardinal_openStrip_le hd0 hα0 hα0 hLu0 hh
    hgu_diff hgu_neg hgu_pos hM_strip N (Sinc.seInv a b t.1)
  have hgu_x : g_u (Sinc.seInv a b t.1 : ℂ) = uℂ (t.1 : ℂ) := by
    dsimp [g_u]; rw [Sinc.seTransform_ofReal, Sinc.seReal_seInv hab ⟨hta, htb⟩]
  have hgu_j : ∀ j : ℤ, g_u ((j : ℂ) * (h : ℂ)) = uℂ (Sinc.seReal a b (j * h) : ℂ) := fun j ↦ by
    dsimp [g_u]
    rw [show (j : ℂ) * (h : ℂ) = (((j : ℝ) * h : ℝ) : ℂ) by push_cast; rfl,
      Sinc.seTransform_ofReal]
  rw [hgu_x] at hcard_err
  have hu_tail_bd : ∀ j : ℤ, (j = -(N : ℤ) ∨ j = (N : ℤ)) →
      ‖uℂ (Sinc.seReal a b (j * h))‖ ≤ L_u * Real.exp (-Real.sqrt (Real.pi * d * α * N)) :=
    fun j hj ↦ by
      have hζ : ((j * h : ℝ) : ℂ) ∈ Quadrature.openStrip d := by
        simp [Quadrature.mem_openStrip_iff, hd0]
      have hst := hu_strip ((j * h : ℝ) : ℂ) hζ
      rw [Sinc.seTransform_ofReal, Complex.ofReal_re] at hst
      have habs : |(j : ℝ) * h| = (N : ℝ) * h := by
        rcases hj with rfl | rfl
        · push_cast; rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg N), abs_of_pos hh]
        · push_cast; rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N), abs_of_pos hh]
      rw [habs, show -α * ((N : ℝ) * h) = -(α * (N : ℝ) * h) by ring, hαNh] at hst
      exact hst
  have hsum_full : ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        g_u ((j : ℂ) * (h : ℂ)) * (Sinc.basis j h (Sinc.seInv a b t.1) : ℂ) =
      uℂ (Sinc.seReal a b ((-(N : ℤ) : ℝ) * h)) *
          (Sinc.basis (-(N : ℤ)) h (Sinc.seInv a b t.1) : ℂ) +
        (∑ j ∈ (Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1)).attach,
          cHat ⟨j.1, Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp j.2).1],
            by linarith [(Finset.mem_Icc.mp j.2).2]⟩⟩ *
            (Sinc.basis j.1 h (Sinc.seInv a b t.1) : ℂ)) +
        uℂ (Sinc.seReal a b (((N : ℤ) : ℝ) * h)) *
          (Sinc.basis (N : ℤ) h (Sinc.seInv a b t.1) : ℂ) := by
    have hcoe : ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
          g_u ((j : ℂ) * (h : ℂ)) * (Sinc.basis j h (Sinc.seInv a b t.1) : ℂ) =
        ∑ j : Finset.Icc (-(N : ℤ)) N,
          g_u (((j : ℤ) : ℂ) * (h : ℂ)) * (Sinc.basis (j : ℤ) h (Sinc.seInv a b t.1) : ℂ) :=
      (Finset.sum_coe_sort (Finset.Icc (-(N : ℤ)) N)
        (fun j : ℤ ↦ g_u ((j : ℂ) * (h : ℂ)) * (Sinc.basis j h (Sinc.seInv a b t.1) : ℂ))).symm
    have hmid : ∑ j ∈ (Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1)).attach,
          g_u (((j.1 : ℤ) : ℂ) * (h : ℂ)) * (Sinc.basis j.1 h (Sinc.seInv a b t.1) : ℂ) =
        ∑ j ∈ (Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1)).attach,
          cHat ⟨j.1, Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp j.2).1],
            by linarith [(Finset.mem_Icc.mp j.2).2]⟩⟩ *
            (Sinc.basis j.1 h (Sinc.seInv a b t.1) : ℂ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj := Finset.mem_Icc.mp j.2
      have hne : ¬((j.1 : ℤ) = -(N : ℤ) ∨ (j.1 : ℤ) = (N : ℤ)) := by omega
      rw [hgu_j]; simp [cHat, hne]
    rw [hcoe, sum_Icc_split_endpoints hN, hgu_j, hgu_j, hmid]
    simp only [Int.cast_neg, Int.cast_natCast]
  set S_in := ∑ j ∈ (Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1)).attach,
    cHat ⟨j.1, Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp j.2).1],
      by linarith [(Finset.mem_Icc.mp j.2).2]⟩⟩ *
      (Sinc.basis j.1 h (Sinc.seInv a b t.1) : ℂ)
  have hdiff_eq : uℂ (t.1 : ℂ) - S_in =
      (uℂ (t.1 : ℂ) - ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        g_u ((j : ℂ) * (h : ℂ)) * (Sinc.basis j h (Sinc.seInv a b t.1) : ℂ)) +
      uℂ (Sinc.seReal a b ((-(N : ℤ) : ℝ) * h)) *
        (Sinc.basis (-(N : ℤ)) h (Sinc.seInv a b t.1) : ℂ) +
      uℂ (Sinc.seReal a b (((N : ℤ) : ℝ) * h)) *
        (Sinc.basis (N : ℤ) h (Sinc.seInv a b t.1) : ℂ) := by
    rw [hsum_full]; ring
  have htailL : ‖uℂ (Sinc.seReal a b ((-(N : ℤ) : ℝ) * h)) *
      (Sinc.basis (-(N : ℤ)) h (Sinc.seInv a b t.1) : ℂ)‖ ≤
      L_u * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have htl := hu_tail_bd (-(N : ℤ)) (Or.inl rfl)
    simp only [Int.cast_neg, Int.cast_natCast] at htl ⊢
    exact (mul_le_mul htl
      (Sinc.abs_basis_le_one (-(N : ℤ)) h (Sinc.seInv a b t.1)) (abs_nonneg _)
      (by positivity)).trans_eq (mul_one _)
  have htailR : ‖uℂ (Sinc.seReal a b (((N : ℤ) : ℝ) * h)) *
      (Sinc.basis (N : ℤ) h (Sinc.seInv a b t.1) : ℂ)‖ ≤
      L_u * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have htr := hu_tail_bd (N : ℤ) (Or.inr rfl)
    simp only [Int.cast_natCast] at htr ⊢
    exact (mul_le_mul htr
      (Sinc.abs_basis_le_one (N : ℤ) h (Sinc.seInv a b t.1)) (abs_nonneg _)
      (by positivity)).trans_eq (mul_one _)
  have hcard_bd : Real.exp (-Real.pi * d / h) / (Real.pi * d) * (4 * L_u / α) +
      L_u / h * (Real.exp (-α * N * h) / α + Real.exp (-α * N * h) / α) ≤
      (4 * L_u / (Real.pi * d * α) + 2 * L_u / α * Real.sqrt (α / (Real.pi * d))) *
        Real.sqrt N * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by
    rw [show -Real.pi * d / h = -(Real.pi * d / h) by ring, hπdh,
      show -α * (N : ℝ) * h = -(α * (N : ℝ) * h) by ring, hαNh,
      show L_u / h = L_u * (1 / h) by ring, hinv_h]
    have h1 : Real.exp (-Real.sqrt (Real.pi * d * α * N)) / (Real.pi * d) * (4 * L_u / α) ≤
        (4 * L_u / (Real.pi * d * α)) * Real.sqrt N *
          Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by
      calc Real.exp (-Real.sqrt (Real.pi * d * α * N)) / (Real.pi * d) * (4 * L_u / α)
          = (4 * L_u / (Real.pi * d * α)) * 1 *
              Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by ring
        _ ≤ (4 * L_u / (Real.pi * d * α)) * Real.sqrt N *
              Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by gcongr
    have h2 : L_u * (Real.sqrt (α / (Real.pi * d)) * Real.sqrt N) *
          (Real.exp (-Real.sqrt (Real.pi * d * α * N)) / α +
            Real.exp (-Real.sqrt (Real.pi * d * α * N)) / α) =
        (2 * L_u / α * Real.sqrt (α / (Real.pi * d))) * Real.sqrt N *
          Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by ring
    linarith
  rw [hdiff_eq]
  have htri := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (hcard_err.trans hcard_bd) htailL)) htailR)
  have htail_sqN : 2 * L_u * Real.exp (-Real.sqrt (Real.pi * d * α * N)) ≤
      2 * L_u * Real.sqrt N * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by
    calc 2 * L_u * Real.exp (-Real.sqrt (Real.pi * d * α * N))
        = (2 * L_u * 1) * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by ring
      _ ≤ (2 * L_u * Real.sqrt N) * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by gcongr
      _ = 2 * L_u * Real.sqrt N * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by ring
  calc _ ≤ (4 * L_u / (Real.pi * d * α) + 2 * L_u / α * Real.sqrt (α / (Real.pi * d))) *
            Real.sqrt N * Real.exp (-Real.sqrt (Real.pi * d * α * N)) +
          2 * L_u * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by linarith
    _ ≤ (4 * L_u / (Real.pi * d * α) + 2 * L_u / α * Real.sqrt (α / (Real.pi * d))) *
            Real.sqrt N * Real.exp (-Real.sqrt (Real.pi * d * α * N)) +
          2 * L_u * Real.sqrt N * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by linarith
    _ = C₁ * Real.sqrt N * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by dsimp [C₁]; ring

/-- Conditional root-exponential convergence estimate for the Shamloo et al. SE-Sinc collocation
method in terms of the $\ell^2$-operator norm
$\mu_N = \|(\tilde{E}_n^{\mathrm{SE}} - \tilde{V}_n^{\mathrm{SE}} -
\tilde{K}_n^{\mathrm{SE}})^{-1}\|_2$. -/
theorem shamloo_error_le {a b α d : ℝ} (hab : a < b) (hα0 : 0 < α)
    (hd0 : 0 < d) (hdπ : d ≤ Real.pi / 2) {k₁ k₂ : ℂ → ℂ → ℂ}
    (hk₁ : ContinuousOn (Function.uncurry k₁)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (hk₂ : ContinuousOn (Function.uncurry k₂)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    {g u : C(Set.Icc a b, ℂ)} (hsol : IsVFIESolutionIcc a b hab.le k₁ k₂ hk₁ hk₂ g u)
    {uℂ : ℂ → ℂ} (huL : IsMemLAlpha a b α d uℂ)
    (hu_eq : ∀ t (ht : t ∈ Set.Ioo a b), u ⟨t, ht.1.le, ht.2.le⟩ = uℂ (t : ℂ))
    (hL₁ : ∃ L₁ : ℝ, ∀ t ∈ Set.Icc a b, ∀ N : ℕ, 1 ≤ N →
      let h := seStepSize d α N
      ∀ j : Finset.Icc (-(N : ℤ)) N,
        DifferentiableOn ℂ (fun z ↦ k₁ (t : ℂ) z * shamlooComplexBasis a b N h j z *
          ((z - a) * ((b : ℂ) - z) / ((b : ℂ) - a))) (Sinc.seDomain a b d) ∧
        ∀ z ∈ Sinc.seDomain a b d,
          ‖k₁ (t : ℂ) z * shamlooComplexBasis a b N h j z *
            ((z - a) * ((b : ℂ) - z) / ((b : ℂ) - a))‖ ≤
          L₁ * ‖(z - a) / ((b : ℂ) - z)‖ ^ α /
            (1 + ‖(z - a) / ((b : ℂ) - z)‖) ^ (2 * α))
    (hL₂ : ∃ L₂ : ℝ, ∀ t ∈ Set.Icc a b, ∀ N : ℕ, 1 ≤ N →
      let h := seStepSize d α N
      ∀ j : Finset.Icc (-(N : ℤ)) N,
        DifferentiableOn ℂ (fun z ↦ k₂ (t : ℂ) z * shamlooComplexBasis a b N h j z *
          ((z - a) * ((b : ℂ) - z) / ((b : ℂ) - a))) (Sinc.seDomain a b d) ∧
        ∀ z ∈ Sinc.seDomain a b d,
          ‖k₂ (t : ℂ) z * shamlooComplexBasis a b N h j z *
            ((z - a) * ((b : ℂ) - z) / ((b : ℂ) - a))‖ ≤
          L₂ * ‖(z - a) / ((b : ℂ) - z)‖ ^ α /
            (1 + ‖(z - a) / ((b : ℂ) - z)‖) ^ (2 * α)) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      let h := seStepSize d α N
      ∀ hh : 0 < h,
        let M := shamlooSEEMatrix a b N h - shamlooSEVMatrix hab k₁ hk₁ N hh -
          shamlooSEKMatrix hab k₂ hk₂ N hh
        IsUnit M →
          let c := M⁻¹ *ᵥ shamlooSERHS hab g N h
          let μ_N := ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M⁻¹‖
          ∀ t : Set.Icc a b,
            ‖u t - shamlooSEApprox hab N hh c t‖ ≤
              C * μ_N * Real.sqrt N * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by
  have hdπ' : d < Real.pi := by linarith [Real.pi_pos]
  obtain ⟨L_u, hLu0, hu_bd⟩ := huL.exists_nonneg_bound
  have hu_strip : ∀ ζ ∈ Quadrature.openStrip d,
      ‖uℂ (Sinc.seTransform a b ζ)‖ ≤ L_u * Real.exp (-α * |ζ.re|) := fun ζ hζ ↦
    norm_seTransform_le_exp_of_lAlpha hab hα0 hLu0 hd0 hdπ' hu_bd hζ
  obtain ⟨L₁, hL₁0, hL₁_end⟩ := shamloo_endpt_weights_of_basis k₁ hL₁
  obtain ⟨L₂, hL₂0, hL₂_end⟩ := shamloo_endpt_weights_of_basis k₂ hL₂
  have hcp : IsCompact ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)) :=
    (isCompact_Icc.image Complex.continuous_ofReal).prod
      (isCompact_Icc.image Complex.continuous_ofReal)
  obtain ⟨B₁, hB₁⟩ := hcp.exists_bound_of_continuousOn hk₁
  obtain ⟨B₂, hB₂⟩ := hcp.exists_bound_of_continuousOn hk₂
  set K₁ : ℝ := max B₁ 0
  set K₂ : ℝ := max B₂ 0
  have hK₁0 : 0 ≤ K₁ := le_max_right _ _
  have hK₂0 : 0 ≤ K₂ := le_max_right _ _
  have hK₁ : ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b, ‖k₁ (t : ℂ) (s : ℂ)‖ ≤ K₁ := fun t ht s hs ↦
    (hB₁ ((t : ℂ), (s : ℂ)) ⟨⟨t, ht, rfl⟩, ⟨s, hs, rfl⟩⟩).trans (le_max_left _ _)
  have hK₂ : ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b, ‖k₂ (t : ℂ) (s : ℂ)‖ ≤ K₂ := fun t ht s hs ↦
    (hB₂ ((t : ℂ), (s : ℂ)) ⟨⟨t, ht, rfl⟩, ⟨s, hs, rfl⟩⟩).trans (le_max_left _ _)
  obtain ⟨C_V, hCV, hV_err⟩ := seIndef_error_uniform_le hα0 hd0 hdπ'
  obtain ⟨C_K, hCK, hK_err⟩ := seQuadrature_error_le hα0 hd0 hdπ'
  set B₀ : ℝ := (11 / 10 * K₁ + K₂) * (b - a) / 4
  set C₀ : ℝ := 1 + B₀ * Real.sqrt (3 * Real.pi * d / α)
  set S_step : ℝ := (b - a) + Real.sqrt (Real.pi * d / α) * (b - a) / 4
  set C_r : ℝ := L_u * (1 + (11 / 10 * K₁ + K₂) * S_step) +
    2 * L₁ * L_u * C_V + 2 * L₂ * L_u * C_K
  set C₁ : ℝ := 4 * L_u / (Real.pi * d * α) +
    2 * L_u / α * Real.sqrt (α / (Real.pi * d)) + 2 * L_u
  set C_tot : ℝ := C₁ * C₀ + Real.sqrt 7 * Real.sqrt 3 * C_r + 1
  refine ⟨C_tot, by dsimp [C_tot, C₁, C₀, C_r, S_step, B₀]; positivity, fun N hN hh hM t ↦ ?_⟩
  set h := seStepSize d α N
  set M := shamlooSEEMatrix a b N h - shamlooSEVMatrix hab k₁ hk₁ N hh -
    shamlooSEKMatrix hab k₂ hk₂ N hh
  set c := M⁻¹ *ᵥ shamlooSERHS hab g N h
  set μ_N := ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M⁻¹‖
  have hμ_lower : 1 ≤ C₀ * μ_N :=
    shamloo_mu_lower_bound hab hα0 hd0 hK₁0 hK₂0 hk₁ hk₂ hK₁ hK₂ hN hh hM
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hM_mul_inv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM_det
  have hM_inv_mul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM_det
  obtain ⟨hπdh, hαNh, _⟩ := seStepIds hd0 hα0 hN
  let cHat : Finset.Icc (-(N : ℤ)) N → ℂ := fun j ↦
    if (j : ℤ) = -(N : ℤ) ∨ (j : ℤ) = (N : ℤ) then 0 else uℂ (Sinc.seReal a b ((j : ℤ) * h))
  let uTilde : C(Set.Icc a b, ℂ) := shamlooSEApprox hab N hh cHat
  have hu_node : ∀ j : Finset.Icc (-(N : ℤ)) N,
      u (Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h j) =
        uℂ (Sinc.seReal a b ((j : ℤ) * h)) := fun j ↦ by
    simpa [Sinc.genSincNode_def] using hu_eq _ (Sinc.seReal_mem_Ioo hab ((j : ℤ) * h))
  have hu_tail_bd : ∀ j : Finset.Icc (-(N : ℤ)) N,
      ((j : ℤ) = -(N : ℤ) ∨ (j : ℤ) = (N : ℤ)) →
        ‖uℂ (Sinc.seReal a b ((j : ℤ) * h))‖ ≤
          L_u * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := fun j hj ↦ by
    have hζ : (((j : ℤ) * h : ℝ) : ℂ) ∈ Quadrature.openStrip d := by
      simp [Quadrature.mem_openStrip_iff, hd0]
    have hst := hu_strip (((j : ℤ) * h : ℝ) : ℂ) hζ
    rw [Sinc.seTransform_ofReal, Complex.ofReal_re] at hst
    have habs : |((j : ℤ) : ℝ) * h| = (N : ℝ) * h := by
      rcases hj with hjL | hjR
      · rw [hjL]; push_cast; rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg N), abs_of_pos hh]
      · rw [hjR]; push_cast; rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N), abs_of_pos hh]
    rw [habs, show -α * ((N : ℝ) * h) = -(α * (N : ℝ) * h) by ring, hαNh] at hst
    exact hst
  have huTilde_node_diff : ∀ i : Finset.Icc (-(N : ℤ)) N,
      ‖uTilde (Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h i) -
          u (Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h i)‖ ≤
        L_u * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := fun i ↦ by
    dsimp [uTilde]
    rw [shamlooSEApprox_apply_node hab hN hh cHat i, hu_node i]
    have hcL : cHat ⟨-(N : ℤ), by simp⟩ = 0 := by simp [cHat]
    have hcR : cHat ⟨(N : ℤ), by simp⟩ = 0 := by simp [cHat]
    rw [hcL, hcR, zero_mul, zero_mul, zero_add, add_zero]
    by_cases hi : (i : ℤ) = -(N : ℤ) ∨ (i : ℤ) = (N : ℤ)
    · simp only [hi, ↓reduceIte, zero_sub, norm_neg]; exact hu_tail_bd i hi
    · simp only [hi, ↓reduceIte, cHat, sub_self, norm_zero]; positivity
  have hres_inf : ∀ i : Finset.Icc (-(N : ℤ)) N,
      ‖(M *ᵥ (cHat - c)) i‖ ≤ C_r * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := fun i ↦ by
    have hMc : (M *ᵥ c) i = g (Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h i) := by
      have h1 : M *ᵥ c = shamlooSERHS hab g N h := by
        dsimp [c]; rw [Matrix.mulVec_mulVec, hM_mul_inv, Matrix.one_mulVec]
      rw [h1, shamlooSERHS_apply]
    have hMcHat : (M *ᵥ cHat) i =
        (uTilde - volterraSECLM hab k₁ hk₁ N hh uTilde -
          fredholmSECLM hab k₂ hk₂ N h uTilde)
          (Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h i) :=
      shamlooSE_mulVec_apply hab k₁ k₂ hk₁ hk₂ N hh cHat i
    have hg_eq : g (Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h i) =
        u (Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h i) -
          volterraOpIcc a b hab.le k₁ hk₁ u (Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h i) -
          fredholmOpIcc a b hab.le k₂ hk₂ u (Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h i) := by
      have hsol_eq : u - volterraOpIcc a b hab.le k₁ hk₁ u -
          fredholmOpIcc a b hab.le k₂ hk₂ u = g := by
        rw [← isVFIESolutionIcc_def a b hab.le k₁ k₂ hk₁ hk₂ g u]; exact hsol
      have := congrArg (fun f : C(Set.Icc a b, ℂ) ↦
        f (Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h i)) hsol_eq.symm
      simpa [ContinuousMap.sub_apply] using this
    set ti := Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h i
    have hdecomp : (M *ᵥ (cHat - c)) i =
        (uTilde ti - u ti) -
        (volterraSECLM hab k₁ hk₁ N hh (uTilde - u) ti) -
        (volterraSECLM hab k₁ hk₁ N hh u ti - volterraOpIcc a b hab.le k₁ hk₁ u ti) -
        (fredholmSECLM hab k₂ hk₂ N h (uTilde - u) ti) -
        (fredholmSECLM hab k₂ hk₂ N h u ti - fredholmOpIcc a b hab.le k₂ hk₂ u ti) := by
      rw [Matrix.mulVec_sub, Pi.sub_apply, hMcHat, hMc, hg_eq]
      simp only [ContinuousMap.sub_apply, map_sub]; ring
    rw [hdecomp]
    have hh_le : h ≤ Real.sqrt (Real.pi * d / α) := by
      dsimp [h]; rw [seStepSize_def]
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (le_mul_of_one_le_right hα0.le (by exact_mod_cast hN)))
    have hstep_se : h * ∑ j ∈ Finset.Icc (-(N : ℤ)) N, Sinc.seDeriv a b ((j : ℝ) * h) ≤ S_step :=
      (Sinc.seDeriv_step_sum_le hab hh N).trans (by dsimp [S_step]; gcongr)
    have h2 : ‖volterraSECLM hab k₁ hk₁ N hh (uTilde - u) ti‖ ≤
        11 / 10 * K₁ * S_step * (L_u * Real.exp (-Real.sqrt (Real.pi * d * α * N))) := by
      rw [volterraSECLM_apply, discreteVolterraCLM_apply_node]
      refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum
        (g := fun j : Finset.Icc (-(N : ℤ)) N ↦
          (11 / 10 * K₁ * (L_u * Real.exp (-Real.sqrt (Real.pi * d * α * N)))) *
            (h * Sinc.seDeriv a b ((j : ℝ) * h))) fun j _ ↦ ?_).trans ?_
      · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, ContinuousMap.sub_apply]
        rw [abs_of_pos (Sinc.seDeriv_pos hab _)]
        have hpos_mid : 0 ≤ K₁ * (L_u * Real.exp (-Real.sqrt (Real.pi * d * α * N))) *
            Sinc.seDeriv a b ((j : ℝ) * h) :=
          mul_nonneg (by positivity) (Sinc.seDeriv_pos hab _).le
        exact (mul_le_mul (mul_le_mul (mul_le_mul
          (hK₁ _ ⟨(Sinc.seReal_mem_Ioo hab _).1.le, (Sinc.seReal_mem_Ioo hab _).2.le⟩
            _ ⟨(Sinc.seReal_mem_Ioo hab _).1.le, (Sinc.seReal_mem_Ioo hab _).2.le⟩)
          (huTilde_node_diff j) (norm_nonneg _) hK₁0)
          le_rfl (Sinc.seDeriv_pos hab _).le (by positivity))
          (Sinc.abs_indefBasis_le hh.le _ _) (abs_nonneg _) hpos_mid).trans_eq (by ring)
      · rw [← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_coe_sort (Finset.Icc (-(N : ℤ)) N)
            (fun j : ℤ ↦ Sinc.seDeriv a b ((j : ℝ) * h))]
        exact (mul_le_mul_of_nonneg_left hstep_se (by positivity)).trans_eq (by ring)
    have h4 : ‖fredholmSECLM hab k₂ hk₂ N h (uTilde - u) ti‖ ≤
        K₂ * S_step * (L_u * Real.exp (-Real.sqrt (Real.pi * d * α * N))) := by
      rw [fredholmSECLM_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
      refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans <| Finset.sum_le_sum
        (g := fun j : Finset.Icc (-(N : ℤ)) N ↦
          (K₂ * (L_u * Real.exp (-Real.sqrt (Real.pi * d * α * N)))) *
            Sinc.seDeriv a b ((j : ℝ) * h)) fun j _ ↦ ?_) hh.le).trans ?_
      · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, ContinuousMap.sub_apply]
        rw [abs_of_pos (Sinc.seDeriv_pos hab _)]
        exact (mul_le_mul (mul_le_mul
          (hK₂ _ ti.2 _ ⟨(Sinc.seReal_mem_Ioo hab _).1.le, (Sinc.seReal_mem_Ioo hab _).2.le⟩)
          (huTilde_node_diff j) (norm_nonneg _) hK₂0)
          le_rfl (Sinc.seDeriv_pos hab _).le (by positivity)).trans_eq (by ring)
      · rw [← Finset.mul_sum,
          Finset.sum_coe_sort (Finset.Icc (-(N : ℤ)) N)
            (fun j : ℤ ↦ Sinc.seDeriv a b ((j : ℝ) * h))]
        calc h * (K₂ * (L_u * Real.exp (-Real.sqrt (Real.pi * d * α * N))) *
                ∑ j ∈ Finset.Icc (-(N : ℤ)) N, Sinc.seDeriv a b ((j : ℝ) * h))
            = K₂ * (L_u * Real.exp (-Real.sqrt (Real.pi * d * α * N))) *
                (h * ∑ j ∈ Finset.Icc (-(N : ℤ)) N, Sinc.seDeriv a b ((j : ℝ) * h)) := by ring
          _ ≤ K₂ * (L_u * Real.exp (-Real.sqrt (Real.pi * d * α * N))) * S_step :=
                mul_le_mul_of_nonneg_left hstep_se (by positivity)
          _ = K₂ * S_step * (L_u * Real.exp (-Real.sqrt (Real.pi * d * α * N))) := by ring
    have h3 := shamloo_volterra_disc_err hab hα0 hd0 hdπ hL₁0 hLu0 hk₁
      (isMemLAlpha_iff.mp huL).2.2.2.2.1 hu_bd hu_eq hL₁_end
      (fun hL' hf' hbd' N' hN' hh' t' ↦ hV_err hab hL' hf' hbd' N' hN' hh' t') hN hh ti
    have h5 := shamloo_fredholm_disc_err hab hα0 hd0 hdπ hL₂0 hLu0 hk₂
      (isMemLAlpha_iff.mp huL).2.2.2.2.1 hu_bd hu_eq hL₂_end
      (fun hL' hf' hbd' N' hN' ↦ hK_err hab hL' hf' hbd' N' hN') hN ti
    have htri := (norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add
          ((norm_sub_le _ _).trans (add_le_add (huTilde_node_diff i) h2)) h3)) h4)) h5)
    exact htri.trans_eq (by dsimp [C_r]; ring)
  have hdiff_l2 : ‖WithLp.toLp 2 (cHat - c)‖ ≤
      Real.sqrt 3 * C_r * μ_N * Real.sqrt N * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by
    have hinv_eq : WithLp.toLp 2 (cHat - c) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) M⁻¹ (WithLp.toLp 2 (M *ᵥ (cHat - c))) := by
      ext i
      rw [Matrix.toEuclideanCLM_apply_apply]
      calc (WithLp.toLp 2 (cHat - c)) i = (cHat - c) i := rfl
        _ = (M⁻¹ *ᵥ (M *ᵥ (cHat - c))) i := by
            rw [Matrix.mulVec_mulVec, hM_inv_mul, Matrix.one_mulVec]
        _ = ∑ j, M⁻¹ i j * (WithLp.toLp 2 (M *ᵥ (cHat - c))) j := rfl
    have hcard : (Fintype.card (Finset.Icc (-(N : ℤ)) N) : ℝ) = 2 * (N : ℝ) + 1 := by
      rw [Fintype.card_coe, Int.card_Icc]
      have : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
      rw [this]; push_cast; ring
    have hres_l2 : ‖WithLp.toLp 2 (M *ᵥ (cHat - c))‖ ≤
        Real.sqrt 3 * Real.sqrt N * (C_r * Real.exp (-Real.sqrt (Real.pi * d * α * N))) := by
      rw [EuclideanSpace.norm_eq]
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have hsum : ∑ i : Finset.Icc (-(N : ℤ)) N, ‖(M *ᵥ (cHat - c)) i‖ ^ 2 ≤
          (3 * (N : ℝ)) * (C_r * Real.exp (-Real.sqrt (Real.pi * d * α * N))) ^ 2 := by
        have h1 : ∑ i : Finset.Icc (-(N : ℤ)) N, ‖(M *ᵥ (cHat - c)) i‖ ^ 2 ≤
            ∑ _i : Finset.Icc (-(N : ℤ)) N,
              (C_r * Real.exp (-Real.sqrt (Real.pi * d * α * N))) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ by nlinarith [hres_inf i, norm_nonneg ((M *ᵥ (cHat - c)) i)]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
      calc Real.sqrt (∑ i, ‖(M *ᵥ (cHat - c)) i‖ ^ 2)
          ≤ Real.sqrt ((3 * (N : ℝ)) * (C_r * Real.exp (-Real.sqrt (Real.pi * d * α * N))) ^ 2) :=
            Real.sqrt_le_sqrt hsum
        _ = Real.sqrt 3 * Real.sqrt N * (C_r * Real.exp (-Real.sqrt (Real.pi * d * α * N))) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
              Real.sqrt_sq (by dsimp [C_r, S_step]; positivity)]
    calc ‖WithLp.toLp 2 (cHat - c)‖
        = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M⁻¹ (WithLp.toLp 2 (M *ᵥ (cHat - c)))‖ := by
          rw [hinv_eq]
      _ ≤ μ_N * ‖WithLp.toLp 2 (M *ᵥ (cHat - c))‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ μ_N * (Real.sqrt 3 * Real.sqrt N *
            (C_r * Real.exp (-Real.sqrt (Real.pi * d * α * N)))) :=
          mul_le_mul_of_nonneg_left hres_l2 (norm_nonneg _)
      _ = Real.sqrt 3 * C_r * μ_N * Real.sqrt N * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by
          ring
  have hstep3 : ‖uTilde t - shamlooSEApprox hab N hh c t‖ ≤
      Real.sqrt 7 * Real.sqrt 3 * C_r * μ_N * Real.sqrt N *
        Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by
    have hlin : uTilde t - shamlooSEApprox hab N hh c t =
        shamlooSEApprox hab N hh (cHat - c) t := by
      simp only [uTilde, shamlooSEApprox_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [hlin]
    calc ‖shamlooSEApprox hab N hh (cHat - c) t‖
        ≤ Real.sqrt 7 * ‖WithLp.toLp 2 (cHat - c)‖ := shamloo_norm_approx_le_sqrt7 hab hN hh _ t
      _ ≤ Real.sqrt 7 * (Real.sqrt 3 * C_r * μ_N * Real.sqrt N *
            Real.exp (-Real.sqrt (Real.pi * d * α * N))) :=
          mul_le_mul_of_nonneg_left hdiff_l2 (Real.sqrt_nonneg _)
      _ = _ := by ring
  have hstep4 : ‖u t - uTilde t‖ ≤ C₁ * Real.sqrt N * Real.exp (-Real.sqrt (Real.pi * d * α * N)) :=
    shamloo_interpolation_error hab hα0 hd0 hdπ hLu0 huL hu_strip hu_eq hN hh t
  have hstep4' : C₁ * Real.sqrt N * Real.exp (-Real.sqrt (Real.pi * d * α * N)) ≤
      (C₁ * C₀) * μ_N * Real.sqrt N * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by
    have hnn : 0 ≤ C₁ * Real.sqrt N * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by
      dsimp [C₁]; positivity
    calc C₁ * Real.sqrt N * Real.exp (-Real.sqrt (Real.pi * d * α * N))
        = 1 * (C₁ * Real.sqrt N * Real.exp (-Real.sqrt (Real.pi * d * α * N))) := (one_mul _).symm
      _ ≤ (C₀ * μ_N) * (C₁ * Real.sqrt N * Real.exp (-Real.sqrt (Real.pi * d * α * N))) :=
          mul_le_mul_of_nonneg_right hμ_lower hnn
      _ = (C₁ * C₀) * μ_N * Real.sqrt N * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by ring
  have htri := norm_sub_le_norm_sub_add_norm_sub (u t) (uTilde t) (shamlooSEApprox hab N hh c t)
  have hpos_tail : 0 ≤ μ_N * Real.sqrt N * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by
    positivity
  calc ‖u t - shamlooSEApprox hab N hh c t‖
      ≤ (C₁ * C₀ + Real.sqrt 7 * Real.sqrt 3 * C_r) *
          (μ_N * Real.sqrt N * Real.exp (-Real.sqrt (Real.pi * d * α * N))) := by linarith
    _ ≤ C_tot * (μ_N * Real.sqrt N * Real.exp (-Real.sqrt (Real.pi * d * α * N))) := by
        dsimp [C_tot]; nlinarith
    _ = C_tot * μ_N * Real.sqrt N * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by ring

/-- Source-theorem obstruction in Shamloo et al. (Theorem 3.1): the uniform-in-$N$
$\mathbf{L}_\alpha(\psi^{\mathrm{SE}}(\mathscr{D}_d))$ assumption (`hL`) on
$k(t, \cdot)\,S(j, h)(\{\psi^{\mathrm{SE}}\}^{-1}(\cdot)) / \{\{\psi^{\mathrm{SE}}\}^{-1}\}'(\cdot)$
forces every continuous kernel $k(t, \cdot)$ on `Sinc.seDomain a b d` to vanish identically on
`Sinc.seDomain a b d`. -/
theorem shamloo_uniform_lAlpha_forces_kernel_zero {a b α d : ℝ} (hab : a < b) (hα0 : 0 < α)
    (hd0 : 0 < d) (hdπ : d ≤ Real.pi / 2) {k : ℂ → ℂ → ℂ}
    (hk_cont : ∀ t ∈ Set.Icc a b, ContinuousOn (k (t : ℂ)) (Sinc.seDomain a b d))
    (hL : ∃ L : ℝ, ∀ t ∈ Set.Icc a b, ∀ N : ℕ, 1 ≤ N →
      let h := seStepSize d α N
      ∀ j : Finset.Icc (-(N : ℤ)) N,
        DifferentiableOn ℂ (fun z ↦ k (t : ℂ) z * shamlooComplexBasis a b N h j z *
          ((z - a) * ((b : ℂ) - z) / ((b : ℂ) - a))) (Sinc.seDomain a b d) ∧
        ∀ z ∈ Sinc.seDomain a b d,
          ‖k (t : ℂ) z * shamlooComplexBasis a b N h j z *
            ((z - a) * ((b : ℂ) - z) / ((b : ℂ) - a))‖ ≤
          L * ‖(z - a) / ((b : ℂ) - z)‖ ^ α /
            (1 + ‖(z - a) / ((b : ℂ) - z)‖) ^ (2 * α)) :
    ∀ t ∈ Set.Icc a b, ∀ z ∈ Sinc.seDomain a b d, k (t : ℂ) z = 0 := by
  have hdπ' : d < Real.pi := by linarith [Real.pi_pos]
  obtain ⟨L, hL_raw⟩ := hL
  have hstep_tendsto : Tendsto (fun N : ℕ ↦ seStepSize d α N) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hdiv : Tendsto (fun N : ℕ ↦ Real.pi * d / (α * (N : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Tendsto.const_mul_atTop hα0 tendsto_natCast_atTop_atTop)
      have hsqrt : Tendsto (fun N : ℕ ↦ Real.sqrt (Real.pi * d / (α * (N : ℝ)))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero] using
          (Real.continuous_sqrt.continuousAt.tendsto.comp hdiv)
      simpa only [seStepSize_def] using hsqrt
    · exact (eventually_ge_atTop 1).mono fun N hN ↦ seStepSize_pos hd0 hα0 hN
  have hzero_im : ∀ t ∈ Set.Icc a b, ∀ ζ ∈ Quadrature.openStrip d, ζ.im ≠ 0 →
      k (t : ℂ) (Sinc.seTransform a b ζ) = 0 := by
    intro t ht ζ hζ hζim
    set z : ℂ := Sinc.seTransform a b ζ
    have hz : z ∈ Sinc.seDomain a b d := by
      rw [Sinc.seDomain_def]; exact Set.mem_image_of_mem _ hζ
    have hmem := (Sinc.mem_seDomain_iff hab hd0 hdπ').mp hz
    have hba : (b : ℂ) - (a : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr hab).ne'
    have hw_ne : (z - a) * ((b : ℂ) - z) / ((b : ℂ) - a) ≠ 0 :=
      div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hmem.1) (sub_ne_zero.mpr hmem.2.1.symm)) hba
    by_contra hkz
    set c : ℝ := ‖k (t : ℂ) z‖ * ‖(z - a) * ((b : ℂ) - z) / ((b : ℂ) - a)‖
    have hc : 0 < c := mul_pos (norm_pos_iff.mpr hkz) (norm_pos_iff.mpr hw_ne)
    set B : ℝ := L * ‖(z - a) / ((b : ℂ) - z)‖ ^ α /
      (1 + ‖(z - a) / ((b : ℂ) - z)‖) ^ (2 * α)
    have hbd_N : ∀ N : ℕ, 1 ≤ N →
        c * ‖Sinc.complexBasis 0 (seStepSize d α N) ((ζ.re : ℂ) + (ζ.im : ℂ) * Complex.I)‖ ≤
          B := fun N hN ↦ by
      let j0 : Finset.Icc (-(N : ℤ)) N := ⟨0, by simp⟩
      have hj0L : (j0 : ℤ) ≠ -(N : ℤ) := by dsimp [j0]; omega
      have hj0R : (j0 : ℤ) ≠ (N : ℤ) := by dsimp [j0]; omega
      have hbas : shamlooComplexBasis a b N (seStepSize d α N) j0 z =
          Sinc.complexBasis 0 (seStepSize d α N) ((ζ.re : ℂ) + (ζ.im : ℂ) * Complex.I) := by
        rw [shamlooComplexBasis_def]
        simp only [hj0L, hj0R, ↓reduceIte, j0]
        rw [Sinc.seComplexInv_seTransform hab hd0 hdπ' hζ, Complex.re_add_im]
      have hL_N := (hL_raw t ht N hN j0).2 z hz
      rw [hbas, norm_mul, norm_mul] at hL_N
      exact hL_N.trans_eq' (by dsimp [c]; ring)
    have hlim : Tendsto (fun N : ℕ ↦
        c * ‖Sinc.complexBasis 0 (seStepSize d α N) ((ζ.re : ℂ) + (ζ.im : ℂ) * Complex.I)‖)
        atTop atTop :=
      Tendsto.const_mul_atTop hc
        ((Sinc.tendsto_norm_complexBasis_nhdsGT_zero_atTop hζim 0 ζ.re).comp hstep_tendsto)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (tendsto_atTop.mp hlim (B + 1))
    have hN1 : max N₀ 1 ≥ N₀ := le_max_left _ _
    have hN2 : 1 ≤ max N₀ 1 := le_max_right _ _
    linarith [hN₀ (max N₀ 1) hN1, hbd_N (max N₀ 1) hN2]
  intro t ht z hz
  have hz' := hz
  rw [Sinc.seDomain_def] at hz'
  obtain ⟨ζ, hζ, rfl⟩ := hz'
  by_cases hζim : ζ.im = 0
  · let ζseq : ℕ → ℂ := fun n ↦ (ζ.re : ℂ) + ((d / (2 * ((n : ℝ) + 1)) : ℝ) : ℂ) * Complex.I
    have him_eq : ∀ n : ℕ, (ζseq n).im = d / (2 * ((n : ℝ) + 1)) := fun n ↦ by
      simp only [ζseq, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero]
    have hζseq_mem : ∀ n : ℕ, ζseq n ∈ Quadrature.openStrip d := fun n ↦ by
      rw [Quadrature.mem_openStrip_iff, him_eq n]
      have hden : (2 : ℝ) ≤ 2 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [abs_of_pos (by positivity)]
      exact div_lt_self hd0 (by linarith)
    have hζseq_im : ∀ n : ℕ, (ζseq n).im ≠ 0 := fun n ↦ by
      rw [him_eq n]; positivity
    have hval_zero : ∀ n : ℕ, k (t : ℂ) (Sinc.seTransform a b (ζseq n)) = 0 := fun n ↦
      hzero_im t ht (ζseq n) (hζseq_mem n) (hζseq_im n)
    have hζseq_lim : Tendsto ζseq atTop (𝓝 ζ) := by
      have him_lim : Tendsto (fun n : ℕ ↦ d / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
        have hden : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) + 1)) atTop atTop :=
          Tendsto.const_mul_atTop zero_lt_two
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        exact tendsto_const_nhds.div_atTop hden
      have hlim_c : Tendsto ζseq atTop (𝓝 ((ζ.re : ℂ) + (0 : ℂ) * Complex.I)) :=
        tendsto_const_nhds.add ((Complex.continuous_ofReal.continuousAt.tendsto.comp him_lim).mul
          tendsto_const_nhds)
      have hζ_eq : (ζ.re : ℂ) + (0 : ℂ) * Complex.I = ζ := by
        apply Complex.ext <;> simp [hζim]
      rwa [hζ_eq] at hlim_c
    have hse_contAt : ContinuousAt (Sinc.seTransform a b) ζ :=
      ((Sinc.differentiableOn_seTransform a b hd0 hdπ').continuousOn.continuousAt
        ((Quadrature.isOpen_openStrip d).mem_nhds hζ))
    have htrans_lim : Tendsto (fun n : ℕ ↦ Sinc.seTransform a b (ζseq n)) atTop
        (𝓝[Sinc.seDomain a b d] (Sinc.seTransform a b ζ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hse_contAt.tendsto.comp hζseq_lim)
        (Eventually.of_forall fun n ↦ by
          rw [Sinc.seDomain_def]; exact Set.mem_image_of_mem _ (hζseq_mem n))
    have hk_lim : Tendsto (fun n : ℕ ↦ k (t : ℂ) (Sinc.seTransform a b (ζseq n))) atTop
        (𝓝 (k (t : ℂ) (Sinc.seTransform a b ζ))) :=
      ((hk_cont t ht).continuousWithinAt hz).tendsto.comp htrans_lim
    have hk_zero_lim : Tendsto (fun n : ℕ ↦ k (t : ℂ) (Sinc.seTransform a b (ζseq n))) atTop
        (𝓝 0) := by
      simp [hval_zero]
    exact tendsto_nhds_unique hk_lim hk_zero_lim
  · exact hzero_im t ht ζ hζ hζim

/-- Restriction of `shamloo_uniform_lAlpha_forces_kernel_zero` to the real interval `(a, b)`. -/
theorem shamloo_uniform_lAlpha_forces_kernel_zero_Ioo {a b α d : ℝ} (hab : a < b) (hα0 : 0 < α)
    (hd0 : 0 < d) (hdπ : d ≤ Real.pi / 2) {k : ℂ → ℂ → ℂ}
    (hk_cont : ∀ t ∈ Set.Icc a b, ContinuousOn (k (t : ℂ)) (Sinc.seDomain a b d))
    (hL : ∃ L : ℝ, ∀ t ∈ Set.Icc a b, ∀ N : ℕ, 1 ≤ N →
      let h := seStepSize d α N
      ∀ j : Finset.Icc (-(N : ℤ)) N,
        DifferentiableOn ℂ (fun z ↦ k (t : ℂ) z * shamlooComplexBasis a b N h j z *
          ((z - a) * ((b : ℂ) - z) / ((b : ℂ) - a))) (Sinc.seDomain a b d) ∧
        ∀ z ∈ Sinc.seDomain a b d,
          ‖k (t : ℂ) z * shamlooComplexBasis a b N h j z *
            ((z - a) * ((b : ℂ) - z) / ((b : ℂ) - a))‖ ≤
          L * ‖(z - a) / ((b : ℂ) - z)‖ ^ α /
            (1 + ‖(z - a) / ((b : ℂ) - z)‖) ^ (2 * α)) :
    ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Ioo a b, k (t : ℂ) (s : ℂ) = 0 := fun t ht s hs ↦
  shamloo_uniform_lAlpha_forces_kernel_zero hab hα0 hd0 hdπ hk_cont hL t ht (s : ℂ)
    (Sinc.Ioo_subset_seDomain hab hd0 ⟨s, hs, rfl⟩)

/-- Non-vacuity witness for `shamloo_error_le` with zero kernels `k₁ = k₂ = 0`, `a = 0`,
`b = 1`, `α = 1`, `d = Real.pi / 2`, and nontrivial solution `uℂ z = z * (1 - z)` (`u ≠ 0`). -/
theorem shamloo_error_le_inhabited_zero_kernel :
    ∃ (hk₁ : ContinuousOn (Function.uncurry (fun _ _ : ℂ ↦ (0 : ℂ)))
        ((((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 1) ×ˢ
          (((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 1)))
      (hk₂ : ContinuousOn (Function.uncurry (fun _ _ : ℂ ↦ (0 : ℂ)))
        ((((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 1) ×ˢ
          (((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 1)))
      (g u : C(Set.Icc (0 : ℝ) 1, ℂ)),
      u ≠ 0 ∧
      IsVFIESolutionIcc 0 1 (by norm_num) (fun _ _ ↦ 0) (fun _ _ ↦ 0) hk₁ hk₂ g u ∧
      IsMemLAlpha 0 1 1 (Real.pi / 2) (fun z : ℂ ↦ z * (1 - z)) ∧
      (∀ t (ht : t ∈ Set.Ioo (0 : ℝ) 1),
        u ⟨t, ht.1.le, ht.2.le⟩ = (t : ℂ) * (1 - (t : ℂ))) ∧
      (∃ C > 0, ∀ N : ℕ, 1 ≤ N →
        let h := seStepSize (Real.pi / 2) 1 N
        ∀ hh : 0 < h,
          let M := shamlooSEEMatrix 0 1 N h -
            shamlooSEVMatrix (by norm_num) (fun _ _ ↦ 0) hk₁ N hh -
            shamlooSEKMatrix (by norm_num) (fun _ _ ↦ 0) hk₂ N hh
          IsUnit M →
            let c := M⁻¹ *ᵥ shamlooSERHS (by norm_num) g N h
            let μ_N := ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M⁻¹‖
            ∀ t : Set.Icc (0 : ℝ) 1,
              ‖u t - shamlooSEApprox (by norm_num) N hh c t‖ ≤
                C * μ_N * Real.sqrt N *
                  Real.exp (-Real.sqrt (Real.pi * (Real.pi / 2) * 1 * N))) := by
  have hab : (0 : ℝ) < 1 := by norm_num
  have hα0 : (0 : ℝ) < 1 := by norm_num
  have hd0 : 0 < Real.pi / 2 := by positivity
  have hdπ : Real.pi / 2 ≤ Real.pi / 2 := le_rfl
  have hk₁ : ContinuousOn (Function.uncurry (fun _ _ : ℂ ↦ (0 : ℂ)))
      ((((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 1) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 1)) :=
    continuousOn_const
  have hk₂ : ContinuousOn (Function.uncurry (fun _ _ : ℂ ↦ (0 : ℂ)))
      ((((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 1) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 1)) :=
    continuousOn_const
  let uℂ : ℂ → ℂ := fun z ↦ z * (1 - z)
  let u : C(Set.Icc (0 : ℝ) 1, ℂ) :=
    ⟨fun t ↦ (t.1 : ℂ) * (1 - (t.1 : ℂ)),
      (Complex.continuous_ofReal.comp continuous_subtype_val).mul
        (continuous_const.sub (Complex.continuous_ofReal.comp continuous_subtype_val))⟩
  have hu_ne : u ≠ 0 := by
    intro h0
    have hval := congrArg (fun f : C(Set.Icc (0 : ℝ) 1, ℂ) ↦ f ⟨1 / 2, by norm_num⟩) h0
    dsimp [u] at hval
    norm_num at hval
  have hsol : IsVFIESolutionIcc 0 1 hab.le (fun _ _ ↦ 0) (fun _ _ ↦ 0) hk₁ hk₂ u u := by
    rw [isVFIESolutionIcc_def]
    ext t
    simp only [ContinuousMap.sub_apply, volterraOpIcc_apply, fredholmOpIcc_apply, zero_mul,
      intervalIntegral.integral_zero, sub_zero]
  have huL : IsMemLAlpha 0 1 1 (Real.pi / 2) uℂ := by
    rw [isMemLAlpha_iff]
    refine ⟨hα0, le_rfl, hd0, hdπ, ?_, ?_⟩
    · exact ((by fun_prop : Differentiable ℂ uℂ).differentiableOn)
    · obtain ⟨R, hR⟩ :=
        (Sinc.isBounded_seDomain hab hd0 (by linarith [Real.pi_pos])).subset_closedBall 0
      refine ⟨(2 * max R 0 + 1) ^ 2, fun z hz ↦ ?_⟩
      have hz_norm : ‖z‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp (hR hz)).trans (le_max_left _ _)
      have h1z_norm : ‖(1 : ℂ) - z‖ ≤ max R 0 + 1 :=
        (norm_sub_le (1 : ℂ) z).trans (by norm_num; linarith)
      have hsum_le : ‖z - (0 : ℂ)‖ + ‖(1 : ℂ) - z‖ ≤ 2 * max R 0 + 1 := by
        rw [sub_zero]; linarith
      have hsum_ge : 1 ≤ ‖z - (0 : ℂ)‖ + ‖(1 : ℂ) - z‖ := by
        calc (1 : ℝ) = ‖(1 : ℂ)‖ := by norm_num
          _ = ‖(z - (0 : ℂ)) + ((1 : ℂ) - z)‖ := by ring_nf
          _ ≤ ‖z - (0 : ℂ)‖ + ‖(1 : ℂ) - z‖ := norm_add_le _ _
      have hmem := (Sinc.mem_seDomain_iff hab hd0 (by linarith [Real.pi_pos])).mp hz
      have h1z_ne : ‖(1 : ℂ) - z‖ ≠ 0 :=
        norm_ne_zero_iff.mpr (sub_ne_zero.mpr hmem.2.1.symm)
      have hsum_ne : ‖z - (0 : ℂ)‖ + ‖(1 : ℂ) - z‖ ≠ 0 := by linarith
      have hrat : ‖(z - (0 : ℂ)) / ((1 : ℂ) - z)‖ ^ (1 : ℝ) /
          (1 + ‖(z - (0 : ℂ)) / ((1 : ℂ) - z)‖) ^ (2 * (1 : ℝ)) =
          ‖z‖ * ‖(1 : ℂ) - z‖ / (‖z - (0 : ℂ)‖ + ‖(1 : ℂ) - z‖) ^ 2 := by
        rw [Real.rpow_one, show (2 : ℝ) * 1 = 2 by norm_num, Real.rpow_two, norm_div, sub_zero]
        field_simp [h1z_ne, hsum_ne]
        ring
      dsimp [uℂ]
      rw [mul_div_assoc, hrat, norm_mul]
      have hdiv_ge :
          1 ≤ (2 * max R 0 + 1) ^ 2 / (‖z - (0 : ℂ)‖ + ‖(1 : ℂ) - z‖) ^ 2 := by
        rw [one_le_div (by positivity)]
        exact pow_le_pow_left₀ (by positivity) hsum_le 2
      calc ‖z‖ * ‖(1 : ℂ) - z‖
          ≤ ((2 * max R 0 + 1) ^ 2 / (‖z - (0 : ℂ)‖ + ‖(1 : ℂ) - z‖) ^ 2) *
              (‖z‖ * ‖(1 : ℂ) - z‖) := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hdiv_ge (by positivity)
        _ = (2 * max R 0 + 1) ^ 2 *
              (‖z‖ * ‖(1 : ℂ) - z‖ / (‖z - (0 : ℂ)‖ + ‖(1 : ℂ) - z‖) ^ 2) := by ring
  have hu_eq : ∀ t (ht : t ∈ Set.Ioo (0 : ℝ) 1),
      u ⟨t, ht.1.le, ht.2.le⟩ = uℂ (t : ℂ) := fun _ _ ↦ rfl
  have hL0 : ∃ L : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ N : ℕ, 1 ≤ N →
      let h := seStepSize (Real.pi / 2) 1 N
      ∀ j : Finset.Icc (-(N : ℤ)) N,
        DifferentiableOn ℂ (fun z : ℂ ↦ (0 : ℂ) * shamlooComplexBasis 0 1 N h j z *
          ((z - ((0 : ℝ) : ℂ)) * (((1 : ℝ) : ℂ) - z) / (((1 : ℝ) : ℂ) - ((0 : ℝ) : ℂ))))
          (Sinc.seDomain 0 1 (Real.pi / 2)) ∧
        ∀ z ∈ Sinc.seDomain 0 1 (Real.pi / 2),
          ‖(0 : ℂ) * shamlooComplexBasis 0 1 N h j z *
            ((z - ((0 : ℝ) : ℂ)) * (((1 : ℝ) : ℂ) - z) / (((1 : ℝ) : ℂ) - ((0 : ℝ) : ℂ)))‖ ≤
          L * ‖(z - ((0 : ℝ) : ℂ)) / (((1 : ℝ) : ℂ) - z)‖ ^ (1 : ℝ) /
            (1 + ‖(z - ((0 : ℝ) : ℂ)) / (((1 : ℝ) : ℂ) - z)‖) ^ (2 * (1 : ℝ)) :=
    ⟨0, fun _ _ _ _ _ ↦ ⟨(differentiableOn_const 0).congr fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩⟩
  refine ⟨hk₁, hk₂, u, u, hu_ne, hsol, huL, hu_eq,
    shamloo_error_le hab hα0 hd0 hdπ hk₁ hk₂ hsol huL hu_eq hL0 hL0⟩

end Papers.arxiv_2503_11569
