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

public import Papers.arxiv_2503_11569.SincProjectors
public import Papers.arxiv_2503_11569.SincPullbacks
public import Papers.arxiv_2503_11569.StripRiemannSurface

/-!
# Generalized SE/DE-Sinc Function-Approximation Error Bounds and Remark 2.1

This module formalizes Theorems 2.1 and 2.2 (`thm:SE-Sinc-general`, `thm:DE-Sinc-general`) and
Remark 2.1 from Section 2.1 of `VolterraFredholm.tex` (`arXiv:2503.11569v3`).

## Main declarations

* `Papers.arxiv_2503_11569.norm_sub_projSECLM_le`: Theorem 2.1 uniform SE-Sinc approximation
  bound $\|f - \mathcal{P}_N^{\mathrm{SE}} f\|_{C([a,b])} \le
  C \sqrt{N} e^{-\sqrt{\pi d \alpha N}}$.
* `Papers.arxiv_2503_11569.norm_sub_projDECLM_le`: Theorem 2.2 uniform DE-Sinc approximation
  bound $\|F|_{[a,b]} - \mathcal{P}_N^{\mathrm{DE}} (F|_{[a,b]})\|_{C([a,b])} \le
  C e^{-\pi d N / \log(2 d N / \alpha)}$ on `StripClosure d`.
* `Papers.arxiv_2503_11569.remark2_1_boundary_mismatch`: Remark 2.1 exactness of `projSECLM` on
  `f ≡ 1` versus $O(1)$ midpoint error of the uncorrected Shamloo linear combination.

## Source correspondence

`VolterraFredholm.tex` (`arXiv:2503.11569v3`):
* `\label{thm:SE-Sinc-general}` (Section 2.1, lines 436–450): `norm_sub_projSECLM_le`.
* `\label{thm:DE-Sinc-general}` (Section 2.1, lines 451–465): `norm_sub_projDECLM_le`.
* Remark 2.1 (Section 2.1, lines 467–482): `remark2_1_boundary_mismatch`.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2503_11569

private lemma abs_le_abs_sinh_approx (u : ℝ) : |u| ≤ |Real.sinh u| := by
  have hpos : ∀ t : ℝ, 0 ≤ t → t ≤ Real.sinh t := fun t ht ↦ by
    have hs' : ∀ x : ℝ, HasDerivAt (fun r : ℝ ↦ Real.sinh r - r) (Real.cosh x - 1) x :=
      fun x ↦ (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
    have hmono := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) (by fun_prop)
      (fun x _ ↦ (hs' x).differentiableAt.differentiableWithinAt) fun x _ ↦ by
        rw [(hs' x).deriv]; linarith [Real.one_le_cosh x]
    simpa using hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hu)]; exact hpos u hu
  · have hs := hpos (-u) (neg_nonneg.mpr hu)
    rw [Real.sinh_neg] at hs
    rw [abs_of_nonpos hu, abs_of_nonpos (Real.sinh_nonpos_iff.mpr hu)]
    linarith

private lemma norm_sub_genSincProj_Ioo_strip_le {a b : ℝ} (hab : a < b) {ψ ψInv : ℝ → ℝ}
    (hψ_cont : Continuous ψ) (hψ_mem : ∀ x : ℝ, ψ x ∈ Set.Ioo a b)
    (hright : ∀ t ∈ Set.Ioo a b, ψ (ψInv t) = t) (hleft : ∀ x : ℝ, ψInv (ψ x) = x)
    (hlim_a : Tendsto ψInv (𝓝[>] a) atBot) (hlim_b : Tendsto ψInv (𝓝[<] b) atTop)
    {N : ℕ} {h : ℝ} (hh : 0 < h) (f_icc : C(Set.Icc a b, ℂ)) {g_real : ℝ → ℂ}
    (hg_eq : ∀ u : ℝ,
      g_real u = f_icc ⟨ψ u, (hψ_mem u).1.le, (hψ_mem u).2.le⟩ -
        f_icc ⟨a, le_rfl, hab.le⟩ * Sinc.complexEndptWeightLeft a b (ψ u : ℂ) -
        f_icc ⟨b, hab.le, le_rfl⟩ * Sinc.complexEndptWeightRight a b (ψ u : ℂ))
    {t : ℝ} (ht : t ∈ Set.Ioo a b)
    {C_leb : ℝ} (hleb : ∑ j ∈ Finset.Icc (-(N : ℤ)) N, |Sinc.basis j h (ψInv t)| ≤
      C_leb * Real.log (N + 1)) :
    ‖f_icc ⟨t, ht.1.le, ht.2.le⟩ -
        Sinc.genSincProjectorCLM ℂ hab hψ_cont hψ_mem hright hleft hlim_a hlim_b N hh f_icc
          ⟨t, ht.1.le, ht.2.le⟩‖ ≤
      ‖g_real (ψInv t) -
          ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
            g_real ((j : ℝ) * h) * (Sinc.basis j h (ψInv t) : ℂ)‖ +
        (1 + C_leb * Real.log (N + 1)) *
          (‖f_icc ⟨a, le_rfl, hab.le⟩ -
              f_icc ⟨ψ (-(N : ℝ) * h), (hψ_mem _).1.le, (hψ_mem _).2.le⟩‖ +
            ‖f_icc ⟨b, hab.le, le_rfl⟩ -
              f_icc ⟨ψ ((N : ℝ) * h), (hψ_mem _).1.le, (hψ_mem _).2.le⟩‖) := by
  rw [Sinc.genSincProjectorCLM_apply_Ioo _ _ _ _ _ _ _ _ _ _ _ ht]
  set x : ℝ := ψInv t
  set fL : ℂ := f_icc ⟨a, le_rfl, hab.le⟩
  set fR : ℂ := f_icc ⟨b, hab.le, le_rfl⟩
  set pL : ℂ := f_icc ⟨ψ (-(N : ℝ) * h), (hψ_mem _).1.le, (hψ_mem _).2.le⟩
  set pR : ℂ := f_icc ⟨ψ ((N : ℝ) * h), (hψ_mem _).1.le, (hψ_mem _).2.le⟩
  set ft : ℂ := f_icc ⟨t, ht.1.le, ht.2.le⟩
  set fj : ℤ → ℂ := fun j ↦ f_icc ⟨ψ ((j : ℝ) * h), (hψ_mem _).1.le, (hψ_mem _).2.le⟩
  have hid : ft - (pL * (((b - t) / (b - a) : ℝ) : ℂ) + pR * (((t - a) / (b - a) : ℝ) : ℂ) +
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        (fj j - pL * (((b - ψ ((j : ℝ) * h)) / (b - a) : ℝ) : ℂ) -
          pR * (((ψ ((j : ℝ) * h) - a) / (b - a) : ℝ) : ℂ)) * (Sinc.basis j h x : ℂ)) =
      (g_real x -
          ∑ j ∈ Finset.Icc (-(N : ℤ)) N, g_real ((j : ℝ) * h) * (Sinc.basis j h x : ℂ)) +
        (fL - pL) * ((((b - t) / (b - a) : ℝ) : ℂ) - ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
          (((b - ψ ((j : ℝ) * h)) / (b - a) : ℝ) : ℂ) * (Sinc.basis j h x : ℂ)) +
        (fR - pR) * ((((t - a) / (b - a) : ℝ) : ℂ) - ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
          (((ψ ((j : ℝ) * h) - a) / (b - a) : ℝ) : ℂ) * (Sinc.basis j h x : ℂ)) := by
    have hsum_g : ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        g_real ((j : ℝ) * h) * (Sinc.basis j h x : ℂ) =
        ∑ j ∈ Finset.Icc (-(N : ℤ)) N, fj j * (Sinc.basis j h x : ℂ) -
        fL * ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
          (((b - ψ ((j : ℝ) * h)) / (b - a) : ℝ) : ℂ) * (Sinc.basis j h x : ℂ) -
        fR * ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
          (((ψ ((j : ℝ) * h) - a) / (b - a) : ℝ) : ℂ) * (Sinc.basis j h x : ℂ) := by
      simp only [hg_eq, fj, fL, fR, Sinc.complexEndptWeightLeft_ofReal,
        Sinc.complexEndptWeightRight_ofReal, Sinc.endptWeightLeft_def, Sinc.endptWeightRight_def,
        sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
    have hsum_lin : ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        (fj j - pL * (((b - ψ ((j : ℝ) * h)) / (b - a) : ℝ) : ℂ) -
          pR * (((ψ ((j : ℝ) * h) - a) / (b - a) : ℝ) : ℂ)) * (Sinc.basis j h x : ℂ) =
        ∑ j ∈ Finset.Icc (-(N : ℤ)) N, fj j * (Sinc.basis j h x : ℂ) -
        pL * ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
          (((b - ψ ((j : ℝ) * h)) / (b - a) : ℝ) : ℂ) * (Sinc.basis j h x : ℂ) -
        pR * ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
          (((ψ ((j : ℝ) * h) - a) / (b - a) : ℝ) : ℂ) * (Sinc.basis j h x : ℂ) := by
      simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
    rw [hsum_g, hsum_lin, hg_eq x,
      show (⟨ψ x, (hψ_mem x).1.le, (hψ_mem x).2.le⟩ : Set.Icc a b) = ⟨t, ht.1.le, ht.2.le⟩ from
        Subtype.ext (hright t ht),
      show ψ x = t from hright t ht,
      Sinc.complexEndptWeightLeft_ofReal, Sinc.complexEndptWeightRight_ofReal,
      Sinc.endptWeightLeft_def, Sinc.endptWeightRight_def]
    dsimp [ft, fL, fR]
    ring
  refine (congrArg norm hid).trans_le ?_
  have hw_bd : ∀ w : ℝ → ℝ,
      w t ∈ Set.Icc 0 1 → (∀ j : ℤ, w (ψ ((j : ℝ) * h)) ∈ Set.Icc 0 1) →
      ‖((w t : ℝ) : ℂ) - ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        ((w (ψ ((j : ℝ) * h)) : ℝ) : ℂ) * (Sinc.basis j h x : ℂ)‖ ≤
        1 + C_leb * Real.log (N + 1) := fun w hwt hwj ↦ by
    have hsum : ‖∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        ((w (ψ ((j : ℝ) * h)) : ℝ) : ℂ) * (Sinc.basis j h x : ℂ)‖ ≤ C_leb * Real.log (N + 1) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans hleb)
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (hwj j).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hwj j).2
    refine (norm_sub_le _ _).trans (add_le_add ?_ hsum)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hwt.1]; exact hwt.2
  have hwa := hw_bd (Sinc.endptWeightLeft a b)
    (Sinc.endptWeightLeft_mem_Icc hab ⟨ht.1.le, ht.2.le⟩)
    fun j ↦ Sinc.endptWeightLeft_mem_Icc hab ⟨(hψ_mem _).1.le, (hψ_mem _).2.le⟩
  have hwb := hw_bd (Sinc.endptWeightRight a b)
    (Sinc.endptWeightRight_mem_Icc hab ⟨ht.1.le, ht.2.le⟩)
    fun j ↦ Sinc.endptWeightRight_mem_Icc hab ⟨(hψ_mem _).1.le, (hψ_mem _).2.le⟩
  simp only [Sinc.endptWeightLeft_def, Sinc.endptWeightRight_def] at hwa hwb
  set wL : ℂ := (((b - t) / (b - a) : ℝ) : ℂ) - ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
    (((b - ψ ((j : ℝ) * h)) / (b - a) : ℝ) : ℂ) * (Sinc.basis j h x : ℂ)
  set wR : ℂ := (((t - a) / (b - a) : ℝ) : ℂ) - ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
    (((ψ ((j : ℝ) * h) - a) / (b - a) : ℝ) : ℂ) * (Sinc.basis j h x : ℂ)
  have h1 := norm_add_le
    ((g_real x -
        ∑ j ∈ Finset.Icc (-(N : ℤ)) N, g_real ((j : ℝ) * h) * (Sinc.basis j h x : ℂ)) +
      (fL - pL) * wL)
    ((fR - pR) * wR)
  have h2 := norm_add_le
    (g_real x -
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N, g_real ((j : ℝ) * h) * (Sinc.basis j h x : ℂ))
    ((fL - pL) * wL)
  rw [norm_mul] at h1 h2
  have hbL := mul_le_mul_of_nonneg_left hwa (norm_nonneg (fL - pL))
  have hbR := mul_le_mul_of_nonneg_left hwb (norm_nonneg (fR - pR))
  change _ ≤ _ at hbL hbR
  linarith

private lemma norm_sub_genSincProj_Ioo_le {a b : ℝ} (hab : a < b) {ψ ψInv : ℝ → ℝ}
    (hψ_cont : Continuous ψ) (hψ_mem : ∀ x : ℝ, ψ x ∈ Set.Ioo a b)
    (hright : ∀ t ∈ Set.Ioo a b, ψ (ψInv t) = t) (hleft : ∀ x : ℝ, ψInv (ψ x) = x)
    (hlim_a : Tendsto ψInv (𝓝[>] a) atBot) (hlim_b : Tendsto ψInv (𝓝[<] b) atTop)
    {N : ℕ} {h : ℝ} (hh : 0 < h) {f : ℂ → ℂ} (f_icc : C(Set.Icc a b, ℂ))
    (hf_eq : ∀ s : Set.Icc a b, f_icc s = f (s : ℝ)) {t : ℝ} (ht : t ∈ Set.Ioo a b)
    {C_leb : ℝ} (hleb : ∑ j ∈ Finset.Icc (-(N : ℤ)) N, |Sinc.basis j h (ψInv t)| ≤
      C_leb * Real.log (N + 1)) :
    let g₀ : ℂ → ℂ := fun z ↦
      f z - f a * Sinc.complexEndptWeightLeft a b z - f b * Sinc.complexEndptWeightRight a b z
    ‖f_icc ⟨t, ht.1.le, ht.2.le⟩ -
        Sinc.genSincProjectorCLM ℂ hab hψ_cont hψ_mem hright hleft hlim_a hlim_b N hh f_icc
          ⟨t, ht.1.le, ht.2.le⟩‖ ≤
      ‖g₀ (ψ (ψInv t) : ℂ) -
          ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
            g₀ (ψ ((j : ℝ) * h) : ℂ) * (Sinc.basis j h (ψInv t) : ℂ)‖ +
        (1 + C_leb * Real.log (N + 1)) *
          (‖f a - f (ψ (-(N : ℝ) * h) : ℂ)‖ + ‖f b - f (ψ ((N : ℝ) * h) : ℂ)‖) := by
  intro g₀
  have hmain := norm_sub_genSincProj_Ioo_strip_le hab hψ_cont hψ_mem hright hleft hlim_a hlim_b hh
    f_icc (g_real := fun u ↦ g₀ (ψ u : ℂ)) (fun u ↦ by simp [g₀, hf_eq]) ht hleb
  simpa only [hf_eq] using hmain

private lemma boundarySub_rpow_val_le {a b α C_f B k : ℝ} (hab : a < b) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hCf : 0 ≤ C_f) (hB : 0 ≤ B) (hk0 : 0 ≤ k) (hk1 : k ≤ 1)
    {val valL valR z : ℂ}
    (hzL : ‖z - a‖ ≤ B * k → ‖val - valL‖ ≤ C_f * ‖z - a‖ ^ α)
    (hzR : ‖(b : ℂ) - z‖ ≤ B * k → ‖valR - val‖ ≤ C_f * ‖(b : ℂ) - z‖ ^ α) :
    let gVal : ℂ :=
      val - valL * Sinc.complexEndptWeightLeft a b z - valR * Sinc.complexEndptWeightRight a b z
    (‖z - a‖ ≤ B * k →
      ‖gVal‖ ≤ (C_f * B ^ α + ‖valR - valL‖ * B / (b - a)) * k ^ α) ∧
    (‖(b : ℂ) - z‖ ≤ B * k →
      ‖gVal‖ ≤ (C_f * B ^ α + ‖valR - valL‖ * B / (b - a)) * k ^ α) := by
  intro gVal
  have hba : 0 < b - a := sub_pos.mpr hab
  have hk_le : k ≤ k ^ α := by
    rcases hk0.eq_or_lt with rfl | hk_pos
    · simp [hα0.ne']
    · simpa using Real.rpow_le_rpow_of_exponent_ge hk_pos hk1 hα1
  have hnorm_ba : ‖(b : ℂ) - a‖ = b - a := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hba.le]
  refine ⟨fun hL ↦ ?_, fun hR ↦ ?_⟩
  · have hg : gVal = (val - valL) - (valR - valL) * Sinc.complexEndptWeightRight a b z := by
      have hwa : Sinc.complexEndptWeightLeft a b z = 1 - Sinc.complexEndptWeightRight a b z :=
        eq_sub_of_add_eq (Sinc.complexEndptWeightLeft_add_right hab z)
      dsimp [gVal]; rw [hwa]; ring
    have hwR : ‖Sinc.complexEndptWeightRight a b z‖ = ‖z - a‖ / (b - a) := by
      rw [Sinc.complexEndptWeightRight_def, norm_div, hnorm_ba]
    have hp1 : ‖val - valL‖ ≤ C_f * B ^ α * k ^ α :=
      (hzL hL).trans ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hL hα0.le) hCf).trans_eq
        (by rw [Real.mul_rpow hB hk0]; ring))
    have hp2 : ‖(valR - valL) * Sinc.complexEndptWeightRight a b z‖ ≤
        (‖valR - valL‖ * B / (b - a)) * k ^ α := by
      rw [norm_mul, hwR]
      calc ‖valR - valL‖ * (‖z - a‖ / (b - a))
          ≤ ‖valR - valL‖ * ((B * k) / (b - a)) := by gcongr
        _ = (‖valR - valL‖ * B / (b - a)) * k := by ring
        _ ≤ (‖valR - valL‖ * B / (b - a)) * k ^ α := by gcongr
    rw [hg]; exact (norm_sub_le _ _).trans ((add_le_add hp1 hp2).trans_eq (by ring))
  · have hg : gVal = -(valR - val) + (valR - valL) * Sinc.complexEndptWeightLeft a b z := by
      have hwb : Sinc.complexEndptWeightRight a b z = 1 - Sinc.complexEndptWeightLeft a b z :=
        eq_sub_of_add_eq' (Sinc.complexEndptWeightLeft_add_right hab z)
      dsimp [gVal]; rw [hwb]; ring
    have hwL : ‖Sinc.complexEndptWeightLeft a b z‖ = ‖(b : ℂ) - z‖ / (b - a) := by
      rw [Sinc.complexEndptWeightLeft_def, norm_div, hnorm_ba]
    have hp1 : ‖-(valR - val)‖ ≤ C_f * B ^ α * k ^ α := by
      rw [norm_neg]
      exact (hzR hR).trans ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hR hα0.le) hCf).trans_eq
        (by rw [Real.mul_rpow hB hk0]; ring))
    have hp2 : ‖(valR - valL) * Sinc.complexEndptWeightLeft a b z‖ ≤
        (‖valR - valL‖ * B / (b - a)) * k ^ α := by
      rw [norm_mul, hwL]
      calc ‖valR - valL‖ * (‖(b : ℂ) - z‖ / (b - a))
          ≤ ‖valR - valL‖ * ((B * k) / (b - a)) := by gcongr
        _ = (‖valR - valL‖ * B / (b - a)) * k := by ring
        _ ≤ (‖valR - valL‖ * B / (b - a)) * k ^ α := by gcongr
    rw [hg]; exact (norm_add_le _ _).trans ((add_le_add hp1 hp2).trans_eq (by ring))

private lemma boundarySub_rpow_le {a b α C_f B k : ℝ} {f : ℂ → ℂ} (hab : a < b) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hCf : 0 ≤ C_f) (hB : 0 ≤ B) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) {z : ℂ}
    (hzL : ‖z - a‖ ≤ B * k → ‖f z - f a‖ ≤ C_f * ‖z - a‖ ^ α)
    (hzR : ‖(b : ℂ) - z‖ ≤ B * k → ‖f b - f z‖ ≤ C_f * ‖(b : ℂ) - z‖ ^ α) :
    let g₀ : ℂ → ℂ := fun w ↦
      f w - f a * Sinc.complexEndptWeightLeft a b w - f b * Sinc.complexEndptWeightRight a b w
    (‖z - a‖ ≤ B * k →
      ‖g₀ z‖ ≤ (C_f * B ^ α + ‖f b - f a‖ * B / (b - a)) * k ^ α) ∧
    (‖(b : ℂ) - z‖ ≤ B * k →
      ‖g₀ z‖ ≤ (C_f * B ^ α + ‖f b - f a‖ * B / (b - a)) * k ^ α) :=
  boundarySub_rpow_val_le hab hα0 hα1 hCf hB hk0 hk1 hzL hzR

/-- Uniform SE-Sinc generalized projection error bound
$\|f - \mathcal{P}_N^{\mathrm{SE}} f\|_{C([a,b])} \le C \sqrt{N} e^{-\sqrt{\pi d \alpha N}}$
for $f \in \mathbf{M}_\alpha(\psi^{\mathrm{SE}}(\mathcal{D}_d))$ with $0 < \alpha \le 1$,
$0 < d < \pi$, and $h = \sqrt{\pi d / (\alpha N)}$. -/
theorem norm_sub_projSECLM_le {a b α d : ℝ} (hab : a < b) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hd0 : 0 < d) (hdπ : d < Real.pi) {f : ℂ → ℂ}
    (hf : IsMemMAlpha a b α (Sinc.seDomain a b d) f) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      let h := seStepSize d α N
      ∀ hh : 0 < h,
        ‖restrictClosedDomainToIcc (isAdmissibleStripImageDomain_seDomain hab hd0 hdπ)
            hf.isMemHC -
          projSECLM hab N hh
            (restrictClosedDomainToIcc (isAdmissibleStripImageDomain_seDomain hab hd0 hdπ)
              hf.isMemHC)‖ ≤
          C * Real.sqrt N * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by
  have hD := isAdmissibleStripImageDomain_seDomain hab hd0 hdπ
  obtain ⟨hf_hc, C_f, hCf, hbd⟩ := (isMemMAlpha_iff_closure hα0.le).mp hf
  obtain ⟨C_leb, hCleb, hleb⟩ := Sinc.exists_sum_abs_basis_le_log
  have hcos : 0 < Real.cos (d / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hba : 0 < b - a := sub_pos.mpr hab
  set B : ℝ := (b - a) / Real.cos (d / 2)
  have hB : 0 < B := div_pos hba hcos
  set K_se : ℝ := C_f * B ^ α + ‖f b - f a‖ * B / (b - a)
  have hKse : 0 ≤ K_se := by positivity
  let g₀ : ℂ → ℂ := fun z ↦
    f z - f a * Sinc.complexEndptWeightLeft a b z - f b * Sinc.complexEndptWeightRight a b z
  let g : ℂ → ℂ := fun ζ ↦ g₀ (Sinc.seTransform a b ζ)
  have hg_diff : DifferentiableOn ℂ g (Quadrature.openStrip d) :=
    ((hf_hc.differentiableOn.comp (Sinc.differentiableOn_seTransform a b hd0 hdπ)
        fun ζ hζ ↦ by rw [Sinc.seDomain_def]; exact Set.mem_image_of_mem _ hζ).sub
      ((differentiableOn_const _).mul
        ((Sinc.differentiable_complexEndptWeightLeft a b).comp_differentiableOn
          (Sinc.differentiableOn_seTransform a b hd0 hdπ)))).sub
      ((differentiableOn_const _).mul
        ((Sinc.differentiable_complexEndptWeightRight a b).comp_differentiableOn
          (Sinc.differentiableOn_seTransform a b hd0 hdπ)))
  have hg_bd : ∀ ζ ∈ Quadrature.openStrip d, ‖g ζ‖ ≤ K_se * Real.exp (-α * |ζ.re|) := fun ζ hζ ↦ by
    have hζ_cl := Quadrature.openStrip_subset_closedStrip d hζ
    have hz_cl := Sinc.seTransform_mapsTo_closure a b hd0 hdπ hζ_cl
    have hdecay := boundarySub_rpow_le (f := f) (k := Real.exp (-|ζ.re|)) hab hα0 hα1 hCf hB.le
      (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith [abs_nonneg ζ.re]))
      (fun _ ↦ (hbd _ hz_cl).1) (fun _ ↦ (hbd _ hz_cl).2)
    rw [← Real.exp_mul, show -|ζ.re| * α = -α * |ζ.re| by ring] at hdecay
    rcases le_total ζ.re 0 with hre | hre
    · refine hdecay.1 ?_
      have h1 := Sinc.norm_seTransform_sub_left_le hab hd0 hdπ hζ_cl
      rwa [min_eq_right (Real.exp_le_one_iff.mpr hre),
        show ζ.re = -|ζ.re| by rw [abs_of_nonpos hre]; ring] at h1
    · refine hdecay.2 ?_
      have h1 := Sinc.norm_right_sub_seTransform_le hab hd0 hdπ hζ_cl
      rwa [min_eq_right (Real.exp_le_one_iff.mpr (by linarith)),
        show -ζ.re = -|ζ.re| by rw [abs_of_nonneg hre]] at h1
  have hg_neg : ∀ ζ ∈ Quadrature.openStrip d, ζ.re ≤ 0 → ‖g ζ‖ ≤ K_se * Real.exp (α * ζ.re) :=
    fun ζ hζ hre ↦ by simpa [abs_of_nonpos hre] using hg_bd ζ hζ
  have hg_pos : ∀ ζ ∈ Quadrature.openStrip d, 0 ≤ ζ.re → ‖g ζ‖ ≤ K_se * Real.exp (-α * ζ.re) :=
    fun ζ hζ hre ↦ by simpa [abs_of_nonneg hre] using hg_bd ζ hζ
  set M : ℝ := 4 * K_se / α
  have hM : ∀ y ∈ Set.Ioo 0 d, Quadrature.stripBoundaryL1 g y ≤ M := fun y hy ↦
    ((Sinc.hasBiExpStripDecay_of_openStrip hg_diff hg_neg hg_pos hy.2).stripBoundaryL1_le
      hy.1.le hα0 hα0).trans_eq (by dsimp [M]; ring)
  set C_tot : ℝ :=
    M / (Real.pi * d) + 2 * K_se / Real.sqrt (Real.pi * d * α) +
      (1 + C_leb * 2 * Real.sqrt 2) * (2 * C_f * B ^ α) + 1
  refine ⟨C_tot, by positivity, fun N hN hh ↦ ?_⟩
  set h := seStepSize d α N
  have hN1 : (1 : ℝ) ≤ Real.sqrt N := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hN)
  obtain ⟨hπdh, hαNh, hinv_h⟩ := seStepIds hd0 hα0 hN
  have hlogN : Real.log ((N : ℝ) + 1) ≤ 2 * Real.sqrt 2 * Real.sqrt N := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < N + 1))
    have h2 : Real.log ((N : ℝ) + 1) = 2 * Real.log (Real.sqrt ((N : ℝ) + 1)) := by
      calc Real.log ((N : ℝ) + 1)
          = Real.log (Real.sqrt ((N : ℝ) + 1) ^ 2) := by rw [Real.sq_sqrt (by positivity)]
        _ = 2 * Real.log (Real.sqrt ((N : ℝ) + 1)) := by rw [Real.log_pow]; norm_num
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h3 : Real.sqrt ((N : ℝ) + 1) ≤ Real.sqrt (2 * (N : ℝ)) :=
      Real.sqrt_le_sqrt (by linarith)
    rw [Real.sqrt_mul zero_le_two] at h3; linarith
  have hend_L : ‖f a - f (Sinc.seReal a b (-(N : ℝ) * h) : ℂ)‖ ≤
      C_f * B ^ α * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by
    have hzcl := hD.mem_closure_of_mem_Icc
      ⟨(Sinc.seReal_mem_Ioo hab (-(N : ℝ) * h)).1.le,
        (Sinc.seReal_mem_Ioo hab (-(N : ℝ) * h)).2.le⟩
    have hse_L := Sinc.norm_seTransform_sub_left_le hab hd0 hdπ
      (ζ := ((-(N : ℝ) * h : ℝ) : ℂ)) (by simpa [Quadrature.mem_closedStrip_iff] using hd0.le)
    rw [Sinc.seTransform_ofReal, Complex.ofReal_re,
      min_eq_right (Real.exp_le_one_iff.mpr (by nlinarith))] at hse_L
    rw [norm_sub_rev]
    calc ‖f (Sinc.seReal a b (-(N : ℝ) * h) : ℂ) - f a‖
        ≤ C_f * ‖(Sinc.seReal a b (-(N : ℝ) * h) : ℂ) - a‖ ^ α := (hbd _ hzcl).1
      _ ≤ C_f * (B * Real.exp (-(N : ℝ) * h)) ^ α := by gcongr
      _ = C_f * B ^ α * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by
          rw [Real.mul_rpow hB.le (Real.exp_pos _).le, ← Real.exp_mul,
            show -(N : ℝ) * h * α = -(α * N * h) by ring, hαNh]; ring
  have hend_R : ‖f b - f (Sinc.seReal a b ((N : ℝ) * h) : ℂ)‖ ≤
      C_f * B ^ α * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by
    have hzcl := hD.mem_closure_of_mem_Icc
      ⟨(Sinc.seReal_mem_Ioo hab ((N : ℝ) * h)).1.le,
        (Sinc.seReal_mem_Ioo hab ((N : ℝ) * h)).2.le⟩
    have hse_R := Sinc.norm_right_sub_seTransform_le hab hd0 hdπ
      (ζ := (((N : ℝ) * h : ℝ) : ℂ)) (by simpa [Quadrature.mem_closedStrip_iff] using hd0.le)
    rw [Sinc.seTransform_ofReal, Complex.ofReal_re,
      min_eq_right (Real.exp_le_one_iff.mpr (by nlinarith))] at hse_R
    calc ‖f b - f (Sinc.seReal a b ((N : ℝ) * h) : ℂ)‖
        ≤ C_f * ‖(b : ℂ) - (Sinc.seReal a b ((N : ℝ) * h) : ℂ)‖ ^ α := (hbd _ hzcl).2
      _ ≤ C_f * (B * Real.exp (-((N : ℝ) * h))) ^ α := by gcongr
      _ = C_f * B ^ α * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by
          rw [Real.mul_rpow hB.le (Real.exp_pos _).le, ← Real.exp_mul,
            show -((N : ℝ) * h) * α = -(α * N * h) by ring, hαNh]; ring
  have hCf_le : C_f * B ^ α ≤ C_tot * Real.sqrt N := by
    have hpos1 : 0 ≤ 1 + C_leb * 2 * Real.sqrt 2 := by positivity
    have h2 : C_f * B ^ α ≤ (1 + C_leb * 2 * Real.sqrt 2) * (2 * C_f * B ^ α) := by
      have h1 : 1 ≤ (1 + C_leb * 2 * Real.sqrt 2) * 2 := by
        have : 0 ≤ C_leb * 2 * Real.sqrt 2 := by positivity
        linarith
      calc C_f * B ^ α
          ≤ ((1 + C_leb * 2 * Real.sqrt 2) * 2) * (C_f * B ^ α) :=
            le_mul_of_one_le_left (by positivity) h1
        _ = (1 + C_leb * 2 * Real.sqrt 2) * (2 * C_f * B ^ α) := by ring
    have hle : C_f * B ^ α ≤ C_tot := by
      dsimp [C_tot]
      linarith [div_nonneg (show 0 ≤ M by positivity) (mul_pos Real.pi_pos hd0).le,
        div_nonneg (mul_nonneg zero_le_two hKse) (Real.sqrt_nonneg (Real.pi * d * α))]
    exact hle.trans (le_mul_of_one_le_right (by positivity) hN1)
  rw [ContinuousMap.norm_le _ (by positivity)]
  rintro ⟨t, ht⟩
  rcases eq_or_lt_of_le ht.1 with rfl | hta
  · rw [ContinuousMap.sub_apply, restrictClosedDomainToIcc_apply, projSECLM_apply_left,
      restrictClosedDomainToIcc_apply]
    exact hend_L.trans (mul_le_mul_of_nonneg_right hCf_le (Real.exp_pos _).le)
  rcases eq_or_lt_of_le ht.2 with rfl | htb
  · rw [ContinuousMap.sub_apply, restrictClosedDomainToIcc_apply, projSECLM_apply_right,
      restrictClosedDomainToIcc_apply]
    exact hend_R.trans (mul_le_mul_of_nonneg_right hCf_le (Real.exp_pos _).le)
  have hmain := norm_sub_genSincProj_Ioo_le hab (Sinc.continuous_seReal a b)
    (Sinc.seReal_mem_Ioo hab) (fun _ ht' ↦ Sinc.seReal_seInv hab ht') (Sinc.seInv_seReal hab)
    (Sinc.tendsto_seInv_nhdsGT hab) (Sinc.tendsto_seInv_nhdsLT hab) hh
    (restrictClosedDomainToIcc hD hf_hc) (fun s ↦ restrictClosedDomainToIcc_apply hD hf_hc s)
    ⟨hta, htb⟩ (hleb N hN h hh _)
  rw [ContinuousMap.sub_apply]
  change ‖restrictClosedDomainToIcc hD hf_hc ⟨t, ht⟩ -
      projSECLM hab N hh (restrictClosedDomainToIcc hD hf_hc) ⟨t, ht⟩‖ ≤ _
  rw [projSECLM_def]
  have hcard := Sinc.norm_sub_sum_sinc_cardinal_openStrip_le hd0 hα0 hα0 hKse hh hg_diff
    hg_neg hg_pos hM N (Sinc.seInv a b t)
  have hg_real : ∀ x : ℝ, g (x : ℂ) = g₀ (Sinc.seReal a b x : ℂ) := fun x ↦ by
    dsimp [g]; rw [Sinc.seTransform_ofReal]
  have hsum_eq : ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
      g ((j : ℂ) * (h : ℂ)) * (Sinc.basis j h (Sinc.seInv a b t) : ℂ) =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        g₀ (Sinc.seReal a b ((j : ℝ) * h) : ℂ) * (Sinc.basis j h (Sinc.seInv a b t) : ℂ) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [show (j : ℂ) * (h : ℂ) = (((j : ℝ) * h : ℝ) : ℂ) by push_cast; rfl, hg_real]
  rw [hg_real, hsum_eq] at hcard
  have hcard_rew : ‖g₀ (Sinc.seReal a b (Sinc.seInv a b t) : ℂ) -
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        g₀ (Sinc.seReal a b ((j : ℝ) * h) : ℂ) * (Sinc.basis j h (Sinc.seInv a b t) : ℂ)‖ ≤
      (M / (Real.pi * d) + 2 * K_se / Real.sqrt (Real.pi * d * α)) * Real.sqrt N *
        Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by
    have hrat : Real.sqrt (α / (Real.pi * d)) / α = 1 / Real.sqrt (Real.pi * d * α) := by
      rw [div_eq_div_iff hα0.ne' (Real.sqrt_ne_zero'.mpr (by positivity)), one_mul,
        ← Real.sqrt_mul (by positivity),
        show α / (Real.pi * d) * (Real.pi * d * α) = α ^ 2 by
          field_simp [Real.pi_ne_zero, hd0.ne'],
        Real.sqrt_sq hα0.le]
    have hcoeff : (K_se / h) * (Real.exp (-α * N * h) / α + Real.exp (-α * N * h) / α) =
        (2 * K_se / Real.sqrt (Real.pi * d * α)) * Real.sqrt N *
          Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by
      rw [show -α * N * h = -(α * N * h) by ring, hαNh,
        show (K_se / h) * (Real.exp (-Real.sqrt (Real.pi * d * α * N)) / α +
          Real.exp (-Real.sqrt (Real.pi * d * α * N)) / α) =
          2 * K_se * ((1 / h) / α) * Real.exp (-Real.sqrt (Real.pi * d * α * N)) by ring,
        hinv_h, show Real.sqrt (α / (Real.pi * d)) * Real.sqrt N / α =
          (Real.sqrt (α / (Real.pi * d)) / α) * Real.sqrt N by ring, hrat]
      ring
    have ht1 : Real.exp (-Real.pi * d / h) / (Real.pi * d) * M ≤
        (M / (Real.pi * d)) * Real.sqrt N * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by
      rw [show -Real.pi * d / h = -(Real.pi * d / h) by ring, hπdh,
        show Real.exp (-Real.sqrt (Real.pi * d * α * N)) / (Real.pi * d) * M =
          (M / (Real.pi * d)) * 1 * Real.exp (-Real.sqrt (Real.pi * d * α * N)) by ring]
      gcongr
    refine hcard.trans ?_
    rw [hcoeff, add_mul, add_mul]
    exact add_le_add ht1 le_rfl
  have hbd_sum : (1 + C_leb * Real.log ((N : ℝ) + 1)) *
      (‖f a - f (Sinc.seReal a b (-(N : ℝ) * h) : ℂ)‖ +
        ‖f b - f (Sinc.seReal a b ((N : ℝ) * h) : ℂ)‖) ≤
      (1 + C_leb * 2 * Real.sqrt 2) * (2 * C_f * B ^ α) * Real.sqrt N *
        Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by
    have hlog_bd : 1 + C_leb * Real.log ((N : ℝ) + 1) ≤
        (1 + C_leb * 2 * Real.sqrt 2) * Real.sqrt N := by
      have hm := mul_le_mul_of_nonneg_left hlogN hCleb.le
      nlinarith
    have hend_tot : ‖f a - f (Sinc.seReal a b (-(N : ℝ) * h) : ℂ)‖ +
        ‖f b - f (Sinc.seReal a b ((N : ℝ) * h) : ℂ)‖ ≤
        (2 * C_f * B ^ α) * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by linarith
    calc (1 + C_leb * Real.log ((N : ℝ) + 1)) *
          (‖f a - f (Sinc.seReal a b (-(N : ℝ) * h) : ℂ)‖ +
            ‖f b - f (Sinc.seReal a b ((N : ℝ) * h) : ℂ)‖)
        ≤ ((1 + C_leb * 2 * Real.sqrt 2) * Real.sqrt N) *
            ((2 * C_f * B ^ α) * Real.exp (-Real.sqrt (Real.pi * d * α * N))) :=
          mul_le_mul hlog_bd hend_tot (by positivity) (by positivity)
      _ = _ := by ring
  refine hmain.trans ?_
  calc _ ≤ (M / (Real.pi * d) + 2 * K_se / Real.sqrt (Real.pi * d * α) +
            (1 + C_leb * 2 * Real.sqrt 2) * (2 * C_f * B ^ α)) * Real.sqrt N *
          Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by linarith
    _ ≤ C_tot * Real.sqrt N * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by
        have : M / (Real.pi * d) + 2 * K_se / Real.sqrt (Real.pi * d * α) +
            (1 + C_leb * 2 * Real.sqrt 2) * (2 * C_f * B ^ α) ≤ C_tot := by
          dsimp [C_tot]; linarith
        gcongr

/-- Uniform DE-Sinc generalized projection error bound
$\|F|_{[a,b]} - \mathcal{P}_N^{\mathrm{DE}} (F|_{[a,b]})\|_{C([a,b])} \le
C e^{-\pi d N / \log(2 d N / \alpha)}$
for $F \in \mathbf{M}_\alpha(\psi^{\mathrm{DE}}(\mathscr{D}_d))$ (`IsMemDEMAlpha a b α d F`)
on `StripClosure d` with $0 < \alpha \le 1$, $0 < d < \pi / 2$, and
$h = \log(2 d N / \alpha) / N$. -/
theorem norm_sub_projDECLM_le {a b α d : ℝ} (hab : a < b) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hd0 : 0 < d) (hdπ : d < Real.pi / 2) {F : StripClosure d → ℂ}
    (hF : IsMemDEMAlpha a b α d F) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N → 1 < 2 * d * N / α →
      let h := deStepSize d α N
      ∀ hh : 0 < h,
        ‖restrictStripToIcc hab hd0.le hF.isMemStripHC.continuous -
          projDECLM hab N hh
            (restrictStripToIcc hab hd0.le hF.isMemStripHC.continuous)‖ ≤
          C * Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) := by
  let hF_hc := hF.isMemStripHC
  obtain ⟨C_f, hCf, hbd⟩ := hF.exists_nonneg_closedStrip_bound hα0.le hd0 hdπ
  obtain ⟨C_leb, hCleb, hleb⟩ := Sinc.exists_sum_abs_basis_le_log
  obtain ⟨C_d, hCd, hdecay_de⟩ := Sinc.exists_deTransform_strip_decay hd0 hdπ
  obtain ⟨_, M_h, M_n, _, _, hMn0, hcut⟩ := deFiniteCutoffBounds α d hα0 hd0
  have hcos_d : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hdπ⟩
  have hba : 0 < b - a := sub_pos.mpr hab
  set B_d : ℝ := C_d * (b - a)
  have hBd : 0 ≤ B_d := (mul_pos hCd hba).le
  set K_de : ℝ := C_f * B_d ^ α + ‖F .right - F .left‖ * B_d / (b - a)
  have hKde : 0 ≤ K_de := by positivity
  set K_r : ℝ := C_f * (b - a) ^ α + ‖F .right - F .left‖
  have hKr : 0 ≤ K_r := by positivity
  let g : ℂ → ℂ := fun ζ ↦
    stripEval F ζ -
      F .left * Sinc.complexEndptWeightLeft a b (Sinc.deTransform a b ζ) -
      F .right * Sinc.complexEndptWeightRight a b (Sinc.deTransform a b ζ)
  have hg_diff : DifferentiableOn ℂ g (Quadrature.openStrip d) :=
    (hF_hc.differentiableOn.sub
      ((differentiableOn_const _).mul
        ((Sinc.differentiable_complexEndptWeightLeft a b).comp_differentiableOn
          (Sinc.differentiableOn_deTransform a b hd0 hdπ)))).sub
      ((differentiableOn_const _).mul
        ((Sinc.differentiable_complexEndptWeightRight a b).comp_differentiableOn
          (Sinc.differentiableOn_deTransform a b hd0 hdπ)))
  set α_bi : ℝ := Real.pi * α * Real.cos d
  have hαbi : 0 < α_bi := by positivity
  have hg_bd : ∀ ζ ∈ Quadrature.openStrip d,
      ‖g ζ‖ ≤ K_de * Real.exp (-α_bi * |ζ.re|) := fun ζ hζ ↦ by
    have hζ_cl := Quadrature.openStrip_subset_closedStrip d hζ
    obtain ⟨_, _, hl_d, hr_d, _⟩ := hdecay_de hab hζ_cl
    set k : ℝ := Real.exp (-Real.pi * Real.cos d * |Real.sinh ζ.re|)
    have hk_le1 : k ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) hcos_d.le)
        (abs_nonneg _))
    have hdec := boundarySub_rpow_val_le (val := stripEval F ζ) (valL := F .left)
      (valR := F .right) (z := Sinc.deTransform a b ζ) hab hα0 hα1 hCf hBd
      (Real.exp_pos _).le hk_le1 (fun _ ↦ (hbd ζ hζ_cl).1) (fun _ ↦ (hbd ζ hζ_cl).2)
    have hk_le : k ^ α ≤ Real.exp (-α_bi * |ζ.re|) := by
      rw [← Real.exp_mul, Real.exp_le_exp]
      have habs := abs_le_abs_sinh_approx ζ.re
      dsimp [α_bi]; nlinarith [mul_pos Real.pi_pos hcos_d]
    have hg0_le : ‖g ζ‖ ≤ K_de * k ^ α := by
      rcases le_total ζ.re 0 with hre | hre
      · exact hdec.1 (hl_d hre)
      · exact hdec.2 (hr_d hre)
    exact hg0_le.trans (mul_le_mul_of_nonneg_left hk_le hKde)
  have hg_neg : ∀ ζ ∈ Quadrature.openStrip d, ζ.re ≤ 0 →
      ‖g ζ‖ ≤ K_de * Real.exp (α_bi * ζ.re) :=
    fun ζ hζ hre ↦ by simpa [abs_of_nonpos hre] using hg_bd ζ hζ
  have hg_pos : ∀ ζ ∈ Quadrature.openStrip d, 0 ≤ ζ.re →
      ‖g ζ‖ ≤ K_de * Real.exp (-α_bi * ζ.re) :=
    fun ζ hζ hre ↦ by simpa [abs_of_nonneg hre] using hg_bd ζ hζ
  set M : ℝ := 4 * K_de / α_bi
  have hM : ∀ y ∈ Set.Ioo 0 d, Quadrature.stripBoundaryL1 g y ≤ M := fun y hy ↦
    ((Sinc.hasBiExpStripDecay_of_openStrip hg_diff hg_neg hg_pos hy.2).stripBoundaryL1_le
      hy.1.le hαbi hαbi).trans_eq (by dsimp [M]; ring)
  have hg_real_bd : ∀ x : ℝ, ‖g (x : ℂ)‖ ≤
      K_r * Real.exp (-Real.pi * α * |Real.sinh x|) := fun x ↦ by
    have hx_cl : (x : ℂ) ∈ Quadrature.closedStrip d := by
      simpa [Quadrature.mem_closedStrip_iff] using hd0.le
    have hk_le1 : Real.exp (-Real.pi * |Real.sinh x|) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (abs_nonneg _))
    have hdec := boundarySub_rpow_val_le (val := stripEval F (x : ℂ))
      (valL := F .left) (valR := F .right) (z := Sinc.deTransform a b (x : ℂ))
      (k := Real.exp (-Real.pi * |Real.sinh x|))
      hab hα0 hα1 hCf hba.le (Real.exp_pos _).le hk_le1
      (fun _ ↦ (hbd (x : ℂ) hx_cl).1) (fun _ ↦ (hbd (x : ℂ) hx_cl).2)
    rw [mul_div_cancel_right₀ _ hba.ne', ← Real.exp_mul,
      show -Real.pi * |Real.sinh x| * α = -Real.pi * α * |Real.sinh x| by ring] at hdec
    have hnormL : ‖(Sinc.deReal a b x : ℂ) - a‖ = Sinc.deReal a b x - a := by
      rw [← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (sub_pos.mpr (Sinc.deReal_mem_Ioo hab x).1).le]
    have hnormR : ‖(b : ℂ) - (Sinc.deReal a b x : ℂ)‖ = b - Sinc.deReal a b x := by
      rw [← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (sub_pos.mpr (Sinc.deReal_mem_Ioo hab x).2).le]
    rcases le_total x 0 with hx | hx
    · refine hdec.1 ?_
      rw [Sinc.deTransform_ofReal, hnormL]
      exact Sinc.deReal_sub_left_le_of_nonpos hab hx
    · refine hdec.2 ?_
      rw [Sinc.deTransform_ofReal, hnormR]
      exact Sinc.right_sub_deReal_le_of_nonneg hab hx
  set C_tail : ℝ := 2 * K_r * Real.exp (2 * d / α) * Real.exp (Real.pi * α / 2) /
    (Real.pi * α) * M_h
  set C_bdry : ℝ := (1 + 2 * C_leb) * (2 * C_f * (b - a) ^ α * Real.exp (Real.pi * α / 2)) * M_n
  set C_tot : ℝ := M / (Real.pi * d) + C_tail + C_bdry + 1
  refine ⟨C_tot, by positivity, fun N hN hlog hh ↦ ?_⟩
  set h := deStepSize d α N
  let f_icc : C(Set.Icc a b, ℂ) := restrictStripToIcc hab hd0.le hF.isMemStripHC.continuous
  have hf_icc_left : f_icc ⟨a, le_rfl, hab.le⟩ = F .left := by
    rw [restrictStripToIcc_apply, deRealEmbed_left]
  have hf_icc_right : f_icc ⟨b, hab.le, le_rfl⟩ = F .right := by
    rw [restrictStripToIcc_apply, deRealEmbed_right]
  have hf_icc_real : ∀ u : ℝ,
      f_icc ⟨Sinc.deReal a b u, (Sinc.deReal_mem_Ioo hab u).1.le,
        (Sinc.deReal_mem_Ioo hab u).2.le⟩ = stripEval F (u : ℂ) := fun u ↦ by
    have hmem : (u : ℂ) ∈ Quadrature.closedStrip d := by
      simpa [Quadrature.mem_closedStrip_iff] using hd0.le
    rw [restrictStripToIcc_apply, deRealEmbed_Ioo a b d hab hd0.le (Sinc.deReal_mem_Ioo hab u),
      Sinc.deInv_deReal hab, stripEval_of_mem F hmem]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (2 * d * N / α) := Real.log_pos hlog
  obtain ⟨_, hsinh_exp⟩ := deTailExp_le hα0 hd0 hN hlog
  obtain ⟨_, hM_h_le, hM_n_le⟩ := hcut hN hlog
  have hπdh : -Real.pi * d / h = -Real.pi * d * N / Real.log (2 * d * N / α) := by
    dsimp [h]; rw [deStepSize_def]; field_simp [hlog_pos.ne', hNpos.ne']
  have hend_L : ‖F .left - stripEval F ((-(N : ℝ) * h : ℝ) : ℂ)‖ ≤
      C_f * (b - a) ^ α * Real.exp (Real.pi * α / 2) * Real.exp (-Real.pi * d * N) := by
    have hx_cl : ((-(N : ℝ) * h : ℝ) : ℂ) ∈ Quadrature.closedStrip d := by
      simpa [Quadrature.mem_closedStrip_iff] using hd0.le
    have hde_L := Sinc.deReal_sub_left_le_of_nonpos hab (by nlinarith : -(N : ℝ) * h ≤ 0)
    rw [neg_mul, Real.sinh_neg, abs_neg,
      abs_of_nonneg (Real.sinh_nonneg_iff.mpr (by nlinarith))] at hde_L
    have hnormL : ‖Sinc.deTransform a b ((-(N : ℝ) * h : ℝ) : ℂ) - a‖ =
        Sinc.deReal a b (-(N : ℝ) * h) - a := by
      rw [Sinc.deTransform_ofReal, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (sub_pos.mpr (Sinc.deReal_mem_Ioo hab _).1).le]
    rw [norm_sub_rev]
    calc ‖stripEval F ((-(N : ℝ) * h : ℝ) : ℂ) - F .left‖
        ≤ C_f * ‖Sinc.deTransform a b ((-(N : ℝ) * h : ℝ) : ℂ) - a‖ ^ α := (hbd _ hx_cl).1
      _ ≤ C_f * ((b - a) * Real.exp (-Real.pi * |Real.sinh ((N : ℝ) * h)|)) ^ α := by
          rw [hnormL]
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
            (sub_pos.mpr (Sinc.deReal_mem_Ioo hab _).1).le ?_ hα0.le) hCf
          rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr (by positivity)), neg_mul]
          exact hde_L
      _ = C_f * (b - a) ^ α * Real.exp (-Real.pi * α * Real.sinh ((N : ℝ) * h)) := by
          rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr (by positivity)),
            Real.mul_rpow hba.le (Real.exp_pos _).le, ← Real.exp_mul]; ring_nf
      _ ≤ C_f * (b - a) ^ α * (Real.exp (Real.pi * α / 2) * Real.exp (-Real.pi * d * N)) :=
          mul_le_mul_of_nonneg_left hsinh_exp (mul_nonneg hCf (Real.rpow_nonneg hba.le α))
      _ = _ := by ring
  have hend_R : ‖F .right - stripEval F (((N : ℝ) * h : ℝ) : ℂ)‖ ≤
      C_f * (b - a) ^ α * Real.exp (Real.pi * α / 2) * Real.exp (-Real.pi * d * N) := by
    have hx_cl : (((N : ℝ) * h : ℝ) : ℂ) ∈ Quadrature.closedStrip d := by
      simpa [Quadrature.mem_closedStrip_iff] using hd0.le
    have hde_R := Sinc.right_sub_deReal_le_of_nonneg hab (by positivity : 0 ≤ (N : ℝ) * h)
    have hnormR : ‖(b : ℂ) - Sinc.deTransform a b (((N : ℝ) * h : ℝ) : ℂ)‖ =
        b - Sinc.deReal a b ((N : ℝ) * h) := by
      rw [Sinc.deTransform_ofReal, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (sub_pos.mpr (Sinc.deReal_mem_Ioo hab _).2).le]
    calc ‖F .right - stripEval F (((N : ℝ) * h : ℝ) : ℂ)‖
        ≤ C_f * ‖(b : ℂ) - Sinc.deTransform a b (((N : ℝ) * h : ℝ) : ℂ)‖ ^ α := (hbd _ hx_cl).2
      _ ≤ C_f * ((b - a) * Real.exp (-Real.pi * |Real.sinh ((N : ℝ) * h)|)) ^ α := by
          rw [hnormR]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
            (sub_pos.mpr (Sinc.deReal_mem_Ioo hab _).2).le hde_R hα0.le) hCf
      _ = C_f * (b - a) ^ α * Real.exp (-Real.pi * α * Real.sinh ((N : ℝ) * h)) := by
          rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr (by positivity)),
            Real.mul_rpow hba.le (Real.exp_pos _).le, ← Real.exp_mul]; ring_nf
      _ ≤ C_f * (b - a) ^ α * (Real.exp (Real.pi * α / 2) * Real.exp (-Real.pi * d * N)) :=
          mul_le_mul_of_nonneg_left hsinh_exp (mul_nonneg hCf (Real.rpow_nonneg hba.le α))
      _ = _ := by ring
  have hC_bdry_ge : C_f * (b - a) ^ α * Real.exp (Real.pi * α / 2) * Real.exp (-Real.pi * d * N) ≤
      C_tot * Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) := by
    have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hba_nn : 0 ≤ C_f * (b - a) ^ α * Real.exp (Real.pi * α / 2) :=
      mul_nonneg (mul_nonneg hCf (Real.rpow_nonneg hba.le α)) (Real.exp_pos _).le
    have hM_nn : 0 ≤ M := div_nonneg (mul_nonneg (by norm_num) hKde) hαbi.le
    have hCtail_nn : 0 ≤ C_tail := by positivity
    have h1 : 1 ≤ (1 + 2 * C_leb) * 2 := by nlinarith
    have hcbd_ge : C_f * (b - a) ^ α * Real.exp (Real.pi * α / 2) * M_n ≤ C_bdry := by
      have hcb_eq : C_bdry =
          ((1 + 2 * C_leb) * 2) * (C_f * (b - a) ^ α * Real.exp (Real.pi * α / 2) * M_n) := by
        dsimp [C_bdry]; ring
      rw [hcb_eq]
      exact le_mul_of_one_le_left (mul_nonneg hba_nn hMn0.le) h1
    have hctot_ge : C_bdry ≤ C_tot := by
      have hm_nn : 0 ≤ M / (Real.pi * d) := div_nonneg hM_nn (mul_pos Real.pi_pos hd0).le
      dsimp [C_tot]; linarith
    calc C_f * (b - a) ^ α * Real.exp (Real.pi * α / 2) * Real.exp (-Real.pi * d * N)
        ≤ C_f * (b - a) ^ α * Real.exp (Real.pi * α / 2) *
            ((N : ℝ) * Real.exp (-Real.pi * d * N)) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.exp_pos _).le hNge1) hba_nn
      _ ≤ C_f * (b - a) ^ α * Real.exp (Real.pi * α / 2) *
            (M_n * Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α))) :=
          mul_le_mul_of_nonneg_left hM_n_le hba_nn
      _ = (C_f * (b - a) ^ α * Real.exp (Real.pi * α / 2) * M_n) *
            Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) := by ring
      _ ≤ C_bdry * Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) :=
          mul_le_mul_of_nonneg_right hcbd_ge (Real.exp_pos _).le
      _ ≤ C_tot * Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) :=
          mul_le_mul_of_nonneg_right hctot_ge (Real.exp_pos _).le
  change ‖f_icc - projDECLM hab N hh f_icc‖ ≤ _
  rw [ContinuousMap.norm_le _ (by positivity)]
  rintro ⟨t, ht⟩
  rcases eq_or_lt_of_le ht.1 with rfl | hta
  · rw [ContinuousMap.sub_apply, projDECLM_apply_left, hf_icc_left, hf_icc_real]
    exact hend_L.trans hC_bdry_ge
  rcases eq_or_lt_of_le ht.2 with rfl | htb
  · rw [ContinuousMap.sub_apply, projDECLM_apply_right, hf_icc_right, hf_icc_real]
    exact hend_R.trans hC_bdry_ge
  have hmain := norm_sub_genSincProj_Ioo_strip_le hab (Sinc.continuous_deReal a b)
    (Sinc.deReal_mem_Ioo hab) (fun _ ht' ↦ Sinc.deReal_deInv hab ht') (Sinc.deInv_deReal hab)
    (Sinc.tendsto_deInv_nhdsGT hab) (Sinc.tendsto_deInv_nhdsLT hab) hh f_icc
    (g_real := fun u ↦ g (u : ℂ))
    (fun u ↦ by
      dsimp [g]
      rw [hf_icc_real u, hf_icc_left, hf_icc_right, Sinc.deTransform_ofReal])
    ⟨hta, htb⟩ (hleb N hN h hh _)
  rw [hf_icc_left, hf_icc_right, hf_icc_real, hf_icc_real] at hmain
  rw [ContinuousMap.sub_apply]
  change ‖f_icc ⟨t, ht⟩ - projDECLM hab N hh f_icc ⟨t, ht⟩‖ ≤ _
  rw [projDECLM_def]
  set x : ℝ := Sinc.deInv a b t
  have halias := Sinc.norm_sub_tsum_sinc_cardinal_openStrip_le hd0 hαbi hαbi hKde hh hg_diff
    hg_neg hg_pos hM x
  have htsum_eq : ∑' j : ℤ, g ((j : ℂ) * (h : ℂ)) * (Sinc.basis j h x : ℂ) =
      ∑' j : ℤ, g (((j : ℝ) * h : ℝ) : ℂ) * (Sinc.basis j h x : ℂ) :=
    tsum_congr fun j ↦ by
      rw [show (j : ℂ) * (h : ℂ) = (((j : ℝ) * h : ℝ) : ℂ) by push_cast; rfl]
  rw [htsum_eq, hπdh] at halias
  have hsumm : Summable (fun j : ℤ ↦ ‖g (((j : ℝ) * h : ℝ) : ℂ) * (Sinc.basis j h x : ℂ)‖) :=
    (Sinc.summable_sinc_cardinal
      (Sinc.hasBiExpStripDecay_of_openStrip hg_diff hg_neg hg_pos (half_lt_self hd0))
      (half_pos hd0).le hαbi hαbi hh x).norm.congr fun j ↦ by
        rw [show (j : ℂ) * (h : ℂ) = (((j : ℝ) * h : ℝ) : ℂ) by push_cast; rfl]
  have htail_bd : ∀ j : ℤ,
      ‖g (((j : ℝ) * h : ℝ) : ℂ) * (Sinc.basis j h x : ℂ)‖ ≤
        K_r * Real.cosh ((j : ℝ) * h) * Real.exp (-Real.pi * α * |Real.sinh ((j : ℝ) * h)|) :=
    fun j ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_of_le_one_right (norm_nonneg _) (Sinc.abs_basis_le_one _ _ _)).trans ?_
      refine (hg_real_bd _).trans ?_
      have h1 := le_mul_of_one_le_right hKr (Real.one_le_cosh ((j : ℝ) * h))
      exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq (by ring)
  have htrunc : ‖(∑' j : ℤ, g (((j : ℝ) * h : ℝ) : ℂ) * (Sinc.basis j h x : ℂ)) -
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        g (((j : ℝ) * h : ℝ) : ℂ) * (Sinc.basis j h x : ℂ)‖ ≤
      C_tail * Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) :=
    (deCoshSinhTailBound hα0 hd0 hKr hN hlog hsumm htail_bd).trans <| by
      dsimp [C_tail]; rw [mul_assoc _ M_h]
      refine mul_le_mul_of_nonneg_left hM_h_le ?_; positivity
  have htri_g := norm_sub_le_norm_sub_add_norm_sub (g (x : ℂ))
    (∑' j : ℤ, g (((j : ℝ) * h : ℝ) : ℂ) * (Sinc.basis j h x : ℂ))
    (∑ j ∈ Finset.Icc (-(N : ℤ)) N,
      g (((j : ℝ) * h : ℝ) : ℂ) * (Sinc.basis j h x : ℂ))
  have hlog_bd : 1 + C_leb * Real.log ((N : ℝ) + 1) ≤ (1 + 2 * C_leb) * (N : ℝ) := by
    have h1 : Real.log ((N : ℝ) + 1) ≤ (N : ℝ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hNge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h2 : C_leb * Real.log ((N : ℝ) + 1) ≤ C_leb * (N : ℝ) :=
      mul_le_mul_of_nonneg_left h1 hCleb.le
    calc 1 + C_leb * Real.log ((N : ℝ) + 1)
        ≤ (N : ℝ) + C_leb * (N : ℝ) := add_le_add hNge1 h2
      _ ≤ (N : ℝ) + 2 * C_leb * (N : ℝ) := by
          have : C_leb * (N : ℝ) ≤ 2 * C_leb * (N : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          exact add_le_add le_rfl this
      _ = (1 + 2 * C_leb) * (N : ℝ) := by ring
  have hbdry_tot : (1 + C_leb * Real.log ((N : ℝ) + 1)) *
      (‖F .left - stripEval F ((-(N : ℝ) * h : ℝ) : ℂ)‖ +
        ‖F .right - stripEval F (((N : ℝ) * h : ℝ) : ℂ)‖) ≤
      C_bdry * Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) := by
    have hend_tot : ‖F .left - stripEval F ((-(N : ℝ) * h : ℝ) : ℂ)‖ +
        ‖F .right - stripEval F (((N : ℝ) * h : ℝ) : ℂ)‖ ≤
        (2 * C_f * (b - a) ^ α * Real.exp (Real.pi * α / 2)) * Real.exp (-Real.pi * d * N) := by
      linarith
    calc (1 + C_leb * Real.log ((N : ℝ) + 1)) *
          (‖F .left - stripEval F ((-(N : ℝ) * h : ℝ) : ℂ)‖ +
            ‖F .right - stripEval F (((N : ℝ) * h : ℝ) : ℂ)‖)
        ≤ ((1 + 2 * C_leb) * (N : ℝ)) *
            ((2 * C_f * (b - a) ^ α * Real.exp (Real.pi * α / 2)) *
              Real.exp (-Real.pi * d * N)) :=
          mul_le_mul hlog_bd hend_tot (by positivity) (by positivity)
      _ = (1 + 2 * C_leb) * (2 * C_f * (b - a) ^ α * Real.exp (Real.pi * α / 2)) *
            ((N : ℝ) * Real.exp (-Real.pi * d * N)) := by ring
      _ ≤ C_bdry * Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) := by
          dsimp [C_bdry]; rw [mul_assoc _ M_n]
          refine mul_le_mul_of_nonneg_left hM_n_le ?_; positivity
  have halias' : ‖g (x : ℂ) -
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        g (((j : ℝ) * h : ℝ) : ℂ) * (Sinc.basis j h x : ℂ)‖ ≤
      (M / (Real.pi * d) + C_tail) * Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) := by
    have ha_rew : Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) / (Real.pi * d) * M =
        (M / (Real.pi * d)) * Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) := by ring
    rw [ha_rew] at halias
    rw [add_mul]
    exact htri_g.trans (add_le_add halias htrunc)
  refine hmain.trans ?_
  calc _ ≤ (M / (Real.pi * d) + C_tail + C_bdry) *
          Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) :=
        (add_le_add halias' hbdry_tot).trans_eq (add_mul _ _ _).symm
    _ ≤ C_tot * Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) := by
        have : M / (Real.pi * d) + C_tail + C_bdry ≤ C_tot := by dsimp [C_tot]; linarith
        gcongr

/-- Boundary mismatch comparison on $f \equiv 1$ over $[a, b]$: the boundary-corrected
projector `projSECLM` reproduces $f$ identically for every $N \ge 1$ and $h > 0$, whereas the naive
uncorrected Shamloo-type linear combination evaluates to $2$ at the midpoint $t = (a + b)/2$,
incurring an $O(1)$ error equal to $1$ regardless of $N$ and $h$. -/
theorem remark2_1_boundary_mismatch {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    {h : ℝ} (hh : 0 < h) :
    let c₁ : C(Set.Icc a b, ℂ) := ContinuousMap.const (Set.Icc a b) 1
    let m : ℝ := (a + b) / 2
    projSECLM hab N hh c₁ = c₁ ∧
      ‖(1 : ℂ) -
          ((1 : ℂ) * (Sinc.endptWeightLeft a b m : ℂ) +
            (∑ j ∈ Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1),
              (1 : ℂ) * (Sinc.basis j h (Sinc.seInv a b m) : ℂ)) +
            (1 : ℂ) * (Sinc.endptWeightRight a b m : ℂ))‖ = 1 := by
  intro c₁ m
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  refine ⟨?_, ?_⟩
  · ext ⟨t, ht⟩
    rcases eq_or_lt_of_le ht.1 with rfl | hta
    · simp [projSECLM_apply_left, c₁]
    rcases eq_or_lt_of_le ht.2 with rfl | htb
    · simp [projSECLM_apply_right, c₁]
    rw [projSECLM_apply_Ioo hab N hh c₁ ⟨hta, htb⟩]
    have hsum0 : ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        (c₁ ⟨Sinc.seReal a b ((j : ℝ) * h), (Sinc.seReal_mem_Ioo hab _).1.le,
            (Sinc.seReal_mem_Ioo hab _).2.le⟩ -
          c₁ ⟨Sinc.seReal a b (-(N : ℝ) * h), (Sinc.seReal_mem_Ioo hab _).1.le,
            (Sinc.seReal_mem_Ioo hab _).2.le⟩ *
            (((b - Sinc.seReal a b ((j : ℝ) * h)) / (b - a) : ℝ) : ℂ) -
          c₁ ⟨Sinc.seReal a b ((N : ℝ) * h), (Sinc.seReal_mem_Ioo hab _).1.le,
            (Sinc.seReal_mem_Ioo hab _).2.le⟩ *
            (((Sinc.seReal a b ((j : ℝ) * h) - a) / (b - a) : ℝ) : ℂ)) *
          (Sinc.basis j h (Sinc.seInv a b t) : ℂ) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        simp only [c₁, ContinuousMap.const_apply, one_mul]
        have hz : (1 : ℂ) - (((b - Sinc.seReal a b ((j : ℝ) * h)) / (b - a) : ℝ) : ℂ) -
            (((Sinc.seReal a b ((j : ℝ) * h) - a) / (b - a) : ℝ) : ℂ) = 0 := by
          have h1 : (b - Sinc.seReal a b ((j : ℝ) * h)) / (b - a) +
              (Sinc.seReal a b ((j : ℝ) * h) - a) / (b - a) = 1 := by
            field_simp [hba]; ring
          exact_mod_cast (by linarith : (1 : ℝ) - (b - Sinc.seReal a b ((j : ℝ) * h)) / (b - a) -
            (Sinc.seReal a b ((j : ℝ) * h) - a) / (b - a) = 0)
        rw [hz, zero_mul]
    rw [hsum0]
    simp only [c₁, ContinuousMap.const_apply, one_mul, add_zero]
    have hw : (b - t) / (b - a) + (t - a) / (b - a) = 1 := by field_simp [hba]; ring
    exact_mod_cast hw
  · have hm_inv : Sinc.seInv a b m = 0 := by
      have hma : m - a = b - m := by dsimp [m]; linarith
      have hbm : b - m ≠ 0 := by dsimp [m]; linarith
      rw [Sinc.seInv_def, hma, div_self hbm, Real.log_one]
    have hsum1 : ∑ j ∈ Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1),
        (1 : ℂ) * (Sinc.basis j h (Sinc.seInv a b m) : ℂ) = 1 := by
      have h0mem : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1) := by
        simp only [Finset.mem_Icc]; omega
      have hcongr : ∑ j ∈ Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1),
          (1 : ℂ) * (Sinc.basis j h (Sinc.seInv a b m) : ℂ) =
          ∑ j ∈ Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1), if (0 : ℤ) = j then (1 : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [one_mul, hm_inv, show (0 : ℝ) = ((0 : ℤ) : ℝ) * h by simp, Sinc.basis_node hh.ne' 0 j]
        split_ifs <;> simp
      rw [hcongr, Finset.sum_ite_eq]; simp [h0mem]
    have hw : Sinc.endptWeightLeft a b m + Sinc.endptWeightRight a b m = 1 :=
      Sinc.endptWeightLeft_add_right hab m
    rw [hsum1]
    have hval : (1 : ℂ) * (Sinc.endptWeightLeft a b m : ℂ) + 1 +
        (1 : ℂ) * (Sinc.endptWeightRight a b m : ℂ) = 2 := by
      have hwC : (Sinc.endptWeightLeft a b m : ℂ) + (Sinc.endptWeightRight a b m : ℂ) = 1 := by
        exact_mod_cast hw
      linear_combination hwC
    rw [hval, show (1 : ℂ) - 2 = -1 by ring, norm_neg, norm_one]

end Papers.arxiv_2503_11569
