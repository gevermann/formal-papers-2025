module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zineb Sabbagh, Ahmad Z. Fino, Mokhtar
   Kirane, "The Fujita exponent for a heat equation with mixed local and nonlocal nonlinearities
   on the Heisenberg group", arXiv:2507.16411, https://arxiv.org/abs/2507.16411. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_16411/README.md.
-/

public import PaperLib.Analysis.HeisenbergHeat.HeatKernelEquation

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Horizontal Integration by Parts on the Heisenberg Group

Formalizes integration by parts for the left-invariant horizontal vector fields $X_j$, $Y_j$ and
the Kohn sub-Laplacian $\Delta_{\mathrm{H}} = \sum_{j = 1}^n (X_j^2 + Y_j^2)$ on
`HeisenbergGroupN n`, together with Leibniz rules and a weighted-cutoff integration-by-parts
identity used both for the $C_0$ heat-semigroup generator and for the weak formulation
(`arXiv:2507.16411`, Section 2.1).

## Main declarations

* `Papers.arxiv_2507_16411.integral_leftFieldX_c1_mul_eq`,
  `Papers.arxiv_2507_16411.integral_leftFieldY_c1_mul_eq`,
  `Papers.arxiv_2507_16411.integral_leftFieldX_mul_eq`,
  `Papers.arxiv_2507_16411.integral_leftFieldY_mul_eq`,
  `Papers.arxiv_2507_16411.integral_subLaplacian_mul_eq`.
* `Papers.arxiv_2507_16411.leftFieldX_mul`,
  `Papers.arxiv_2507_16411.leftFieldY_mul`,
  `Papers.arxiv_2507_16411.integral_subLaplacian_mul_cutoff_eq`.

## Source correspondence

Source file: `FK22072025.tex` (`arXiv:2507.16411`):
* Section 2.1 (`\eqref{40}`, lines 284–298): horizontal integration by parts for $X_j$, $Y_j$,
  and $\Delta_{\mathrm{H}}$.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff

namespace Papers.arxiv_2507_16411

open HeisenbergGroupN

/-! ### Horizontal Integration by Parts and Weighted Cutoff Identity -/

section HorizontalIntegration

private abbrev ProdSpace (n : ℕ) := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ

private instance instSigmaFiniteVolumeIBP (n : ℕ) :
    SigmaFinite (volume : Measure (HeisenbergGroupN n)) := haarMeasure_eq_volume ▸ inferInstance

private instance instIsHaarMeasureVolumeIBP (n : ℕ) :
    (volume : Measure (HeisenbergGroupN n)).IsHaarMeasure := haarMeasure_eq_volume ▸ inferInstance

private theorem continuous_heisenbergMk {n : ℕ} {fx fy : ℝ → EuclideanSpace ℝ (Fin n)}
    {fτ : ℝ → ℝ} (hfx : Continuous fx) (hfy : Continuous fy) (hfτ : Continuous fτ) :
    Continuous (fun a : ℝ ↦ (⟨fx a, fy a, fτ a⟩ : HeisenbergGroupN n)) :=
  homeomorphProd.isEmbedding.continuous_iff.mpr (hfx.prodMk (hfy.prodMk hfτ))

private theorem continuous_of_contDiff_prodSpace {n : ℕ} {m : WithTop ℕ∞}
    {f : HeisenbergGroupN n → ℝ} (hf : ContDiff ℝ m (f ∘ equivProd.symm)) : Continuous f :=
  (show f = (f ∘ equivProd.symm) ∘ homeomorphProd from funext fun η ↦ by simp) ▸
    hf.continuous.comp homeomorphProd.continuous

private theorem integrable_of_compact_bound {n : ℕ} {K : Set (HeisenbergGroupN n)}
    (hK_comp : IsCompact K) (hK_fin : volume K < ⊤) {f : HeisenbergGroupN n → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (C : ℝ)
    (h_in : ∀ η ∈ K, |f η| ≤ C) (h_out : ∀ η ∉ K, f η = 0) : Integrable f := by
  refine ((integrableOn_const (hs := hK_fin.ne)).integrable_indicator hK_comp.measurableSet).mono'
    hf_meas (Eventually.of_forall fun η ↦ ?_)
  by_cases hη : η ∈ K
  · rw [Set.indicator_of_mem hη, Real.norm_eq_abs]; exact h_in η hη
  · rw [Set.indicator_of_notMem hη, h_out η hη, norm_zero]

private theorem integrable_mul_of_compact_support {n : ℕ} {f g : HeisenbergGroupN n → ℝ}
    (hf_cont : Continuous f) (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    Integrable (fun η ↦ f η * g η) := by
  obtain ⟨Cf, hCf⟩ := hg_supp.exists_bound_of_continuousOn hf_cont.continuousOn
  obtain ⟨Cg, hCg⟩ := hg_cont.bounded_above_of_compact_support hg_supp
  refine integrable_of_compact_bound hg_supp hg_supp.measure_lt_top
    (hf_cont.mul hg_cont).aestronglyMeasurable (max Cf 0 * max Cg 0) (fun η hη ↦ ?_)
    (fun η hη ↦ by rw [image_eq_zero_of_notMem_tsupport hη, mul_zero])
  rw [abs_mul]; exact mul_le_mul
    ((by simpa [Real.norm_eq_abs] using hCf η hη : |f η| ≤ Cf).trans (le_max_left _ _))
    ((by simpa [Real.norm_eq_abs] using hCg η : |g η| ≤ Cg).trans (le_max_left _ _))
    (abs_nonneg _) (le_max_right _ _)

private noncomputable abbrev vecX {n : ℕ} (j : Fin n) (p : ProdSpace n) : ProdSpace n :=
  (EuclideanSpace.single j 1, 0, -2 * p.2.1 j)

private noncomputable abbrev vecY {n : ℕ} (j : Fin n) (p : ProdSpace n) : ProdSpace n :=
  (0, EuclideanSpace.single j 1, 2 * p.1 j)

private theorem contDiff_vecX {n : ℕ} (j : Fin n) : ContDiff ℝ 1 (vecX (n := n) j) :=
  contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.mul
    ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp
      (contDiff_fst.comp contDiff_snd))))

private theorem contDiff_vecY {n : ℕ} (j : Fin n) : ContDiff ℝ 1 (vecY (n := n) j) :=
  contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.mul
    ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp contDiff_fst)))

private theorem contDiff_fderiv_vec {n : ℕ} {m : WithTop ℕ∞} {f : HeisenbergGroupN n → ℝ}
    (hf : ContDiff ℝ (m + 1) (f ∘ equivProd.symm)) {v : ProdSpace n → ProdSpace n}
    (hv : ContDiff ℝ m v) :
    ContDiff ℝ m (fun p : ProdSpace n ↦ fderiv ℝ (f ∘ equivProd.symm) p (v p)) :=
  (hf.fderiv_right le_rfl).clm_apply hv

private theorem leftFieldX_apply_fderiv {n : ℕ} (j : Fin n) {g : HeisenbergGroupN n → ℝ}
    (hg : ContDiff ℝ 1 (g ∘ equivProd.symm)) (η : HeisenbergGroupN n) :
    leftFieldX j g η = fderiv ℝ (g ∘ equivProd.symm) (equivProd η) (vecX j (equivProd η)) := by
  have hd := (hg.contDiffAt (x := equivProd η)).differentiableAt one_ne_zero
  rw [leftFieldX_eq_fderiv j hd, centralDeriv_eq_fderiv hd,
    show vecX j (equivProd η) =
      (EuclideanSpace.single j 1, 0, 0) + (-2 * η.y j) • ((0, 0, 1) : ProdSpace n) by
        ext <;> simp,
    map_add, map_smul, smul_eq_mul]; ring

private theorem leftFieldY_apply_fderiv {n : ℕ} (j : Fin n) {g : HeisenbergGroupN n → ℝ}
    (hg : ContDiff ℝ 1 (g ∘ equivProd.symm)) (η : HeisenbergGroupN n) :
    leftFieldY j g η = fderiv ℝ (g ∘ equivProd.symm) (equivProd η) (vecY j (equivProd η)) := by
  have hd := (hg.contDiffAt (x := equivProd η)).differentiableAt one_ne_zero
  rw [leftFieldY_eq_fderiv j hd, centralDeriv_eq_fderiv hd,
    show vecY j (equivProd η) =
      (0, EuclideanSpace.single j 1, 0) + (2 * η.x j) • ((0, 0, 1) : ProdSpace n) by
        ext <;> simp,
    map_add, map_smul, smul_eq_mul]

private theorem contDiff_leftFieldX {n : ℕ} (j : Fin n) {f : HeisenbergGroupN n → ℝ}
    (hf : ContDiff ℝ 2 (f ∘ equivProd.symm)) :
    ContDiff ℝ 1 ((leftFieldX j f) ∘ equivProd.symm) :=
  (funext fun p ↦ by rw [Function.comp_apply, leftFieldX_apply_fderiv j (hf.of_le one_le_two),
    equivProd.apply_symm_apply] : (leftFieldX j f) ∘ equivProd.symm = _) ▸
    contDiff_fderiv_vec (m := 1) hf (contDiff_vecX j)

private theorem contDiff_leftFieldY {n : ℕ} (j : Fin n) {f : HeisenbergGroupN n → ℝ}
    (hf : ContDiff ℝ 2 (f ∘ equivProd.symm)) :
    ContDiff ℝ 1 ((leftFieldY j f) ∘ equivProd.symm) :=
  (funext fun p ↦ by rw [Function.comp_apply, leftFieldY_apply_fderiv j (hf.of_le one_le_two),
    equivProd.apply_symm_apply] : (leftFieldY j f) ∘ equivProd.symm = _) ▸
    contDiff_fderiv_vec (m := 1) hf (contDiff_vecY j)

private theorem continuous_leftFieldX_c1 {n : ℕ} (j : Fin n) {f : HeisenbergGroupN n → ℝ}
    (hf : ContDiff ℝ 1 (f ∘ equivProd.symm)) : Continuous (leftFieldX j f) :=
  (funext (leftFieldX_apply_fderiv j hf) : leftFieldX j f = _) ▸
    ((contDiff_fderiv_vec (m := 0) hf ((contDiff_vecX j).of_le zero_le_one)).continuous.comp
      homeomorphProd.continuous)

private theorem continuous_leftFieldY_c1 {n : ℕ} (j : Fin n) {f : HeisenbergGroupN n → ℝ}
    (hf : ContDiff ℝ 1 (f ∘ equivProd.symm)) : Continuous (leftFieldY j f) :=
  (funext (leftFieldY_apply_fderiv j hf) : leftFieldY j f = _) ▸
    ((contDiff_fderiv_vec (m := 0) hf ((contDiff_vecY j).of_le zero_le_one)).continuous.comp
      homeomorphProd.continuous)

private theorem continuous_leftFieldX_sq {n : ℕ} (j : Fin n) {f : HeisenbergGroupN n → ℝ}
    (hf : ContDiff ℝ 2 (f ∘ equivProd.symm)) : Continuous (leftFieldX j (leftFieldX j f)) :=
  continuous_leftFieldX_c1 j (contDiff_leftFieldX j hf)

private theorem continuous_leftFieldY_sq {n : ℕ} (j : Fin n) {f : HeisenbergGroupN n → ℝ}
    (hf : ContDiff ℝ 2 (f ∘ equivProd.symm)) : Continuous (leftFieldY j (leftFieldY j f)) :=
  continuous_leftFieldY_c1 j (contDiff_leftFieldY j hf)

private theorem continuous_subLaplacian_of_contDiff {n : ℕ} {f : HeisenbergGroupN n → ℝ}
    (hf : ContDiff ℝ 2 (f ∘ equivProd.symm)) : Continuous (subLaplacian f) :=
  (funext (subLaplacian_def f) : subLaplacian f = _) ▸
    Finset.induction_on (Finset.univ : Finset (Fin n)) continuous_const fun j _ hj ih ↦ by
      simp_rw [Finset.sum_insert hj]
      exact ((continuous_leftFieldX_sq j hf).add (continuous_leftFieldY_sq j hf)).add ih

private theorem hasCompactSupport_curve_deriv {n : ℕ} {γ : ℝ → HeisenbergGroupN n}
    (hγ_cont : Continuous γ) (hγ_zero : γ 0 = 1) {φ : HeisenbergGroupN n → ℝ}
    (hφ : HasCompactSupport φ) :
    HasCompactSupport (fun η : HeisenbergGroupN n ↦ deriv (fun s : ℝ ↦ φ (η * γ s)) 0) := by
  refine HasCompactSupport.of_support_subset_isCompact hφ fun η hη ↦ ?_
  rw [Function.mem_support] at hη; by_contra hnot
  have hmem' : (tsupport φ)ᶜ ∈ 𝓝 (η * γ 0) := by
    rw [hγ_zero, mul_one]; exact (isClosed_tsupport φ).isOpen_compl.mem_nhds hnot
  have hev : (fun s : ℝ ↦ φ (η * γ s)) =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [(continuousAt_const.mul hγ_cont.continuousAt) hmem'] with s hs
    exact image_eq_zero_of_notMem_tsupport hs
  exact hη (by rw [hev.deriv_eq]; simp)

private theorem hasCompactSupport_leftFieldX {n : ℕ} (j : Fin n) {φ : HeisenbergGroupN n → ℝ}
    (hφ : HasCompactSupport φ) : HasCompactSupport (leftFieldX j φ) :=
  (funext (leftFieldX_def j φ) : leftFieldX j φ = _) ▸ hasCompactSupport_curve_deriv
    (continuous_heisenbergMk (by fun_prop) continuous_const continuous_const)
    (by ext <;> simp) hφ

private theorem hasCompactSupport_leftFieldY {n : ℕ} (j : Fin n) {φ : HeisenbergGroupN n → ℝ}
    (hφ : HasCompactSupport φ) : HasCompactSupport (leftFieldY j φ) :=
  (funext (leftFieldY_def j φ) : leftFieldY j φ = _) ▸ hasCompactSupport_curve_deriv
    (continuous_heisenbergMk continuous_const (by fun_prop) continuous_const)
    (by ext <;> simp) hφ

private theorem hasDerivAt_integral_at_zero {n : ℕ} {K : Set (HeisenbergGroupN n)}
    (hK_comp : IsCompact K) (hK_fin : volume K < ⊤)
    {F F' : ℝ → HeisenbergGroupN n → ℝ} {C : ℝ}
    (hF_meas : ∀ s ∈ Ioo (-1 : ℝ) 1, AEStronglyMeasurable (F s) volume)
    (hF0_int : Integrable (F 0)) (hF'0_meas : AEStronglyMeasurable (F' 0) volume)
    (hF'_bd : ∀ η ∈ K, ∀ s ∈ Ioo (-1 : ℝ) 1, |F' s η| ≤ C)
    (hF'_out : ∀ η ∉ K, ∀ s ∈ Ioo (-1 : ℝ) 1, F' s η = 0)
    (hF_deriv : ∀ η (s : ℝ), s ∈ Ioo (-1 : ℝ) 1 → HasDerivAt (fun u ↦ F u η) (F' s η) s) :
    HasDerivAt (fun s : ℝ ↦ ∫ η : HeisenbergGroupN n, F s η)
      (∫ η : HeisenbergGroupN n, F' 0 η) 0 :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioo (-1 : ℝ) 1)
    (bound := K.indicator fun _ ↦ C) (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩) hF_meas)
    hF0_int hF'0_meas
    (Eventually.of_forall fun η s hs ↦ by
      by_cases hη : η ∈ K
      · rw [Set.indicator_of_mem hη, Real.norm_eq_abs]; exact hF'_bd η hη s hs
      · rw [Set.indicator_of_notMem hη, hF'_out η hη s hs, norm_zero])
    ((integrableOn_const (hs := hK_fin.ne)).integrable_indicator hK_comp.measurableSet)
    (Eventually.of_forall hF_deriv)).2

private theorem integral_curve_deriv_mul_eq {n : ℕ}
    {γ : ℝ → HeisenbergGroupN n} {v : ProdSpace n → ProdSpace n}
    (hγ_cont : Continuous γ) (hγ_zero : γ 0 = 1) (hγ_inv : ∀ s : ℝ, (γ s)⁻¹ = γ (-s))
    (hv_cont : Continuous v) (hγ_line : ∀ (η : HeisenbergGroupN n) (s : ℝ),
      equivProd (η * γ s) = equivProd η + s • v (equivProd η))
    {h φ : HeisenbergGroupN n → ℝ} (hh : ContDiff ℝ 1 (h ∘ equivProd.symm))
    (hφ : ContDiff ℝ 1 (φ ∘ equivProd.symm)) (hφ_supp : HasCompactSupport φ) :
    ∫ η : HeisenbergGroupN n, deriv (fun s : ℝ ↦ h (η * γ s)) 0 * φ η =
      -∫ η : HeisenbergGroupN n, h η * deriv (fun s : ℝ ↦ φ (η * γ s)) 0 := by
  have hh_cont := continuous_of_contDiff_prodSpace hh
  have hφ_cont := continuous_of_contDiff_prodSpace hφ
  have hline_deriv : ∀ (f : HeisenbergGroupN n → ℝ), ContDiff ℝ 1 (f ∘ equivProd.symm) →
      ∀ (η : HeisenbergGroupN n) (s : ℝ), HasDerivAt (fun u : ℝ ↦ f (η * γ u))
        (fderiv ℝ (f ∘ equivProd.symm) (equivProd η + s • v (equivProd η))
          (v (equivProd η))) s := fun f hf η s ↦ by
    rw [show (fun u : ℝ ↦ f (η * γ u)) =
      fun u ↦ (f ∘ equivProd.symm) (equivProd η + u • v (equivProd η)) from
      funext fun u ↦ by simp only [Function.comp_apply, ← hγ_line η u, equivProd.symm_apply_apply]]
    have hd1 : HasDerivAt (fun u : ℝ ↦ equivProd η + u • v (equivProd η))
        (v (equivProd η)) s := by
      simpa [one_smul] using
        ((hasDerivAt_id s).smul_const (v (equivProd η))).const_add (equivProd η)
    have hcomp := (((hf.contDiffAt (x := equivProd η + s • v (equivProd η))).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt s hd1)
    exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
      simp [Function.comp_apply, equivProd_symm_apply])
  obtain ⟨Rφ, _, hKRφ⟩ : ∃ R : ℝ, 0 < R ∧ tsupport φ ⊆ closedBall 1 R := by
    rcases (tsupport φ).eq_empty_or_nonempty with he | hne
    · exact ⟨1, zero_lt_one, by rw [he]; exact empty_subset _⟩
    · obtain ⟨x₀, _, hx₀⟩ := hφ_supp.exists_isMaxOn hne continuous_koranyiNorm.continuousOn
      exact ⟨max (koranyiNorm x₀) 1, by positivity, fun η hη ↦ by
        simp only [mem_closedBall, dist_eq, inv_one, one_mul]
        exact (isMaxOn_iff.mp hx₀ η hη).trans (le_max_left _ _)⟩
  obtain ⟨Rγ, _, hRγ_max⟩ := isCompact_Icc.exists_isMaxOn (⟨(0 : ℝ), by norm_num⟩ :
      (Icc (-1 : ℝ) 1).Nonempty)
    (continuous_koranyiNorm.comp (hγ_cont.comp continuous_neg)).continuousOn
  let R_tot : ℝ := Rφ + max (koranyiNorm (γ (-Rγ))) 0 + 1
  let B : Set (HeisenbergGroupN n) := closedBall 1 R_tot
  have hB_comp : IsCompact B := isCompact_closedBall_one (n := n) R_tot
  have hsupp_in_B : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ η ∉ B, φ (η * γ (-s)) = 0 ∧
      fderiv ℝ (φ ∘ equivProd.symm)
        (equivProd η + (-s) • v (equivProd η)) (v (equivProd η)) = 0 := fun s hs η hηB ↦ by
    have hgt : R_tot < koranyiNorm η := by
      simpa [B, mem_closedBall, dist_eq, inv_one, one_mul, not_le] using hηB
    have hγ_le : koranyiNorm (γ (-s)) ≤ max (koranyiNorm (γ (-Rγ))) 0 :=
      (isMaxOn_iff.mp hRγ_max s hs).trans (le_max_left _ _)
    have hk_prod : Rφ + 1 < koranyiNorm (η * γ (-s)) := by
      have htri := koranyiNorm_mul_le (η * γ (-s)) (γ (-s))⁻¹
      rw [mul_inv_cancel_right, koranyiNorm_inv] at htri; dsimp [R_tot] at hgt; linarith
    have hnot_mem : ∀ ζ : HeisenbergGroupN n, Rφ < koranyiNorm ζ → ζ ∉ tsupport φ :=
      fun ζ hζ hmem ↦ by
        have : koranyiNorm ζ ≤ Rφ := by simpa [mem_closedBall, dist_eq] using hKRφ hmem
        linarith
    have hev0 : (fun u : ℝ ↦ φ (η * γ u)) =ᶠ[𝓝 (-s)] 0 := by
      filter_upwards [(continuousAt_const.mul hγ_cont.continuousAt)
        ((isOpen_lt continuous_const continuous_koranyiNorm).mem_nhds
          (by linarith [hk_prod] : Rφ < koranyiNorm (η * γ (-s))))] with u hu
      exact image_eq_zero_of_notMem_tsupport (hnot_mem _ hu)
    exact ⟨image_eq_zero_of_notMem_tsupport
        (hnot_mem _ (by linarith [hk_prod] : Rφ < koranyiNorm (η * γ (-s)))), by
      rw [← (hline_deriv φ hφ η (-s)).deriv, hev0.deriv_eq]; simp⟩
  obtain ⟨Mφ, hMφ⟩ := hφ_cont.bounded_above_of_compact_support hφ_supp
  let df_h : ℝ × ProdSpace n → ℝ := fun q ↦
    fderiv ℝ (h ∘ equivProd.symm) (q.2 + q.1 • v q.2) (v q.2)
  have hdf_h_cont : Continuous df_h :=
    ((hh.fderiv_right (m := 0) (by norm_num)).continuous.comp
      (continuous_snd.add (continuous_fst.smul (hv_cont.comp continuous_snd)))).clm_apply
      (hv_cont.comp continuous_snd)
  obtain ⟨Mh, hMh⟩ := (isCompact_Icc.prod (hφ_supp.image homeomorphProd.continuous) :
    IsCompact (Icc (-1 : ℝ) 1 ×ˢ (equivProd '' tsupport φ))).exists_bound_of_continuousOn
      hdf_h_cont.continuousOn
  have h0_prod : Continuous (fun η : HeisenbergGroupN n ↦ ((0 : ℝ), equivProd η)) :=
    continuous_const.prodMk homeomorphProd.continuous
  have h1_deriv : HasDerivAt (fun s : ℝ ↦ ∫ η : HeisenbergGroupN n, h (η * γ s) * φ η)
      (∫ η : HeisenbergGroupN n, deriv (fun u : ℝ ↦ h (η * γ u)) 0 * φ η) 0 := by
    refine (hasDerivAt_integral_at_zero hφ_supp hφ_supp.measure_lt_top (C := max Mh 0 * max Mφ 0)
      (fun s _ ↦ ((hh_cont.comp (continuous_id.mul continuous_const)).mul
        hφ_cont).aestronglyMeasurable)
      ((integrable_mul_of_compact_support hh_cont hφ_cont hφ_supp).congr
        (Eventually.of_forall fun η ↦ by simp [hγ_zero]))
      (((hdf_h_cont.comp h0_prod).mul hφ_cont).aestronglyMeasurable)
      (fun η hη s hs ↦ by
        have hm := hMh (s, equivProd η) (Set.mk_mem_prod (Ioo_subset_Icc_self hs) ⟨η, hη, rfl⟩)
        rw [Real.norm_eq_abs] at hm
        rw [abs_mul]; exact mul_le_mul (hm.trans (le_max_left _ _))
          ((by simpa [Real.norm_eq_abs] using hMφ η : |φ η| ≤ Mφ).trans (le_max_left _ _))
          (abs_nonneg _) (le_max_right _ _))
      (fun η hη _ _ ↦ by rw [image_eq_zero_of_notMem_tsupport hη, mul_zero])
      (fun η s _ ↦ (hline_deriv h hh η s).mul_const (φ η))).congr_deriv
      (integral_congr_ae (Eventually.of_forall fun η ↦ by
        dsimp only; rw [← (hline_deriv h hh η 0).deriv]))
  let df_φ : ℝ × ProdSpace n → ℝ := fun q ↦
    -(fderiv ℝ (φ ∘ equivProd.symm) (q.2 + (-q.1) • v q.2) (v q.2))
  have hdf_φ_cont : Continuous df_φ :=
    (((hφ.fderiv_right (m := 0) (by norm_num)).continuous.comp
      (continuous_snd.add (continuous_fst.neg.smul (hv_cont.comp continuous_snd)))).clm_apply
      (hv_cont.comp continuous_snd)).neg
  obtain ⟨Mφ', hMφ'_bd⟩ := (isCompact_Icc.prod (hB_comp.image homeomorphProd.continuous) :
    IsCompact (Icc (-1 : ℝ) 1 ×ˢ (equivProd '' B))).exists_bound_of_continuousOn
      hdf_φ_cont.continuousOn
  obtain ⟨ChB, hChB⟩ := hB_comp.exists_bound_of_continuousOn hh_cont.continuousOn
  have hφ_neg_deriv : ∀ (η : HeisenbergGroupN n) (s : ℝ),
      HasDerivAt (fun u : ℝ ↦ φ (η * γ (-u))) (df_φ (s, equivProd η)) s := fun η s ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ equivProd η + (-u) • v (equivProd η))
        (-(v (equivProd η))) s := by
      simpa using ((hasDerivAt_neg s).smul_const (v (equivProd η))).const_add (equivProd η)
    rw [show (fun u : ℝ ↦ φ (η * γ (-u))) =
      fun u ↦ (φ ∘ equivProd.symm) (equivProd η + (-u) • v (equivProd η)) from
      funext fun u ↦ by
        simp only [Function.comp_apply, ← hγ_line η (-u), equivProd.symm_apply_apply]]
    have hres := (((hφ.contDiffAt (x := equivProd η + (-s) • v (equivProd η))).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt s h1)
    exact (hres.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
      simp [Function.comp_apply, equivProd_symm_apply])).congr_deriv (by simp [df_φ])
  have h2_deriv : HasDerivAt (fun s : ℝ ↦ ∫ η : HeisenbergGroupN n, h η * φ (η * γ (-s)))
      (-∫ η : HeisenbergGroupN n, h η * deriv (fun u : ℝ ↦ φ (η * γ u)) 0) 0 := by
    refine (hasDerivAt_integral_at_zero hB_comp
      (volume_closedBall_lt_top (1 : HeisenbergGroupN n) R_tot) (C := max ChB 0 * max Mφ' 0)
      (fun s _ ↦ (hh_cont.mul
        (hφ_cont.comp (continuous_id.mul continuous_const))).aestronglyMeasurable)
      ((integrable_mul_of_compact_support hh_cont hφ_cont hφ_supp).congr
        (Eventually.of_forall fun η ↦ by simp [hγ_zero]))
      ((hh_cont.mul (hdf_φ_cont.comp h0_prod)).aestronglyMeasurable)
      (fun η hη s hs ↦ by
        have hm := hMφ'_bd (s, equivProd η) (Set.mk_mem_prod (Ioo_subset_Icc_self hs) ⟨η, hη, rfl⟩)
        rw [Real.norm_eq_abs] at hm
        rw [abs_mul]; exact mul_le_mul
          ((by simpa [Real.norm_eq_abs] using hChB η hη : |h η| ≤ ChB).trans (le_max_left _ _))
          (hm.trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _))
      (fun η hη s hs ↦ by
        simp only [df_φ]; rw [(hsupp_in_B s (Ioo_subset_Icc_self hs) η hη).2]; simp)
      (fun η s _ ↦ (hφ_neg_deriv η s).const_mul (h η))).congr_deriv (by
        rw [← integral_neg]; refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
        have hd0 := (hline_deriv φ hφ η 0).deriv
        simp only [zero_smul, add_zero] at hd0; simp [df_φ, hd0])
  have hshift_eq : (fun s : ℝ ↦ ∫ η : HeisenbergGroupN n, h (η * γ s) * φ η) =
      fun s : ℝ ↦ ∫ η : HeisenbergGroupN n, h η * φ (η * γ (-s)) := funext fun s ↦ by
    rw [← integral_mul_right_eq_self (μ := (volume : Measure (HeisenbergGroupN n)))
      (fun η : HeisenbergGroupN n ↦ h η * φ (η * γ (-s))) (γ s)]
    refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
    dsimp only; rw [mul_assoc, ← hγ_inv s, mul_inv_cancel, mul_one]
  rw [hshift_eq] at h1_deriv; exact h1_deriv.unique h2_deriv

private theorem line_vecX {n : ℕ} (j : Fin n) (η : HeisenbergGroupN n) (s : ℝ) :
    equivProd (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩) =
      equivProd η + s • vecX j (equivProd η) := by
  have hin : inner ℝ (s • EuclideanSpace.single j (1 : ℝ)) η.y = s * η.y j := by
    rw [real_inner_smul_left, EuclideanSpace.inner_single_left]; simp
  ext <;> [simp [vecX]; simp [vecX];
    (simp only [equivProd_apply, mul_τ, inner_zero_right, zero_sub, hin, vecX,
      Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring)]

private theorem line_vecY {n : ℕ} (j : Fin n) (η : HeisenbergGroupN n) (s : ℝ) :
    equivProd (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩) =
      equivProd η + s • vecY j (equivProd η) := by
  have hin : inner ℝ η.x (s • EuclideanSpace.single j (1 : ℝ)) = s * η.x j := by
    rw [real_inner_smul_right, EuclideanSpace.inner_single_right]; simp
  ext <;> [simp [vecY]; simp [vecY];
    (simp only [equivProd_apply, mul_τ, inner_zero_left, sub_zero, hin, vecY,
      Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring)]

/-- Horizontal integration by parts for the $C^1$ action of $X_j$ on $\mathbf{H}_n$:
for $h \in C^1(\mathbf{H}_n)$ and $\varphi \in C_c^1(\mathbf{H}_n)$,
$$\int_{\mathbf{H}_n} (X_j h)(\eta) \, \varphi(\eta)\,d\eta =
  -\int_{\mathbf{H}_n} h(\eta) \, (X_j \varphi)(\eta)\,d\eta.$$ -/
theorem integral_leftFieldX_c1_mul_eq {n : ℕ} (j : Fin n) {h φ : HeisenbergGroupN n → ℝ}
    (hh : ContDiff ℝ 1 (h ∘ equivProd.symm)) (hφ : ContDiff ℝ 1 (φ ∘ equivProd.symm))
    (hφ_supp : HasCompactSupport φ) :
    ∫ η : HeisenbergGroupN n, leftFieldX j h η * φ η =
      -∫ η : HeisenbergGroupN n, h η * leftFieldX j φ η :=
  integral_curve_deriv_mul_eq
    (γ := fun s : ℝ ↦ ⟨s • EuclideanSpace.single j 1, 0, 0⟩)
    (v := vecX j)
    (continuous_heisenbergMk (by fun_prop) continuous_const continuous_const)
    (by ext <;> simp) (fun s ↦ by ext <;> simp) (by fun_prop) (line_vecX j)
    hh hφ hφ_supp

/-- Horizontal integration by parts for the $C^1$ action of $Y_j$ on $\mathbf{H}_n$:
for $h \in C^1(\mathbf{H}_n)$ and $\varphi \in C_c^1(\mathbf{H}_n)$,
$$\int_{\mathbf{H}_n} (Y_j h)(\eta) \, \varphi(\eta)\,d\eta =
  -\int_{\mathbf{H}_n} h(\eta) \, (Y_j \varphi)(\eta)\,d\eta.$$ -/
theorem integral_leftFieldY_c1_mul_eq {n : ℕ} (j : Fin n) {h φ : HeisenbergGroupN n → ℝ}
    (hh : ContDiff ℝ 1 (h ∘ equivProd.symm)) (hφ : ContDiff ℝ 1 (φ ∘ equivProd.symm))
    (hφ_supp : HasCompactSupport φ) :
    ∫ η : HeisenbergGroupN n, leftFieldY j h η * φ η =
      -∫ η : HeisenbergGroupN n, h η * leftFieldY j φ η :=
  integral_curve_deriv_mul_eq
    (γ := fun s : ℝ ↦ ⟨0, s • EuclideanSpace.single j 1, 0⟩)
    (v := vecY j)
    (continuous_heisenbergMk continuous_const (by fun_prop) continuous_const)
    (by ext <;> simp) (fun s ↦ by ext <;> simp) (by fun_prop) (line_vecY j)
    hh hφ hφ_supp

/-- Horizontal integration by parts for the left-invariant vector field $X_j$ on $\mathbf{H}_n$
(`FK22072025.tex`, Section 2.1, `\eqref{40}`): for $h \in C^2(\mathbf{H}_n)$ and
$\varphi \in C_c^2(\mathbf{H}_n)$,
$$\int_{\mathbf{H}_n} (X_j h)(\eta) \, \varphi(\eta)\,d\eta =
  -\int_{\mathbf{H}_n} h(\eta) \, (X_j \varphi)(\eta)\,d\eta.$$ -/
theorem integral_leftFieldX_mul_eq {n : ℕ} (j : Fin n) {h φ : HeisenbergGroupN n → ℝ}
    (hh : ContDiff ℝ 2 (h ∘ equivProd.symm)) (hφ : ContDiff ℝ 2 (φ ∘ equivProd.symm))
    (hφ_supp : HasCompactSupport φ) :
    ∫ η : HeisenbergGroupN n, leftFieldX j h η * φ η =
      -∫ η : HeisenbergGroupN n, h η * leftFieldX j φ η :=
  integral_leftFieldX_c1_mul_eq j (hh.of_le one_le_two) (hφ.of_le one_le_two) hφ_supp

/-- Horizontal integration by parts for the left-invariant vector field $Y_j$ on $\mathbf{H}_n$
(`FK22072025.tex`, Section 2.1, `\eqref{40}`): for $h \in C^2(\mathbf{H}_n)$ and
$\varphi \in C_c^2(\mathbf{H}_n)$,
$$\int_{\mathbf{H}_n} (Y_j h)(\eta) \, \varphi(\eta)\,d\eta =
  -\int_{\mathbf{H}_n} h(\eta) \, (Y_j \varphi)(\eta)\,d\eta.$$ -/
theorem integral_leftFieldY_mul_eq {n : ℕ} (j : Fin n) {h φ : HeisenbergGroupN n → ℝ}
    (hh : ContDiff ℝ 2 (h ∘ equivProd.symm)) (hφ : ContDiff ℝ 2 (φ ∘ equivProd.symm))
    (hφ_supp : HasCompactSupport φ) :
    ∫ η : HeisenbergGroupN n, leftFieldY j h η * φ η =
      -∫ η : HeisenbergGroupN n, h η * leftFieldY j φ η :=
  integral_leftFieldY_c1_mul_eq j (hh.of_le one_le_two) (hφ.of_le one_le_two) hφ_supp

/-- Formal self-adjointness of the Kohn sub-Laplacian
$\Delta_{\mathrm{H}} = \sum_{j=1}^n (X_j^2 + Y_j^2)$ on $\mathbf{H}_n$: for
$h \in C^2(\mathbf{H}_n)$ and $\varphi \in C_c^2(\mathbf{H}_n)$,
$$\int_{\mathbf{H}_n} (\Delta_{\mathrm{H}} h)(\eta) \, \varphi(\eta)\,d\eta =
  \int_{\mathbf{H}_n} h(\eta) \, (\Delta_{\mathrm{H}} \varphi)(\eta)\,d\eta.$$ -/
theorem integral_subLaplacian_mul_eq {n : ℕ} {h φ : HeisenbergGroupN n → ℝ}
    (hh : ContDiff ℝ 2 (h ∘ equivProd.symm)) (hφ : ContDiff ℝ 2 (φ ∘ equivProd.symm))
    (hφ_supp : HasCompactSupport φ) :
    ∫ η : HeisenbergGroupN n, subLaplacian h η * φ η =
      ∫ η : HeisenbergGroupN n, h η * subLaplacian φ η := by
  have hh_cont := continuous_of_contDiff_prodSpace hh
  have hφ_cont := continuous_of_contDiff_prodSpace hφ
  have hix1 : ∀ j, Integrable (fun η ↦ leftFieldX j (leftFieldX j h) η * φ η) := fun j ↦
    integrable_mul_of_compact_support (continuous_leftFieldX_sq j hh) hφ_cont hφ_supp
  have hiy1 : ∀ j, Integrable (fun η ↦ leftFieldY j (leftFieldY j h) η * φ η) := fun j ↦
    integrable_mul_of_compact_support (continuous_leftFieldY_sq j hh) hφ_cont hφ_supp
  have hix2 : ∀ j, Integrable (fun η ↦ h η * leftFieldX j (leftFieldX j φ) η) := fun j ↦
    integrable_mul_of_compact_support hh_cont (continuous_leftFieldX_sq j hφ)
      (hasCompactSupport_leftFieldX j (hasCompactSupport_leftFieldX j hφ_supp))
  have hiy2 : ∀ j, Integrable (fun η ↦ h η * leftFieldY j (leftFieldY j φ) η) := fun j ↦
    integrable_mul_of_compact_support hh_cont (continuous_leftFieldY_sq j hφ)
      (hasCompactSupport_leftFieldY j (hasCompactSupport_leftFieldY j hφ_supp))
  simp_rw [subLaplacian_def, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ ↦ by
        have h1 := (hix1 j).add (hiy1 j); simp_rw [add_mul]; exact h1,
    integral_finsetSum _ fun j _ ↦ by
        have h1 := (hix2 j).add (hiy2 j); simp_rw [mul_add]; exact h1]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [add_mul, mul_add]
  rw [integral_add (hix1 j) (hiy1 j), integral_add (hix2 j) (hiy2 j),
    integral_leftFieldX_c1_mul_eq j (contDiff_leftFieldX j hh) (hφ.of_le one_le_two) hφ_supp,
    integral_leftFieldX_c1_mul_eq j (hh.of_le one_le_two) (contDiff_leftFieldX j hφ)
      (hasCompactSupport_leftFieldX j hφ_supp),
    integral_leftFieldY_c1_mul_eq j (contDiff_leftFieldY j hh) (hφ.of_le one_le_two) hφ_supp,
    integral_leftFieldY_c1_mul_eq j (hh.of_le one_le_two) (contDiff_leftFieldY j hφ)
      (hasCompactSupport_leftFieldY j hφ_supp)]
  ring

private theorem differentiableAt_curve_of_contDiff {n : ℕ}
    {γ : ℝ → HeisenbergGroupN n} {v : ProdSpace n → ProdSpace n}
    (hγ_line : ∀ (η : HeisenbergGroupN n) (s : ℝ),
      equivProd (η * γ s) = equivProd η + s • v (equivProd η))
    {f : HeisenbergGroupN n → ℝ} (hf : ContDiff ℝ 1 (f ∘ equivProd.symm))
    (η : HeisenbergGroupN n) :
    DifferentiableAt ℝ (fun s : ℝ ↦ f (η * γ s)) 0 := by
  have heq : (fun s : ℝ ↦ f (η * γ s)) =
      (f ∘ equivProd.symm) ∘ (fun s : ℝ ↦ equivProd η + s • v (equivProd η)) :=
    funext fun s ↦ by simp only [Function.comp_apply, ← hγ_line η s, equivProd.symm_apply_apply]
  have hd : HasDerivAt (fun s : ℝ ↦ equivProd η + s • v (equivProd η)) (v (equivProd η)) 0 := by
    simpa [one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (v (equivProd η))).const_add (equivProd η)
  rw [heq]
  exact ((hf.contDiffAt (x := equivProd η + (0 : ℝ) • v (equivProd η))).differentiableAt
    one_ne_zero).comp 0 hd.differentiableAt

/-- Leibniz product rule $X_j(a \cdot b) = (X_j a) b + a (X_j b)$ for $C^1$ functions on
$\mathbf{H}_n$. -/
theorem leftFieldX_mul {n : ℕ} (j : Fin n) {a b : HeisenbergGroupN n → ℝ}
    (ha : ContDiff ℝ 1 (a ∘ equivProd.symm)) (hb : ContDiff ℝ 1 (b ∘ equivProd.symm))
    (η : HeisenbergGroupN n) :
    leftFieldX j (fun ξ ↦ a ξ * b ξ) η = leftFieldX j a η * b η + a η * leftFieldX j b η := by
  have hda := differentiableAt_curve_of_contDiff (line_vecX j) ha η
  have hdb := differentiableAt_curve_of_contDiff (line_vecX j) hb η
  have h1 : (⟨(0 : ℝ) • EuclideanSpace.single j (1 : ℝ), 0, 0⟩ : HeisenbergGroupN n) = 1 := by
    ext <;> simp
  rw [leftFieldX_def, leftFieldX_def, leftFieldX_def]
  have hdm := deriv_mul hda hdb
  simp only [h1, mul_one] at hdm
  exact hdm

/-- Leibniz product rule $Y_j(a \cdot b) = (Y_j a) b + a (Y_j b)$ for $C^1$ functions on
$\mathbf{H}_n$. -/
theorem leftFieldY_mul {n : ℕ} (j : Fin n) {a b : HeisenbergGroupN n → ℝ}
    (ha : ContDiff ℝ 1 (a ∘ equivProd.symm)) (hb : ContDiff ℝ 1 (b ∘ equivProd.symm))
    (η : HeisenbergGroupN n) :
    leftFieldY j (fun ξ ↦ a ξ * b ξ) η = leftFieldY j a η * b η + a η * leftFieldY j b η := by
  have hda := differentiableAt_curve_of_contDiff (line_vecY j) ha η
  have hdb := differentiableAt_curve_of_contDiff (line_vecY j) hb η
  have h1 : (⟨0, (0 : ℝ) • EuclideanSpace.single j (1 : ℝ), 0⟩ : HeisenbergGroupN n) = 1 := by
    ext <;> simp
  rw [leftFieldY_def, leftFieldY_def, leftFieldY_def]
  have hdm := deriv_mul hda hdb
  simp only [h1, mul_one] at hdm
  exact hdm

/-- Weighted-cutoff integration by parts for $\Delta_{\mathrm{H}}$: for $h, w \in C^2(\mathbf{H}_n)$
and $\chi \in C_c^2(\mathbf{H}_n)$,
$$\int (\Delta_{\mathrm{H}} h)(w\chi) = \int (\Delta_{\mathrm{H}} w)(\chi h) -
  2\sum_{j=1}^n \int w(X_j h \, X_j \chi + Y_j h \, Y_j \chi) -
  \int w h (\Delta_{\mathrm{H}} \chi).$$ -/
theorem integral_subLaplacian_mul_cutoff_eq {n : ℕ} {h w χ : HeisenbergGroupN n → ℝ}
    (hh : ContDiff ℝ 2 (h ∘ equivProd.symm)) (hw : ContDiff ℝ 2 (w ∘ equivProd.symm))
    (hχ : ContDiff ℝ 2 (χ ∘ equivProd.symm)) (hχ_supp : HasCompactSupport χ) :
    (∫ η : HeisenbergGroupN n, subLaplacian h η * (w η * χ η)) =
      (∫ η : HeisenbergGroupN n, subLaplacian w η * (χ η * h η)) -
        2 * ∑ j : Fin n, (∫ η : HeisenbergGroupN n,
          w η * (leftFieldX j h η * leftFieldX j χ η + leftFieldY j h η * leftFieldY j χ η)) -
        (∫ η : HeisenbergGroupN n, w η * (h η * subLaplacian χ η)) := by
  have hh1 := hh.of_le one_le_two
  have hw1 := hw.of_le one_le_two
  have hχ1 := hχ.of_le one_le_two
  have hh_cont := continuous_of_contDiff_prodSpace hh
  have hw_cont := continuous_of_contDiff_prodSpace hw
  have hχ_cont := continuous_of_contDiff_prodSpace hχ
  have htermX : ∀ j : Fin n,
      (∫ η : HeisenbergGroupN n, leftFieldX j (leftFieldX j h) η * (w η * χ η)) =
        (∫ η, leftFieldX j (leftFieldX j w) η * (χ η * h η)) -
          2 * (∫ η, w η * (leftFieldX j h η * leftFieldX j χ η)) -
          (∫ η, w η * (h η * leftFieldX j (leftFieldX j χ) η)) := fun j ↦ by
    have hXh := contDiff_leftFieldX j hh; have hXw := contDiff_leftFieldX j hw
    have hXχ := contDiff_leftFieldX j hχ
    have hXχ_supp := hasCompactSupport_leftFieldX j hχ_supp
    have hwχ : ContDiff ℝ 1 ((fun ξ ↦ w ξ * χ ξ) ∘ equivProd.symm) := hw1.mul hχ1
    have hXwχ : ContDiff ℝ 1 ((fun ξ ↦ leftFieldX j w ξ * χ ξ) ∘ equivProd.symm) := hXw.mul hχ1
    have hhXχ : ContDiff ℝ 1 ((fun ξ ↦ h ξ * leftFieldX j χ ξ) ∘ equivProd.symm) := hh1.mul hXχ
    have hstep1 := integral_leftFieldX_c1_mul_eq j hXh hwχ hχ_supp.mul_left
    have hsplit1 : (∫ η, leftFieldX j h η * leftFieldX j (fun ξ ↦ w ξ * χ ξ) η) =
        (∫ η, leftFieldX j h η * (leftFieldX j w η * χ η)) +
          (∫ η, w η * (leftFieldX j h η * leftFieldX j χ η)) := by
      have hcongr : (fun η ↦ leftFieldX j h η * leftFieldX j (fun ξ ↦ w ξ * χ ξ) η) =
          fun η ↦ leftFieldX j h η * (leftFieldX j w η * χ η) +
            w η * (leftFieldX j h η * leftFieldX j χ η) := funext fun η ↦ by
        rw [leftFieldX_mul j hw1 hχ1 η]; ring
      rw [hcongr]
      exact integral_add
        (integrable_mul_of_compact_support (continuous_leftFieldX_c1 j hh1)
          ((continuous_leftFieldX_c1 j hw1).mul hχ_cont) hχ_supp.mul_left)
        (integrable_mul_of_compact_support hw_cont
          ((continuous_leftFieldX_c1 j hh1).mul (continuous_leftFieldX_c1 j hχ1))
          hXχ_supp.mul_left)
    have hstep2 := integral_leftFieldX_c1_mul_eq j hh1 hXwχ hχ_supp.mul_left
    have hsplit2 : (∫ η, h η * leftFieldX j (fun ξ ↦ leftFieldX j w ξ * χ ξ) η) =
        (∫ η, leftFieldX j (leftFieldX j w) η * (χ η * h η)) +
          (∫ η, leftFieldX j w η * (h η * leftFieldX j χ η)) := by
      have hcongr : (fun η ↦ h η * leftFieldX j (fun ξ ↦ leftFieldX j w ξ * χ ξ) η) =
          fun η ↦ leftFieldX j (leftFieldX j w) η * (χ η * h η) +
            leftFieldX j w η * (h η * leftFieldX j χ η) := funext fun η ↦ by
        rw [leftFieldX_mul j hXw hχ1 η]; ring
      rw [hcongr]
      exact integral_add
        (integrable_mul_of_compact_support (continuous_leftFieldX_sq j hw)
          (hχ_cont.mul hh_cont) hχ_supp.mul_right)
        (integrable_mul_of_compact_support (continuous_leftFieldX_c1 j hw1)
          (hh_cont.mul (continuous_leftFieldX_c1 j hχ1)) hXχ_supp.mul_left)
    have hstep3 := integral_leftFieldX_c1_mul_eq j hw1 hhXχ hXχ_supp.mul_left
    have hsplit3 : (∫ η, w η * leftFieldX j (fun ξ ↦ h ξ * leftFieldX j χ ξ) η) =
        (∫ η, w η * (leftFieldX j h η * leftFieldX j χ η)) +
          (∫ η, w η * (h η * leftFieldX j (leftFieldX j χ) η)) := by
      have hcongr : (fun η ↦ w η * leftFieldX j (fun ξ ↦ h ξ * leftFieldX j χ ξ) η) =
          fun η ↦ w η * (leftFieldX j h η * leftFieldX j χ η) +
            w η * (h η * leftFieldX j (leftFieldX j χ) η) := funext fun η ↦ by
        rw [leftFieldX_mul j hh1 hXχ η]; ring
      rw [hcongr]
      exact integral_add
        (integrable_mul_of_compact_support hw_cont
          ((continuous_leftFieldX_c1 j hh1).mul (continuous_leftFieldX_c1 j hχ1))
          hXχ_supp.mul_left)
        (integrable_mul_of_compact_support hw_cont
          (hh_cont.mul (continuous_leftFieldX_sq j hχ))
          (hasCompactSupport_leftFieldX j hXχ_supp).mul_left)
    linarith
  have htermY : ∀ j : Fin n,
      (∫ η : HeisenbergGroupN n, leftFieldY j (leftFieldY j h) η * (w η * χ η)) =
        (∫ η, leftFieldY j (leftFieldY j w) η * (χ η * h η)) -
          2 * (∫ η, w η * (leftFieldY j h η * leftFieldY j χ η)) -
          (∫ η, w η * (h η * leftFieldY j (leftFieldY j χ) η)) := fun j ↦ by
    have hYh := contDiff_leftFieldY j hh; have hYw := contDiff_leftFieldY j hw
    have hYχ := contDiff_leftFieldY j hχ
    have hYχ_supp := hasCompactSupport_leftFieldY j hχ_supp
    have hwχ : ContDiff ℝ 1 ((fun ξ ↦ w ξ * χ ξ) ∘ equivProd.symm) := hw1.mul hχ1
    have hYwχ : ContDiff ℝ 1 ((fun ξ ↦ leftFieldY j w ξ * χ ξ) ∘ equivProd.symm) := hYw.mul hχ1
    have hhYχ : ContDiff ℝ 1 ((fun ξ ↦ h ξ * leftFieldY j χ ξ) ∘ equivProd.symm) := hh1.mul hYχ
    have hstep1 := integral_leftFieldY_c1_mul_eq j hYh hwχ hχ_supp.mul_left
    have hsplit1 : (∫ η, leftFieldY j h η * leftFieldY j (fun ξ ↦ w ξ * χ ξ) η) =
        (∫ η, leftFieldY j h η * (leftFieldY j w η * χ η)) +
          (∫ η, w η * (leftFieldY j h η * leftFieldY j χ η)) := by
      have hcongr : (fun η ↦ leftFieldY j h η * leftFieldY j (fun ξ ↦ w ξ * χ ξ) η) =
          fun η ↦ leftFieldY j h η * (leftFieldY j w η * χ η) +
            w η * (leftFieldY j h η * leftFieldY j χ η) := funext fun η ↦ by
        rw [leftFieldY_mul j hw1 hχ1 η]; ring
      rw [hcongr]
      exact integral_add
        (integrable_mul_of_compact_support (continuous_leftFieldY_c1 j hh1)
          ((continuous_leftFieldY_c1 j hw1).mul hχ_cont) hχ_supp.mul_left)
        (integrable_mul_of_compact_support hw_cont
          ((continuous_leftFieldY_c1 j hh1).mul (continuous_leftFieldY_c1 j hχ1))
          hYχ_supp.mul_left)
    have hstep2 := integral_leftFieldY_c1_mul_eq j hh1 hYwχ hχ_supp.mul_left
    have hsplit2 : (∫ η, h η * leftFieldY j (fun ξ ↦ leftFieldY j w ξ * χ ξ) η) =
        (∫ η, leftFieldY j (leftFieldY j w) η * (χ η * h η)) +
          (∫ η, leftFieldY j w η * (h η * leftFieldY j χ η)) := by
      have hcongr : (fun η ↦ h η * leftFieldY j (fun ξ ↦ leftFieldY j w ξ * χ ξ) η) =
          fun η ↦ leftFieldY j (leftFieldY j w) η * (χ η * h η) +
            leftFieldY j w η * (h η * leftFieldY j χ η) := funext fun η ↦ by
        rw [leftFieldY_mul j hYw hχ1 η]; ring
      rw [hcongr]
      exact integral_add
        (integrable_mul_of_compact_support (continuous_leftFieldY_sq j hw)
          (hχ_cont.mul hh_cont) hχ_supp.mul_right)
        (integrable_mul_of_compact_support (continuous_leftFieldY_c1 j hw1)
          (hh_cont.mul (continuous_leftFieldY_c1 j hχ1)) hYχ_supp.mul_left)
    have hstep3 := integral_leftFieldY_c1_mul_eq j hw1 hhYχ hYχ_supp.mul_left
    have hsplit3 : (∫ η, w η * leftFieldY j (fun ξ ↦ h ξ * leftFieldY j χ ξ) η) =
        (∫ η, w η * (leftFieldY j h η * leftFieldY j χ η)) +
          (∫ η, w η * (h η * leftFieldY j (leftFieldY j χ) η)) := by
      have hcongr : (fun η ↦ w η * leftFieldY j (fun ξ ↦ h ξ * leftFieldY j χ ξ) η) =
          fun η ↦ w η * (leftFieldY j h η * leftFieldY j χ η) +
            w η * (h η * leftFieldY j (leftFieldY j χ) η) := funext fun η ↦ by
        rw [leftFieldY_mul j hh1 hYχ η]; ring
      rw [hcongr]
      exact integral_add
        (integrable_mul_of_compact_support hw_cont
          ((continuous_leftFieldY_c1 j hh1).mul (continuous_leftFieldY_c1 j hχ1))
          hYχ_supp.mul_left)
        (integrable_mul_of_compact_support hw_cont
          (hh_cont.mul (continuous_leftFieldY_sq j hχ))
          (hasCompactSupport_leftFieldY j hYχ_supp).mul_left)
    linarith
  have hi_hX : ∀ j, Integrable (fun η ↦ leftFieldX j (leftFieldX j h) η * (w η * χ η)) :=
    fun j ↦ integrable_mul_of_compact_support (continuous_leftFieldX_sq j hh)
      (hw_cont.mul hχ_cont) hχ_supp.mul_left
  have hi_hY : ∀ j, Integrable (fun η ↦ leftFieldY j (leftFieldY j h) η * (w η * χ η)) :=
    fun j ↦ integrable_mul_of_compact_support (continuous_leftFieldY_sq j hh)
      (hw_cont.mul hχ_cont) hχ_supp.mul_left
  have hi_wX : ∀ j, Integrable (fun η ↦ leftFieldX j (leftFieldX j w) η * (χ η * h η)) :=
    fun j ↦ integrable_mul_of_compact_support (continuous_leftFieldX_sq j hw)
      (hχ_cont.mul hh_cont) hχ_supp.mul_right
  have hi_wY : ∀ j, Integrable (fun η ↦ leftFieldY j (leftFieldY j w) η * (χ η * h η)) :=
    fun j ↦ integrable_mul_of_compact_support (continuous_leftFieldY_sq j hw)
      (hχ_cont.mul hh_cont) hχ_supp.mul_right
  have hi_cX : ∀ j, Integrable (fun η ↦ w η * (leftFieldX j h η * leftFieldX j χ η)) :=
    fun j ↦ integrable_mul_of_compact_support hw_cont
      ((continuous_leftFieldX_c1 j hh1).mul (continuous_leftFieldX_c1 j hχ1))
      (hasCompactSupport_leftFieldX j hχ_supp).mul_left
  have hi_cY : ∀ j, Integrable (fun η ↦ w η * (leftFieldY j h η * leftFieldY j χ η)) :=
    fun j ↦ integrable_mul_of_compact_support hw_cont
      ((continuous_leftFieldY_c1 j hh1).mul (continuous_leftFieldY_c1 j hχ1))
      (hasCompactSupport_leftFieldY j hχ_supp).mul_left
  have hi_dX : ∀ j, Integrable (fun η ↦ w η * (h η * leftFieldX j (leftFieldX j χ) η)) :=
    fun j ↦ integrable_mul_of_compact_support hw_cont
      (hh_cont.mul (continuous_leftFieldX_sq j hχ))
      (hasCompactSupport_leftFieldX j (hasCompactSupport_leftFieldX j hχ_supp)).mul_left
  have hi_dY : ∀ j, Integrable (fun η ↦ w η * (h η * leftFieldY j (leftFieldY j χ) η)) :=
    fun j ↦ integrable_mul_of_compact_support hw_cont
      (hh_cont.mul (continuous_leftFieldY_sq j hχ))
      (hasCompactSupport_leftFieldY j (hasCompactSupport_leftFieldY j hχ_supp)).mul_left
  have hL : (∫ η : HeisenbergGroupN n, subLaplacian h η * (w η * χ η)) =
      ∑ j : Fin n, (∫ η : HeisenbergGroupN n,
        (leftFieldX j (leftFieldX j h) η + leftFieldY j (leftFieldY j h) η) * (w η * χ η)) := by
    simp_rw [subLaplacian_def, Finset.sum_mul]
    exact integral_finsetSum Finset.univ fun j _ ↦ by
      have h1 := (hi_hX j).add (hi_hY j); simp_rw [add_mul]; exact h1
  have hR1 : (∫ η : HeisenbergGroupN n, subLaplacian w η * (χ η * h η)) =
      ∑ j : Fin n, (∫ η : HeisenbergGroupN n,
        (leftFieldX j (leftFieldX j w) η + leftFieldY j (leftFieldY j w) η) * (χ η * h η)) := by
    simp_rw [subLaplacian_def, Finset.sum_mul]
    exact integral_finsetSum Finset.univ fun j _ ↦ by
      have h1 := (hi_wX j).add (hi_wY j); simp_rw [add_mul]; exact h1
  have hR3 : (∫ η : HeisenbergGroupN n, w η * (h η * subLaplacian χ η)) =
      ∑ j : Fin n, (∫ η : HeisenbergGroupN n,
        w η * (h η * (leftFieldX j (leftFieldX j χ) η + leftFieldY j (leftFieldY j χ) η))) := by
    simp_rw [subLaplacian_def, Finset.mul_sum]
    exact integral_finsetSum Finset.univ fun j _ ↦ by
      have h1 := (hi_dX j).add (hi_dY j); simp_rw [mul_add]; exact h1
  have hcross_sum : (∑ j : Fin n, (∫ η : HeisenbergGroupN n,
        w η * (leftFieldX j h η * leftFieldX j χ η + leftFieldY j h η * leftFieldY j χ η))) =
      ∑ j : Fin n, ((∫ η, w η * (leftFieldX j h η * leftFieldX j χ η)) +
        (∫ η, w η * (leftFieldY j h η * leftFieldY j χ η))) :=
    Finset.sum_congr rfl fun j _ ↦ by
      simp_rw [mul_add]; exact integral_add (hi_cX j) (hi_cY j)
  rw [hL, hR1, hR3, hcross_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [add_mul, mul_add]
  rw [integral_add (hi_hX j) (hi_hY j), integral_add (hi_wX j) (hi_wY j),
    integral_add (hi_dX j) (hi_dY j), htermX j, htermY j]
  ring

end HorizontalIntegration

end Papers.arxiv_2507_16411
