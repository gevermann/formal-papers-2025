module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rafael Abreu, Stephanie Durand, Jochen Kamm, Christine Thomas, Monika Pandey,
"The Complex-Step Integral Transform", arXiv:2512.09459 (v1), https://arxiv.org/abs/2512.09459.
Original paper copyright (c) 2025 Rafael Abreu, Stephanie Durand, Jochen Kamm, Christine Thomas,
Monika Pandey, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2512_09459.ComplexExtension

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Complex-Step Integral Transform: Operator Properties and Complex Sharpness

This module establishes the operator properties of the $\mathbb{C}$-linear Schwarz-symmetric
Complex-Step Integral Transform (`Papers.arxiv_2512_09459.csitComplexTrunc`,
`Papers.arxiv_2512_09459.csitComplex`), its agreement with `Papers.arxiv_2512_09459.csit`
under Schwarz reflection, and exact evaluation on the purely complex cubic $z \mapsto i z^3$
witnessing sharpness of both constants $1/6$ and $1/18$ in
`Papers.arxiv_2512_09459.norm_csitComplex_sub_deriv_le`.

## Main declarations

* **$\mathbb{C}$-linearity**:
  - `Papers.arxiv_2512_09459.csitComplexTrunc_zero`,
    `Papers.arxiv_2512_09459.csitComplex_zero`: zero preservation.
  - `Papers.arxiv_2512_09459.csitComplexTrunc_const_mul`,
    `Papers.arxiv_2512_09459.csitComplex_const_mul_of_tendsto`,
    `Papers.arxiv_2512_09459.csitComplex_const_mul`: complex scalar homogeneity.
  - `Papers.arxiv_2512_09459.csitComplex_add`,
    `Papers.arxiv_2512_09459.csitComplex_linear_combination`,
    `Papers.arxiv_2512_09459.csitComplex_finset_sum`: binary additivity, $\mathbb{C}$-linear
    combinations, and finite-sum linearity.
* **Translation invariance, boundedness, and Schwarz reflection**:
  - `Papers.arxiv_2512_09459.csitComplexTrunc_translate`,
    `Papers.arxiv_2512_09459.csitComplex_translate`: horizontal shift invariance.
  - `Papers.arxiv_2512_09459.norm_csitComplex_le`,
    `Papers.arxiv_2512_09459.norm_csitComplex_le_of_strip`: pointwise and uniform strip bounds.
  - `Papers.arxiv_2512_09459.csitComplexTrunc_eq_of_conj_symm`,
    `Papers.arxiv_2512_09459.csitComplex_eq_of_conj_symm`: agreement with `csitTrunc` and `csit`
    for Schwarz-symmetric functions.
* **Complex cubic sharpness witness**:
  - `Papers.arxiv_2512_09459.csitComplex_mul_I_cube`: exact evaluation on $z \mapsto i z^3$.

## Source correspondence

* `CSHT_V0.tex` (`arXiv:2512.09459v1`):
  - Section 2.1, Theorem 2.1: complex cubic sharpness witness
    `Papers.arxiv_2512_09459.csitComplex_mul_I_cube`.
  - Section 2.2 (Operator Properties — Linearity, Translation Invariance, Boundedness):
    `Papers.arxiv_2512_09459.csitComplex_const_mul`, `Papers.arxiv_2512_09459.csitComplex_add`,
    `Papers.arxiv_2512_09459.csitComplex_linear_combination`,
    `Papers.arxiv_2512_09459.csitComplex_finset_sum`,
    `Papers.arxiv_2512_09459.csitComplex_translate`,
    `Papers.arxiv_2512_09459.norm_csitComplex_le`, and
    `Papers.arxiv_2512_09459.norm_csitComplex_le_of_strip`.

## Formalization Notes

See `README.md#formalization-notes` for formalization notes on $\mathbb{C}$-linearity: the
imaginary-part integrand $\mathrm{Im}[f(x+\eta+i\tau)]/\tau$ is $\mathbb{R}$-linear, whereas the
Schwarz-symmetric extension `csitComplex` is genuinely $\mathbb{C}$-linear for arbitrary
$\alpha, \beta \in \mathbb{C}$ and reduces to `csit` whenever $f(\overline{z}) = \overline{f(z)}$.
-/

public section

namespace Papers.arxiv_2512_09459

open Filter MeasureTheory Set Topology intervalIntegral

/-! ### $\mathbb{C}$-linearity of `csitComplexTrunc` and `csitComplex` -/

/-- `csitComplexTrunc` vanishes identically on the zero function. -/
theorem csitComplexTrunc_zero (H Z x ε : ℝ) :
    csitComplexTrunc H Z (fun _ ↦ 0) x ε = 0 := by
  simp [csitComplexTrunc_def]

/-- `csitComplex` vanishes identically on the zero function. -/
theorem csitComplex_zero (H Z x : ℝ) :
    csitComplex H Z (fun _ ↦ 0) x = 0 := by
  rw [csitComplex_def, show csitComplexTrunc H Z (fun _ ↦ 0) x = fun _ ↦ (0 : ℂ) from
    funext (csitComplexTrunc_zero H Z x)]
  exact tendsto_const_nhds.limUnder_eq

/-- $\mathbb{C}$-scalar homogeneity of `csitComplexTrunc` for every complex scalar `α : ℂ`. -/
theorem csitComplexTrunc_const_mul (H Z : ℝ) (α : ℂ) (f : ℂ → ℂ) (x ε : ℝ) :
    csitComplexTrunc H Z (fun z ↦ α * f z) x ε = α * csitComplexTrunc H Z f x ε := by
  rw [csitComplexTrunc_def, csitComplexTrunc_def]
  have hinner : ∀ η : ℝ,
      ∫ τ in ε..Z,
        (α * f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) -
          α * f (((x + η : ℝ) : ℂ) - (τ : ℂ) * Complex.I)) / (2 * Complex.I * (τ : ℂ)) =
        α * ∫ τ in ε..Z,
          (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) -
            f (((x + η : ℝ) : ℂ) - (τ : ℂ) * Complex.I)) / (2 * Complex.I * (τ : ℂ)) :=
    fun η ↦ by
      have heq : (fun τ : ℝ ↦
          (α * f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) -
            α * f (((x + η : ℝ) : ℂ) - (τ : ℂ) * Complex.I)) / (2 * Complex.I * (τ : ℂ))) =
          fun τ : ℝ ↦ α * ((f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) -
            f (((x + η : ℝ) : ℂ) - (τ : ℂ) * Complex.I)) / (2 * Complex.I * (τ : ℂ))) := by
        ext τ; ring
      rw [heq, intervalIntegral.integral_const_mul]
  simp_rw [hinner, intervalIntegral.integral_const_mul]
  ring

/-- $\mathbb{C}$-scalar homogeneity of `csitComplex` whenever `csitComplexTrunc H Z f x` converges
as `ε → 0⁺`. -/
theorem csitComplex_const_mul_of_tendsto {f : ℂ → ℂ} {x H Z : ℝ} {L : ℂ} (α : ℂ)
    (hf : Tendsto (csitComplexTrunc H Z f x) (𝓝[>] 0) (𝓝 L)) :
    csitComplex H Z (fun z ↦ α * f z) x = α * csitComplex H Z f x := by
  rw [csitComplex_def, csitComplex_def, hf.limUnder_eq]
  exact ((hf.const_mul α).congr fun ε ↦
    (csitComplexTrunc_const_mul H Z α f x ε).symm).limUnder_eq

/-- $\mathbb{C}$-scalar homogeneity of `csitComplex` for functions analytic in a neighborhood of
`csitSymRect x H Z` with `H > 0` and `Z > 0`. -/
theorem csitComplex_const_mul {f : ℂ → ℂ} {x H Z : ℝ} (α : ℂ)
    (hf : AnalyticOnNhd ℂ f (csitSymRect x H Z)) (hH : 0 < H) (hZ : 0 < Z) :
    csitComplex H Z (fun z ↦ α * f z) x = α * csitComplex H Z f x :=
  csitComplex_const_mul_of_tendsto α (tendsto_csitComplexTrunc hf hH hZ)

/-- Additivity of `csitComplex` for functions analytic in a neighborhood of `csitSymRect x H Z`
with `H > 0` and `Z > 0`. -/
theorem csitComplex_add {f g : ℂ → ℂ} {x H Z : ℝ}
    (hf : AnalyticOnNhd ℂ f (csitSymRect x H Z))
    (hg : AnalyticOnNhd ℂ g (csitSymRect x H Z)) (hH : 0 < H) (hZ : 0 < Z) :
    csitComplex H Z (fun z ↦ f z + g z) x = csitComplex H Z f x + csitComplex H Z g x := by
  have hfg : AnalyticOnNhd ℂ (fun z ↦ f z + g z) (csitSymRect x H Z) := hf.add hg
  rw [csitComplex_def, csitComplex_def, csitComplex_def,
    (tendsto_csitComplexTrunc hfg hH hZ).limUnder_eq,
    (tendsto_csitComplexTrunc hf hH hZ).limUnder_eq,
    (tendsto_csitComplexTrunc hg hH hZ).limUnder_eq]
  obtain ⟨hinner_f, hcont_f⟩ := csitComplex_integrability hf hZ
  obtain ⟨hinner_g, hcont_g⟩ := csitComplex_integrability hg hZ
  have houter_f : IntervalIntegrable
      (fun η : ℝ ↦ ∫ τ in (0 : ℝ)..Z,
        (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) -
          f (((x + η : ℝ) : ℂ) - (τ : ℂ) * Complex.I)) / (2 * Complex.I * (τ : ℂ)))
      volume (-H) H := by
    rw [← uIcc_of_le (by linarith : -H ≤ H)] at hcont_f; exact hcont_f.intervalIntegrable
  have houter_g : IntervalIntegrable
      (fun η : ℝ ↦ ∫ τ in (0 : ℝ)..Z,
        (g (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) -
          g (((x + η : ℝ) : ℂ) - (τ : ℂ) * Complex.I)) / (2 * Complex.I * (τ : ℂ)))
      volume (-H) H := by
    rw [← uIcc_of_le (by linarith : -H ≤ H)] at hcont_g; exact hcont_g.intervalIntegrable
  have hsplit :
      ∫ η in (-H)..H, ∫ τ in (0 : ℝ)..Z,
        ((f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) +
          g (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) -
          (f (((x + η : ℝ) : ℂ) - (τ : ℂ) * Complex.I) +
            g (((x + η : ℝ) : ℂ) - (τ : ℂ) * Complex.I))) / (2 * Complex.I * (τ : ℂ)) =
      ∫ η in (-H)..H,
        ((∫ τ in (0 : ℝ)..Z,
            (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) -
              f (((x + η : ℝ) : ℂ) - (τ : ℂ) * Complex.I)) / (2 * Complex.I * (τ : ℂ))) +
         (∫ τ in (0 : ℝ)..Z,
            (g (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) -
              g (((x + η : ℝ) : ℂ) - (τ : ℂ) * Complex.I)) / (2 * Complex.I * (τ : ℂ)))) := by
    refine intervalIntegral.integral_congr fun η hη ↦ ?_
    rw [uIcc_of_le (by linarith : -H ≤ H)] at hη
    rw [← intervalIntegral.integral_add (hinner_f η hη) (hinner_g η hη)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hsplit, intervalIntegral.integral_add houter_f houter_g, mul_add]

/-- Full $\mathbb{C}$-linearity of `csitComplex` on functions analytic in a neighborhood of
`csitSymRect x H Z` with `H > 0` and `Z > 0`. -/
theorem csitComplex_linear_combination {f g : ℂ → ℂ} {x H Z : ℝ} (α β : ℂ)
    (hf : AnalyticOnNhd ℂ f (csitSymRect x H Z))
    (hg : AnalyticOnNhd ℂ g (csitSymRect x H Z)) (hH : 0 < H) (hZ : 0 < Z) :
    csitComplex H Z (fun z ↦ α * f z + β * g z) x =
      α * csitComplex H Z f x + β * csitComplex H Z g x := by
  rw [csitComplex_add ((analyticOnNhd_const (v := α)).mul hf)
      ((analyticOnNhd_const (v := β)).mul hg) hH hZ,
    csitComplex_const_mul α hf hH hZ, csitComplex_const_mul β hg hH hZ]

private lemma analyticOnNhd_finset_sum {ι : Type*} {s : Finset ι} {g : ι → ℂ → ℂ} {S : Set ℂ}
    (hg : ∀ i ∈ s, AnalyticOnNhd ℂ (g i) S) :
    AnalyticOnNhd ℂ (fun z ↦ ∑ i ∈ s, g i z) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using analyticOnNhd_const (v := (0 : ℂ))
  | @insert a t hat ih =>
    simp only [Finset.sum_insert hat]
    exact (hg a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Finite-sum linearity of `csitComplex` for families of functions analytic in a neighborhood of
`csitSymRect x H Z` with `H > 0` and `Z > 0`. -/
theorem csitComplex_finset_sum {ι : Type*} {s : Finset ι} {g : ι → ℂ → ℂ} {x H Z : ℝ}
    (hg : ∀ i ∈ s, AnalyticOnNhd ℂ (g i) (csitSymRect x H Z)) (hH : 0 < H) (hZ : 0 < Z) :
    csitComplex H Z (fun z ↦ ∑ i ∈ s, g i z) x = ∑ i ∈ s, csitComplex H Z (g i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [csitComplex_zero]
  | @insert a t hat ih =>
    have ha : AnalyticOnNhd ℂ (g a) (csitSymRect x H Z) := hg a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, AnalyticOnNhd ℂ (g i) (csitSymRect x H Z) :=
      fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert hat]
    rw [csitComplex_add ha (analyticOnNhd_finset_sum ht) hH hZ, ih ht]

/-! ### Translation invariance, boundedness, and Schwarz agreement -/

/-- Translation invariance of `csitComplexTrunc`. -/
theorem csitComplexTrunc_translate (H Z : ℝ) (f : ℂ → ℂ) (x x₀ ε : ℝ) :
    csitComplexTrunc H Z (fun z ↦ f (z - (x₀ : ℂ))) x ε = csitComplexTrunc H Z f (x - x₀) ε := by
  rw [csitComplexTrunc_def, csitComplexTrunc_def]
  congr 1
  refine intervalIntegral.integral_congr fun η _ ↦ intervalIntegral.integral_congr fun τ _ ↦ ?_
  congr 2 <;> (congr 1; push_cast; ring)

/-- Translation invariance of `csitComplex`. -/
theorem csitComplex_translate (H Z : ℝ) (f : ℂ → ℂ) (x x₀ : ℝ) :
    csitComplex H Z (fun z ↦ f (z - (x₀ : ℂ))) x = csitComplex H Z f (x - x₀) := by
  rw [csitComplex_def, csitComplex_def]
  congr 1
  funext ε
  exact csitComplexTrunc_translate H Z f x x₀ ε

/-- Pointwise operator bound for `csitComplex` on functions analytic in a neighborhood of
`csitSymRect x H Z` with `‖deriv f x‖ ≤ A` and `‖iteratedDeriv 3 f z‖ ≤ M` on
`csitSymRect x H Z`. -/
theorem norm_csitComplex_le {f : ℂ → ℂ} {x H Z A M : ℝ}
    (hf : AnalyticOnNhd ℂ f (csitSymRect x H Z)) (hH : 0 < H) (hZ : 0 < Z)
    (hA : ‖deriv f (x : ℂ)‖ ≤ A)
    (hM : ∀ z ∈ csitSymRect x H Z, ‖iteratedDeriv 3 f z‖ ≤ M) :
    ‖csitComplex H Z f x‖ ≤ A + (M / 6) * H ^ 2 + (M / 18) * Z ^ 2 := by
  have hrem := norm_csitComplex_sub_deriv_le hf hH hZ hM
  have htri := norm_add_le (csitComplex H Z f x - deriv f (x : ℂ)) (deriv f (x : ℂ))
  rw [sub_add_cancel] at htri
  linarith

/-- Uniform $L^\infty(\mathbb{R})$ operator bound for `csitComplex` when `f` is analytic in a
neighborhood of the closed horizontal strip `{z : ℂ | -Z ≤ z.im ∧ z.im ≤ Z}` with uniform bounds
`‖deriv f y‖ ≤ A` along `ℝ` and `‖iteratedDeriv 3 f z‖ ≤ M` on the strip. -/
theorem norm_csitComplex_le_of_strip {f : ℂ → ℂ} {H Z A M : ℝ}
    (hf : AnalyticOnNhd ℂ f {z : ℂ | -Z ≤ z.im ∧ z.im ≤ Z}) (hH : 0 < H) (hZ : 0 < Z)
    (hA : ∀ y : ℝ, ‖deriv f (y : ℂ)‖ ≤ A)
    (hM : ∀ z : ℂ, -Z ≤ z.im → z.im ≤ Z → ‖iteratedDeriv 3 f z‖ ≤ M) (x : ℝ) :
    ‖csitComplex H Z f x‖ ≤ A + (M / 6) * H ^ 2 + (M / 18) * Z ^ 2 := by
  have hsub : csitSymRect x H Z ⊆ {z : ℂ | -Z ≤ z.im ∧ z.im ≤ Z} := fun z hz ↦ by
    rw [mem_csitSymRect_iff] at hz
    exact ⟨hz.2.2.1, hz.2.2.2⟩
  exact norm_csitComplex_le (hf.mono hsub) hH hZ (hA x)
    fun z hz ↦ hM z (hsub hz).1 (hsub hz).2

/-- For a function obeying Schwarz reflection `f (starRingEnd ℂ z) = starRingEnd ℂ (f z)` on
`csitRect x H Z`, the truncated $\mathbb{C}$-linear Schwarz-symmetric CSIT agrees with
`(csitTrunc H Z f x ε : ℂ)` for `0 < ε ≤ Z` and `0 < H`. -/
theorem csitComplexTrunc_eq_of_conj_symm {H Z : ℝ} {f : ℂ → ℂ} {x ε : ℝ}
    (hε : 0 < ε) (hZ : ε ≤ Z) (hH : 0 < H)
    (hsymm : ∀ z ∈ csitRect x H Z, f (starRingEnd ℂ z) = starRingEnd ℂ (f z)) :
    csitComplexTrunc H Z f x ε = (csitTrunc H Z f x ε : ℂ) := by
  rw [csitComplexTrunc_def, csitTrunc_def, Complex.ofReal_mul]
  congr 1
  rw [← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun η hη ↦ ?_
  rw [uIcc_of_le (by linarith : -H ≤ H)] at hη
  rw [← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le hZ] at hτ
  have hmem := add_add_mul_I_mem_csitRect (x := x) (H := H) (Z := Z) hη ⟨hε.le.trans hτ.1, hτ.2⟩
  have hconj_arg : starRingEnd ℂ (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) =
      ((x + η : ℝ) : ℂ) - (τ : ℂ) * Complex.I := by
    simp [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, sub_eq_add_neg]
  have hsym := hsymm _ hmem
  rw [hconj_arg] at hsym
  rw [hsym, Complex.sub_conj, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
    mul_assoc (2 : ℂ), mul_comm ((_ : ℝ) : ℂ) Complex.I, ← mul_assoc (2 : ℂ),
    mul_div_mul_left _ _ (mul_ne_zero two_ne_zero Complex.I_ne_zero)]

/-- For a function analytic in a neighborhood of `csitSymRect x H Z` (`H > 0`, `Z > 0`) and
obeying Schwarz reflection `f (starRingEnd ℂ z) = starRingEnd ℂ (f z)` on `csitRect x H Z`,
`csitComplex H Z f x` agrees with `(csit H Z f x : ℂ)`. -/
theorem csitComplex_eq_of_conj_symm {f : ℂ → ℂ} {x H Z : ℝ}
    (hf : AnalyticOnNhd ℂ f (csitSymRect x H Z)) (hH : 0 < H) (hZ : 0 < Z)
    (hsymm : ∀ z ∈ csitRect x H Z, f (starRingEnd ℂ z) = starRingEnd ℂ (f z)) :
    csitComplex H Z f x = (csit H Z f x : ℂ) := by
  have hlim := tendsto_csitComplexTrunc hf hH hZ
  have h_eq : csitComplexTrunc H Z f x =ᶠ[𝓝[>] 0] fun ε ↦ (csitTrunc H Z f x ε : ℂ) := by
    filter_upwards [Ioo_mem_nhdsGT hZ] with ε hε
    exact csitComplexTrunc_eq_of_conj_symm hε.1 hε.2.le hH hsymm
  set L : ℂ := ((1 / (2 * H * Z) : ℝ) : ℂ) *
    ∫ η in (-H)..H, ∫ τ in (0 : ℝ)..Z,
      (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) -
        f (((x + η : ℝ) : ℂ) - (τ : ℂ) * Complex.I)) / (2 * Complex.I * (τ : ℂ))
  have hlim_real : Tendsto (fun ε : ℝ ↦ (csitTrunc H Z f x ε : ℂ)) (𝓝[>] 0) (𝓝 L) :=
    hlim.congr' h_eq
  have hre : Tendsto (csitTrunc H Z f x) (𝓝[>] 0) (𝓝 L.re) :=
    (Complex.continuous_re.continuousAt.tendsto.comp hlim_real).congr fun _ ↦ by simp
  have him : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[>] 0) (𝓝 L.im) :=
    (Complex.continuous_im.continuousAt.tendsto.comp hlim_real).congr fun _ ↦ by simp
  have hLim0 : L.im = 0 := tendsto_nhds_unique him tendsto_const_nhds
  rw [csitComplex_def, csit_def, hlim.limUnder_eq, hre.limUnder_eq]
  exact Complex.ext rfl (by simp [hLim0])

/-! ### Sharpness witness for complex-valued functions -/

/-- Exact evaluation of `csitComplex` on the purely complex cubic `z ↦ Complex.I * z ^ 3`,
showing that the error `(H ^ 2 - Z ^ 2 / 3) * i` attains both constants `1 / 6` and `1 / 18` in
`norm_csitComplex_sub_deriv_le` (since `‖iteratedDeriv 3 (fun z ↦ I * z ^ 3) z‖ = 6`). -/
theorem csitComplex_mul_I_cube {H Z : ℝ} (hH : 0 < H) (hZ : 0 < Z) (x : ℝ) :
    csitComplex H Z (fun z : ℂ ↦ Complex.I * z ^ 3) x =
      Complex.I * ((3 * x ^ 2 + H ^ 2 - Z ^ 2 / 3 : ℝ) : ℂ) := by
  have hf : AnalyticOnNhd ℂ (fun z : ℂ ↦ Complex.I * z ^ 3) (csitSymRect x H Z) :=
    analyticOnNhd_of_differentiable (by fun_prop) _
  rw [csitComplex_def, (tendsto_csitComplexTrunc hf hH hZ).limUnder_eq]
  have hinner : ∀ η : ℝ,
      ∫ τ in (0 : ℝ)..Z,
        (Complex.I * (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) ^ 3 -
          Complex.I * (((x + η : ℝ) : ℂ) - (τ : ℂ) * Complex.I) ^ 3) /
          (2 * Complex.I * (τ : ℂ)) =
        Complex.I * ((3 * (x + η) ^ 2 * Z - Z ^ 3 / 3 : ℝ) : ℂ) := fun η ↦ by
    have hcongr :
        ∫ τ in (0 : ℝ)..Z,
          (Complex.I * (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) ^ 3 -
            Complex.I * (((x + η : ℝ) : ℂ) - (τ : ℂ) * Complex.I) ^ 3) /
            (2 * Complex.I * (τ : ℂ)) =
        ∫ τ in (0 : ℝ)..Z,
          Complex.I * ((3 * (x + η) ^ 2 - τ ^ 2 : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with τ hτ
      rw [uIoc_of_le hZ.le] at hτ
      have h2Iτ : (2 * Complex.I * (τ : ℂ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
          (Complex.ofReal_ne_zero.mpr hτ.1.ne')
      have hnum :
          Complex.I * (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) ^ 3 -
            Complex.I * (((x + η : ℝ) : ℂ) - (τ : ℂ) * Complex.I) ^ 3 =
          (2 * Complex.I * (τ : ℂ)) * (Complex.I * ((3 * (x + η) ^ 2 - τ ^ 2 : ℝ) : ℂ)) := by
        push_cast
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        have hI4 : Complex.I ^ 4 = 1 := by
          rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, hI2]; norm_num
        linear_combination 2 * (τ : ℂ) ^ 3 * hI4 + 2 * (τ : ℂ) ^ 3 * hI2
      rw [hnum, mul_div_cancel_left₀ _ h2Iτ]
    rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    congr 2
    rw [intervalIntegral.integral_sub intervalIntegrable_const
        ((by fun_prop : Continuous fun τ : ℝ ↦ τ ^ 2).intervalIntegrable 0 Z),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, integral_pow, zero_pow (by norm_num)]
    ring
  simp_rw [hinner, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  have houter : ∫ η in (-H)..H, (3 * (x + η) ^ 2 * Z - Z ^ 3 / 3) =
      2 * H * Z * (3 * x ^ 2 + H ^ 2 - Z ^ 2 / 3) := by
    have hprim : ∀ η ∈ uIcc (-H) H,
        HasDerivAt (fun t : ℝ ↦ (x + t) ^ 3 * Z - Z ^ 3 / 3 * t)
          (3 * (x + η) ^ 2 * Z - Z ^ 3 / 3) η := fun η _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ (x + t) ^ 3 * Z) (3 * (x + η) ^ 2 * Z) η := by
        refine ((((hasDerivAt_id η).const_add x).pow 3).mul_const Z).congr_deriv ?_
        norm_num
      have h2 : HasDerivAt (fun t : ℝ ↦ Z ^ 3 / 3 * t) (Z ^ 3 / 3) η := by
        simpa using (hasDerivAt_id η).const_mul (Z ^ 3 / 3)
      exact h1.sub h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      ((by fun_prop : Continuous fun η : ℝ ↦ 3 * (x + η) ^ 2 * Z - Z ^ 3 / 3).intervalIntegrable
        (-H) H)]
    ring
  rw [houter, mul_left_comm, ← Complex.ofReal_mul]
  congr 2
  field_simp [hH.ne', hZ.ne']

end Papers.arxiv_2512_09459
