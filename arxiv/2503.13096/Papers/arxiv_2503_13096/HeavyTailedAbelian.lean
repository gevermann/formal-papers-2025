module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Cypres Verbeeck and Nikolaos Sfakianakis,
"Beyond Classical Diffusion: Fractional Derivatives in Transport and Stochastic Systems",
arXiv:2503.13096 (v1), https://arxiv.org/abs/2503.13096. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv-2503.13096/README.md.
-/

public import Papers.arxiv_2503_13096.FractionalDerivatives
public import Papers.arxiv_2503_13096.MontrollWeiss

/-!
# Rescaled CTRW Densities and Heavy-Tailed Power-Law Abelian Theorems

Formalizes the rescaled CTRW transforms and power-law Abelian asymptotics of Section 2.4
(`\label{subdifflim}`, `\label{tNxN}`–`\label{asFw}`, `ex_article.tex`, lines 463–527) of Cypres
Verbeeck and Nikolaos Sfakianakis, *"Beyond Classical Diffusion: Fractional Derivatives in Transport
and Stochastic Systems"* (`arXiv:2503.13096v1`), under standard Lean axioms:

1. **Rescaled CTRW densities and transforms**: `ctrwEpoch_zero_mul`, `ctrwPosition_zero_mul`,
   `rescaledWaitingPDF`, `rescaledJumpPDF`, mass-preservation identities, Laplace/Fourier scaling,
   and `montrollWeissTransform_rescaled`.
2. **Heavy-tailed power-law Abelian theorems**: `powerLawLaplaceConst`, `powerLawFourierConst`,
   `tendsto_one_sub_oneSidedLaplace_powerLaw`, `tendsto_one_sub_angularFourier_powerLaw`, and
   `tendsto_one_sub_angularFourier_of_asymptoticForm`.

## Source correspondence

* `\label{tNxN}`–`\label{MontrollWeissscaled}` (`ex_article.tex`, lines 465–505):
  `ctrwEpoch_zero_mul`, `ctrwPosition_zero_mul`, `rescaledWaitingPDF`, `rescaledJumpPDF`,
  `integral_rescaledWaitingPDF`, `integral_rescaledJumpPDF`, `integrable_rescaledJumpPDF`,
  `oneSidedLaplace_rescaledWaitingPDF`, `angularFourier_rescaledJumpPDF`,
  `montrollWeissTransform_rescaled`.
* `\label{asphi}`–`\label{asFw}` (`ex_article.tex`, lines 506–527): `powerLawLaplaceConst`,
  `powerLawFourierConst`, `tendsto_one_sub_oneSidedLaplace_powerLaw`,
  `tendsto_one_sub_angularFourier_powerLaw`, `tendsto_one_sub_angularFourier_of_asymptoticForm`.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_13096

open Complex Filter MeasureTheory Set
open scoped ENNReal NNReal Real Topology

/-! ### Section 1: Rescaled CTRW Densities and Integral-Transform Scaling -/

section RescaledCTRW

/-- Rescaling individual waiting intervals by $r$ scales `ctrwEpoch 0` by $r$. -/
theorem ctrwEpoch_zero_mul (r : ℝ) (τ : ℕ → ℝ) (n : ℕ) :
    ctrwEpoch 0 (fun i ↦ r * τ i) n = r * ctrwEpoch 0 τ n := by simp [ctrwEpoch_def, Finset.mul_sum]

/-- Rescaling individual jump displacements by $h$ scales `ctrwPosition 0` by $h$. -/
theorem ctrwPosition_zero_mul {Ω : Type*} (h : ℝ) (ξ : ℕ → Ω → ℝ) (T : ℕ → Ω → ℝ≥0) (t : ℝ≥0)
    (v : Ω) : ctrwPosition 0 (fun i v' ↦ h * ξ i v') T t v = h * ctrwPosition 0 ξ T t v := by
  simp [ctrwPosition_def, Finset.mul_sum]

/-- Rescaled waiting-time probability density $\eta_r(\tau) = \eta(\tau / r) / r$. -/
def rescaledWaitingPDF (r : ℝ) (η : ℝ → ℝ) (τ : ℝ) : ℝ := η (τ / r) / r

lemma rescaledWaitingPDF_def (r : ℝ) (η : ℝ → ℝ) (τ : ℝ) :
    rescaledWaitingPDF r η τ = η (τ / r) / r := by rfl

/-- Rescaled jump-length probability density $w_h(x) = w(x / h) / h$. -/
def rescaledJumpPDF (h : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ := w (x / h) / h

lemma rescaledJumpPDF_def (h : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    rescaledJumpPDF h w x = w (x / h) / h := by rfl

/-- Mass preservation of `rescaledWaitingPDF` on $(0, \infty)$ for $r > 0$. -/
theorem integral_rescaledWaitingPDF {r : ℝ} (hr : 0 < r) (η : ℝ → ℝ) :
    (∫ τ in Ioi (0 : ℝ), rescaledWaitingPDF r η τ) = ∫ u in Ioi (0 : ℝ), η u := by
  have hind : Set.indicator (Ioi (0 : ℝ)) (rescaledWaitingPDF r η) =
      fun τ ↦ r⁻¹ * Set.indicator (Ioi (0 : ℝ)) η (r⁻¹ * τ) := by
    ext τ; by_cases hτ : τ ∈ Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hτ, Set.indicator_of_mem (mul_pos (inv_pos.mpr hr) hτ),
        rescaledWaitingPDF]; ring
    · have hu : r⁻¹ * τ ∉ Ioi (0 : ℝ) := fun h ↦ hτ (by
        have := mul_pos hr h; rwa [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at this)
      rw [Set.indicator_of_notMem hτ, Set.indicator_of_notMem hu, mul_zero]
  rw [← integral_indicator measurableSet_Ioi, hind, integral_const_mul,
    Measure.integral_comp_mul_left (Set.indicator (Ioi (0 : ℝ)) η) r⁻¹, inv_inv, abs_of_pos hr,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul, integral_indicator measurableSet_Ioi]

/-- Mass preservation of `rescaledJumpPDF` on $\mathbb{R}$ for $h > 0$. -/
theorem integral_rescaledJumpPDF {h : ℝ} (hh : 0 < h) (w : ℝ → ℝ) :
    (∫ x : ℝ, rescaledJumpPDF h w x) = ∫ u : ℝ, w u := by
  rw [show rescaledJumpPDF h w = fun x ↦ h⁻¹ * w (h⁻¹ * x) by
      ext x; simp [rescaledJumpPDF, div_eq_mul_inv, mul_comm], integral_const_mul,
    Measure.integral_comp_mul_left w h⁻¹, inv_inv, abs_of_pos hh, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hh.ne', one_mul]

/-- Integrability of `rescaledJumpPDF h w` for $h > 0$ and $w \in L^1(\mathbb{R})$. -/
theorem integrable_rescaledJumpPDF {h : ℝ} (hh : 0 < h) {w : ℝ → ℝ} (hw : Integrable w volume) :
    Integrable (rescaledJumpPDF h w) volume := by
  rw [show rescaledJumpPDF h w = fun x ↦ h⁻¹ * w (h⁻¹ * x) by
    ext x; simp [rescaledJumpPDF, div_eq_mul_inv, mul_comm]]
  exact (hw.comp_mul_left' (inv_ne_zero hh.ne')).const_mul h⁻¹

/-- Unilateral Laplace transform of `rescaledWaitingPDF`: $\mathcal{L}[\eta_r](s) =
\mathcal{L}[\eta](r s)$ for $r > 0$. -/
theorem oneSidedLaplace_rescaledWaitingPDF {r : ℝ} (hr : 0 < r) (η : ℝ → ℝ) (s : ℂ) :
    PaleyWiener.oneSidedLaplace (fun τ ↦ (rescaledWaitingPDF r η τ : ℂ)) s =
      PaleyWiener.oneSidedLaplace (fun τ ↦ (η τ : ℂ)) ((r : ℂ) * s) := by
  let F : ℝ → ℂ := Set.indicator (Ioi (0 : ℝ))
    (fun u ↦ Complex.exp (-((r : ℂ) * s) * (u : ℂ)) * (η u : ℂ))
  have hind : Set.indicator (Ioi (0 : ℝ))
      (fun τ ↦ Complex.exp (-s * (τ : ℂ)) * (rescaledWaitingPDF r η τ : ℂ)) =
      fun τ ↦ ((r⁻¹ : ℝ) : ℂ) * F (r⁻¹ * τ) := by
    ext τ; by_cases hτ : τ ∈ Ioi (0 : ℝ)
    · dsimp only [F]; rw [Set.indicator_of_mem hτ,
        Set.indicator_of_mem (mul_pos (inv_pos.mpr hr) hτ), rescaledWaitingPDF,
        show -((r : ℂ) * s) * ((r⁻¹ * τ : ℝ) : ℂ) = -s * (τ : ℂ) by push_cast; field_simp [hr.ne']]
      push_cast; ring
    · have hu : r⁻¹ * τ ∉ Ioi (0 : ℝ) := fun h ↦ hτ (by
        have := mul_pos hr h; rwa [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at this)
      dsimp only [F]; rw [Set.indicator_of_notMem hτ, Set.indicator_of_notMem hu, mul_zero]
  have hrc : ((r⁻¹ : ℝ) : ℂ) * (r : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hr.ne', Complex.ofReal_one]
  rw [PaleyWiener.oneSidedLaplace_def, PaleyWiener.oneSidedLaplace_def,
    ← integral_indicator measurableSet_Ioi, hind, integral_const_mul,
    Measure.integral_comp_mul_left F r⁻¹, inv_inv, abs_of_pos hr, Complex.real_smul, ← mul_assoc,
    hrc, one_mul, integral_indicator measurableSet_Ioi]

/-- Angular Fourier transform of `rescaledJumpPDF`: $\mathcal{F}[w_h](k) = \mathcal{F}[w](h k)$ for
$h > 0$. -/
theorem angularFourier_rescaledJumpPDF {h : ℝ} (hh : 0 < h) (w : ℝ → ℝ) (k : ℝ) :
    angularFourier (fun x ↦ (rescaledJumpPDF h w x : ℂ)) k =
      angularFourier (fun x ↦ (w x : ℂ)) (h * k) := by
  let G : ℝ → ℂ := fun u ↦ Complex.exp (-(Complex.I * ((h * k : ℝ) : ℂ) * (u : ℂ))) * (w u : ℂ)
  have hrew : (fun x : ℝ ↦
      Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) * (rescaledJumpPDF h w x : ℂ)) =
      fun x ↦ ((h⁻¹ : ℝ) : ℂ) * G (h⁻¹ * x) := by
    ext x; dsimp only [G]; rw [rescaledJumpPDF,
      show -(Complex.I * ((h * k : ℝ) : ℂ) * ((h⁻¹ * x : ℝ) : ℂ)) =
        -(Complex.I * (k : ℂ) * (x : ℂ)) by push_cast; field_simp [hh.ne'],
      show x / h = h⁻¹ * x by ring]; push_cast; ring
  have hhc : ((h⁻¹ : ℝ) : ℂ) * (h : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hh.ne', Complex.ofReal_one]
  rw [angularFourier_def, angularFourier_def, hrew, integral_const_mul,
    Measure.integral_comp_mul_left G h⁻¹, inv_inv, abs_of_pos hh, Complex.real_smul, ← mul_assoc,
    hhc, one_mul]

/-- Rescaled Montroll–Weiss Fourier–Laplace transform for $r > 0$ and $h > 0$. -/
theorem montrollWeissTransform_rescaled {r h : ℝ} (hr : 0 < r) (hh : 0 < h) (p₀ w η : ℝ → ℝ)
    (k : ℝ) (s : ℂ) :
    montrollWeissTransform p₀ (rescaledJumpPDF h w) (rescaledWaitingPDF r η) k s =
      angularFourier (fun x ↦ (p₀ x : ℂ)) k / s *
        ((1 - PaleyWiener.oneSidedLaplace (fun τ ↦ (η τ : ℂ)) ((r : ℂ) * s)) /
          (1 - angularFourier (fun x ↦ (w x : ℂ)) (h * k) *
            PaleyWiener.oneSidedLaplace (fun τ ↦ (η τ : ℂ)) ((r : ℂ) * s))) := by
  rw [montrollWeissTransform_def, oneSidedLaplace_rescaledWaitingPDF hr,
    angularFourier_rescaledJumpPDF hh]

end RescaledCTRW

/-! ### Section 2: Heavy-Tailed Power-Law Abelian Theorems -/

section HeavyTailedAbelian

/-- Asymptotic Laplace constant $c_1 = A \Gamma(1 - \beta) / \beta$. -/
def powerLawLaplaceConst (A β : ℝ) : ℝ := A * Real.Gamma (1 - β) / β

lemma powerLawLaplaceConst_def (A β : ℝ) :
    powerLawLaplaceConst A β = A * Real.Gamma (1 - β) / β := by rfl

/-- Positivity of `powerLawLaplaceConst A β` for $A > 0$ and $\beta \in (0, 1)$. -/
theorem powerLawLaplaceConst_pos {A β : ℝ} (hA : 0 < A) (hβ : β ∈ Ioo 0 1) :
    0 < powerLawLaplaceConst A β :=
  div_pos (mul_pos hA (Real.Gamma_pos_of_pos (by linarith [hβ.2]))) hβ.1

/-- Asymptotic Fourier constant $c_2 = b \pi / (\Gamma(1 + \alpha) \sin(\alpha \pi / 2))$. -/
def powerLawFourierConst (b α : ℝ) : ℝ :=
  b * Real.pi / (Real.Gamma (1 + α) * Real.sin (α * Real.pi / 2))

lemma powerLawFourierConst_def (b α : ℝ) :
    powerLawFourierConst b α = b * Real.pi / (Real.Gamma (1 + α) * Real.sin (α * Real.pi / 2)) :=
  by rfl

/-- Positivity of `powerLawFourierConst b α` for $b > 0$ and $\alpha \in (0, 2)$. -/
theorem powerLawFourierConst_pos {b α : ℝ} (hb : 0 < b) (hα : α ∈ Ioo 0 2) :
    0 < powerLawFourierConst b α := by
  have hG : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by linarith [hα.1])
  have hsin : 0 < Real.sin (α * Real.pi / 2) := Real.sin_pos_of_pos_of_lt_pi
    (by nlinarith [hα.1, Real.pi_pos]) (by nlinarith [hα.2, Real.pi_pos])
  rw [powerLawFourierConst]; positivity

private lemma tendsto_rescaled_powerLaw_kernel {γ p C A : ℝ} {K : ℝ → ℂ} {f : ℝ → ℝ}
    (hγ0 : 0 < γ) (hγp : γ < p) (hC : 0 ≤ C) (hK_meas : Measurable K)
    (hK_near : ∀ u > 0, ‖K u‖ ≤ C * u ^ p)
    (hK_int : IntegrableOn (fun u : ℝ ↦ ‖K u‖ * u ^ (-(1 + γ))) (Ioi 0) volume)
    (hf_int : IntegrableOn f (Ioi 0) volume)
    (hKf_int : ∀ r > 0, IntegrableOn (fun τ : ℝ ↦ K (r * τ) * (f τ : ℂ)) (Ioi 0) volume)
    (hf_tail : Tendsto (fun τ : ℝ ↦ τ ^ (1 + γ) * f τ) atTop (𝓝 A)) :
    Tendsto (fun r : ℝ ↦ (∫ τ in Ioi (0 : ℝ), K (r * τ) * (f τ : ℂ)) / ((r ^ γ : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 ((A : ℂ) * ∫ u in Ioi (0 : ℝ), K u * ((u ^ (-(1 + γ)) : ℝ) : ℂ))) := by
  have hp0 : 0 < p := hγ0.trans hγp
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hf_tail 1 zero_lt_one
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  let B : ℝ := |A| + 1
  have hbound : ∀ τ ≥ M, |τ ^ (1 + γ) * f τ| ≤ B := fun τ hτ ↦ by
    have hd := hM₀ τ ((le_max_left M₀ 1).trans hτ)
    rw [Real.dist_eq] at hd; linarith [abs_sub_abs_le_abs_sub (τ ^ (1 + γ) * f τ) A]
  let J₁ : ℝ → ℂ := fun r ↦ (∫ τ in Ioc 0 M, K (r * τ) * (f τ : ℂ)) / ((r ^ γ : ℝ) : ℂ)
  let J₂ : ℝ → ℂ := fun r ↦ (∫ τ in Ioi M, K (r * τ) * (f τ : ℂ)) / ((r ^ γ : ℝ) : ℂ)
  have hsplit : ∀ r > 0, (∫ τ in Ioi (0 : ℝ), K (r * τ) * (f τ : ℂ)) / ((r ^ γ : ℝ) : ℂ) =
      J₁ r + J₂ r := fun r hr ↦ by
    rw [← Ioc_union_Ioi_eq_Ioi hM_pos.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((hKf_int r hr).mono_set Ioc_subset_Ioi_self)
      ((hKf_int r hr).mono_set (Ioi_subset_Ioi hM_pos.le)), add_div]
  have hJ₁ : Tendsto J₁ (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let C₁ : ℝ := C * M ^ p * ∫ τ in Ioc 0 M, ‖f τ‖
    have hle : ∀ r > (0 : ℝ), ‖J₁ r‖ ≤ C₁ * r ^ (p - γ) := fun r hr ↦ by
      have hpt : ∀ τ ∈ Ioc 0 M, ‖K (r * τ) * (f τ : ℂ)‖ ≤ (C * r ^ p * M ^ p) * ‖f τ‖ :=
        fun τ hτ ↦ by
          rw [norm_mul, Complex.norm_real]
          have hb := hK_near (r * τ) (mul_pos hr hτ.1)
          rw [Real.mul_rpow hr.le hτ.1.le, ← mul_assoc] at hb
          exact mul_le_mul_of_nonneg_right (hb.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hτ.1.le hτ.2 hp0.le) (mul_nonneg hC (Real.rpow_nonneg hr.le p))))
            (norm_nonneg _)
      have hnum : ‖∫ τ in Ioc 0 M, K (r * τ) * (f τ : ℂ)‖ ≤
          (C * r ^ p * M ^ p) * ∫ τ in Ioc 0 M, ‖f τ‖ :=
        (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
          (((hKf_int r hr).mono_set Ioc_subset_Ioi_self).norm)
          ((hf_int.mono_set Ioc_subset_Ioi_self).norm.const_mul _) measurableSet_Ioc hpt).trans_eq
          (integral_const_mul _ _))
      dsimp only [J₁]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hr.le γ)]
      exact (div_le_div_of_nonneg_right hnum (Real.rpow_pos_of_pos hr γ).le).trans_eq
        (by rw [show (C * r ^ p * M ^ p) * (∫ τ in Ioc 0 M, ‖f τ‖) / r ^ γ =
          C₁ * (r ^ p / r ^ γ) by dsimp only [C₁]; ring, ← Real.rpow_sub hr p γ])
    have hc : Continuous (fun r : ℝ ↦ C₁ * r ^ (p - γ)) :=
      continuous_const.mul (Real.continuous_rpow_const (by linarith))
    exact squeeze_zero' (eventually_nhdsWithin_of_forall fun _ _ ↦ norm_nonneg _)
      (eventually_nhdsWithin_of_forall hle)
      (by simpa [Real.zero_rpow (by linarith : (p - γ : ℝ) ≠ 0)] using
        (hc.tendsto 0).mono_left nhdsWithin_le_nhds)
  have hJ₂ : Tendsto J₂ (𝓝[>] 0)
      (𝓝 ((A : ℂ) * ∫ u in Ioi (0 : ℝ), K u * ((u ^ (-(1 + γ)) : ℝ) : ℂ))) := by
    let F : ℝ → ℝ → ℂ := fun r u ↦ Set.indicator (Ioi (r * M))
      (fun u ↦ K u * ((u ^ (-(1 + γ)) : ℝ) : ℂ) *
        ((((r⁻¹ * u) ^ (1 + γ) * f (r⁻¹ * u)) : ℝ) : ℂ)) u
    have hJ₂_eq : ∀ r > (0 : ℝ), J₂ r = ∫ u in Ioi (0 : ℝ), F r u := fun r hr ↦ by
      let G : ℝ → ℂ := Set.indicator (Ioi M) (fun τ ↦ K (r * τ) * (f τ : ℂ))
      have hG : J₂ r = (((r ^ γ)⁻¹ * r⁻¹ : ℝ) : ℂ) * ∫ u : ℝ, G (r⁻¹ * u) := by
        dsimp only [J₂]; rw [div_eq_inv_mul, ← integral_indicator measurableSet_Ioi,
          Measure.integral_comp_mul_left G r⁻¹, inv_inv, abs_of_pos hr, Complex.real_smul,
          ← mul_assoc]
        congr 1; rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]; congr 1
        rw [mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]
      rw [hG, ← integral_const_mul, ← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      by_cases hum : u ∈ Ioi (r * M)
      · have hu0 : u ∈ Ioi (0 : ℝ) := (mul_pos hr hM_pos).trans hum
        have hτm : r⁻¹ * u ∈ Ioi M := by
          have := mul_lt_mul_of_pos_left hum (inv_pos.mpr hr)
          rwa [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul] at this
        dsimp only [G, F]
        rw [Set.indicator_of_mem hτm, Set.indicator_of_mem hu0, Set.indicator_of_mem hum,
          ← mul_assoc r r⁻¹ u, mul_inv_cancel₀ hr.ne', one_mul]
        have hscale : (r ^ γ)⁻¹ * r⁻¹ * f (r⁻¹ * u) =
            u ^ (-(1 + γ)) * ((r⁻¹ * u) ^ (1 + γ) * f (r⁻¹ * u)) := by
          rw [Real.mul_rpow (inv_nonneg.mpr hr.le) hu0.le, Real.inv_rpow hr.le,
            Real.rpow_add hr, Real.rpow_one]
          have h3 : u ^ (-(1 + γ)) * u ^ (1 + γ) = 1 := by
            rw [← Real.rpow_add hu0, neg_add_cancel, Real.rpow_zero]
          calc (r ^ γ)⁻¹ * r⁻¹ * f (r⁻¹ * u)
              = (r ^ γ)⁻¹ * r⁻¹ * (u ^ (-(1 + γ)) * u ^ (1 + γ)) * f (r⁻¹ * u) := by
                rw [h3, mul_one]
            _ = u ^ (-(1 + γ)) * (((r * r ^ γ)⁻¹ * u ^ (1 + γ)) * f (r⁻¹ * u)) := by
                rw [mul_inv_rev]; ring
        have hscC := congrArg Complex.ofReal hscale
        push_cast at hscC ⊢; linear_combination K u * hscC
      · have hτm : r⁻¹ * u ∉ Ioi M := fun h ↦ hum (by
          have := mul_lt_mul_of_pos_left h hr
          rwa [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at this)
        dsimp only [G, F]; by_cases hu0 : u ∈ Ioi (0 : ℝ)
        · rw [Set.indicator_of_notMem hτm, Set.indicator_of_mem hu0, Set.indicator_of_notMem hum,
            mul_zero]
        · rw [Set.indicator_of_notMem hτm, Set.indicator_of_notMem hu0, mul_zero]
    let bound : ℝ → ℝ := fun u ↦ B * (‖K u‖ * u ^ (-(1 + γ)))
    let flim : ℝ → ℂ := fun u ↦ (A : ℂ) * (K u * ((u ^ (-(1 + γ)) : ℝ) : ℂ))
    have hF_meas : ∀ᶠ r in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F r) (volume.restrict (Ioi 0)) := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      have hf_meas : AEStronglyMeasurable (fun u : ℝ ↦ f (r⁻¹ * u)) (volume.restrict (Ioi 0)) := by
        refine ((hf_int.integrable_indicator measurableSet_Ioi).comp_mul_left'
          (inv_ne_zero hr.ne')).aestronglyMeasurable.restrict.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
        exact Set.indicator_of_mem (mul_pos (inv_pos.mpr hr) hu) _
      exact AEStronglyMeasurable.indicator ((hK_meas.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable
          (measurable_id'.pow_const (-(1 + γ))).aestronglyMeasurable)).mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable
          (((measurable_const.mul measurable_id').pow_const
            (1 + γ)).aestronglyMeasurable.mul hf_meas))) measurableSet_Ioi
    have hF_bound : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        ∀ᵐ u ∂volume.restrict (Ioi 0), ‖F r u‖ ≤ bound u := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      dsimp only [F, bound]; by_cases hum : u ∈ Ioi (r * M)
      · have hτm : M ≤ r⁻¹ * u := by
          have := mul_lt_mul_of_pos_left hum (inv_pos.mpr hr)
          rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul] at this; exact this.le
        rw [Set.indicator_of_mem hum, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg hu.le _), Real.norm_eq_abs,
          mul_comm (‖K u‖ * u ^ (-(1 + γ))) _]
        exact mul_le_mul_of_nonneg_right (hbound _ hτm)
          (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hu.le _))
      · rw [Set.indicator_of_notMem hum, norm_zero]
        exact mul_nonneg (by dsimp only [B]; positivity)
          (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hu.le _))
    have h_lim : ∀ᵐ u ∂volume.restrict (Ioi 0), Tendsto (fun r ↦ F r u) (𝓝[>] 0) (𝓝 (flim u)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      have hev : (fun r : ℝ ↦ F r u) =ᶠ[𝓝[>] 0] fun r ↦
          K u * ((u ^ (-(1 + γ)) : ℝ) : ℂ) * ((((r⁻¹ * u) ^ (1 + γ) * f (r⁻¹ * u)) : ℝ) : ℂ) := by
        filter_upwards [Ioo_mem_nhdsGT (div_pos hu hM_pos)] with r hr
        exact Set.indicator_of_mem ((lt_div_iff₀ hM_pos).mp hr.2) _
      have htail_u : Tendsto (fun r : ℝ ↦ ((((r⁻¹ * u) ^ (1 + γ) * f (r⁻¹ * u)) : ℝ) : ℂ))
          (𝓝[>] 0) (𝓝 (A : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp
          (hf_tail.comp (Filter.Tendsto.atTop_mul_const hu tendsto_inv_nhdsGT_zero))
      have hm : Tendsto (fun r : ℝ ↦ K u * ((u ^ (-(1 + γ)) : ℝ) : ℂ) *
          ((((r⁻¹ * u) ^ (1 + γ) * f (r⁻¹ * u)) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (flim u)) := by
        simpa only [flim, mul_comm (A : ℂ)] using
          (tendsto_const_nhds (x := K u * ((u ^ (-(1 + γ)) : ℝ) : ℂ))).mul htail_u
      exact Tendsto.congr' hev.symm hm
    have hdct := tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bound
      (hK_int.const_mul B) h_lim
    dsimp only [flim] at hdct; rw [integral_const_mul] at hdct
    exact hdct.congr' (by filter_upwards [self_mem_nhdsWithin] with r hr; exact (hJ₂_eq r hr).symm)
  simpa only [zero_add] using (hJ₁.add hJ₂).congr'
    (by filter_upwards [self_mem_nhdsWithin] with r hr; exact (hsplit r hr).symm)

private lemma norm_one_sub_cexp_neg_mul_le {z : ℂ} (hz : 0 ≤ z.re) {u : ℝ} (hu : 0 ≤ u) :
    ‖1 - Complex.exp (-(z * (u : ℂ)))‖ ≤ ‖z‖ * u := by
  have hderiv : ∀ v ∈ uIcc (0 : ℝ) u, HasDerivAt (fun t : ℝ ↦ -Complex.exp (-(z * (t : ℂ))))
      (z * Complex.exp (-(z * (v : ℂ)))) v := fun v _ ↦
    (((((hasDerivAt_id v).ofReal_comp).const_mul z).neg.cexp).neg).congr_deriv (by simp; ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 u)
  have hsub : 1 - Complex.exp (-(z * (u : ℂ))) =
      ∫ v in Ioc (0 : ℝ) u, z * Complex.exp (-(z * (v : ℂ))) := by
    rw [← intervalIntegral.integral_of_le hu]
    simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero] at hftc
    linear_combination -hftc
  rw [hsub]; refine (norm_integral_le_integral_norm _).trans ?_
  refine (setIntegral_mono_on (Continuous.integrableOn_Ioc (by fun_prop))
    (integrableOn_const (C := ‖z‖) (hs := by simp)) measurableSet_Ioc fun v hv ↦ ?_).trans_eq ?_
  · rw [norm_mul, Complex.norm_exp]; refine mul_le_of_le_one_right (norm_nonneg z)
      (Real.exp_le_one_iff.mpr ?_)
    rw [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; nlinarith [hv.1]
  · rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hu,
      smul_eq_mul, mul_comm]

private lemma integral_Ioi_rpow_neg_one_add {β v : ℝ} (hβ : 0 < β) (hv : 0 < v) :
    (∫ u in Ioi v, u ^ (-(1 + β))) = v ^ (-β) / β := by
  have hderiv : ∀ u ∈ Ici v, HasDerivAt (fun x : ℝ ↦ -(x ^ (-β) / β)) (u ^ (-(1 + β))) u :=
    fun u (hu : v ≤ u) ↦ (((Real.hasDerivAt_rpow_const
      (Or.inl (hv.trans_le hu).ne')).div_const β).neg).congr_deriv
      (by rw [show -β - 1 = -(1 + β) by ring]; field_simp [hβ.ne'])
  linarith [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun u (hu : v < u) ↦ Real.rpow_nonneg (hv.trans hu).le _)
    (by simpa using ((tendsto_rpow_neg_atTop hβ).div_const β).neg)]

private lemma integrableOn_norm_one_sub_cexp_mul_rpow {β : ℝ} (hβ : β ∈ Ioo 0 1) {s : ℂ}
    (hs : 0 ≤ s.re) :
    IntegrableOn (fun u : ℝ ↦ ‖1 - Complex.exp (-(s * (u : ℂ)))‖ * u ^ (-(1 + β))) (Ioi 0)
      volume := by
  have hm : AEStronglyMeasurable
      (fun u : ℝ ↦ ‖1 - Complex.exp (-(s * (u : ℂ)))‖ * u ^ (-(1 + β)))
      (volume.restrict (Ioi 0)) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (measurable_id'.pow_const (-(1 + β))).aestronglyMeasurable
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (r := -β) (by linarith [hβ.2]))).const_mul
      ‖s‖).mono' (hm.mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hu.1.le _))]
    have hp : u * u ^ (-(1 + β)) = u ^ (-β) := by
      nth_rw 1 [← Real.rpow_one u]; rw [← Real.rpow_add hu.1]; congr 1; ring
    exact (mul_le_mul_of_nonneg_right (norm_one_sub_cexp_neg_mul_le hs hu.1.le)
      (Real.rpow_nonneg hu.1.le _)).trans_eq (by rw [mul_assoc, hp])
  · refine ((integrableOn_Ioi_rpow_of_lt (by linarith [hβ.1] : -(1 + β) < -1)
      zero_lt_one).const_mul 2).mono' (hm.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
    have hu0 : 0 ≤ u := (zero_lt_one.trans hu).le
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hu0 _))]
    refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (Real.rpow_nonneg hu0 _)
    rw [norm_one, Complex.norm_exp]; linarith [Real.exp_le_one_iff.mpr (show
      (-(s * (u : ℂ))).re ≤ 0 by simp [Complex.mul_re]; nlinarith)]

private lemma integral_Ioi_one_sub_cexp_mul_rpow {β : ℝ} (hβ : β ∈ Ioo 0 1) {s : ℂ}
    (hs : 0 < s.re) :
    (∫ u in Ioi (0 : ℝ), (1 - Complex.exp (-(s * (u : ℂ)))) * ((u ^ (-(1 + β)) : ℝ) : ℂ)) =
      ((Real.Gamma (1 - β) / β : ℝ) : ℂ) * s ^ (β : ℂ) := by
  have hs_ne : s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs
  let μ₀ : Measure ℝ := volume.restrict (Ioi 0)
  let K : ℝ × ℝ → ℂ := fun p ↦
    if p.2 < p.1 then s * Complex.exp (-(s * (p.2 : ℂ))) * ((p.1 ^ (-(1 + β)) : ℝ) : ℂ) else 0
  have hK_meas : Measurable K := ((Continuous.measurable (by fun_prop)).mul
    (Complex.continuous_ofReal.measurable.comp (measurable_fst.pow_const (-(1 + β))))).indicator
    (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hv_base : IntegrableOn (fun v : ℝ ↦ Real.exp (-s.re * v) * v ^ (-β)) (Ioi 0) volume := by
    by_contra hni
    have hL := MeasureTheory.oneSidedLaplace_rpow_sub_one (α := 1 - β) (z := (s.re : ℂ))
      (by linarith [hβ.2]) (by simpa using hs)
    have hrew : PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ ((t ^ ((1 - β) - 1) : ℝ) : ℂ))
        (s.re : ℂ) = ((∫ v in Ioi (0 : ℝ), Real.exp (-s.re * v) * v ^ (-β) : ℝ) : ℂ) := by
      rw [PaleyWiener.oneSidedLaplace_def, ← integral_complex_ofReal]
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
      rw [show (1 - β) - 1 = -β by ring, Complex.ofReal_mul, Complex.ofReal_exp]; push_cast; rfl
    rw [hrew, integral_undef hni, Complex.ofReal_zero, ← Complex.ofReal_neg,
      ← Complex.ofReal_cpow hs.le, ← Complex.ofReal_mul] at hL
    exact (mul_pos (Real.Gamma_pos_of_pos (by linarith [hβ.2]))
      (Real.rpow_pos_of_pos hs _)).ne' (Complex.ofReal_eq_zero.mp hL.symm)
  have hK_int : Integrable K (μ₀.prod μ₀) := by
    refine ⟨hK_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hK_meas.aestronglyMeasurable.eNorm]
    have hslice : ∀ v ∈ Ioi (0 : ℝ), (∫⁻ u, ‖K (u, v)‖ₑ ∂μ₀) =
        ENNReal.ofReal ((‖s‖ / β) * (Real.exp (-s.re * v) * v ^ (-β))) := fun v (hv : 0 < v) ↦ by
      have hind : (fun u : ℝ ↦ ‖K (u, v)‖ₑ) = Set.indicator (Ioi v)
          (fun u ↦ ENNReal.ofReal ((‖s‖ * Real.exp (-s.re * v)) * u ^ (-(1 + β)))) := by
        ext u; by_cases huv : v < u
        · dsimp only [K]; rw [ite_eq_left huv, Set.indicator_of_mem huv, ← ofReal_norm, norm_mul,
            norm_mul, Complex.norm_exp, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg (hv.trans huv).le _)]; simp [Complex.mul_re]
        · dsimp only [K]; rw [ite_eq_right huv, Set.indicator_of_notMem huv, eNorm_zero]
      have hu_int := (integrableOn_Ioi_rpow_of_lt (by linarith [hβ.1] : -(1 + β) < -1)
        hv).const_mul (‖s‖ * Real.exp (-s.re * v))
      have hu_nn : ∀ᵐ u ∂volume.restrict (Ioi v),
          0 ≤ (‖s‖ * Real.exp (-s.re * v)) * u ^ (-(1 + β)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : v < u)
        exact mul_nonneg (mul_nonneg (norm_nonneg s) (Real.exp_pos _).le)
          (Real.rpow_nonneg (hv.trans hu).le _)
      rw [hind, lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        inter_eq_left.mpr (Ioi_subset_Ioi hv.le),
        ← ofReal_integral_eq_lintegral_ofReal hu_int hu_nn,
        integral_const_mul, integral_Ioi_rpow_neg_one_add hβ.1 hv]; congr 1; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hslice]
    refine (lintegral_mono_ae ?_).trans_lt (hv_base.const_mul (‖s‖ / β)).2
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    rw [Real.eNorm_eq_ofReal (mul_nonneg (div_nonneg (norm_nonneg s) hβ.1.le)
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hv.le _)))]
  have hlhs : (∫ u in Ioi (0 : ℝ),
      (1 - Complex.exp (-(s * (u : ℂ)))) * ((u ^ (-(1 + β)) : ℝ) : ℂ)) =
      ∫ u, ∫ v, K (u, v) ∂μ₀ ∂μ₀ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have hind : (fun v : ℝ ↦ K (u, v)) = Set.indicator (Iio u)
        (fun v ↦ (s * Complex.exp (-(s * (v : ℂ)))) * ((u ^ (-(1 + β)) : ℝ) : ℂ)) := rfl
    have hderiv : ∀ v ∈ uIcc (0 : ℝ) u, HasDerivAt (fun t : ℝ ↦ -Complex.exp (-(s * (t : ℂ))))
        (s * Complex.exp (-(s * (v : ℂ)))) v := fun v _ ↦
      (((((hasDerivAt_id v).ofReal_comp).const_mul s).neg.cexp).neg).congr_deriv (by simp; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 u)
    rw [hind, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, integral_mul_const,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.le, hftc]
    simp [sub_eq_add_neg, add_comm]
  rw [hlhs, integral_integral_swap hK_int]
  have hrhs : (∫ v, ∫ u, K (u, v) ∂μ₀ ∂μ₀) = (s / (β : ℂ)) *
      PaleyWiener.oneSidedLaplace (fun v ↦ ((v ^ ((1 - β) - 1) : ℝ) : ℂ)) s := by
    rw [PaleyWiener.oneSidedLaplace_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) ↦ ?_
    have hind : (fun u : ℝ ↦ K (u, v)) = Set.indicator (Ioi v)
        (fun u ↦ (s * Complex.exp (-(s * (v : ℂ)))) * ((u ^ (-(1 + β)) : ℝ) : ℂ)) := rfl
    rw [hind, setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi hv.le),
      integral_const_mul, integral_complex_ofReal, integral_Ioi_rpow_neg_one_add hβ.1 hv,
      show (1 - β) - 1 = -β by ring, Complex.ofReal_div]; ring
  rw [hrhs, MeasureTheory.oneSidedLaplace_rpow_sub_one (by linarith [hβ.2]) hs, Complex.ofReal_div]
  have hpow : s * s ^ (-((1 - β : ℝ) : ℂ)) = s ^ (β : ℂ) := by
    nth_rw 1 [← Complex.cpow_one s]; rw [← Complex.cpow_add _ _ hs_ne]; congr 1; push_cast; ring
  linear_combination ((Real.Gamma (1 - β) : ℂ) / (β : ℂ)) * hpow

/-- Heavy-tailed power-law Abelian theorem for `PaleyWiener.oneSidedLaplace`: if $\beta \in (0, 1)$,
$\eta \in L^1(0, \infty)$ with $\int_0^\infty \eta = 1$, and $\tau^{1 + \beta} \eta(\tau) \to A$
as $\tau \to \infty$, then $(1 - \mathcal{L}[\eta](r s)) / r^\beta \to c_1 s^\beta$ as $r \to 0^+$
for every $s \in \mathbb{C}$ with $\mathrm{Re}(s) > 0$. -/
theorem tendsto_one_sub_oneSidedLaplace_powerLaw {β A : ℝ} {η : ℝ → ℝ} {s : ℂ}
    (hβ : β ∈ Ioo 0 1) (hs : 0 < s.re) (hη_int : IntegrableOn η (Ioi 0) volume)
    (hη_norm : ∫ τ in Ioi (0 : ℝ), η τ = 1)
    (hη_tail : Tendsto (fun τ : ℝ ↦ τ ^ (1 + β) * η τ) atTop (𝓝 A)) :
    Tendsto (fun r : ℝ ↦
      (1 - PaleyWiener.oneSidedLaplace (fun τ ↦ (η τ : ℂ)) ((r : ℂ) * s)) / ((r ^ β : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 ((powerLawLaplaceConst A β : ℂ) * s ^ (β : ℂ))) := by
  let K : ℝ → ℂ := fun u ↦ 1 - Complex.exp (-(s * (u : ℂ)))
  have h1 : IntegrableOn (fun τ : ℝ ↦ (η τ : ℂ)) (Ioi 0) volume :=
    Complex.ofRealCLM.integrable_comp hη_int
  have hKf : ∀ r > 0, IntegrableOn (fun τ : ℝ ↦ K (r * τ) * (η τ : ℂ)) (Ioi 0) volume :=
    fun r hr ↦ by
      have h2 : IntegrableOn (fun τ : ℝ ↦ Complex.exp (-(s * ((r * τ : ℝ) : ℂ))) * (η τ : ℂ))
          (Ioi 0) volume := by
        refine hη_int.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
          h1.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
        rw [norm_mul, Complex.norm_exp, Complex.norm_real]
        refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr ?_)
        have hre : (-(s * ((r * τ : ℝ) : ℂ))).re = -(s.re * (r * τ)) := by simp [Complex.mul_re]
        rw [hre]; nlinarith [mul_pos hs (mul_pos hr hτ)]
      exact (h1.sub h2).congr_fun (fun _ _ ↦ by dsimp [K]; ring) measurableSet_Ioi
  have hkern := tendsto_rescaled_powerLaw_kernel hβ.1 hβ.2 (norm_nonneg s)
    (Continuous.measurable (by fun_prop))
    (fun u hu ↦ by simpa [K, Real.rpow_one] using norm_one_sub_cexp_neg_mul_le hs.le hu.le)
    (integrableOn_norm_one_sub_cexp_mul_rpow hβ hs.le) hη_int hKf hη_tail
  rw [integral_Ioi_one_sub_cexp_mul_rpow hβ hs, ← mul_assoc,
    show (A : ℂ) * ((Real.Gamma (1 - β) / β : ℝ) : ℂ) = (powerLawLaplaceConst A β : ℂ) by
      rw [powerLawLaplaceConst]; push_cast; ring] at hkern
  refine hkern.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  congr 1; symm
  have h2 : IntegrableOn (fun τ : ℝ ↦ Complex.exp (-((r : ℂ) * s) * (τ : ℂ)) * (η τ : ℂ))
      (Ioi 0) volume := (h1.sub (hKf r hr)).congr_fun (fun τ _ ↦ by
    dsimp only [K, Pi.sub_apply]
    rw [show -(s * ((r * τ : ℝ) : ℂ)) = -((r : ℂ) * s) * (τ : ℂ) by push_cast; ring]; ring)
    measurableSet_Ioi
  have hone : (1 : ℂ) = ∫ τ in Ioi (0 : ℝ), (η τ : ℂ) := by
    rw [integral_complex_ofReal, hη_norm, Complex.ofReal_one]
  rw [PaleyWiener.oneSidedLaplace_def]; nth_rw 1 [hone]; rw [← integral_sub h1 h2]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
  rw [show -(s * ((r * τ : ℝ) : ℂ)) = -((r : ℂ) * s) * (τ : ℂ) by push_cast; ring]; ring

private lemma integral_even_eq_two_mul_Ioi {g : ℝ → ℝ} (hg_even : ∀ x, g (-x) = g x)
    (hg_int : Integrable g volume) : (∫ x : ℝ, g x) = 2 * ∫ x in Ioi (0 : ℝ), g x := by
  have hneg : (∫ x in Iic (0 : ℝ), g x) = ∫ x in Ioi (0 : ℝ), g x := by
    simpa only [neg_zero, hg_even] using integral_comp_neg_Iic (0 : ℝ) g
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hg_int.integrableOn hg_int.integrableOn, hneg, two_mul]

private lemma one_sub_angularFourier_even {w : ℝ → ℝ} (hw_even : ∀ x, w (-x) = w x)
    (hw_int : Integrable w volume) (hw_norm : ∫ x : ℝ, w x = 1) (q : ℝ) :
    1 - angularFourier (fun x ↦ (w x : ℂ)) q =
      ((2 * ∫ x in Ioi (0 : ℝ), (1 - Real.cos (|q| * x)) * w x : ℝ) : ℂ) := by
  let F : ℝ → ℂ := fun x ↦ Complex.exp (-(Complex.I * (q : ℂ) * (x : ℂ))) * (w x : ℂ)
  have hF_int : Integrable F volume := hw_int.norm.mono'
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Complex.ofRealCLM.integrable_comp hw_int).aestronglyMeasurable) (ae_of_all _ fun x ↦ by
      dsimp only [F]; rw [norm_mul, show -(Complex.I * (q : ℂ) * (x : ℂ)) =
        ((-(q * x) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I,
        one_mul, Complex.norm_real])
  have hF_neg : (∫ x : ℝ, F (-x)) = ∫ x : ℝ, F x := by
    simpa using Measure.integral_comp_mul_left F (-1)
  have h2F : 2 * angularFourier (fun x ↦ (w x : ℂ)) q =
      ∫ x : ℝ, ((2 * (Real.cos (|q| * x) * w x) : ℝ) : ℂ) := by
    rw [two_mul, angularFourier_def]; change (∫ x, F x) + ∫ x, F x = _
    nth_rw 1 [← hF_neg]; rw [← integral_add (hF_int.comp_neg) hF_int]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [F]; rw [hw_even x, Complex.ofReal_neg]
    have hcos_abs : Real.cos (|q| * x) = Real.cos (q * x) := by
      rcases le_or_gt 0 q with hq | hq
      · rw [abs_of_nonneg hq]
      · rw [abs_of_neg hq, neg_mul, Real.cos_neg]
    have hcos : Complex.exp (-(Complex.I * (q : ℂ) * -(x : ℂ))) +
        Complex.exp (-(Complex.I * (q : ℂ) * (x : ℂ))) =
        2 * ((Real.cos (q * x) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cos, Complex.cos,
        show -(Complex.I * (q : ℂ) * -(x : ℂ)) = ((q * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show -(Complex.I * (q : ℂ) * (x : ℂ)) = -((q * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
      ring
    rw [hcos_abs, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_mul]
    linear_combination (w x : ℂ) * hcos
  have hF_cos : angularFourier (fun x ↦ (w x : ℂ)) q =
      ((∫ x : ℝ, Real.cos (|q| * x) * w x : ℝ) : ℂ) := by
    rw [integral_complex_ofReal, integral_const_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
      at h2F
    linear_combination (1 / 2 : ℂ) * h2F
  have hcos_int : Integrable (fun x : ℝ ↦ Real.cos (|q| * x) * w x) volume :=
    hw_int.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      hw_int.aestronglyMeasurable) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))
  have hsub_int : Integrable (fun x : ℝ ↦ (1 - Real.cos (|q| * x)) * w x) volume :=
    (hw_int.sub hcos_int).congr (ae_of_all _ fun _ ↦ by dsimp; ring)
  rw [hF_cos, show (1 : ℂ) = ((∫ x : ℝ, w x : ℝ) : ℂ) by rw [hw_norm, Complex.ofReal_one],
    ← Complex.ofReal_sub, ← integral_sub hw_int hcos_int,
    show (∫ x : ℝ, w x - Real.cos (|q| * x) * w x) = ∫ x : ℝ, (1 - Real.cos (|q| * x)) * w x from
      integral_congr_ae (ae_of_all _ fun _ ↦ by ring),
    integral_even_eq_two_mul_Ioi (fun x ↦ by rw [mul_neg, Real.cos_neg, hw_even]) hsub_int]

/-- Heavy-tailed power-law Abelian theorem for `angularFourier`: if $\alpha \in (0, 2)$,
$w \in L^1(\mathbb{R})$ is even with $\int_{\mathbb{R}} w = 1$, and $x^{1 + \alpha} w(x) \to b$
as $x \to \infty$, then $(1 - \mathcal{F}[w](h k)) / h^\alpha \to c_2 |k|^\alpha$ as $h \to 0^+$
for every $k \in \mathbb{R}$. -/
theorem tendsto_one_sub_angularFourier_powerLaw {α b : ℝ} {w : ℝ → ℝ}
    (hα : α ∈ Ioo 0 2) (hw_even : ∀ x, w (-x) = w x) (hw_int : Integrable w volume)
    (hw_norm : ∫ x : ℝ, w x = 1)
    (hw_tail : Tendsto (fun x : ℝ ↦ x ^ (1 + α) * w x) atTop (𝓝 b)) (k : ℝ) :
    Tendsto (fun h : ℝ ↦
      (1 - angularFourier (fun x ↦ (w x : ℂ)) (h * k)) / ((h ^ α : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (((powerLawFourierConst b α * |k| ^ α : ℝ) : ℂ))) := by
  by_cases hk : k = 0
  · subst hk
    have h0 : angularFourier (fun x ↦ (w x : ℂ)) 0 = 1 := by
      rw [angularFourier_def]; simp [integral_complex_ofReal, hw_norm]
    simp [h0, Real.zero_rpow hα.1.ne']
  · have hk_pos : 0 < |k| := abs_pos.mpr hk
    let K : ℝ → ℂ := fun u ↦ ((2 * (1 - Real.cos u) : ℝ) : ℂ)
    have hK_near : ∀ u > 0, ‖K u‖ ≤ 1 * u ^ (2 : ℝ) := fun u _ ↦ by
      dsimp only [K]; rw [Complex.norm_real, Real.norm_of_nonneg
        (mul_nonneg zero_le_two (by linarith [Real.cos_le_one u])), one_mul, Real.rpow_two]
      have h1 := Real.cos_two_mul' (u / 2); rw [show 2 * (u / 2) = u by ring] at h1
      have hsin : Real.sin (u / 2) ^ 2 ≤ (u / 2) ^ 2 := by
        rw [← sq_abs, ← sq_abs (u / 2)]; exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
      nlinarith [Real.sin_sq_add_cos_sq (u / 2)]
    have hcos_int : IntegrableOn (fun u : ℝ ↦ (1 - Real.cos u) / u ^ (1 + α)) (Ioi 0) volume := by
      by_contra hni
      have h0 : (∫ u in Ioi (0 : ℝ), (1 - Real.cos u) / u ^ (1 + α)) = 0 := integral_undef hni
      rw [integral_Ioi_one_sub_cos_div_rpow hα] at h0
      have hG : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by linarith [hα.1])
      have hsin : 0 < Real.sin (α * Real.pi / 2) := Real.sin_pos_of_pos_of_lt_pi
        (by nlinarith [hα.1, Real.pi_pos]) (by nlinarith [hα.2, Real.pi_pos])
      exact (div_pos Real.pi_pos (by positivity)).ne' h0
    have hK_int : IntegrableOn (fun u : ℝ ↦ ‖K u‖ * u ^ (-(1 + α))) (Ioi 0) volume :=
      IntegrableOn.congr_fun (hcos_int.const_mul 2) (fun u (hu : 0 < u) ↦ by
        dsimp only [K]; rw [Complex.norm_real, Real.norm_of_nonneg
          (mul_nonneg zero_le_two (by linarith [Real.cos_le_one u])), Real.rpow_neg hu.le,
          div_eq_mul_inv, mul_assoc]) measurableSet_Ioi
    have hKw_int : ∀ q > 0, IntegrableOn (fun x : ℝ ↦ K (q * x) * (w x : ℂ)) (Ioi 0) volume :=
      fun q _ ↦ by
        refine (hw_int.integrableOn.norm.const_mul 4).mono'
          ((Continuous.aestronglyMeasurable (by fun_prop)).mul
            (Complex.ofRealCLM.integrable_comp hw_int.integrableOn).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
        dsimp only [K]; rw [norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg zero_le_two (by linarith [Real.cos_le_one (q * x)]))]
        exact mul_le_mul_of_nonneg_right (by linarith [Real.neg_one_le_cos (q * x)])
          (norm_nonneg _)
    have hkern := tendsto_rescaled_powerLaw_kernel hα.1 hα.2 zero_le_one
      (Continuous.measurable (by fun_prop)) hK_near hK_int hw_int.integrableOn hKw_int hw_tail
    have hkern_val : ((b : ℂ) * ∫ u in Ioi (0 : ℝ), K u * ((u ^ (-(1 + α)) : ℝ) : ℂ)) =
        (powerLawFourierConst b α : ℂ) := by
      have hint_eq : (∫ u in Ioi (0 : ℝ), K u * ((u ^ (-(1 + α)) : ℝ) : ℂ)) =
          ((2 * ∫ u in Ioi (0 : ℝ), (1 - Real.cos u) / u ^ (1 + α) : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, ← integral_complex_ofReal, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
        dsimp only [K]; rw [Real.rpow_neg hu.le, div_eq_mul_inv]; push_cast; ring
      rw [hint_eq, integral_Ioi_one_sub_cos_div_rpow hα, powerLawFourierConst, ← Complex.ofReal_mul]
      congr 1; field_simp
    rw [hkern_val] at hkern
    have h0_lin : Tendsto (fun h : ℝ ↦ |k| * h) (𝓝[>] 0) (𝓝 0) := by
      simpa [Pi.mul_def] using
        ((continuous_const.mul continuous_id').tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hq_tend : Tendsto (fun h : ℝ ↦ |k| * h) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨h0_lin, eventually_nhdsWithin_of_forall fun _ hh ↦
        mul_pos hk_pos hh⟩
    have hcomp := (hkern.comp hq_tend).mul_const ((|k| ^ α : ℝ) : ℂ)
    rw [← Complex.ofReal_mul] at hcomp
    refine hcomp.congr' (eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦ ?_)
    dsimp only [Function.comp_apply]
    have habs : |h * k| = |k| * h := by rw [abs_mul, abs_of_pos hh, mul_comm]
    have hint_eq : (∫ x in Ioi (0 : ℝ), K ((|k| * h) * x) * (w x : ℂ)) =
        1 - angularFourier (fun x ↦ (w x : ℂ)) (h * k) := by
      rw [one_sub_angularFourier_even hw_even hw_int hw_norm (h * k), habs, Complex.ofReal_mul,
        ← integral_complex_ofReal, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by dsimp only [K]; push_cast; ring
    have hk_ne : (((|k| ^ α : ℝ) : ℂ)) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hk_pos α).ne'
    have hh_ne : ((h ^ α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hh α).ne'
    rw [hint_eq, Real.mul_rpow hk_pos.le hh.le, Complex.ofReal_mul]; field_simp [hk_ne, hh_ne]

/-- Specialization of `tendsto_one_sub_angularFourier_powerLaw` to jump densities of the form
$w(x) = (b + \varepsilon(|x|)) |x|^{-(1 + \alpha)}$ ($x \ne 0$) with $\varepsilon(r) \to 0$. -/
theorem tendsto_one_sub_angularFourier_of_asymptoticForm {α b : ℝ} {w ε : ℝ → ℝ}
    (hα : α ∈ Ioo 0 2) (hw_int : Integrable w volume) (hw_norm : ∫ x : ℝ, w x = 1)
    (hw_form : ∀ x ≠ 0, w x = (b + ε |x|) * |x| ^ (-(1 + α)))
    (hε : Tendsto ε atTop (𝓝 0)) (k : ℝ) :
    Tendsto (fun h : ℝ ↦
      (1 - angularFourier (fun x ↦ (w x : ℂ)) (h * k)) / ((h ^ α : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (((powerLawFourierConst b α * |k| ^ α : ℝ) : ℂ))) := by
  have hw_even : ∀ x, w (-x) = w x := fun x ↦ by
    by_cases hx : x = 0; · simp [hx]
    · rw [hw_form (-x) (neg_ne_zero.mpr hx), hw_form x hx, abs_neg]
  have hw_tail : Tendsto (fun x : ℝ ↦ x ^ (1 + α) * w x) atTop (𝓝 b) := by
    have hev : (fun x : ℝ ↦ x ^ (1 + α) * w x) =ᶠ[atTop] fun x ↦ b + ε x := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [hw_form x hx.ne', abs_of_pos hx, mul_comm (b + ε x), ← mul_assoc, ← Real.rpow_add hx,
        add_neg_cancel, Real.rpow_zero, one_mul]
    simpa only [add_zero] using (tendsto_const_nhds.add hε).congr' hev.symm
  exact tendsto_one_sub_angularFourier_powerLaw hα hw_even hw_int hw_norm hw_tail k

end HeavyTailedAbelian

end Papers.arxiv_2503_13096
