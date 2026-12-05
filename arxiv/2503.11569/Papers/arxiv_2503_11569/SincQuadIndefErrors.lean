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

/-!
# SE/DE-Sinc Quadrature and Indefinite Integration Error Bounds

This module formalizes Corollaries 2.3 and 2.4 (`cor:SE-Sinc-quadrature`,
`cor:DE-Sinc-quadrature`), Theorems 2.5 and 2.6 (`thm:SE-Sinc-indefinite`,
`thm:DE-Sinc-indefinite`), their uniform-in-`L` forms, and the parameterized DE strip-envelope
variants needed in Section 6 from Section 2.2–2.3 of `VolterraFredholm.tex`
(`arXiv:2503.11569v3`).

## Main declarations

* `Papers.arxiv_2503_11569.seQuadrature_error_le` (`cor:SE-Sinc-quadrature`),
  `Papers.arxiv_2503_11569.deQuadrature_error_of_strip_envelope`,
  `Papers.arxiv_2503_11569.deQuadrature_error_le` (`cor:DE-Sinc-quadrature`).
* `Papers.arxiv_2503_11569.seIndef_error_uniform_le`,
  `Papers.arxiv_2503_11569.seIndef_error_le` (`thm:SE-Sinc-indefinite`).
* `Papers.arxiv_2503_11569.deIndef_error_of_strip_envelope`,
  `Papers.arxiv_2503_11569.deIndef_error_uniform_le`,
  `Papers.arxiv_2503_11569.deIndef_error_le` (`thm:DE-Sinc-indefinite`).

## Source correspondence

`VolterraFredholm.tex` (`arXiv:2503.11569v3`):
* `\label{cor:SE-Sinc-quadrature}` (Section 2.2, lines 493–513): `seQuadrature_error_le`.
* `\label{cor:DE-Sinc-quadrature}` (Section 2.2, lines 515–531): `deQuadrature_error_le`.
* `\label{thm:SE-Sinc-indefinite}` (Section 2.3, lines 553–567): `seIndef_error_uniform_le`,
  `seIndef_error_le`.
* `\label{thm:DE-Sinc-indefinite}` (Section 2.3, lines 569–584): `deIndef_error_uniform_le`,
  `deIndef_error_le`.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2503_11569

/-- SE-Sinc quadrature error bound with constant $C_{\alpha,d}^{\mathrm{SE}} > 0$ depending
only on $\alpha$ and $d$. -/
theorem seQuadrature_error_le {α d : ℝ} (hα : 0 < α) (hd0 : 0 < d) (hdπ : d < Real.pi) :
    ∃ C > 0, ∀ {a b L : ℝ} {f : ℂ → ℂ}, a < b → 0 ≤ L →
      DifferentiableOn ℂ f (Sinc.seDomain a b d) →
      (∀ z ∈ Sinc.seDomain a b d,
        ‖f z‖ ≤ L * ‖z - a‖ ^ (α - 1) * ‖(b : ℂ) - z‖ ^ (α - 1)) →
      ∀ N : ℕ, 1 ≤ N →
        let h := seStepSize d α N
        ‖(∫ s in a..b, f (s : ℂ)) -
            (h : ℂ) * ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
              f (Sinc.seReal a b (j * h) : ℂ) * (Sinc.seDeriv a b (j * h) : ℂ)‖ ≤
          L * (b - a) ^ (2 * α - 1) * C * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by
  have hcos : 0 < Real.cos (d / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  set c_r : ℝ := Real.cos (d / 2) ^ (-2 * α)
  have hcr : 0 < c_r := Real.rpow_pos_of_pos hcos _
  set C₀ : ℝ :=
    (1 / (2 * Real.sinh (Real.sqrt (Real.pi * d * α)))) * (4 * c_r / α) + 2 * c_r / α
  refine ⟨C₀, by positivity, fun {a b L f} hab hL hf_diff hf_bd N hN ↦ ?_⟩
  have hba : 0 < b - a := sub_pos.mpr hab
  set h := seStepSize d α N
  have hh : 0 < h := seStepSize_pos hd0 hα hN
  rw [intervalIntegral_eq_pullback_se hab hα hL hd0 hdπ hf_diff hf_bd]
  let g : ℂ → ℂ := fun ζ ↦ f (Sinc.seTransform a b ζ) * Sinc.seComplexDeriv a b ζ
  have hg_diff : DifferentiableOn ℂ g (Quadrature.openStrip d) := by
    have h1 := hf_diff.comp (Sinc.differentiableOn_seTransform a b hd0 hdπ)
      fun ζ hζ ↦ by rw [Sinc.seDomain_def]; exact Set.mem_image_of_mem _ hζ
    have h2 : DifferentiableOn ℂ (Sinc.seComplexDeriv a b) (Quadrature.openStrip d) := by
      rw [funext (Sinc.seComplexDeriv_def a b)]
      refine DifferentiableOn.div (differentiableOn_const _)
        ((by fun_prop : Differentiable ℂ fun ζ ↦
          (4 : ℂ) * Complex.cosh (ζ / 2) ^ 2).differentiableOn)
        fun ζ hζ ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2
          (Sinc.cosh_half_ne_zero hd0 hdπ (Quadrature.openStrip_subset_closedStrip d hζ)))
    exact h1.mul h2
  set K : ℝ := L * (b - a) ^ (2 * α - 1) * c_r
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg hL (Real.rpow_nonneg hba.le _)) hcr.le
  have hg_bd : ∀ ζ ∈ Quadrature.openStrip d, ‖g ζ‖ ≤ K * Real.exp (-α * |ζ.re|) := fun ζ hζ ↦
    Sinc.norm_mul_seComplexDeriv_le_of_endpoint_rpow hab hd0 hdπ hα hL hf_bd hζ
  have hg_neg : ∀ ζ ∈ Quadrature.openStrip d, ζ.re ≤ 0 → ‖g ζ‖ ≤ K * Real.exp (α * ζ.re) :=
    fun ζ hζ hre ↦ by simpa [abs_of_nonpos hre] using hg_bd ζ hζ
  have hg_pos : ∀ ζ ∈ Quadrature.openStrip d, 0 ≤ ζ.re → ‖g ζ‖ ≤ K * Real.exp (-α * ζ.re) :=
    fun ζ hζ hre ↦ by simpa [abs_of_nonneg hre] using hg_bd ζ hζ
  set M : ℝ := 4 * K / α
  have hM : ∀ y ∈ Set.Ioo 0 d, Quadrature.stripBoundaryL1 g y ≤ M := fun y hy ↦
    ((Sinc.hasBiExpStripDecay_of_openStrip hg_diff hg_neg hg_pos hy.2).stripBoundaryL1_le
      hy.1.le hα hα).trans_eq (by dsimp [M]; ring)
  have hquad := Sinc.norm_integral_sub_sincQuadTruncComplex_openStrip_le
    hd0 hα hα hK hh hg_diff hg_neg hg_pos hM N N
  have hg_real : ∀ x : ℝ, g (x : ℂ) = f (Sinc.seReal a b x : ℂ) * (Sinc.seDeriv a b x : ℂ) :=
    fun x ↦ by dsimp [g]; rw [Sinc.seTransform_ofReal, Sinc.seComplexDeriv_ofReal]
  have htrunc_eq : Quadrature.sincQuadTruncComplex g h N N =
      (h : ℂ) * ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        f (Sinc.seReal a b (j * h) : ℂ) * (Sinc.seDeriv a b (j * h) : ℂ) := by
    rw [Quadrature.sincQuadTruncComplex_def]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (j : ℂ) * (h : ℂ) = (((j : ℝ) * h : ℝ) : ℂ) by push_cast; rfl, hg_real]
  simp_rw [hg_real] at hquad
  rw [htrunc_eq] at hquad
  obtain ⟨hπdh, hαNh, _⟩ := seStepIds hd0 hα hN
  have hsinh_le : Real.sinh (Real.sqrt (Real.pi * d * α)) ≤ Real.sinh (Real.pi * d / h) := by
    rw [hπdh]
    exact Real.sinh_strictMono.monotone (Real.sqrt_le_sqrt
      (le_mul_of_one_le_right (by positivity) (show (1 : ℝ) ≤ N by exact_mod_cast hN)))
  have hsinh0 : 0 < Real.sinh (Real.sqrt (Real.pi * d * α)) :=
    Real.sinh_pos_iff.mpr (Real.sqrt_pos.mpr (by positivity))
  refine hquad.trans ?_
  calc (Real.exp (-Real.pi * d / h) / (2 * Real.sinh (Real.pi * d / h))) * M +
        (K / α) * Real.exp (-α * N * h) + (K / α) * Real.exp (-α * N * h)
      ≤ (Real.exp (-Real.sqrt (Real.pi * d * α * N)) /
          (2 * Real.sinh (Real.sqrt (Real.pi * d * α)))) * M +
          (2 * K / α) * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by
        rw [show -Real.pi * d / h = -(Real.pi * d / h) by ring, hπdh,
          show -α * N * h = -(α * N * h) by ring, hαNh]
        have hdiv : Real.exp (-Real.sqrt (Real.pi * d * α * N)) /
            (2 * Real.sinh (Real.pi * d / h)) ≤
            Real.exp (-Real.sqrt (Real.pi * d * α * N)) /
              (2 * Real.sinh (Real.sqrt (Real.pi * d * α))) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
            (mul_le_mul_of_nonneg_left hsinh_le zero_le_two)
        have hMnn : 0 ≤ M := by positivity
        rw [hπdh] at hdiv
        rw [show (2 * K / α) * Real.exp (-Real.sqrt (Real.pi * d * α * N)) =
          (K / α) * Real.exp (-Real.sqrt (Real.pi * d * α * N)) +
            (K / α) * Real.exp (-Real.sqrt (Real.pi * d * α * N)) by ring, ← add_assoc]
        exact add_le_add
          (add_le_add (mul_le_mul_of_nonneg_right hdiv hMnn) le_rfl) le_rfl
    _ = L * (b - a) ^ (2 * α - 1) * C₀ * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by
        dsimp [C₀, M, K]; ring

/-- Parameterized DE-Sinc quadrature bound on `openStrip d` for functions `Φ : ℂ → ℂ` satisfying
separate strip (`K`) and real-line (`K₀`) hyperbolic-cosine double-exponential envelopes. -/
theorem deQuadrature_error_of_strip_envelope {α d : ℝ} (hα : 0 < α) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) :
    ∃ C > 0, ∀ {Φ : ℂ → ℂ} {K K₀ : ℝ}, 0 ≤ K → 0 ≤ K₀ →
      DifferentiableOn ℂ Φ (Quadrature.openStrip d) →
      (∀ ζ ∈ Quadrature.openStrip d,
        ‖Φ ζ‖ ≤ K * Real.cosh ζ.re * Real.exp (-Real.pi * α * Real.cos d * |Real.sinh ζ.re|)) →
      (∀ x : ℝ, ‖Φ x‖ ≤ K₀ * Real.cosh x * Real.exp (-Real.pi * α * |Real.sinh x|)) →
      ∀ N : ℕ, 1 ≤ N → 1 < 2 * d * N / α →
        let h := deStepSize d α N
        ‖(∫ x : ℝ, Φ x) -
            (h : ℂ) * ∑ j ∈ Finset.Icc (-(N : ℤ)) N, Φ (j * h)‖ ≤
          (K + K₀) * C * Real.exp (-2 * Real.pi * d * N / Real.log (2 * d * N / α)) := by
  have hcos_d : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hdπ⟩
  set c_s : ℝ := Real.pi * α * Real.cos d
  have hcs : 0 < c_s := by positivity
  set c₀ : ℝ := Real.pi * α * Real.exp 1 / 2
  have hc₀ : 0 < c₀ := by positivity
  have hden_pos : 0 < 1 - Real.exp (-2 * c₀) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  obtain ⟨M_q, _, _, _, _, _, hcut⟩ := deFiniteCutoffBounds α d hα hd0
  set C_strip : ℝ := (1 - Real.exp (-2 * c₀))⁻¹ * (4 * (2 / c_s + 1) / (c_s / 2))
  set C_real : ℝ := (2 / (Real.pi * α)) * Real.exp (2 * d / α) * Real.exp (Real.pi * α / 2) * M_q
  refine ⟨max C_strip C_real + 1, by positivity,
    fun {Φ K K₀} hK hK₀ hdiff hstrip hreal N hN hlog ↦ ?_⟩
  set h := deStepSize d α N
  have hh : 0 < h := deStepSize_pos hN hlog
  have hstrip' : ∀ ζ ∈ Quadrature.openStrip d,
      ‖Φ ζ‖ ≤ K * Real.cosh ζ.re * Real.exp (-c_s * |Real.sinh ζ.re|) := fun ζ hζ ↦
    (hstrip ζ hζ).trans_eq (by dsimp [c_s]; ring_nf)
  obtain ⟨hbi_bd, hM_bd, hdec_of⟩ := hasBiExpStripDecay_of_cosh_sinh_bound hcs hK hdiff hstrip'
  set C_bi : ℝ := K * (2 / c_s + 1)
  set α_bi : ℝ := c_s / 2
  have hCbi : 0 ≤ C_bi := by positivity
  have hαbi : 0 < α_bi := by positivity
  have hneg : ∀ ζ ∈ Quadrature.openStrip d, ζ.re ≤ 0 → ‖Φ ζ‖ ≤ C_bi * Real.exp (α_bi * ζ.re) :=
    fun ζ hζ hre ↦ by simpa [abs_of_nonpos hre] using hbi_bd ζ hζ
  have hpos : ∀ ζ ∈ Quadrature.openStrip d, 0 ≤ ζ.re → ‖Φ ζ‖ ≤ C_bi * Real.exp (-α_bi * ζ.re) :=
    fun ζ hζ hre ↦ by simpa [abs_of_nonneg hre] using hbi_bd ζ hζ
  have halias := Sinc.norm_integral_sub_tsum_sincQuad_openStrip_le
    hd0 hαbi hαbi hCbi hh hdiff hneg hpos hM_bd
  have hsinh_bd := deSinhRatio_le hα hd0 hN hlog
  have hdec := hdec_of (y := d / 2) (half_lt_self hd0)
  have hsumm : Summable (fun j : ℤ ↦ ‖Φ (j * h)‖) :=
    (hdec.summable_sample (half_pos hd0).le hαbi hαbi hh).norm
  have ha_bd : ∀ j : ℤ, ‖Φ (j * h)‖ ≤
      K₀ * Real.cosh (j * h) * Real.exp (-Real.pi * α * |Real.sinh (j * h)|) := fun j ↦ by
    rw [show (j : ℂ) * (h : ℂ) = (((j : ℝ) * h : ℝ) : ℂ) by push_cast; rfl]
    exact hreal _
  obtain ⟨hMq_le, _, _⟩ := hcut hN hlog
  have htrunc : ‖(h : ℂ) * (∑' j : ℤ, Φ (j * h)) -
      (h : ℂ) * ∑ j ∈ Finset.Icc (-(N : ℤ)) N, Φ (j * h)‖ ≤
      K₀ * C_real * Real.exp (-2 * Real.pi * d * N / Real.log (2 * d * N / α)) := by
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
    calc h * ‖(∑' j : ℤ, Φ (j * h)) - ∑ j ∈ Finset.Icc (-(N : ℤ)) N, Φ (j * h)‖
        ≤ h * ((2 * K₀ * Real.exp (2 * d / α) * Real.exp (Real.pi * α / 2) / (Real.pi * α)) *
            ((1 / h) * Real.exp (-Real.pi * d * N))) :=
          mul_le_mul_of_nonneg_left (deCoshSinhTailBound hα hd0 hK₀ hN hlog hsumm ha_bd) hh.le
      _ = K₀ * ((2 / (Real.pi * α)) * Real.exp (2 * d / α) * Real.exp (Real.pi * α / 2)) *
            Real.exp (-Real.pi * d * N) := by field_simp [hh.ne', Real.pi_ne_zero, hα.ne']
      _ ≤ K₀ * C_real * Real.exp (-2 * Real.pi * d * N / Real.log (2 * d * N / α)) := by
          dsimp [C_real]
          calc K₀ * (2 / (Real.pi * α) * Real.exp (2 * d / α) * Real.exp (Real.pi * α / 2)) *
                  Real.exp (-Real.pi * d * N)
              ≤ K₀ * (2 / (Real.pi * α) * Real.exp (2 * d / α) * Real.exp (Real.pi * α / 2)) *
                  (M_q * Real.exp (-2 * Real.pi * d * N / Real.log (2 * d * N / α))) :=
                mul_le_mul_of_nonneg_left hMq_le (by positivity)
            _ = _ := by ring
  have halias' : ‖(∫ x : ℝ, Φ x) - (h : ℂ) * ∑' j : ℤ, Φ (j * h)‖ ≤
      K * C_strip * Real.exp (-2 * Real.pi * d * N / Real.log (2 * d * N / α)) := by
    refine halias.trans ?_
    have hMpos : 0 ≤ 4 * C_bi / α_bi := by positivity
    calc (Real.exp (-Real.pi * d / h) / (2 * Real.sinh (Real.pi * d / h))) * (4 * C_bi / α_bi)
        ≤ ((1 - Real.exp (-2 * c₀))⁻¹ *
            Real.exp (-2 * Real.pi * d * N / Real.log (2 * d * N / α))) * (4 * C_bi / α_bi) :=
          mul_le_mul_of_nonneg_right hsinh_bd hMpos
      _ = K * C_strip * Real.exp (-2 * Real.pi * d * N / Real.log (2 * d * N / α)) := by
          dsimp [C_strip, C_bi, α_bi]; ring
  have htri := norm_sub_le_norm_sub_add_norm_sub (∫ x : ℝ, Φ x) ((h : ℂ) * ∑' j : ℤ, Φ (j * h))
    ((h : ℂ) * ∑ j ∈ Finset.Icc (-(N : ℤ)) N, Φ (j * h))
  have hc1 : K * C_strip + K₀ * C_real ≤ (K + K₀) * (max C_strip C_real + 1) := by
    have hs : C_strip ≤ max C_strip C_real + 1 := (le_max_left _ _).trans (by linarith)
    have hr : C_real ≤ max C_strip C_real + 1 := (le_max_right _ _).trans (by linarith)
    nlinarith
  calc ‖(∫ x : ℝ, Φ x) - (h : ℂ) * ∑ j ∈ Finset.Icc (-(N : ℤ)) N, Φ (j * h)‖
      ≤ (K * C_strip + K₀ * C_real) *
          Real.exp (-2 * Real.pi * d * N / Real.log (2 * d * N / α)) := by linarith
    _ ≤ (K + K₀) * (max C_strip C_real + 1) *
          Real.exp (-2 * Real.pi * d * N / Real.log (2 * d * N / α)) := by gcongr

/-- DE-Sinc quadrature error bound with constant $C_{\alpha,d}^{\mathrm{DE}} > 0$ depending
only on $\alpha$ and $d$, stated directly on the strip pullback `F` over `Quadrature.openStrip d`
(the uniformizing parameter chart for the Riemann surface $\psi^{\mathrm{DE}}(\mathscr{D}_d)$). -/
theorem deQuadrature_error_le {α d : ℝ} (hα : 0 < α) (hd0 : 0 < d) (hdπ : d < Real.pi / 2) :
    ∃ C > 0, ∀ {a b L : ℝ} {F : ℂ → ℂ}, a < b → 0 ≤ L →
      DifferentiableOn ℂ F (Quadrature.openStrip d) →
      (∀ ζ ∈ Quadrature.openStrip d,
        ‖F ζ‖ ≤ L * ‖Sinc.deTransform a b ζ - a‖ ^ (α - 1) *
          ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ (α - 1)) →
      ∀ N : ℕ, 1 ≤ N → 1 < 2 * d * N / α →
        let h := deStepSize d α N
        ‖(∫ s in a..b, F (Sinc.deInv a b s : ℂ)) -
            (h : ℂ) * ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
              F ((j * h : ℝ) : ℂ) * (Sinc.deDeriv a b (j * h) : ℂ)‖ ≤
          L * (b - a) ^ (2 * α - 1) * C *
            Real.exp (-2 * Real.pi * d * N / Real.log (2 * d * N / α)) := by
  obtain ⟨C_d, hCd, hstrip_de⟩ := exists_norm_mul_deComplexDeriv_le_strip hd0 hdπ
  obtain ⟨C_env, hCenv, henv⟩ := deQuadrature_error_of_strip_envelope hα hd0 hdπ
  refine ⟨(Real.pi * C_d ^ (2 * α) + Real.pi) * C_env, by positivity,
    fun {a b L F} hab hL hF_diff hF_bd N hN hlog ↦ ?_⟩
  have hba : 0 < b - a := sub_pos.mpr hab
  have hrpow_nn : 0 ≤ (b - a) ^ (2 * α - 1) := Real.rpow_nonneg hba.le _
  set h := deStepSize d α N
  rw [intervalIntegral_eq_pullback_de_strip hab hα hL hd0 hF_diff hF_bd]
  let Φ : ℂ → ℂ := fun ζ ↦ F ζ * Sinc.deComplexDeriv a b ζ
  have hΦ_diff : DifferentiableOn ℂ Φ (Quadrature.openStrip d) := by
    have h2 : DifferentiableOn ℂ (Sinc.deComplexDeriv a b) (Quadrature.openStrip d) := by
      rw [funext (Sinc.deComplexDeriv_def a b)]
      refine DifferentiableOn.div
        ((differentiableOn_const _).mul (Complex.differentiable_cosh.differentiableOn))
        ((by fun_prop : Differentiable ℂ fun ζ ↦
          (4 : ℂ) * Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ) ^ 2).differentiableOn)
        fun ζ hζ ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2
          (Sinc.cosh_pi_half_sinh_ne_zero hd0 hdπ (Quadrature.openStrip_subset_closedStrip d hζ)))
    exact hF_diff.mul h2
  set K : ℝ := Real.pi * C_d ^ (2 * α) * L * (b - a) ^ (2 * α - 1)
  set K₀ : ℝ := Real.pi * L * (b - a) ^ (2 * α - 1)
  have hK : 0 ≤ K := by positivity
  have hK₀ : 0 ≤ K₀ := by positivity
  have hΦ_real : ∀ x : ℝ,
      ‖Φ x‖ ≤ K₀ * Real.cosh x * Real.exp (-Real.pi * α * |Real.sinh x|) := fun x ↦ by
    have hreal := Sinc.norm_mul_deDeriv_le_of_endpoint_rpow
      (f := fun t : ℝ ↦ ‖F (Sinc.deInv a b t : ℂ)‖) hab hα hL (fun t ht ↦ by
        have hζ : (Sinc.deInv a b t : ℂ) ∈ Quadrature.openStrip d := by
          simp [Quadrature.mem_openStrip_iff, hd0]
        simpa [Sinc.deTransform_ofReal, Sinc.deReal_deInv hab ht, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr ht.1).le,
          Real.norm_of_nonneg (sub_pos.mpr ht.2).le] using hF_bd (Sinc.deInv a b t : ℂ) hζ) x
    have hnorm_eq : ‖Φ x‖ =
        ‖‖F (Sinc.deInv a b (Sinc.deReal a b x) : ℂ)‖ * Sinc.deDeriv a b x‖ := by
      dsimp [Φ]
      rw [Sinc.deInv_deReal hab x, Sinc.deComplexDeriv_ofReal, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (Sinc.deDeriv_pos hab x).le]
      exact (abs_of_nonneg (mul_nonneg (norm_nonneg _) (Sinc.deDeriv_pos hab x).le)).symm
    rw [hnorm_eq]; exact hreal
  have hΦ_bd := henv hK hK₀ hΦ_diff (fun ζ hζ ↦ hstrip_de hab hα hL hF_bd hζ) hΦ_real N hN hlog
  change ‖(∫ x : ℝ, Φ x) - (h : ℂ) * ∑ j ∈ Finset.Icc (-(N : ℤ)) N, Φ (j * h)‖ ≤ _ at hΦ_bd
  have hsum_eq : ∑ j ∈ Finset.Icc (-(N : ℤ)) N, Φ (j * h) =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        F ((j * h : ℝ) : ℂ) * (Sinc.deDeriv a b (j * h) : ℂ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (j : ℂ) * (h : ℂ) = (((j : ℝ) * h : ℝ) : ℂ) by push_cast; rfl]
    dsimp [Φ]; rw [Sinc.deComplexDeriv_ofReal]
  have hΦ_real_fun : (fun x : ℝ ↦ Φ (x : ℂ)) =
      fun x : ℝ ↦ F (x : ℂ) * (Sinc.deDeriv a b x : ℂ) := by
    ext x; dsimp [Φ]; rw [Sinc.deComplexDeriv_ofReal]
  rw [hΦ_real_fun, hsum_eq] at hΦ_bd
  exact hΦ_bd.trans_eq (by dsimp [K, K₀]; ring)

/-- Uniform-in-`L` SE-Sinc indefinite integration error bound on `[a, b]` with constant
$C > 0$ depending only on $\alpha$ and $d$. -/
theorem seIndef_error_uniform_le {α d : ℝ} (hα : 0 < α) (hd0 : 0 < d) (hdπ : d < Real.pi) :
    ∃ C > 0, ∀ {a b L : ℝ} {f : ℂ → ℂ} (hab : a < b), 0 ≤ L →
      DifferentiableOn ℂ f (Sinc.seDomain a b d) →
      (∀ z ∈ Sinc.seDomain a b d,
        ‖f z‖ ≤ L * ‖z - a‖ ^ (α - 1) * ‖(b : ℂ) - z‖ ^ (α - 1)) →
      ∀ N : ℕ, 1 ≤ N →
        let h := seStepSize d α N
        ∀ hh : 0 < h, ∀ t : Set.Icc a b,
          ‖(∫ s in a..(t : ℝ), f (s : ℂ)) -
              ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
                f (Sinc.seReal a b (j * h) : ℂ) * (Sinc.seDeriv a b (j * h) : ℂ) *
                  Sinc.pulledIndefSincC ℂ hab (Sinc.continuous_seReal a b)
                    (Sinc.seReal_mem_Ioo hab) (fun _ ht ↦ Sinc.seReal_seInv hab ht)
                    (Sinc.seInv_seReal hab) (Sinc.tendsto_seInv_nhdsGT hab)
                    (Sinc.tendsto_seInv_nhdsLT hab) j hh t‖ ≤
            L * (b - a) ^ (2 * α - 1) * C * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by
  obtain ⟨C_q, hCq, hquad⟩ := seQuadrature_error_le hα hd0 hdπ
  have hcos : 0 < Real.cos (d / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  set c_r : ℝ := Real.cos (d / 2) ^ (-2 * α)
  have hcr : 0 < c_r := Real.rpow_pos_of_pos hcos _
  set C_i : ℝ := (3 * Real.sqrt (Real.pi * d / α) / (Real.pi ^ 2 * d)) * (4 * c_r / α) +
    (11 / 10) * c_r * (2 / α)
  refine ⟨max C_q C_i + 1, by positivity,
    fun {a b L f} hab hL hf_diff hf_bd N hN hh ⟨t, ht⟩ ↦ ?_⟩
  set h := seStepSize d α N
  have hba : 0 < b - a := sub_pos.mpr hab
  have hrpow_nn : 0 ≤ (b - a) ^ (2 * α - 1) := Real.rpow_nonneg hba.le _
  have hC_ge_q : C_q ≤ max C_q C_i + 1 := (le_max_left _ _).trans (by linarith)
  have hC_ge_i : C_i ≤ max C_q C_i + 1 := (le_max_right _ _).trans (by linarith)
  rcases eq_or_lt_of_le ht.1 with rfl | hta
  · have hnn : 0 ≤ L * (b - a) ^ (2 * α - 1) * (max C_q C_i + 1) *
        Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by positivity
    simpa [Sinc.pulledIndefSincC_apply_left] using hnn
  rcases eq_or_lt_of_le ht.2 with htb_eq | htb
  · have hp_val : ∀ j : ℤ, Sinc.pulledIndefSincC ℂ hab (Sinc.continuous_seReal a b)
        (Sinc.seReal_mem_Ioo hab) (fun _ ht' ↦ Sinc.seReal_seInv hab ht')
        (Sinc.seInv_seReal hab) (Sinc.tendsto_seInv_nhdsGT hab)
        (Sinc.tendsto_seInv_nhdsLT hab) j hh ⟨t, ht⟩ = (h : ℂ) := fun j ↦ by
      have hsub : (⟨t, ht⟩ : Set.Icc a b) = ⟨b, hab.le, le_rfl⟩ := Subtype.ext htb_eq
      rw [hsub]
      exact Sinc.pulledIndefSincC_apply_right ..
    simp_rw [hp_val]
    rw [htb_eq]
    have hsum_rew : ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        f (Sinc.seReal a b (j * h) : ℂ) * (Sinc.seDeriv a b (j * h) : ℂ) * (h : ℂ) =
        (h : ℂ) * ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
          f (Sinc.seReal a b (j * h) : ℂ) * (Sinc.seDeriv a b (j * h) : ℂ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_rew]
    refine (hquad hab hL hf_diff hf_bd N hN).trans ?_
    gcongr
  have hpull := intervalIntegral_Ioo_eq_pullback_se hab hα hL hd0 hdπ hf_diff hf_bd ⟨hta, htb⟩
  have hsum_rew : ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
      f (Sinc.seReal a b (j * h) : ℂ) * (Sinc.seDeriv a b (j * h) : ℂ) *
        Sinc.pulledIndefSincC ℂ hab (Sinc.continuous_seReal a b) (Sinc.seReal_mem_Ioo hab)
          (fun _ ht' ↦ Sinc.seReal_seInv hab ht') (Sinc.seInv_seReal hab)
          (Sinc.tendsto_seInv_nhdsGT hab) (Sinc.tendsto_seInv_nhdsLT hab) j hh ⟨t, ht⟩ =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        (f (Sinc.seReal a b (j * h) : ℂ) * (Sinc.seDeriv a b (j * h) : ℂ)) *
          (Sinc.indefBasis j h (Sinc.seInv a b t) : ℂ) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [Sinc.pulledIndefSincC_apply_Ioo _ _ _ _ _ _ _ _ _ _ ⟨hta, htb⟩]; rfl
  rw [hpull, hsum_rew]
  let g : ℂ → ℂ := fun ζ ↦ f (Sinc.seTransform a b ζ) * Sinc.seComplexDeriv a b ζ
  have hg_diff : DifferentiableOn ℂ g (Quadrature.openStrip d) := by
    have h1 := hf_diff.comp (Sinc.differentiableOn_seTransform a b hd0 hdπ)
      fun ζ hζ ↦ by rw [Sinc.seDomain_def]; exact Set.mem_image_of_mem _ hζ
    have h2 : DifferentiableOn ℂ (Sinc.seComplexDeriv a b) (Quadrature.openStrip d) := by
      rw [funext (Sinc.seComplexDeriv_def a b)]
      refine DifferentiableOn.div (differentiableOn_const _)
        ((by fun_prop : Differentiable ℂ fun ζ ↦
          (4 : ℂ) * Complex.cosh (ζ / 2) ^ 2).differentiableOn)
        fun ζ hζ ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2
          (Sinc.cosh_half_ne_zero hd0 hdπ (Quadrature.openStrip_subset_closedStrip d hζ)))
    exact h1.mul h2
  set K : ℝ := L * (b - a) ^ (2 * α - 1) * c_r
  have hK : 0 ≤ K := by positivity
  have hg_bd : ∀ ζ ∈ Quadrature.openStrip d, ‖g ζ‖ ≤ K * Real.exp (-α * |ζ.re|) := fun ζ hζ ↦
    Sinc.norm_mul_seComplexDeriv_le_of_endpoint_rpow hab hd0 hdπ hα hL hf_bd hζ
  have hg_neg : ∀ ζ ∈ Quadrature.openStrip d, ζ.re ≤ 0 → ‖g ζ‖ ≤ K * Real.exp (α * ζ.re) :=
    fun ζ hζ hre ↦ by simpa [abs_of_nonpos hre] using hg_bd ζ hζ
  have hg_pos : ∀ ζ ∈ Quadrature.openStrip d, 0 ≤ ζ.re → ‖g ζ‖ ≤ K * Real.exp (-α * ζ.re) :=
    fun ζ hζ hre ↦ by simpa [abs_of_nonneg hre] using hg_bd ζ hζ
  set M : ℝ := 4 * K / α
  have hM : ∀ y ∈ Set.Ioo 0 d, Quadrature.stripBoundaryL1 g y ≤ M := fun y hy ↦
    ((Sinc.hasBiExpStripDecay_of_openStrip hg_diff hg_neg hg_pos hy.2).stripBoundaryL1_le
      hy.1.le hα hα).trans_eq (by dsimp [M]; ring)
  have hind := Sinc.norm_integral_Iic_sub_sum_sinc_indef_openStrip_le
    hd0 hα hα hK hh hg_diff hg_neg hg_pos hM N (Sinc.seInv a b t)
  have hg_real : ∀ x : ℝ, g (x : ℂ) = f (Sinc.seReal a b x : ℂ) * (Sinc.seDeriv a b x : ℂ) :=
    fun x ↦ by dsimp [g]; rw [Sinc.seTransform_ofReal, Sinc.seComplexDeriv_ofReal]
  have hg_real_fun : (fun x : ℝ ↦ g (x : ℂ)) =
      fun x : ℝ ↦ f (Sinc.seReal a b x : ℂ) * (Sinc.seDeriv a b x : ℂ) := funext hg_real
  have hsum_eq : ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        g ((j : ℂ) * (h : ℂ)) * (Sinc.indefBasis j h (Sinc.seInv a b t) : ℂ) =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        f (Sinc.seReal a b (j * h) : ℂ) * (Sinc.seDeriv a b (j * h) : ℂ) *
          (Sinc.indefBasis j h (Sinc.seInv a b t) : ℂ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (j : ℂ) * (h : ℂ) = (((j : ℝ) * h : ℝ) : ℂ) by push_cast; rfl, hg_real]
  rw [hg_real_fun, hsum_eq] at hind
  have hh_le : h ≤ Real.sqrt (Real.pi * d / α) := by
    dsimp [h]; rw [seStepSize_def]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (le_mul_of_one_le_right hα.le (by exact_mod_cast hN)))
  obtain ⟨hπdh, hαNh, _⟩ := seStepIds hd0 hα hN
  refine hind.trans ?_
  have h1 : (3 * h * Real.exp (-Real.pi * d / h) / (Real.pi ^ 2 * d)) * M ≤
      (3 * Real.sqrt (Real.pi * d / α) / (Real.pi ^ 2 * d)) * M *
        Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by
    rw [show -Real.pi * d / h = -(Real.pi * d / h) by ring, hπdh]
    have hm := mul_le_mul_of_nonneg_left hh_le (by positivity : 0 ≤ (3 : ℝ))
    have hd := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hm (Real.exp_pos (-Real.sqrt (Real.pi * d * α * N))).le)
      (by positivity : 0 ≤ Real.pi ^ 2 * d)
    exact (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ M)).trans_eq (by ring)
  have h2 : (11 / 10 : ℝ) * K * (Real.exp (-α * N * h) / α + Real.exp (-α * N * h) / α) =
      (11 / 10) * K * (2 / α) * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by
    rw [show -α * N * h = -(α * N * h) by ring, hαNh]; ring
  calc _ ≤ (3 * Real.sqrt (Real.pi * d / α) / (Real.pi ^ 2 * d)) * M *
            Real.exp (-Real.sqrt (Real.pi * d * α * N)) +
          (11 / 10 : ℝ) * K * (2 / α) * Real.exp (-Real.sqrt (Real.pi * d * α * N)) :=
        add_le_add h1 h2.le
    _ = L * (b - a) ^ (2 * α - 1) * C_i * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by
        dsimp [C_i, M, K]; ring
    _ ≤ L * (b - a) ^ (2 * α - 1) * (max C_q C_i + 1) *
          Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by gcongr

/-- Uniform SE-Sinc indefinite integration error bound on `[a, b]`. -/
theorem seIndef_error_le {a b α d L : ℝ} (hab : a < b) (hα : 0 < α) (hL : 0 ≤ L) (hd0 : 0 < d)
    (hdπ : d < Real.pi) {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f (Sinc.seDomain a b d))
    (hf_bd : ∀ z ∈ Sinc.seDomain a b d,
      ‖f z‖ ≤ L * ‖z - a‖ ^ (α - 1) * ‖(b : ℂ) - z‖ ^ (α - 1)) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      let h := seStepSize d α N
      ∀ hh : 0 < h, ∀ t : Set.Icc a b,
        ‖(∫ s in a..(t : ℝ), f (s : ℂ)) -
            ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
              f (Sinc.seReal a b (j * h) : ℂ) * (Sinc.seDeriv a b (j * h) : ℂ) *
                Sinc.pulledIndefSincC ℂ hab (Sinc.continuous_seReal a b)
                  (Sinc.seReal_mem_Ioo hab) (fun _ ht ↦ Sinc.seReal_seInv hab ht)
                  (Sinc.seInv_seReal hab) (Sinc.tendsto_seInv_nhdsGT hab)
                  (Sinc.tendsto_seInv_nhdsLT hab) j hh t‖ ≤
          C * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by
  obtain ⟨C_u, _, hu⟩ := seIndef_error_uniform_le hα hd0 hdπ
  set C : ℝ := max (L * (b - a) ^ (2 * α - 1) * C_u) 1
  refine ⟨C, by positivity, fun N hN hh t ↦ (hu hab hL hf_diff hf_bd N hN hh t).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

/-- Parameterized DE-Sinc indefinite integration bound on `openStrip d` for functions `Φ : ℂ → ℂ`
satisfying separate strip (`K`) and real-line (`K₀`) hyperbolic-cosine double-exponential
envelopes. -/
theorem deIndef_error_of_strip_envelope {α d : ℝ} (hα : 0 < α) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) :
    ∃ C > 0, ∀ {Φ : ℂ → ℂ} {K K₀ : ℝ}, 0 ≤ K → 0 ≤ K₀ →
      DifferentiableOn ℂ Φ (Quadrature.openStrip d) →
      (∀ ζ ∈ Quadrature.openStrip d,
        ‖Φ ζ‖ ≤ K * Real.cosh ζ.re * Real.exp (-Real.pi * α * Real.cos d * |Real.sinh ζ.re|)) →
      (∀ x : ℝ, ‖Φ x‖ ≤ K₀ * Real.cosh x * Real.exp (-Real.pi * α * |Real.sinh x|)) →
      ∀ N : ℕ, 1 ≤ N → 1 < 2 * d * N / α →
        let h := deStepSize d α N
        ∀ x : ℝ,
          ‖(∫ u in Set.Iic x, Φ u) -
              ∑ j ∈ Finset.Icc (-(N : ℤ)) N, Φ (j * h) * (Sinc.indefBasis j h x : ℂ)‖ ≤
            (K + K₀) * C * (Real.log (2 * d * N / α) / N) *
              Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) := by
  have hcos_d : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hdπ⟩
  set c_s : ℝ := Real.pi * α * Real.cos d
  have hcs : 0 < c_s := by positivity
  obtain ⟨_, M_h, _, _, _, _, hcut⟩ := deFiniteCutoffBounds α d hα hd0
  set C_strip : ℝ := (3 / (Real.pi ^ 2 * d)) * (4 * (2 / c_s + 1) / (c_s / 2))
  set C_real : ℝ := (11 / 5) * Real.exp (2 * d / α) * Real.exp (Real.pi * α / 2) /
    (Real.pi * α) * M_h
  refine ⟨max C_strip C_real + 1, by positivity,
    fun {Φ K K₀} hK hK₀ hdiff hstrip hreal N hN hlog x ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (2 * d * N / α) := Real.log_pos hlog
  set h := deStepSize d α N
  have hh : 0 < h := deStepSize_pos hN hlog
  have hstrip' : ∀ ζ ∈ Quadrature.openStrip d,
      ‖Φ ζ‖ ≤ K * Real.cosh ζ.re * Real.exp (-c_s * |Real.sinh ζ.re|) := fun ζ hζ ↦
    (hstrip ζ hζ).trans_eq (by dsimp [c_s]; ring_nf)
  obtain ⟨hbi_bd, hM_bd, hdec_of⟩ := hasBiExpStripDecay_of_cosh_sinh_bound hcs hK hdiff hstrip'
  set C_bi : ℝ := K * (2 / c_s + 1)
  set α_bi : ℝ := c_s / 2
  have hCbi : 0 ≤ C_bi := by positivity
  have hαbi : 0 < α_bi := by positivity
  have hneg : ∀ ζ ∈ Quadrature.openStrip d, ζ.re ≤ 0 → ‖Φ ζ‖ ≤ C_bi * Real.exp (α_bi * ζ.re) :=
    fun ζ hζ hre ↦ by simpa [abs_of_nonpos hre] using hbi_bd ζ hζ
  have hpos : ∀ ζ ∈ Quadrature.openStrip d, 0 ≤ ζ.re → ‖Φ ζ‖ ≤ C_bi * Real.exp (-α_bi * ζ.re) :=
    fun ζ hζ hre ↦ by simpa [abs_of_nonneg hre] using hbi_bd ζ hζ
  have halias := Sinc.norm_integral_Iic_sub_tsum_sinc_indef_openStrip_le
    hd0 hαbi hαbi hCbi hh hdiff hneg hpos hM_bd x
  have hdec := hdec_of (y := d / 2) (half_lt_self hd0)
  have hsumm : Summable (fun j : ℤ ↦ ‖Φ (j * h) * (Sinc.indefBasis j h x : ℂ)‖) :=
    (Sinc.summable_sinc_indef hdec (half_pos hd0).le hαbi hαbi hh x).norm
  have ha_bd : ∀ j : ℤ,
      ‖Φ (j * h) * (Sinc.indefBasis j h x : ℂ)‖ ≤
        ((11 / 10) * h * K₀) * Real.cosh (j * h) * Real.exp (-Real.pi * α * |Real.sinh (j * h)|) :=
    fun j ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        show (j : ℂ) * (h : ℂ) = (((j : ℝ) * h : ℝ) : ℂ) by push_cast; rfl]
      exact (mul_le_mul (hreal _) (Sinc.abs_indefBasis_le hh.le j x)
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
  obtain ⟨_, hMh_le, _⟩ := hcut hN hlog
  have htrunc : ‖(∑' j : ℤ, Φ (j * h) * (Sinc.indefBasis j h x : ℂ)) -
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N, Φ (j * h) * (Sinc.indefBasis j h x : ℂ)‖ ≤
      K₀ * C_real * h * Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) := by
    calc _ ≤ (2 * ((11 / 10) * h * K₀) * Real.exp (2 * d / α) * Real.exp (Real.pi * α / 2) /
            (Real.pi * α)) * ((1 / h) * Real.exp (-Real.pi * d * N)) :=
          deCoshSinhTailBound hα hd0 (by positivity) hN hlog hsumm ha_bd
      _ = K₀ * ((11 / 5) * Real.exp (2 * d / α) * Real.exp (Real.pi * α / 2) / (Real.pi * α)) *
            (h * ((1 / h) * Real.exp (-Real.pi * d * N))) := by
          field_simp [hh.ne', Real.pi_ne_zero, hα.ne']; ring
      _ ≤ K₀ * ((11 / 5) * Real.exp (2 * d / α) * Real.exp (Real.pi * α / 2) / (Real.pi * α)) *
            (h * (M_h * Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)))) := by
          gcongr
      _ = K₀ * C_real * h * Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) := by
          dsimp [C_real]; ring
  have hπdh : -Real.pi * d / h = -Real.pi * d * N / Real.log (2 * d * N / α) := by
    dsimp [h]; rw [deStepSize_def]; field_simp [hlog_pos.ne', hNpos.ne']
  have halias' : ‖(∫ u in Set.Iic x, Φ u) - ∑' j : ℤ, Φ (j * h) * (Sinc.indefBasis j h x : ℂ)‖ ≤
      K * C_strip * h * Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) := by
    refine halias.trans ?_
    rw [hπdh]
    exact le_of_eq (by dsimp [C_strip, C_bi, α_bi]; ring)
  have htri := norm_sub_le_norm_sub_add_norm_sub (∫ u in Set.Iic x, Φ u)
    (∑' j : ℤ, Φ (j * h) * (Sinc.indefBasis j h x : ℂ))
    (∑ j ∈ Finset.Icc (-(N : ℤ)) N, Φ (j * h) * (Sinc.indefBasis j h x : ℂ))
  have hc1 : K * C_strip + K₀ * C_real ≤ (K + K₀) * (max C_strip C_real + 1) := by
    have hs : C_strip ≤ max C_strip C_real + 1 := (le_max_left _ _).trans (by linarith)
    have hr : C_real ≤ max C_strip C_real + 1 := (le_max_right _ _).trans (by linarith)
    nlinarith
  calc ‖(∫ u in Set.Iic x, Φ u) -
          ∑ j ∈ Finset.Icc (-(N : ℤ)) N, Φ (j * h) * (Sinc.indefBasis j h x : ℂ)‖
      ≤ (K * C_strip + K₀ * C_real) * h *
          Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) := by linarith
    _ ≤ (K + K₀) * (max C_strip C_real + 1) * (Real.log (2 * d * N / α) / N) *
          Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) := by
        rw [show h = Real.log (2 * d * N / α) / N from deStepSize_def d α N]
        gcongr

/-- Uniform-in-`L` DE-Sinc indefinite integration error bound on `[a, b]` with constant
$C > 0$ depending only on $\alpha$ and $d$, stated directly on the strip pullback `F` over
`Quadrature.openStrip d`. -/
theorem deIndef_error_uniform_le {α d : ℝ} (hα : 0 < α) (hd0 : 0 < d) (hdπ : d < Real.pi / 2) :
    ∃ C > 0, ∀ {a b L : ℝ} {F : ℂ → ℂ} (hab : a < b), 0 ≤ L →
      DifferentiableOn ℂ F (Quadrature.openStrip d) →
      (∀ ζ ∈ Quadrature.openStrip d,
        ‖F ζ‖ ≤ L * ‖Sinc.deTransform a b ζ - a‖ ^ (α - 1) *
          ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ (α - 1)) →
      ∀ N : ℕ, 1 ≤ N → 1 < 2 * d * N / α →
        let h := deStepSize d α N
        ∀ hh : 0 < h, ∀ t : Set.Icc a b,
          ‖(∫ s in a..(t : ℝ), F (Sinc.deInv a b s : ℂ)) -
              ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
                F ((j * h : ℝ) : ℂ) * (Sinc.deDeriv a b (j * h) : ℂ) *
                  Sinc.pulledIndefSincC ℂ hab (Sinc.continuous_deReal a b)
                    (Sinc.deReal_mem_Ioo hab) (fun _ ht ↦ Sinc.deReal_deInv hab ht)
                    (Sinc.deInv_deReal hab) (Sinc.tendsto_deInv_nhdsGT hab)
                    (Sinc.tendsto_deInv_nhdsLT hab) j hh t‖ ≤
            L * (b - a) ^ (2 * α - 1) * C * (Real.log (2 * d * N / α) / N) *
              Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) := by
  obtain ⟨C_q, hCq, hquad⟩ := deQuadrature_error_le hα hd0 hdπ
  obtain ⟨C_d, hCd, hstrip_de⟩ := exists_norm_mul_deComplexDeriv_le_strip hd0 hdπ
  obtain ⟨C_env, hCenv, henv⟩ := deIndef_error_of_strip_envelope hα hd0 hdπ
  set C_tot : ℝ := max (C_q / (Real.pi * d)) ((Real.pi * C_d ^ (2 * α) + Real.pi) * C_env) + 1
  refine ⟨C_tot, by positivity, fun {a b L F} hab hL hF_diff hF_bd N hN hlog hh ⟨t, ht⟩ ↦ ?_⟩
  set h := deStepSize d α N
  have hba : 0 < b - a := sub_pos.mpr hab
  have hrpow_nn : 0 ≤ (b - a) ^ (2 * α - 1) := Real.rpow_nonneg hba.le _
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (2 * d * N / α) := Real.log_pos hlog
  have hC_q : C_q / (Real.pi * d) ≤ C_tot :=
    (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hC_i : (Real.pi * C_d ^ (2 * α) + Real.pi) * C_env ≤ C_tot :=
    (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  rcases eq_or_lt_of_le ht.1 with rfl | hta
  · have hnn : 0 ≤ L * (b - a) ^ (2 * α - 1) * C_tot * (Real.log (2 * d * N / α) / N) *
        Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) := by
      have hlog_nn : 0 ≤ Real.log (2 * d * N / α) / N :=
        div_nonneg hlog_pos.le (Nat.cast_nonneg N)
      positivity
    simpa [Sinc.pulledIndefSincC_apply_left] using hnn
  rcases eq_or_lt_of_le ht.2 with htb_eq | htb
  · have hp_val : ∀ j : ℤ, Sinc.pulledIndefSincC ℂ hab (Sinc.continuous_deReal a b)
        (Sinc.deReal_mem_Ioo hab) (fun _ ht' ↦ Sinc.deReal_deInv hab ht')
        (Sinc.deInv_deReal hab) (Sinc.tendsto_deInv_nhdsGT hab)
        (Sinc.tendsto_deInv_nhdsLT hab) j hh ⟨t, ht⟩ = (h : ℂ) := fun j ↦ by
      have hsub : (⟨t, ht⟩ : Set.Icc a b) = ⟨b, hab.le, le_rfl⟩ := Subtype.ext htb_eq
      rw [hsub]
      exact Sinc.pulledIndefSincC_apply_right ..
    simp_rw [hp_val]
    rw [htb_eq]
    have hsum_rew : ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        F ((j * h : ℝ) : ℂ) * (Sinc.deDeriv a b (j * h) : ℂ) * (h : ℂ) =
        (h : ℂ) * ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
          F ((j * h : ℝ) : ℂ) * (Sinc.deDeriv a b (j * h) : ℂ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_rew]
    set u : ℝ := Real.pi * d * N / Real.log (2 * d * N / α)
    have hu0 : 0 < u := by positivity
    have hexp_split : Real.exp (-2 * Real.pi * d * N / Real.log (2 * d * N / α)) =
        Real.exp (-u) * Real.exp (-u) := by
      rw [← Real.exp_add]; congr 1; dsimp [u]; ring
    have hexp_inv : Real.exp (-u) ≤ (1 / (Real.pi * d)) * (Real.log (2 * d * N / α) / N) := by
      have hlin : u ≤ Real.exp u :=
        (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp u)
      have hmul := mul_le_mul_of_nonneg_right hlin (Real.exp_pos (-u)).le
      have hcan : Real.exp u * Real.exp (-u) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [hcan] at hmul
      calc Real.exp (-u) ≤ 1 / u := (le_div_iff₀ hu0).mpr (by rwa [mul_comm])
        _ = (1 / (Real.pi * d)) * (Real.log (2 * d * N / α) / N) := by
            dsimp [u]; field_simp [Real.pi_ne_zero, hd0.ne', hNpos.ne', hlog_pos.ne']
    refine (hquad hab hL hF_diff hF_bd N hN hlog).trans ?_
    rw [hexp_split]
    calc L * (b - a) ^ (2 * α - 1) * C_q * (Real.exp (-u) * Real.exp (-u))
        ≤ L * (b - a) ^ (2 * α - 1) * C_q *
            (((1 / (Real.pi * d)) * (Real.log (2 * d * N / α) / N)) * Real.exp (-u)) := by
          gcongr
      _ = L * (b - a) ^ (2 * α - 1) * (C_q / (Real.pi * d)) *
            (Real.log (2 * d * N / α) / N) * Real.exp (-u) := by ring
      _ ≤ L * (b - a) ^ (2 * α - 1) * C_tot * (Real.log (2 * d * N / α) / N) *
            Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) := by
          rw [show -Real.pi * d * N / Real.log (2 * d * N / α) = -u by dsimp [u]; ring]
          gcongr
  have hpull := intervalIntegral_Ioo_eq_pullback_de_strip hab hα hL hd0 hF_diff hF_bd ⟨hta, htb⟩
  have hsum_rew : ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
      F ((j * h : ℝ) : ℂ) * (Sinc.deDeriv a b (j * h) : ℂ) *
        Sinc.pulledIndefSincC ℂ hab (Sinc.continuous_deReal a b) (Sinc.deReal_mem_Ioo hab)
          (fun _ ht' ↦ Sinc.deReal_deInv hab ht') (Sinc.deInv_deReal hab)
          (Sinc.tendsto_deInv_nhdsGT hab) (Sinc.tendsto_deInv_nhdsLT hab) j hh ⟨t, ht⟩ =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        (F ((j * h : ℝ) : ℂ) * (Sinc.deDeriv a b (j * h) : ℂ)) *
          (Sinc.indefBasis j h (Sinc.deInv a b t) : ℂ) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [Sinc.pulledIndefSincC_apply_Ioo _ _ _ _ _ _ _ _ _ _ ⟨hta, htb⟩]; rfl
  rw [hpull, hsum_rew]
  let Φ : ℂ → ℂ := fun ζ ↦ F ζ * Sinc.deComplexDeriv a b ζ
  have hΦ_diff : DifferentiableOn ℂ Φ (Quadrature.openStrip d) := by
    have h2 : DifferentiableOn ℂ (Sinc.deComplexDeriv a b) (Quadrature.openStrip d) := by
      rw [funext (Sinc.deComplexDeriv_def a b)]
      refine DifferentiableOn.div
        ((differentiableOn_const _).mul (Complex.differentiable_cosh.differentiableOn))
        ((by fun_prop : Differentiable ℂ fun ζ ↦
          (4 : ℂ) * Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ) ^ 2).differentiableOn)
        fun ζ hζ ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2
          (Sinc.cosh_pi_half_sinh_ne_zero hd0 hdπ (Quadrature.openStrip_subset_closedStrip d hζ)))
    exact hF_diff.mul h2
  set K : ℝ := Real.pi * C_d ^ (2 * α) * L * (b - a) ^ (2 * α - 1)
  set K₀ : ℝ := Real.pi * L * (b - a) ^ (2 * α - 1)
  have hK : 0 ≤ K := by positivity
  have hK₀ : 0 ≤ K₀ := by positivity
  have hΦ_real : ∀ x : ℝ,
      ‖Φ x‖ ≤ K₀ * Real.cosh x * Real.exp (-Real.pi * α * |Real.sinh x|) := fun x ↦ by
    have hreal := Sinc.norm_mul_deDeriv_le_of_endpoint_rpow
      (f := fun s : ℝ ↦ ‖F (Sinc.deInv a b s : ℂ)‖) hab hα hL (fun s hs ↦ by
        have hζ : (Sinc.deInv a b s : ℂ) ∈ Quadrature.openStrip d := by
          simp [Quadrature.mem_openStrip_iff, hd0]
        simpa [Sinc.deTransform_ofReal, Sinc.deReal_deInv hab hs, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr hs.1).le,
          Real.norm_of_nonneg (sub_pos.mpr hs.2).le] using hF_bd (Sinc.deInv a b s : ℂ) hζ) x
    have hnorm_eq : ‖Φ x‖ =
        ‖‖F (Sinc.deInv a b (Sinc.deReal a b x) : ℂ)‖ * Sinc.deDeriv a b x‖ := by
      dsimp [Φ]
      rw [Sinc.deInv_deReal hab x, Sinc.deComplexDeriv_ofReal, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (Sinc.deDeriv_pos hab x).le]
      exact (abs_of_nonneg (mul_nonneg (norm_nonneg _) (Sinc.deDeriv_pos hab x).le)).symm
    rw [hnorm_eq]; exact hreal
  have hΦ_bd := henv hK hK₀ hΦ_diff (fun ζ hζ ↦ hstrip_de hab hα hL hF_bd hζ) hΦ_real N hN hlog
    (Sinc.deInv a b t)
  change ‖(∫ u in Set.Iic (Sinc.deInv a b t), Φ u) -
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N, Φ (j * h) * (Sinc.indefBasis j h (Sinc.deInv a b t) : ℂ)‖ ≤
      _ at hΦ_bd
  have hΦ_real_fun : (fun u : ℝ ↦ Φ (u : ℂ)) =
      fun u : ℝ ↦ F (u : ℂ) * (Sinc.deDeriv a b u : ℂ) := by
    ext u; dsimp [Φ]; rw [Sinc.deComplexDeriv_ofReal]
  have hsum_eq : ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        Φ (j * h) * (Sinc.indefBasis j h (Sinc.deInv a b t) : ℂ) =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        F ((j * h : ℝ) : ℂ) * (Sinc.deDeriv a b (j * h) : ℂ) *
          (Sinc.indefBasis j h (Sinc.deInv a b t) : ℂ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (j : ℂ) * (h : ℂ) = (((j : ℝ) * h : ℝ) : ℂ) by push_cast; rfl]
    dsimp [Φ]; rw [Sinc.deComplexDeriv_ofReal]
  rw [hΦ_real_fun, hsum_eq] at hΦ_bd
  refine hΦ_bd.trans ?_
  calc (K + K₀) * C_env * (Real.log (2 * d * N / α) / N) *
        Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α))
      = L * (b - a) ^ (2 * α - 1) * ((Real.pi * C_d ^ (2 * α) + Real.pi) * C_env) *
          (Real.log (2 * d * N / α) / N) *
          Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) := by
        dsimp [K, K₀]; ring
    _ ≤ L * (b - a) ^ (2 * α - 1) * C_tot * (Real.log (2 * d * N / α) / N) *
          Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) := by gcongr

/-- Uniform DE-Sinc indefinite integration error bound on `[a, b]` for the strip pullback `F` over
`Quadrature.openStrip d`. -/
theorem deIndef_error_le {a b α d L : ℝ} (hab : a < b) (hα : 0 < α) (hL : 0 ≤ L) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {F : ℂ → ℂ} (hF_diff : DifferentiableOn ℂ F (Quadrature.openStrip d))
    (hF_bd : ∀ ζ ∈ Quadrature.openStrip d,
      ‖F ζ‖ ≤ L * ‖Sinc.deTransform a b ζ - a‖ ^ (α - 1) *
        ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ (α - 1)) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N → 1 < 2 * d * N / α →
      let h := deStepSize d α N
      ∀ hh : 0 < h, ∀ t : Set.Icc a b,
        ‖(∫ s in a..(t : ℝ), F (Sinc.deInv a b s : ℂ)) -
            ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
              F ((j * h : ℝ) : ℂ) * (Sinc.deDeriv a b (j * h) : ℂ) *
                Sinc.pulledIndefSincC ℂ hab (Sinc.continuous_deReal a b)
                  (Sinc.deReal_mem_Ioo hab) (fun _ ht ↦ Sinc.deReal_deInv hab ht)
                  (Sinc.deInv_deReal hab) (Sinc.tendsto_deInv_nhdsGT hab)
                  (Sinc.tendsto_deInv_nhdsLT hab) j hh t‖ ≤
          C * (Real.log (2 * d * N / α) / N) *
            Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) := by
  obtain ⟨C_u, _, hu⟩ := deIndef_error_uniform_le hα hd0 hdπ
  set C : ℝ := max (L * (b - a) ^ (2 * α - 1) * C_u) 1
  refine ⟨C, by positivity, fun N hN hlog hh t ↦ (hu hab hL hF_diff hF_bd N hN hlog hh t).trans ?_⟩
  have hlog_nn : 0 ≤ Real.log (2 * d * N / α) / N :=
    div_nonneg (Real.log_pos hlog).le (Nat.cast_nonneg N)
  have hle : L * (b - a) ^ (2 * α - 1) * C_u ≤ C := le_max_left _ _
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle hlog_nn) (Real.exp_pos _).le

end Papers.arxiv_2503_11569
