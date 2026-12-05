module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Elvin Rada, "Fixed Point Theorems for Kannan and Chatterjea-type Mappings in Probabilistic Cone
Metric Spaces", arXiv:2509.06962, https://arxiv.org/abs/2509.06962v1.
Original paper copyright (c) 2025 Elvin Rada, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2509_06962.RandomOperators
public import Papers.arxiv_2509_06962.VolterraSchur

/-!
# Fixed-Point Theorem for Stochastic Volterra Integral Equations (`arXiv:2509.06962`)

This module completes the formalization of Section 4.2 (`Stochastic Integral Equations`,
Theorem 4.2) of Elvin Rada, *"Fixed Point Theorems for Kannan and
Chatterjea-type Mappings in Probabilistic Cone Metric Spaces"* (`arXiv:2509.06962`), on
`Lp ℝ 2 (volterraMeasure μ)`:

1. **Cone invariance (`volterraOperator_nonneg_ae`)**: under nonnegative forcing `h ≥ 0` a.e.,
   nonnegative kernel `k ≥ 0`, and `f s x ω ≥ 0` a.s. on `x ≥ 0`, `volterraOperator` maps the
   closed nonnegative $L^2$ cone `aeConeSet 2 (volterraMeasure μ) (Set.Ici 0)` into itself.
2. **Schur $L^2$-contraction (`volterraOperator_contractingWith`)**: under measurable Schur $L^1$
   row/column bounds `A, B : ℝ≥0` with `L * Real.sqrt (A * B) ≤ K` and `K < 1`, `volterraOperator`
   is `ContractingWith K` on `Lp ℝ 2 (volterraMeasure μ)`.
3. **Probabilistic Zamfirescu bridge (`volterraOperator_isProbZamfirescuContraction`)**:
   `volterraOperator` induces a probabilistic Zamfirescu contraction on
   `(Lp ℝ 2 (volterraMeasure μ), metricDistFun, tNormMin)`.
4. **Existence and uniqueness in the nonnegative $L^2$ cone
   (`volterraOperator_existsUnique_fixedPt_cone`)**: applying `zamfirescu_fixed_point_pcm` on the
   complete cone `aeConeSet 2 (volterraMeasure μ) (Set.Ici 0)` yields a unique nonnegative $L^2$
   solution.
5. **Non-vacuity witness (`volterra_positive_witness`)**: concrete positive witness on the
   two-point probability space `Ω = Fin 2` (`μ = (1 / 2) • Measure.count`) with genuinely
   `ω`-dependent `h(t, ω)`, `k(t, s, ω)`, and `f(s, x, ω)` verifying joint satisfiability of all
   hypotheses.

## Main declarations

- `Papers.arxiv_2509_06962.volterraOperator_nonneg_ae`,
  `Papers.arxiv_2509_06962.volterraOperator_contractingWith`,
  `Papers.arxiv_2509_06962.volterraOperator_isProbZamfirescuContraction`,
  `Papers.arxiv_2509_06962.volterraOperator_existsUnique_fixedPt_cone`,
  `Papers.arxiv_2509_06962.volterra_positive_witness`.

## Source correspondence

- `arXiv:2509.06962` (main compiled TeX source):
  - Section 4.2, Theorem 4.2 (`\label{thm:integral}`, lines 350–381):
    `Papers.arxiv_2509_06962.volterraOperator_nonneg_ae`,
    `Papers.arxiv_2509_06962.volterraOperator_contractingWith`,
    `Papers.arxiv_2509_06962.volterraOperator_isProbZamfirescuContraction`,
    `Papers.arxiv_2509_06962.volterraOperator_existsUnique_fixedPt_cone`,
    `Papers.arxiv_2509_06962.volterra_positive_witness`.

## Formalization notes

See `Papers/arxiv_2509_06962/README.md` (`## Formalization Notes`) for Theorem 4.2 (row-only vs
Schur row-and-column integral bound `L * √(A * B) < 1`, missing `f(·, 0, ·) ∈ L²`
integrability, and missing nonnegativity for cone preservation).
-/

public section

namespace Papers.arxiv_2509_06962

open PaperLib.ConeMetric MeasureTheory PaperLib.ProbabilisticMetric Set
open scoped ENNReal NNReal

section StochasticVolterraFixedPoint

/-- Cone invariance of `volterraOperator` inside the nonnegative cone
`aeConeSet 2 (volterraMeasure μ) (Set.Ici 0)` under nonnegative forcing `h`, kernel `k`, and
random nonlinearity `f` on `[0, ∞)`. -/
theorem volterraOperator_nonneg_ae {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    {h : ℝ × Ω → ℝ} {k : ℝ → ℝ → Ω → ℝ} {f : ℝ → ℝ → Ω → ℝ}
    (hh_mem : MemLp h 2 (volterraMeasure μ))
    (hk_meas : Measurable (fun p : (ℝ × ℝ) × Ω ↦ k p.1.1 p.1.2 p.2))
    {A B : ℝ≥0}
    (hA : ∀ᵐ ω ∂μ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∫⁻ s in Set.Ioc (0 : ℝ) t, ENNReal.ofReal |k t s ω| ≤ A)
    (hB : ∀ᵐ ω ∂μ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∫⁻ t in Set.Ioc s 1, ENNReal.ofReal |k t s ω| ≤ B)
    {L : ℝ}
    (hL : ∀ᵐ ω ∂μ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x y : ℝ, |f s x ω - f s y ω| ≤ L * |x - y|)
    (hf_meas : Measurable (fun p : (ℝ × ℝ) × Ω ↦ f p.1.1 p.1.2 p.2))
    (hf_zero : MemLp (fun z : ℝ × Ω ↦ f z.1 0 z.2) 2 (volterraMeasure μ))
    (hh_nonneg : ∀ᵐ z ∂(volterraMeasure μ), 0 ≤ h z)
    (hk_nonneg : ∀ᵐ ω ∂μ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Ioc (0 : ℝ) t, 0 ≤ k t s ω)
    (hf_nonneg : ∀ᵐ ω ∂μ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : ℝ, 0 ≤ x → 0 ≤ f s x ω) :
    Set.MapsTo (volterraOperator μ hh_mem hk_meas hA hB hL hf_meas hf_zero)
      (aeConeSet 2 (volterraMeasure μ) (Set.Ici 0))
      (aeConeSet 2 (volterraMeasure μ) (Set.Ici 0)) := by
  intro X hX
  let lam : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hlam : IsProbabilityMeasure lam := isProbabilityMeasure_volume_restrict_Icc
  have hX_ae_swap : ∀ᵐ p ∂(μ.prod lam), 0 ≤ X (p.2, p.1) :=
    (Measure.measurePreserving_swap (μ := μ) (ν := lam)).quasiMeasurePreserving.ae hX
  have hX_ae_ω : ∀ᵐ ω ∂μ, ∀ᵐ s ∂lam, 0 ≤ X (s, ω) :=
    Measure.ae_ae_of_ae_prod hX_ae_swap
  have hX_ae_z : ∀ᵐ z ∂(lam.prod μ), ∀ᵐ s ∂lam, 0 ≤ X (s, z.2) :=
    Measure.quasiMeasurePreserving_snd.ae hX_ae_ω
  have h_ae_t : ∀ᵐ z ∂(volterraMeasure μ), z.1 ∈ Set.Icc (0 : ℝ) 1 := by
    rw [volterraMeasure_def]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have hk_nonneg_z : ∀ᵐ z ∂(volterraMeasure μ),
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Ioc (0 : ℝ) t, 0 ≤ k t s z.2 := by
    rw [volterraMeasure_def]
    exact Measure.quasiMeasurePreserving_snd.ae hk_nonneg
  have hf_nonneg_z : ∀ᵐ z ∂(volterraMeasure μ),
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : ℝ, 0 ≤ x → 0 ≤ f s x z.2 := by
    rw [volterraMeasure_def]
    exact Measure.quasiMeasurePreserving_snd.ae hf_nonneg
  rw [mem_aeConeSet_iff]
  filter_upwards [volterraOperator_ae_eq μ hh_mem hk_meas hA hB hL hf_meas hf_zero X,
    hh_nonneg, h_ae_t, hX_ae_z, hk_nonneg_z, hf_nonneg_z] with
    z hz_eq hz_h hz_t hz_X hz_k hz_f
  rw [hz_eq, stochasticVolterraFun_of_mem hz_t]
  refine add_nonneg hz_h ?_
  have hsub : Set.Ioc (0 : ℝ) z.1 ⊆ Set.Icc (0 : ℝ) 1 := fun s hs ↦ ⟨hs.1.le, hs.2.trans hz_t.2⟩
  have hrestrict : volume.restrict (Set.Ioc (0 : ℝ) z.1) = lam.restrict (Set.Ioc (0 : ℝ) z.1) := by
    dsimp only [lam]
    rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub]
  rw [hrestrict]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (μ := lam) (s := Set.Ioc (0 : ℝ) z.1) hz_X] with s hs_mem hs_X
  have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 := hsub hs_mem
  exact mul_nonneg (hz_k z.1 hz_t s hs_mem) (hz_f s hs_Icc (X (s, z.2)) hs_X)

/-- **Theorem 4.2 (`\label{thm:integral}`, Schur `L²`-contraction bound)**: `volterraOperator`
is `ContractingWith K` on `Lp ℝ 2 (volterraMeasure μ)` whenever `L * Real.sqrt (A * B) ≤ K` and
`K < 1`. -/
theorem volterraOperator_contractingWith {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [SFinite μ] {h : ℝ × Ω → ℝ} {k : ℝ → ℝ → Ω → ℝ} {f : ℝ → ℝ → Ω → ℝ}
    (hh_mem : MemLp h 2 (volterraMeasure μ))
    (hk_meas : Measurable (fun p : (ℝ × ℝ) × Ω ↦ k p.1.1 p.1.2 p.2))
    {A B : ℝ≥0}
    (hA : ∀ᵐ ω ∂μ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∫⁻ s in Set.Ioc (0 : ℝ) t, ENNReal.ofReal |k t s ω| ≤ A)
    (hB : ∀ᵐ ω ∂μ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∫⁻ t in Set.Ioc s 1, ENNReal.ofReal |k t s ω| ≤ B)
    {L : ℝ} (hL_nonneg : 0 ≤ L)
    (hL : ∀ᵐ ω ∂μ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x y : ℝ, |f s x ω - f s y ω| ≤ L * |x - y|)
    (hf_meas : Measurable (fun p : (ℝ × ℝ) × Ω ↦ f p.1.1 p.1.2 p.2))
    (hf_zero : MemLp (fun z : ℝ × Ω ↦ f z.1 0 z.2) 2 (volterraMeasure μ))
    {K : ℝ≥0} (hK_bound : L * Real.sqrt ((A : ℝ) * B) ≤ K) (hK_lt : K < 1) :
    ContractingWith K (volterraOperator μ hh_mem hk_meas hA hB hL hf_meas hf_zero) := by
  refine ⟨hK_lt, LipschitzWith.of_dist_le_mul fun X Y ↦ ?_⟩
  let φX : ℝ × Ω → ℝ := fun z ↦ f z.1 (X z) z.2
  let φY : ℝ × Ω → ℝ := fun z ↦ f z.1 (Y z) z.2
  let ψ : ℝ × Ω → ℝ := fun z ↦ φX z - φY z
  have hφX_mem : MemLp φX 2 (volterraMeasure μ) :=
    memLp_comp_volterra μ hL hf_meas hf_zero X
  have hφY_mem : MemLp φY 2 (volterraMeasure μ) :=
    memLp_comp_volterra μ hL hf_meas hf_zero Y
  have hψ_mem : MemLp ψ 2 (volterraMeasure μ) := hφX_mem.sub hφY_mem
  have hintX := volterra_integral_integrable_ae μ hk_meas hA hB hφX_mem
  have hintY := volterra_integral_integrable_ae μ hk_meas hA hB hφY_mem
  obtain ⟨_, h_schur⟩ :=
    volterra_integral_aestronglyMeasurable_and_bound μ hk_meas hA hB hψ_mem
  have h_ae_t : ∀ᵐ z ∂(volterraMeasure μ), z.1 ∈ Set.Icc (0 : ℝ) 1 := by
    rw [volterraMeasure_def]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have hL_z : ∀ᵐ z ∂(volterraMeasure μ),
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x y : ℝ, |f s x z.2 - f s y z.2| ≤ L * |x - y| := by
    rw [volterraMeasure_def]
    exact Measure.quasiMeasurePreserving_snd.ae hL
  let T := volterraOperator μ hh_mem hk_meas hA hB hL hf_meas hf_zero
  have h_diff_ae : (⇑(T X - T Y)) =ᵐ[volterraMeasure μ]
      fun z : ℝ × Ω ↦
        if z.1 ∈ Set.Icc (0 : ℝ) 1 then ∫ s in Set.Ioc 0 z.1, k z.1 s z.2 * ψ (s, z.2) else 0 := by
    filter_upwards [Lp.coeFn_sub (T X) (T Y),
      volterraOperator_ae_eq μ hh_mem hk_meas hA hB hL hf_meas hf_zero X,
      volterraOperator_ae_eq μ hh_mem hk_meas hA hB hL hf_meas hf_zero Y,
      h_ae_t, hintX, hintY] with z hz_sub hz_X hz_Y hz_t hz_iX hz_iY
    rw [hz_sub, Pi.sub_apply, hz_X, hz_Y, stochasticVolterraFun_of_mem hz_t,
      stochasticVolterraFun_of_mem hz_t, ite_eq_left_of_eq_true _ _ (eq_true hz_t)]
    have hsub_add : (h z + ∫ s in Set.Ioc 0 z.1, k z.1 s z.2 * φX (s, z.2)) -
        (h z + ∫ s in Set.Ioc 0 z.1, k z.1 s z.2 * φY (s, z.2)) =
        (∫ s in Set.Ioc 0 z.1, k z.1 s z.2 * φX (s, z.2)) -
        (∫ s in Set.Ioc 0 z.1, k z.1 s z.2 * φY (s, z.2)) := by ring
    rw [hsub_add, ← integral_sub (hz_iX hz_t) (hz_iY hz_t)]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    dsimp only [ψ, φX, φY]
    ring
  have h_eLp_diff : eLpNorm (⇑(T X - T Y)) 2 (volterraMeasure μ) ≤
      (A : ℝ≥0∞) ^ (1 / 2 : ℝ) * (B : ℝ≥0∞) ^ (1 / 2 : ℝ) *
        eLpNorm ψ 2 (volterraMeasure μ) := by
    rw [eLpNorm_congr_ae h_diff_ae]
    exact h_schur
  have h_eLp_ψ : eLpNorm ψ 2 (volterraMeasure μ) ≤
      ENNReal.ofReal L * eLpNorm (⇑(X - Y)) 2 (volterraMeasure μ) := by
    have h_ae_le : ∀ᵐ z ∂(volterraMeasure μ), ‖ψ z‖ ≤ ‖(L • (⇑(X - Y))) z‖ := by
      filter_upwards [h_ae_t, hL_z, Lp.coeFn_sub X Y] with z hz_t hzL hz_sub
      rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg hL_nonneg, hz_sub, Pi.sub_apply]
      exact hzL z.1 hz_t (X z) (Y z)
    have h1 : eLpNorm ψ 2 (volterraMeasure μ) ≤
        eLpNorm (L • ⇑(X - Y)) 2 (volterraMeasure μ) :=
      eLpNorm_mono_ae hψ_mem.aestronglyMeasurable h_ae_le
    have h2 : eLpNorm (L • ⇑(X - Y)) 2 (volterraMeasure μ) =
        ENNReal.ofReal L * eLpNorm (⇑(X - Y)) 2 (volterraMeasure μ) := by
      simpa only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hL_nonneg] using
        eLpNorm_const_smul L (⇑(X - Y)) 2 (volterraMeasure μ)
    exact h1.trans_eq h2
  have h_eLp_bound : eLpNorm (⇑(T X - T Y)) 2 (volterraMeasure μ) ≤
      (A : ℝ≥0∞) ^ (1 / 2 : ℝ) * (B : ℝ≥0∞) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal L * eLpNorm (⇑(X - Y)) 2 (volterraMeasure μ)) :=
    h_eLp_diff.trans (mul_le_mul_right h_eLp_ψ _)
  have h_rhs_ne_top :
      (A : ℝ≥0∞) ^ (1 / 2 : ℝ) * (B : ℝ≥0∞) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal L * eLpNorm (⇑(X - Y)) 2 (volterraMeasure μ)) ≠ ∞ := by
    have h1 : (A : ℝ≥0∞) ^ (1 / 2 : ℝ) < ∞ :=
      ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.coe_ne_top
    have h2 : (B : ℝ≥0∞) ^ (1 / 2 : ℝ) < ∞ :=
      ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.coe_ne_top
    have h3 : ENNReal.ofReal L < ∞ := ENNReal.ofReal_lt_top
    have h4 : eLpNorm (⇑(X - Y)) 2 (volterraMeasure μ) < ∞ := (Lp.memLp (X - Y)).eLpNorm_lt_top
    exact (ENNReal.mul_lt_top (ENNReal.mul_lt_top h1 h2) (ENNReal.mul_lt_top h3 h4)).ne
  have h_real := ENNReal.toReal_mono h_rhs_ne_top h_eLp_bound
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ENNReal.coe_toReal, ENNReal.coe_toReal,
    ENNReal.toReal_ofReal hL_nonneg, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_mul A.coe_nonneg] at h_real
  rw [dist_eq_norm, dist_eq_norm, Lp.norm_def, Lp.norm_def]
  calc
    (eLpNorm (⇑(T X - T Y)) 2 (volterraMeasure μ)).toReal
        ≤ Real.sqrt ((A : ℝ) * B) * (L * (eLpNorm (⇑(X - Y)) 2 (volterraMeasure μ)).toReal) :=
          h_real
    _ = (L * Real.sqrt ((A : ℝ) * B)) * (eLpNorm (⇑(X - Y)) 2 (volterraMeasure μ)).toReal := by
          ring
    _ ≤ (K : ℝ) * (eLpNorm (⇑(X - Y)) 2 (volterraMeasure μ)).toReal :=
          mul_le_mul_of_nonneg_right hK_bound ENNReal.toReal_nonneg

/-- **Theorem 4.2 (`\label{thm:integral}`, probabilistic Zamfirescu contraction bridge)**:
under `L * Real.sqrt (A * B) ≤ K` and `K < 1`, `volterraOperator` induces a probabilistic
Zamfirescu contraction on `(Lp ℝ 2 (volterraMeasure μ), metricDistFun)` (and on the closed
nonnegative cone `aeConeSet 2 (volterraMeasure μ) (Set.Ici 0)`). -/
theorem volterraOperator_isProbZamfirescuContraction {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] {h : ℝ × Ω → ℝ} {k : ℝ → ℝ → Ω → ℝ} {f : ℝ → ℝ → Ω → ℝ}
    (hh_mem : MemLp h 2 (volterraMeasure μ))
    (hk_meas : Measurable (fun p : (ℝ × ℝ) × Ω ↦ k p.1.1 p.1.2 p.2))
    {A B : ℝ≥0}
    (hA : ∀ᵐ ω ∂μ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∫⁻ s in Set.Ioc (0 : ℝ) t, ENNReal.ofReal |k t s ω| ≤ A)
    (hB : ∀ᵐ ω ∂μ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∫⁻ t in Set.Ioc s 1, ENNReal.ofReal |k t s ω| ≤ B)
    {L : ℝ} (hL_nonneg : 0 ≤ L)
    (hL : ∀ᵐ ω ∂μ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x y : ℝ, |f s x ω - f s y ω| ≤ L * |x - y|)
    (hf_meas : Measurable (fun p : (ℝ × ℝ) × Ω ↦ f p.1.1 p.1.2 p.2))
    (hf_zero : MemLp (fun z : ℝ × Ω ↦ f z.1 0 z.2) 2 (volterraMeasure μ))
    {K : ℝ≥0} (hK_bound : L * Real.sqrt ((A : ℝ) * B) ≤ K) (hK_lt : K < 1) :
    IsProbZamfirescuContraction
      (metricDistFun : Lp ℝ 2 (volterraMeasure μ) → Lp ℝ 2 (volterraMeasure μ) → ℝ → ℝ)
      (max (K : ℝ) (1 / 2)) (1 / 4) (1 / 4)
      (volterraOperator μ hh_mem hk_meas hA hB hL hf_meas hf_zero) := by
  have hcw := volterraOperator_contractingWith μ hh_mem hk_meas hA hB hL_nonneg hL hf_meas hf_zero
    hK_bound hK_lt
  let α : ℝ := max (K : ℝ) (1 / 2)
  have hα0 : 0 < α := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hα1 : α < 1 := max_lt (by exact_mod_cast hK_lt) (by norm_num)
  refine isProbZamfirescuContraction_iff.mpr ⟨hα0, hα1, by norm_num, by norm_num, by norm_num,
    by norm_num, fun X Y t ht ↦ Or.inl ?_⟩
  simp only [metricDistFun_apply, unitStepDist_apply]
  change (if dist X Y < t / α then (1 : ℝ) else 0) ≤ _
  by_cases hXY : dist X Y < t / α
  · have hdist : dist
        (volterraOperator μ hh_mem hk_meas hA hB hL hf_meas hf_zero X)
        (volterraOperator μ hh_mem hk_meas hA hB hL hf_meas hf_zero Y) < t := by
      have h1 : dist
          (volterraOperator μ hh_mem hk_meas hA hB hL hf_meas hf_zero X)
          (volterraOperator μ hh_mem hk_meas hA hB hL hf_meas hf_zero Y) ≤
          (K : ℝ) * dist X Y := hcw.2.dist_le_mul X Y
      have h2 : (K : ℝ) * dist X Y ≤ α * dist X Y :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
      have h3 : α * dist X Y < α * (t / α) := mul_lt_mul_of_pos_left hXY hα0
      have ha : α * (t / α) = t := mul_div_cancel₀ t hα0.ne'
      exact (h1.trans h2).trans_lt (h3.trans_eq ha)
    rw [ite_eq_left_of_eq_true _ _ (eq_true hXY), ite_eq_left_of_eq_true _ _ (eq_true hdist)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hXY)]
    split_ifs <;> norm_num

/-- **Theorem 4.2 (`\label{thm:integral}`, existence and uniqueness in the nonnegative `L²`
cone)**: under the measurable Schur row/column bounds `A, B : ℝ≥0` with `L * Real.sqrt (A * B) ≤ K`
and `K < 1`, nonnegative forcing `h ≥ 0`, nonnegative kernel `k ≥ 0`, and `f s x ω ≥ 0` a.s. on
`x ≥ 0`, `volterraOperator` admits a unique fixed point inside the nonnegative `L²` cone
`aeConeSet 2 (volterraMeasure μ) (Set.Ici 0)`. -/
theorem volterraOperator_existsUnique_fixedPt_cone {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] {h : ℝ × Ω → ℝ} {k : ℝ → ℝ → Ω → ℝ} {f : ℝ → ℝ → Ω → ℝ}
    (hh_mem : MemLp h 2 (volterraMeasure μ))
    (hk_meas : Measurable (fun p : (ℝ × ℝ) × Ω ↦ k p.1.1 p.1.2 p.2))
    {A B : ℝ≥0}
    (hA : ∀ᵐ ω ∂μ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∫⁻ s in Set.Ioc (0 : ℝ) t, ENNReal.ofReal |k t s ω| ≤ A)
    (hB : ∀ᵐ ω ∂μ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∫⁻ t in Set.Ioc s 1, ENNReal.ofReal |k t s ω| ≤ B)
    {L : ℝ} (hL_nonneg : 0 ≤ L)
    (hL : ∀ᵐ ω ∂μ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x y : ℝ, |f s x ω - f s y ω| ≤ L * |x - y|)
    (hf_meas : Measurable (fun p : (ℝ × ℝ) × Ω ↦ f p.1.1 p.1.2 p.2))
    (hf_zero : MemLp (fun z : ℝ × Ω ↦ f z.1 0 z.2) 2 (volterraMeasure μ))
    (hh_nonneg : ∀ᵐ z ∂(volterraMeasure μ), 0 ≤ h z)
    (hk_nonneg : ∀ᵐ ω ∂μ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Ioc (0 : ℝ) t, 0 ≤ k t s ω)
    (hf_nonneg : ∀ᵐ ω ∂μ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : ℝ, 0 ≤ x → 0 ≤ f s x ω)
    {K : ℝ≥0} (hK_bound : L * Real.sqrt ((A : ℝ) * B) ≤ K) (hK_lt : K < 1) :
    ∃! X : Lp ℝ 2 (volterraMeasure μ),
      X ∈ aeConeSet 2 (volterraMeasure μ) (Set.Ici 0) ∧
        Function.IsFixedPt
          (volterraOperator μ hh_mem hk_meas hA hB hL hf_meas hf_zero) X := by
  let T := volterraOperator μ hh_mem hk_meas hA hB hL hf_meas hf_zero
  have hmaps : Set.MapsTo T
      (aeConeSet 2 (volterraMeasure μ) (Set.Ici 0))
      (aeConeSet 2 (volterraMeasure μ) (Set.Ici 0)) :=
    volterraOperator_nonneg_ae μ hh_mem hk_meas hA hB hL hf_meas hf_zero
      hh_nonneg hk_nonneg hf_nonneg
  let C : Set (Lp ℝ 2 (volterraMeasure μ)) := aeConeSet 2 (volterraMeasure μ) (Set.Ici 0)
  have hcompl : CompleteSpace C :=
    (isClosed_aeConeSet 2 (volterraMeasure μ) isCone_Ici.isClosed).completeSpace_coe
  have hne : Nonempty C := ⟨⟨0, zero_mem_aeConeSet isCone_Ici⟩⟩
  let Tcone : C → C := hmaps.restrict T _ _
  have hZ := volterraOperator_isProbZamfirescuContraction μ hh_mem hk_meas hA hB hL_nonneg hL
    hf_meas hf_zero hK_bound hK_lt
  have hZcone : IsProbZamfirescuContraction (metricDistFun : C → C → ℝ → ℝ)
      (max (K : ℝ) (1 / 2)) (1 / 4) (1 / 4) Tcone := by
    refine isProbZamfirescuContraction_iff.mpr ⟨hZ.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2.1,
      hZ.2.2.2.2.1, hZ.2.2.2.2.2.1, fun X Y t ht ↦ ?_⟩
    simpa only [metricDistFun_apply, Subtype.dist_eq, Tcone, Set.MapsTo.val_restrict_apply] using
      hZ.2.2.2.2.2.2 X.1 Y.1 t ht
  obtain ⟨Xstar, hXfix, hXuniq⟩ :=
    zamfirescu_fixed_point_pcm isStdProbConeMetric_metricDistFun isHTypeTNorm_tNormMin
      (isComplete_metricDistFun_iff.mpr hcompl) hZcone
  refine ⟨Xstar.1, ⟨Xstar.2, Subtype.ext_iff.mp hXfix⟩, fun Y ⟨hYmem, hYfix⟩ ↦ ?_⟩
  exact congrArg Subtype.val (hXuniq ⟨Y, hYmem⟩ (Subtype.ext hYfix))

/-- Non-degenerate positive witness for Theorem 4.2 on the two-point probability space
`Ω = Fin 2` (`μ = (1 / 2) • Measure.count`) with genuinely `ω`-dependent forcing
`h(t, ω) = if ω = 0 then 1 / 2 else 1 / 3`, kernel `k(t, s, ω) = if ω = 0 then 1 / 4 else 1 / 8`,
and random nonlinearity `f(s, x, ω) = if ω = 0 then x else x / 2` (`L = 1`, `A = B = 1 / 4`,
`K = 1 / 4 < 1`): all hypotheses of `volterraOperator_existsUnique_fixedPt_cone` are jointly
satisfied and yield a unique nonnegative `L²` solution. -/
theorem volterra_positive_witness :
    let μ : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • Measure.count
    let h : ℝ × Fin 2 → ℝ := fun z ↦ if z.2 = 0 then 1 / 2 else 1 / 3
    let k : ℝ → ℝ → Fin 2 → ℝ := fun _ _ ω ↦ if ω = 0 then 1 / 4 else 1 / 8
    let f : ℝ → ℝ → Fin 2 → ℝ := fun _ x ω ↦ if ω = 0 then x else x / 2
    have : IsFiniteMeasure (volterraMeasure μ) := by
      have : IsFiniteMeasure μ := ⟨by
        simp only [μ, smul_apply, smul_eq_mul, one_div]
        exact ENNReal.mul_lt_top (by norm_num) (measure_lt_top Measure.count Set.univ)⟩
      rw [volterraMeasure_def]
      infer_instance
    let hh_mem : MemLp h 2 (volterraMeasure μ) := by
      refine (memLp_const (1 : ℝ)).mono'
        (Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
          measurable_const measurable_const).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
      dsimp only [h]
      split_ifs <;> simp <;> norm_num
    let hk_meas : Measurable (fun p : (ℝ × ℝ) × Fin 2 ↦ k p.1.1 p.1.2 p.2) :=
      Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
        measurable_const measurable_const
    let hA : ∀ᵐ ω ∂μ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∫⁻ s in Set.Ioc (0 : ℝ) t, ENNReal.ofReal |k t s ω| ≤ (1 / 4 : ℝ≥0) := by
      refine ae_of_all _ fun ω t ht ↦ ?_
      change ∫⁻ (_ : ℝ) in Set.Ioc 0 t,
        ENNReal.ofReal |if ω = 0 then (1 / 4 : ℝ) else 1 / 8| ≤ (1 / 4 : ℝ≥0)
      rw [setLIntegral_const]
      have hk_le : ENNReal.ofReal |if ω = 0 then (1 / 4 : ℝ) else 1 / 8| ≤ (1 / 4 : ℝ≥0) := by
        rw [← ENNReal.ofReal_coe_nnreal (p := (1 / 4 : ℝ≥0))]
        refine ENNReal.ofReal_le_ofReal ?_
        split_ifs <;> norm_num
      have hvol : volume (Set.Ioc (0 : ℝ) t) ≤ 1 := by
        rw [Real.volume_Ioc, sub_zero]
        exact ENNReal.ofReal_le_one.mpr ht.2
      calc
        ENNReal.ofReal |if ω = 0 then (1 / 4 : ℝ) else 1 / 8| * volume (Set.Ioc (0 : ℝ) t)
            ≤ (1 / 4 : ℝ≥0) * 1 := mul_le_mul' hk_le hvol
        _ = (1 / 4 : ℝ≥0) := mul_one _
    let hB : ∀ᵐ ω ∂μ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ∫⁻ t in Set.Ioc s 1, ENNReal.ofReal |k t s ω| ≤ (1 / 4 : ℝ≥0) := by
      refine ae_of_all _ fun ω s hs ↦ ?_
      change ∫⁻ (_ : ℝ) in Set.Ioc s 1,
        ENNReal.ofReal |if ω = 0 then (1 / 4 : ℝ) else 1 / 8| ≤ (1 / 4 : ℝ≥0)
      rw [setLIntegral_const]
      have hk_le : ENNReal.ofReal |if ω = 0 then (1 / 4 : ℝ) else 1 / 8| ≤ (1 / 4 : ℝ≥0) := by
        rw [← ENNReal.ofReal_coe_nnreal (p := (1 / 4 : ℝ≥0))]
        refine ENNReal.ofReal_le_ofReal ?_
        split_ifs <;> norm_num
      have hvol : volume (Set.Ioc s 1) ≤ 1 := by
        rw [Real.volume_Ioc]
        exact ENNReal.ofReal_le_one.mpr (by linarith [hs.1])
      calc
        ENNReal.ofReal |if ω = 0 then (1 / 4 : ℝ) else 1 / 8| * volume (Set.Ioc s 1)
            ≤ (1 / 4 : ℝ≥0) * 1 := mul_le_mul' hk_le hvol
        _ = (1 / 4 : ℝ≥0) := mul_one _
    let hL : ∀ᵐ ω ∂μ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x y : ℝ, |f s x ω - f s y ω| ≤ 1 * |x - y| := by
      refine ae_of_all _ fun ω _ _ x y ↦ ?_
      by_cases hω : ω = 0
      · simp [f, hω]
      · simp only [f, hω, ↓reduceIte, one_mul]
        rw [← sub_div, abs_div, abs_two]
        linarith [abs_nonneg (x - y)]
    let hf_meas : Measurable (fun p : (ℝ × ℝ) × Fin 2 ↦ f p.1.1 p.1.2 p.2) :=
      Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
        (measurable_snd.comp measurable_fst) ((measurable_snd.comp measurable_fst).div_const 2)
    let hf_zero : MemLp (fun z : ℝ × Fin 2 ↦ f z.1 0 z.2) 2 (volterraMeasure μ) := by
      have h0 : (fun z : ℝ × Fin 2 ↦ f z.1 0 z.2) = fun _ ↦ 0 :=
        funext fun z ↦ by simp [f]
      rw [h0]
      exact memLp_const 0
    ∃! X : Lp ℝ 2 (volterraMeasure μ),
      X ∈ aeConeSet 2 (volterraMeasure μ) (Set.Ici 0) ∧
        Function.IsFixedPt (volterraOperator μ hh_mem hk_meas hA hB hL hf_meas hf_zero) X := by
  intro μ h k f _ hh_mem hk_meas hA hB hL hf_meas hf_zero
  have hsqrt : 1 * Real.sqrt ((1 / 4 : ℝ≥0) * (1 / 4 : ℝ≥0)) ≤ (1 / 4 : ℝ≥0) := by
    have h1 : ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 := by norm_num
    rw [h1, one_mul, Real.sqrt_mul_self (by norm_num)]
  exact volterraOperator_existsUnique_fixedPt_cone μ hh_mem hk_meas hA hB zero_le_one hL
    hf_meas hf_zero (ae_of_all _ fun z ↦ by dsimp only [h]; split_ifs <;> norm_num)
    (ae_of_all _ fun ω _ _ _ _ ↦ by dsimp only [k]; split_ifs <;> norm_num)
    (ae_of_all _ fun ω _ _ x hx ↦ by dsimp only [f]; split_ifs <;> linarith)
    (K := (1 / 4 : ℝ≥0)) hsqrt (by norm_num)

end StochasticVolterraFixedPoint

end Papers.arxiv_2509_06962
