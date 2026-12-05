module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mario P. Maletzki,
"Embedding $H^\infty(\mathbb{D})$ into $L^\infty(\mathbb{T})$: a proof without non-tangential
limits", arXiv:2511.16489 (v1), https://arxiv.org/abs/2511.16489.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2511_16489.PolydiskRadial

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Polydisk Boundary Isometry on $h^\infty_{\mathbb{C}}(\mathbb{D}^n)$ and Algebra Embedding
$H^\infty(\mathbb{D}^n) \hookrightarrow L^\infty(\mathbb{T}^n)$

Second half of the polydisk boundary theory (Remark, lines 285--287 of `arXiv:2511.16489v1`):

* `existsUnique_boundaryLinfty_of_boundedNHarmonicPolydisk`,
  `polydiskHarmonicBoundaryLinearIsometry`, and
  `integral_polydiskPoissonKernelCircle_mul_boundaryLinearIsometry`: weak-$*$ sequential compactness
  extraction of the unique boundary representative $u^* \in L^\infty(\mathbb{T}^n)$ and the
  complex-linear isometry
  $h^\infty_{\mathbb{C}}(\mathbb{D}^n) \toₗᵢ[\mathbb{C}] L^\infty(\mathbb{T}^n)$.
* `hInftyPolydiskBoundaryHom`, `norm_hInftyPolydiskBoundaryHom`,
  `isometry_hInftyPolydiskBoundaryHom`, `injective_hInftyPolydiskBoundaryHom`,
  `existsUnique_boundaryLinfty_of_hInftyPolydisk`,
  `polydisk_holomorphic_poissonIntegral_of_differentiableOn_ball_one_add`,
  `hInftyPolydiskBoundaryHom_coord`, and `polydiskBoundaryHom_two_witness`: the isometric
  $\mathbb{C}$-algebra homomorphism
  $H^\infty(\mathbb{D}^n) \toₐ[\mathbb{C}] L^\infty(\mathbb{T}^n)$, Polydisk Lemma 1, and
  explicit coordinate witnesses on $\mathbb{D}^2$.
-/

public section

noncomputable section

open BoundedContinuousFunction Complex Filter InnerProductSpace MeasureTheory Metric Set
  TauCeti.Probability
open scoped ComplexConjugate ENNReal Topology

namespace Papers.arxiv_2511_16489

local instance instFactOneLeTopPolydiskBoundary : Fact ((1 : ℝ≥0∞) ≤ ∞) := ⟨le_top⟩

local instance instFactOneNeTopPolydiskBoundary : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩

private lemma mem_polydisk_iff {n : ℕ} {z : Fin n → ℂ} :
    z ∈ ball (0 : Fin n → ℂ) 1 ↔ ∀ i : Fin n, z i ∈ ball (0 : ℂ) 1 := by
  simp only [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]

private lemma real_smul_circle_mem_polydisk' {n : ℕ} {r : ℝ} (hr : |r| < 1)
    (ζ : Fin n → Circle) :
    (r : ℂ) • (fun i : Fin n ↦ (ζ i : ℂ)) ∈ ball (0 : Fin n → ℂ) 1 := by
  rw [mem_polydisk_iff]
  intro i
  rw [Pi.smul_apply, smul_eq_mul, mem_ball_zero_iff, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, Circle.norm_coe, mul_one]
  exact hr

private lemma inv_smul_mem_polydisk {n : ℕ} {z : ball (0 : Fin n → ℂ) 1} {ρ : ℝ}
    (hρ : ‖z.1‖ < ρ) :
    ((ρ⁻¹ : ℝ) : ℂ) • z.1 ∈ ball (0 : Fin n → ℂ) 1 := by
  have hρ_pos : 0 < ρ := (norm_nonneg z.1).trans_lt hρ
  rw [mem_ball_zero_iff, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le), inv_mul_lt_one₀ hρ_pos]
  exact hρ

private lemma polydiskPoissonKernelCircle_eq_prod_disk' {n : ℕ} (z : Fin n → ℂ)
    (ζ : Fin n → Circle) :
    polydiskPoissonKernelCircle n z (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) =
      ∏ i : Fin n, diskPoissonKernelCircle (z i) (ζ i) := by
  have hdef := polydiskPoissonKernelCircle_def n z (fun i ↦ (ζ i : sphere (0 : ℂ) 1))
  rw [hdef]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact (diskPoissonKernelCircle_eq_poissonKernel (z i) (ζ i)).symm

private lemma integral_polydiskPoissonKernelCircle_real {n : ℕ} (z : ball (0 : Fin n → ℂ) 1) :
    ∫ ζ : Fin n → Circle,
        polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1))
        ∂(torusCircleMeasure n) = 1 := by
  let z' : Fin n → ball (0 : ℂ) 1 := fun i ↦ ⟨z.1 i, mem_polydisk_iff.mp z.2 i⟩
  rw [torusCircleMeasure_def]
  exact integral_polydiskPoissonKernelCircle_eq_one n z'

private def linftyToL1Torus' (n : ℕ) (f : Lp ℂ ∞ (torusCircleMeasure n)) :
    Lp ℂ 1 (torusCircleMeasure n) :=
  ((Lp.memLp f).mono_exponent le_top).toLp f

private lemma coeFn_linftyToL1Torus' (n : ℕ) (f : Lp ℂ ∞ (torusCircleMeasure n)) :
    ⇑(linftyToL1Torus' n f) =ᵐ[torusCircleMeasure n] ⇑f :=
  MemLp.coeFn_toLp _

private lemma linftyToL1Torus_eq_zero_iff' {n : ℕ} {f : Lp ℂ ∞ (torusCircleMeasure n)} :
    linftyToL1Torus' n f = 0 ↔ f = 0 := by
  constructor
  · intro h
    apply Lp.ext
    filter_upwards [coeFn_linftyToL1Torus' n f,
      Lp.coeFn_zero (E := ℂ) (p := 1) (μ := torusCircleMeasure n),
      Lp.coeFn_zero (E := ℂ) (p := ∞) (μ := torusCircleMeasure n)] with ζ h1 h2 h3
    have hval : linftyToL1Torus' n f ζ = (0 : Lp ℂ 1 (torusCircleMeasure n)) ζ := by rw [h]
    rw [h1, h2] at hval
    exact hval.trans h3.symm
  · rintro rfl
    apply Lp.ext
    filter_upwards [coeFn_linftyToL1Torus' n 0,
      Lp.coeFn_zero (E := ℂ) (p := 1) (μ := torusCircleMeasure n),
      Lp.coeFn_zero (E := ℂ) (p := ∞) (μ := torusCircleMeasure n)] with ζ h1 h2 h3
    rw [h1, h3, h2]

private lemma integrable_polydiskPoissonKernelCircle_mul {n : ℕ} (z : ball (0 : Fin n → ℂ) 1)
    (g : Lp ℂ ∞ (torusCircleMeasure n)) :
    Integrable (fun ζ : Fin n → Circle ↦
        (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) * g ζ)
      (torusCircleMeasure n) := by
  have hmem : MemLp (fun ζ : Fin n → Circle ↦
        (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ)) 1
      (torusCircleMeasure n) :=
    (Lp.memLp (polydiskPoissonKernelL1 n z)).ae_eq (coeFn_polydiskPoissonKernelL1 n z)
  exact ((Lp.memLp g).integrable_mul hmem).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)

private lemma coeFn_norm_le_norm_torus {n : ℕ} (f : Lp ℂ ∞ (torusCircleMeasure n)) :
    ∀ᵐ ζ ∂(torusCircleMeasure n), ‖f ζ‖ ≤ ‖f‖ := by
  simpa only [← toReal_eLpNorm, ← Lp.norm_def] using ae_le_lpNorm_exponent_top (Lp.memLp f)

private lemma exists_boundaryLinfty_of_boundedNHarmonicPolydisk (n : ℕ)
    (u : BoundedNHarmonicPolydisk n) :
    ∃ ustar : Lp ℂ ∞ (torusCircleMeasure n),
      ‖ustar‖ ≤ ‖u‖ ∧
      ∀ z : ball (0 : Fin n → ℂ) 1,
        u.1 z =
          ∫ ζ : Fin n → Circle,
            (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
              ustar ζ
            ∂(torusCircleMeasure n) := by
  let E1 := Lp ℂ 1 (torusCircleMeasure n)
  let Φ := Lp.dualEquivOfHolderConjugate ℂ (torusCircleMeasure n) ∞ 1 ENNReal.one_ne_top
  let rseq : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hrseq_lt_one : ∀ k : ℕ, rseq k < 1 := fun k ↦ by
    dsimp only [rseq]
    have hpos : 0 < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  have hrseq_tendsto : Tendsto rseq atTop (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hrseq_lt_one⟩
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 (1 - 0)) := by
      refine tendsto_const_nhds.sub ?_
      exact (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
        fun k ↦ by simp only [Function.comp_apply, one_div]; congr 1; push_cast; ring
    simpa [rseq] using h0
  let K : Set (WeakDual ℂ E1) :=
    WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℂ E1) ‖u‖
  have hK_seq : IsSeqCompact K :=
    WeakDual.isSeqCompact_closedBall ℂ E1 (0 : StrongDual ℂ E1) ‖u‖
  let ψseq : ℕ → WeakDual ℂ E1 := fun k ↦
    StrongDual.toWeakDual (Φ (polydiskRadialSliceLinfty n u (rseq k)))
  have hψ_mem : ∀ k : ℕ, ψseq k ∈ K := fun k ↦ by
    simp only [K, ψseq, mem_preimage, mem_closedBall, dist_zero_right]
    change ‖Φ (polydiskRadialSliceLinfty n u (rseq k))‖ ≤ ‖u‖
    rw [LinearIsometryEquiv.norm_map]
    exact norm_polydiskRadialSliceLinfty_le n u (rseq k)
  obtain ⟨ψlim, hψlim_mem, φ, hφ_mono, hφ_lim⟩ := hK_seq hψ_mem
  let ustar : Lp ℂ ∞ (torusCircleMeasure n) := Φ.symm (WeakDual.toStrongDual ψlim)
  refine ⟨ustar, ?_, ?_⟩
  · change ‖Φ.symm (WeakDual.toStrongDual ψlim)‖ ≤ ‖u‖
    rw [LinearIsometryEquiv.norm_map]
    simpa [K, dist_zero_right] using hψlim_mem
  · intro z
    have hweak_ker : Tendsto
        (fun k : ℕ ↦
          ∫ ζ : Fin n → Circle,
            polydiskRadialSliceLinfty n u (rseq (φ k)) ζ *
              polydiskPoissonKernelL1 n z ζ ∂(torusCircleMeasure n))
        atTop
        (𝓝 (∫ ζ : Fin n → Circle,
          ustar ζ * polydiskPoissonKernelL1 n z ζ ∂(torusCircleMeasure n))) := by
      have hev :=
        ((WeakDual.eval_continuous (polydiskPoissonKernelL1 n z)).tendsto ψlim).comp hφ_lim
      have hfn : (fun k : ℕ ↦ (ψseq (φ k)) (polydiskPoissonKernelL1 n z)) =
          fun k : ℕ ↦ ∫ ζ : Fin n → Circle,
            polydiskRadialSliceLinfty n u (rseq (φ k)) ζ *
              polydiskPoissonKernelL1 n z ζ ∂(torusCircleMeasure n) := by
        ext k
        change Φ (polydiskRadialSliceLinfty n u (rseq (φ k))) (polydiskPoissonKernelL1 n z) = _
        rw [Lp.dualEquivOfHolderConjugate_apply]
      have hlim_eq : ψlim (polydiskPoissonKernelL1 n z) =
          ∫ ζ : Fin n → Circle, ustar ζ * polydiskPoissonKernelL1 n z ζ
            ∂(torusCircleMeasure n) := by
        have h1 : ψlim (polydiskPoissonKernelL1 n z) =
            (Φ ustar) (polydiskPoissonKernelL1 n z) := by
          change WeakDual.toStrongDual ψlim (polydiskPoissonKernelL1 n z) = _
          rw [Φ.apply_symm_apply]
        rw [h1, Lp.dualEquivOfHolderConjugate_apply]
      change Tendsto (fun k : ℕ ↦ (ψseq (φ k)) (polydiskPoissonKernelL1 n z)) atTop
          (𝓝 (ψlim (polydiskPoissonKernelL1 n z))) at hev
      rw [hfn, hlim_eq] at hev
      exact hev
    have hweak_ker' : Tendsto
        (fun k : ℕ ↦
          ∫ ζ : Fin n → Circle,
            (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
              polydiskRadialSliceLinfty n u (rseq (φ k)) ζ ∂(torusCircleMeasure n))
        atTop
        (𝓝 (∫ ζ : Fin n → Circle,
          (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
            ustar ζ ∂(torusCircleMeasure n))) := by
      have hcongr1 : ∀ k : ℕ,
          (∫ ζ : Fin n → Circle,
            (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
              polydiskRadialSliceLinfty n u (rseq (φ k)) ζ ∂(torusCircleMeasure n)) =
          ∫ ζ : Fin n → Circle,
            polydiskRadialSliceLinfty n u (rseq (φ k)) ζ *
              polydiskPoissonKernelL1 n z ζ ∂(torusCircleMeasure n) := fun k ↦ by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_polydiskPoissonKernelL1 n z] with ζ hζ
        have hζ' : polydiskPoissonKernelL1 n z ζ =
            (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) := hζ
        rw [hζ', mul_comm]
      have hcongr2 :
          (∫ ζ : Fin n → Circle,
            (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
              ustar ζ ∂(torusCircleMeasure n)) =
          ∫ ζ : Fin n → Circle, ustar ζ * polydiskPoissonKernelL1 n z ζ
            ∂(torusCircleMeasure n) := by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_polydiskPoissonKernelL1 n z] with ζ hζ
        have hζ' : polydiskPoissonKernelL1 n z ζ =
            (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) := hζ
        rw [hζ', mul_comm]
      simpa only [hcongr1, hcongr2] using hweak_ker
    have hz_norm : ‖z.1‖ < 1 := mem_ball_zero_iff.mp z.2
    have hr_ev : ∀ᶠ k : ℕ in atTop, ‖z.1‖ < rseq (φ k) ∧ rseq (φ k) < 1 := by
      have hlt : ∀ᶠ m : ℕ in atTop, ‖z.1‖ < rseq m :=
        (tendsto_nhdsWithin_iff.mp hrseq_tendsto).1.eventually (Ioi_mem_nhds hz_norm)
      filter_upwards [hφ_mono.tendsto_atTop.eventually hlt] with k hk
      exact ⟨hk, hrseq_lt_one (φ k)⟩
    have hker_norm_lim : Tendsto
        (fun k : ℕ ↦
          if h : ‖z.1‖ < rseq (φ k) ∧ rseq (φ k) < 1 then
            ‖polydiskPoissonKernelL1 n ⟨(((rseq (φ k))⁻¹ : ℝ) : ℂ) • z.1, by
                have hρ_pos : 0 < rseq (φ k) := (norm_nonneg z.1).trans_lt h.1
                rw [mem_ball_zero_iff, norm_smul, Complex.norm_real,
                  Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le), inv_mul_lt_one₀ hρ_pos]
                exact h.1⟩ -
              polydiskPoissonKernelL1 n z‖
          else 0)
        atTop (𝓝 0) :=
      (tendsto_norm_polydiskPoissonKernelL1_div_sub n z).comp
        (hrseq_tendsto.comp hφ_mono.tendsto_atTop)
    have hdiff_lim : Tendsto
        (fun k : ℕ ↦
          u.1 z -
            ∫ ζ : Fin n → Circle,
              (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
                polydiskRadialSliceLinfty n u (rseq (φ k)) ζ ∂(torusCircleMeasure n))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hmul_lim : Tendsto (fun k : ℕ ↦ ‖u‖ *
          (if h : ‖z.1‖ < rseq (φ k) ∧ rseq (φ k) < 1 then
            ‖polydiskPoissonKernelL1 n ⟨(((rseq (φ k))⁻¹ : ℝ) : ℂ) • z.1, by
                have hρ_pos : 0 < rseq (φ k) := (norm_nonneg z.1).trans_lt h.1
                rw [mem_ball_zero_iff, norm_smul, Complex.norm_real,
                  Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le), inv_mul_lt_one₀ hρ_pos]
                exact h.1⟩ -
              polydiskPoissonKernelL1 n z‖
          else 0)) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_const_nhds (x := ‖u‖)).mul hker_norm_lim
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmul_lim
      filter_upwards [hr_ev] with k hk
      have hr_abs : |rseq (φ k)| < 1 := abs_lt.mpr ⟨by linarith [norm_nonneg z.1, hk.1], hk.2⟩
      have hrad := polydisk_harmonic_radial_dilation_integral u z hk.1 hk.2
      have hslice_int :
          (∫ ζ : Fin n → Circle,
              (polydiskPoissonKernelCircle n ((((rseq (φ k))⁻¹ : ℝ) : ℂ) • z.1)
                (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
                polydiskRadialSliceLinfty n u (rseq (φ k)) ζ ∂(torusCircleMeasure n)) =
            u.1 z := by
        rw [hrad]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_polydiskRadialSliceLinfty n u hr_abs] with ζ hζ
        have hζ' : polydiskRadialSliceLinfty n u (rseq (φ k)) ζ =
            u.1 ⟨(rseq (φ k) : ℂ) • (fun i ↦ (ζ i : ℂ)),
              real_smul_circle_mem_polydisk' hr_abs ζ⟩ := hζ
        rw [hζ']
      let w₁ : ball (0 : Fin n → ℂ) 1 :=
        ⟨(((rseq (φ k))⁻¹ : ℝ) : ℂ) • z.1, inv_smul_mem_polydisk hk.1⟩
      have hsub_int :
          (∫ ζ : Fin n → Circle,
              (polydiskPoissonKernelCircle n w₁.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
                polydiskRadialSliceLinfty n u (rseq (φ k)) ζ ∂(torusCircleMeasure n)) -
            (∫ ζ : Fin n → Circle,
              (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
                polydiskRadialSliceLinfty n u (rseq (φ k)) ζ ∂(torusCircleMeasure n)) =
          ∫ ζ : Fin n → Circle,
            polydiskRadialSliceLinfty n u (rseq (φ k)) ζ *
              (polydiskPoissonKernelL1 n w₁ - polydiskPoissonKernelL1 n z) ζ
            ∂(torusCircleMeasure n) := by
        have hint1 := integrable_polydiskPoissonKernelCircle_mul w₁
          (polydiskRadialSliceLinfty n u (rseq (φ k)))
        have hint2 := integrable_polydiskPoissonKernelCircle_mul z
          (polydiskRadialSliceLinfty n u (rseq (φ k)))
        have hsub :
            (∫ ζ : Fin n → Circle,
                (polydiskPoissonKernelCircle n w₁.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
                  polydiskRadialSliceLinfty n u (rseq (φ k)) ζ ∂(torusCircleMeasure n)) -
              (∫ ζ : Fin n → Circle,
                (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
                  polydiskRadialSliceLinfty n u (rseq (φ k)) ζ ∂(torusCircleMeasure n)) =
            ∫ ζ : Fin n → Circle,
              (polydiskPoissonKernelCircle n w₁.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
                  polydiskRadialSliceLinfty n u (rseq (φ k)) ζ -
                (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
                  polydiskRadialSliceLinfty n u (rseq (φ k)) ζ
              ∂(torusCircleMeasure n) :=
          (integral_sub hint1 hint2).symm
        rw [hsub]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_polydiskPoissonKernelL1 n w₁, coeFn_polydiskPoissonKernelL1 n z,
          Lp.coeFn_sub (polydiskPoissonKernelL1 n w₁) (polydiskPoissonKernelL1 n z)] with
          ζ h1 h2 hsub_ae
        have h1' : polydiskPoissonKernelL1 n w₁ ζ =
            (polydiskPoissonKernelCircle n w₁.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) := h1
        have h2' : polydiskPoissonKernelL1 n z ζ =
            (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) := h2
        have hsub' : (polydiskPoissonKernelL1 n w₁ - polydiskPoissonKernelL1 n z) ζ =
            polydiskPoissonKernelL1 n w₁ ζ - polydiskPoissonKernelL1 n z ζ := hsub_ae
        rw [hsub', h1', h2']
        ring
      rw [← hslice_int]
      change ‖(∫ ζ : Fin n → Circle,
          (polydiskPoissonKernelCircle n w₁.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
            polydiskRadialSliceLinfty n u (rseq (φ k)) ζ ∂(torusCircleMeasure n)) -
          (∫ ζ : Fin n → Circle,
            (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
              polydiskRadialSliceLinfty n u (rseq (φ k)) ζ ∂(torusCircleMeasure n))‖ ≤ _
      rw [hsub_int]
      have hholder : ‖∫ ζ : Fin n → Circle,
          polydiskRadialSliceLinfty n u (rseq (φ k)) ζ *
            (polydiskPoissonKernelL1 n w₁ - polydiskPoissonKernelL1 n z) ζ
          ∂(torusCircleMeasure n)‖ ≤
          ‖polydiskRadialSliceLinfty n u (rseq (φ k))‖ *
            ‖polydiskPoissonKernelL1 n w₁ - polydiskPoissonKernelL1 n z‖ := by
        have hdual := ContinuousLinearMap.le_opNorm
          (Φ (polydiskRadialSliceLinfty n u (rseq (φ k))))
          (polydiskPoissonKernelL1 n w₁ - polydiskPoissonKernelL1 n z)
        rw [LinearIsometryEquiv.norm_map, Lp.dualEquivOfHolderConjugate_apply] at hdual
        exact hdual
      simp only [hk, and_self, ↓reduceDIte]
      exact hholder.trans
        (mul_le_mul_of_nonneg_right (norm_polydiskRadialSliceLinfty_le n u _) (norm_nonneg _))
    have hconst_lim : Tendsto
        (fun k : ℕ ↦
          ∫ ζ : Fin n → Circle,
            (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
              polydiskRadialSliceLinfty n u (rseq (φ k)) ζ ∂(torusCircleMeasure n))
        atTop (𝓝 (u.1 z)) := by
      have hsum := (tendsto_const_nhds (x := u.1 z)).sub hdiff_lim
      simpa using hsum
    exact tendsto_nhds_unique hconst_lim hweak_ker'

/-- Existence and uniqueness of the boundary function $u^* \in L^\infty(\mathbb{T}^n)$
representing $u \in h^\infty_{\mathbb{C}}(\mathbb{D}^n)$ via the polydisk Poisson integral. -/
theorem existsUnique_boundaryLinfty_of_boundedNHarmonicPolydisk (n : ℕ)
    (u : BoundedNHarmonicPolydisk n) :
    ∃! ustar : Lp ℂ ∞ (torusCircleMeasure n),
      ∀ z : ball (0 : Fin n → ℂ) 1,
        u.1 z =
          ∫ ζ : Fin n → Circle,
            (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
              ustar ζ
            ∂(torusCircleMeasure n) := by
  obtain ⟨ustar, -, hustar⟩ := exists_boundaryLinfty_of_boundedNHarmonicPolydisk n u
  exact ⟨ustar, hustar, fun g hg ↦
    eq_of_integral_polydiskPoissonKernelCircle_mul_eq fun z ↦ (hg z).symm.trans (hustar z)⟩

private def polydiskBoundaryLinftyFun (n : ℕ) (u : BoundedNHarmonicPolydisk n) :
    Lp ℂ ∞ (torusCircleMeasure n) :=
  (existsUnique_boundaryLinfty_of_boundedNHarmonicPolydisk n u).choose

private lemma polydiskBoundaryLinftyFun_spec (n : ℕ) (u : BoundedNHarmonicPolydisk n)
    (z : ball (0 : Fin n → ℂ) 1) :
    u.1 z =
      ∫ ζ : Fin n → Circle,
        (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
          polydiskBoundaryLinftyFun n u ζ
        ∂(torusCircleMeasure n) :=
  (existsUnique_boundaryLinfty_of_boundedNHarmonicPolydisk n u).choose_spec.1 z

private lemma integrable_polydiskPoissonKernelCircle_real {n : ℕ}
    (z : ball (0 : Fin n → ℂ) 1) :
    Integrable
      (fun ζ : Fin n → Circle ↦
        polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)))
      (torusCircleMeasure n) := by
  let k : ContinuousMap (Fin n → Circle) ℝ :=
    ⟨fun ζ ↦ polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)),
      continuous_polydiskPoissonKernelCircle z.2⟩
  have hmem : MemLp
      (fun ζ : Fin n → Circle ↦
        polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1))) 1
      (torusCircleMeasure n) :=
    (Lp.memLp (ContinuousMap.toLp 1 (torusCircleMeasure n) ℝ k)).ae_eq
      (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) (torusCircleMeasure n) k)
  exact memLp_one_iff_integrable.mp hmem

private lemma norm_polydiskBoundaryLinftyFun_eq (n : ℕ) (u : BoundedNHarmonicPolydisk n) :
    ‖polydiskBoundaryLinftyFun n u‖ = ‖u‖ := by
  obtain ⟨ustar, hle1, hustar⟩ := exists_boundaryLinfty_of_boundedNHarmonicPolydisk n u
  have heq : polydiskBoundaryLinftyFun n u = ustar :=
    ((existsUnique_boundaryLinfty_of_boundedNHarmonicPolydisk n u).choose_spec.2
      ustar hustar).symm
  rw [heq]
  refine le_antisymm hle1 ?_
  refine (BoundedContinuousFunction.norm_le (norm_nonneg ustar)).mpr fun z ↦ ?_
  change ‖u.1 z‖ ≤ ‖ustar‖
  rw [hustar z]
  have hker_nonneg : ∀ ζ : Fin n → Circle,
      0 ≤ polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) := fun ζ ↦
    polydiskPoissonKernelCircle_nonneg (mem_polydisk_iff.mp z.2) _
  have hae_bound : ∀ᵐ ζ ∂(torusCircleMeasure n),
      ‖(polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) * ustar ζ‖ ≤
        polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) * ‖ustar‖ := by
    filter_upwards [coeFn_norm_le_norm_torus ustar] with ζ hζ
    have hζ' : ‖ustar ζ‖ ≤ ‖ustar‖ := hζ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hker_nonneg ζ)]
    exact mul_le_mul_of_nonneg_left hζ' (hker_nonneg ζ)
  have hint_ker : Integrable
      (fun ζ : Fin n → Circle ↦
        polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) * ‖ustar‖)
      (torusCircleMeasure n) :=
    (integrable_polydiskPoissonKernelCircle_real z).mul_const ‖ustar‖
  have hint_lhs : Integrable
      (fun ζ : Fin n → Circle ↦
        ‖(polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) * ustar ζ‖)
      (torusCircleMeasure n) :=
    (integrable_polydiskPoissonKernelCircle_mul z ustar).norm
  have hmono :
      (∫ ζ : Fin n → Circle,
          ‖(polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
            ustar ζ‖
          ∂(torusCircleMeasure n)) ≤
        ∫ ζ : Fin n → Circle,
          polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) * ‖ustar‖
          ∂(torusCircleMeasure n) :=
    integral_mono_ae hint_lhs hint_ker hae_bound
  have hmul :
      (∫ ζ : Fin n → Circle,
          polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) * ‖ustar‖
          ∂(torusCircleMeasure n)) =
        (∫ ζ : Fin n → Circle,
          polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1))
          ∂(torusCircleMeasure n)) * ‖ustar‖ :=
    integral_mul_const _ _
  calc ‖∫ ζ : Fin n → Circle,
          (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) * ustar ζ
          ∂(torusCircleMeasure n)‖
      ≤ ∫ ζ : Fin n → Circle,
          ‖(polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
            ustar ζ‖
          ∂(torusCircleMeasure n) := norm_integral_le_integral_norm _
    _ ≤ ∫ ζ : Fin n → Circle,
          polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) * ‖ustar‖
          ∂(torusCircleMeasure n) := hmono
    _ = (∫ ζ : Fin n → Circle,
          polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1))
          ∂(torusCircleMeasure n)) * ‖ustar‖ := hmul
    _ = 1 * ‖ustar‖ := by rw [integral_polydiskPoissonKernelCircle_real z]
    _ = ‖ustar‖ := one_mul _

/-- The boundary-value linear isometry
$h^\infty_{\mathbb{C}}(\mathbb{D}^n) \toₗᵢ[\mathbb{C}] L^\infty(\mathbb{T}^n)$ sending $u$ to
its unique radial boundary function $u^*$. -/
def polydiskHarmonicBoundaryLinearIsometry (n : ℕ) :
    BoundedNHarmonicPolydisk n →ₗᵢ[ℂ] Lp ℂ ∞ (torusCircleMeasure n) where
  toFun := polydiskBoundaryLinftyFun n
  map_add' u v := by
    refine eq_of_integral_polydiskPoissonKernelCircle_mul_eq fun z ↦ ?_
    have hint1 := integrable_polydiskPoissonKernelCircle_mul z (polydiskBoundaryLinftyFun n u)
    have hint2 := integrable_polydiskPoissonKernelCircle_mul z (polydiskBoundaryLinftyFun n v)
    have hae : (fun ζ : Fin n → Circle ↦
        (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
          (polydiskBoundaryLinftyFun n u + polydiskBoundaryLinftyFun n v) ζ)
        =ᵐ[torusCircleMeasure n]
        fun ζ : Fin n → Circle ↦
          (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
              polydiskBoundaryLinftyFun n u ζ +
            (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
              polydiskBoundaryLinftyFun n v ζ := by
      filter_upwards [Lp.coeFn_add (polydiskBoundaryLinftyFun n u)
        (polydiskBoundaryLinftyFun n v)] with ζ hζ
      have hζ' : (polydiskBoundaryLinftyFun n u + polydiskBoundaryLinftyFun n v) ζ =
          polydiskBoundaryLinftyFun n u ζ + polydiskBoundaryLinftyFun n v ζ := hζ
      rw [hζ', mul_add]
    have hadd :
        (∫ ζ : Fin n → Circle,
            (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
                polydiskBoundaryLinftyFun n u ζ +
              (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
                polydiskBoundaryLinftyFun n v ζ
            ∂(torusCircleMeasure n)) =
          (∫ ζ : Fin n → Circle,
              (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
                polydiskBoundaryLinftyFun n u ζ
              ∂(torusCircleMeasure n)) +
            ∫ ζ : Fin n → Circle,
              (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
                polydiskBoundaryLinftyFun n v ζ
              ∂(torusCircleMeasure n) :=
      integral_add hint1 hint2
    change (∫ ζ : Fin n → Circle,
        (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
          polydiskBoundaryLinftyFun n (u + v) ζ
        ∂(torusCircleMeasure n)) =
      ∫ ζ : Fin n → Circle,
        (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
          (polydiskBoundaryLinftyFun n u + polydiskBoundaryLinftyFun n v) ζ
        ∂(torusCircleMeasure n)
    refine (polydiskBoundaryLinftyFun_spec n (u + v) z).symm.trans ?_
    refine Eq.trans ?_ (integral_congr_ae hae).symm
    have huv : (u + v).1 z = u.1 z + v.1 z := rfl
    rw [huv, polydiskBoundaryLinftyFun_spec n u z, polydiskBoundaryLinftyFun_spec n v z, ← hadd]
  map_smul' c u := by
    refine eq_of_integral_polydiskPoissonKernelCircle_mul_eq fun z ↦ ?_
    have hae : (fun ζ : Fin n → Circle ↦
        (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
          (c • polydiskBoundaryLinftyFun n u) ζ)
        =ᵐ[torusCircleMeasure n]
        fun ζ : Fin n → Circle ↦
          c * ((polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
            polydiskBoundaryLinftyFun n u ζ) := by
      filter_upwards [Lp.coeFn_smul c (polydiskBoundaryLinftyFun n u)] with ζ hζ
      have hζ' : (c • polydiskBoundaryLinftyFun n u) ζ = c • polydiskBoundaryLinftyFun n u ζ := hζ
      rw [hζ', smul_eq_mul]
      ring
    have hcmul :
        (∫ ζ : Fin n → Circle,
            c * ((polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
              polydiskBoundaryLinftyFun n u ζ)
            ∂(torusCircleMeasure n)) =
          c * ∫ ζ : Fin n → Circle,
            (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
              polydiskBoundaryLinftyFun n u ζ
            ∂(torusCircleMeasure n) :=
      integral_const_mul _ _
    change (∫ ζ : Fin n → Circle,
        (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
          polydiskBoundaryLinftyFun n (c • u) ζ
        ∂(torusCircleMeasure n)) =
      ∫ ζ : Fin n → Circle,
        (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
          (c • polydiskBoundaryLinftyFun n u) ζ
        ∂(torusCircleMeasure n)
    refine (polydiskBoundaryLinftyFun_spec n (c • u) z).symm.trans ?_
    refine Eq.trans ?_ (integral_congr_ae hae).symm
    have hcu : (c • u).1 z = c * u.1 z := rfl
    rw [hcu, polydiskBoundaryLinftyFun_spec n u z, ← hcmul]
  norm_map' := norm_polydiskBoundaryLinftyFun_eq n

/-- Polydisk Poisson integral representation for `polydiskHarmonicBoundaryLinearIsometry n u`. -/
@[simp]
theorem integral_polydiskPoissonKernelCircle_mul_boundaryLinearIsometry (n : ℕ)
    (u : BoundedNHarmonicPolydisk n) (z : ball (0 : Fin n → ℂ) 1) :
    (∫ ζ : Fin n → Circle,
        (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
          polydiskHarmonicBoundaryLinearIsometry n u ζ
          ∂(torusCircleMeasure n)) = u.1 z :=
  (polydiskBoundaryLinftyFun_spec n u z).symm

/-! ### 2. Isometric Algebra Homomorphism
$H^\infty(\mathbb{D}^n) \hookrightarrow L^\infty(\mathbb{T}^n)$ and Coordinate Witnesses -/

private lemma linftyToL1Torus_radialSliceLinfty_eq_conv {n : ℕ}
    (u : BoundedNHarmonicPolydisk n) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    linftyToL1Torus' n (polydiskRadialSliceLinfty n u r) =
      polydiskPoissonConvL1 n r
        (linftyToL1Torus' n (polydiskHarmonicBoundaryLinearIsometry n u)) := by
  have habs : |r| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
  apply Lp.ext
  filter_upwards [coeFn_linftyToL1Torus' n (polydiskRadialSliceLinfty n u r),
    coeFn_polydiskRadialSliceLinfty n u habs,
    coeFn_polydiskPoissonConvL1 n r
      (linftyToL1Torus' n (polydiskHarmonicBoundaryLinearIsometry n u))] with ζ h1 h2 h3
  have h1' : linftyToL1Torus' n (polydiskRadialSliceLinfty n u r) ζ =
      polydiskRadialSliceLinfty n u r ζ := h1
  have h2' : polydiskRadialSliceLinfty n u r ζ =
      u.1 ⟨(r : ℂ) • (fun i ↦ (ζ i : ℂ)), real_smul_circle_mem_polydisk' habs ζ⟩ := h2
  have h3' :
      polydiskPoissonConvL1 n r
          (linftyToL1Torus' n (polydiskHarmonicBoundaryLinearIsometry n u)) ζ =
        polydiskPoissonConv n r
          (fun ξ : Fin n → Circle ↦
            linftyToL1Torus' n (polydiskHarmonicBoundaryLinearIsometry n u) ξ) ζ := h3
  rw [h1', h2', h3', polydiskPoissonConv_def]
  simp only [habs, ↓reduceIte]
  let z : ball (0 : Fin n → ℂ) 1 :=
    ⟨(r : ℂ) • (fun i ↦ (ζ i : ℂ)), real_smul_circle_mem_polydisk' habs ζ⟩
  rw [← integral_polydiskPoissonKernelCircle_mul_boundaryLinearIsometry n u z]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_linftyToL1Torus' n (polydiskHarmonicBoundaryLinearIsometry n u)]
    with ξ hξ
  have hξ' : linftyToL1Torus' n (polydiskHarmonicBoundaryLinearIsometry n u) ξ =
      polydiskHarmonicBoundaryLinearIsometry n u ξ := hξ
  rw [hξ', mul_comm]
  rfl

private lemma tendsto_linftyToL1Torus_radialSliceLinfty {n : ℕ}
    (u : BoundedNHarmonicPolydisk n) :
    Tendsto (fun r : ℝ ↦ linftyToL1Torus' n (polydiskRadialSliceLinfty n u r))
      (𝓝[<] 1) (𝓝 (linftyToL1Torus' n (polydiskHarmonicBoundaryLinearIsometry n u))) := by
  refine (tendsto_polydiskPoissonConvL1 n
    (linftyToL1Torus' n (polydiskHarmonicBoundaryLinearIsometry n u))).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact (linftyToL1Torus_radialSliceLinfty_eq_conv u hr.1.le hr.2).symm

private lemma polydiskRadialSliceLinfty_hInfty_mul {n : ℕ}
    (f g : HInftyAlg (ball (0 : Fin n → ℂ) 1)) {r : ℝ} (hr : |r| < 1) :
    polydiskRadialSliceLinfty n (hInftyPolydiskToBoundedNHarmonic n (f * g)) r =
      polydiskRadialSliceLinfty n (hInftyPolydiskToBoundedNHarmonic n f) r *
        polydiskRadialSliceLinfty n (hInftyPolydiskToBoundedNHarmonic n g) r := by
  apply Lp.ext
  filter_upwards [coeFn_polydiskRadialSliceLinfty n (hInftyPolydiskToBoundedNHarmonic n (f * g)) hr,
    coeFn_polydiskRadialSliceLinfty n (hInftyPolydiskToBoundedNHarmonic n f) hr,
    coeFn_polydiskRadialSliceLinfty n (hInftyPolydiskToBoundedNHarmonic n g) hr,
    Lp.coeFn_mul (polydiskRadialSliceLinfty n (hInftyPolydiskToBoundedNHarmonic n f) r)
      (polydiskRadialSliceLinfty n (hInftyPolydiskToBoundedNHarmonic n g) r)]
    with ζ hfg hf hg hmul
  have hfg' :
      polydiskRadialSliceLinfty n (hInftyPolydiskToBoundedNHarmonic n (f * g)) r ζ =
        (hInftyPolydiskToBoundedNHarmonic n (f * g)).1
          ⟨(r : ℂ) • (fun i ↦ (ζ i : ℂ)), real_smul_circle_mem_polydisk' hr ζ⟩ := hfg
  have hf' :
      polydiskRadialSliceLinfty n (hInftyPolydiskToBoundedNHarmonic n f) r ζ =
        (hInftyPolydiskToBoundedNHarmonic n f).1
          ⟨(r : ℂ) • (fun i ↦ (ζ i : ℂ)), real_smul_circle_mem_polydisk' hr ζ⟩ := hf
  have hg' :
      polydiskRadialSliceLinfty n (hInftyPolydiskToBoundedNHarmonic n g) r ζ =
        (hInftyPolydiskToBoundedNHarmonic n g).1
          ⟨(r : ℂ) • (fun i ↦ (ζ i : ℂ)), real_smul_circle_mem_polydisk' hr ζ⟩ := hg
  have hmul' :
      (polydiskRadialSliceLinfty n (hInftyPolydiskToBoundedNHarmonic n f) r *
          polydiskRadialSliceLinfty n (hInftyPolydiskToBoundedNHarmonic n g) r) ζ =
        polydiskRadialSliceLinfty n (hInftyPolydiskToBoundedNHarmonic n f) r ζ *
          polydiskRadialSliceLinfty n (hInftyPolydiskToBoundedNHarmonic n g) r ζ := hmul
  rw [hfg', hmul', hf', hg', coe_hInftyPolydiskToBoundedNHarmonic,
    coe_hInftyPolydiskToBoundedNHarmonic, coe_hInftyPolydiskToBoundedNHarmonic]
  rfl

private lemma norm_linftyToL1Torus_mul_sub_le {n : ℕ}
    (a₁ a₂ b₁ b₂ : Lp ℂ ∞ (torusCircleMeasure n)) :
    ‖linftyToL1Torus' n (a₁ * b₁) - linftyToL1Torus' n (a₂ * b₂)‖ ≤
      ‖a₁‖ * ‖linftyToL1Torus' n b₁ - linftyToL1Torus' n b₂‖ +
        ‖b₂‖ * ‖linftyToL1Torus' n a₁ - linftyToL1Torus' n a₂‖ := by
  have h1 : ‖linftyToL1Torus' n (a₁ * (b₁ - b₂))‖ ≤
      ‖a₁‖ * ‖linftyToL1Torus' n b₁ - linftyToL1Torus' n b₂‖ := by
    rw [L1.norm_eq_integral_norm]
    have hae : (fun ζ : Fin n → Circle ↦ ‖linftyToL1Torus' n (a₁ * (b₁ - b₂)) ζ‖)
        =ᵐ[torusCircleMeasure n]
        fun ζ : Fin n → Circle ↦ ‖a₁ ζ‖ * ‖(linftyToL1Torus' n b₁ - linftyToL1Torus' n b₂) ζ‖ := by
      filter_upwards [coeFn_linftyToL1Torus' n (a₁ * (b₁ - b₂)),
        Lp.coeFn_mul a₁ (b₁ - b₂), Lp.coeFn_sub b₁ b₂,
        Lp.coeFn_sub (linftyToL1Torus' n b₁) (linftyToL1Torus' n b₂),
        coeFn_linftyToL1Torus' n b₁, coeFn_linftyToL1Torus' n b₂] with ζ hA hB hC hD hE hF
      have hA' : linftyToL1Torus' n (a₁ * (b₁ - b₂)) ζ = (a₁ * (b₁ - b₂)) ζ := hA
      have hB' : (a₁ * (b₁ - b₂)) ζ = a₁ ζ * (b₁ - b₂) ζ := hB
      have hC' : (b₁ - b₂) ζ = b₁ ζ - b₂ ζ := hC
      have hD' : (linftyToL1Torus' n b₁ - linftyToL1Torus' n b₂) ζ =
          linftyToL1Torus' n b₁ ζ - linftyToL1Torus' n b₂ ζ := hD
      have hE' : linftyToL1Torus' n b₁ ζ = b₁ ζ := hE
      have hF' : linftyToL1Torus' n b₂ ζ = b₂ ζ := hF
      rw [hA', hB', norm_mul, hC', hD', hE', hF']
    have hae2 :
        (fun ζ : Fin n → Circle ↦
            ‖a₁ ζ‖ * ‖(linftyToL1Torus' n b₁ - linftyToL1Torus' n b₂) ζ‖)
        ≤ᵐ[torusCircleMeasure n]
        fun ζ : Fin n → Circle ↦ ‖a₁‖ * ‖(linftyToL1Torus' n b₁ - linftyToL1Torus' n b₂) ζ‖ := by
      filter_upwards [coeFn_norm_le_norm_torus a₁] with ζ hζ
      have hζ' : ‖a₁ ζ‖ ≤ ‖a₁‖ := hζ
      exact mul_le_mul_of_nonneg_right hζ' (norm_nonneg _)
    have hle :
        (∫ ζ : Fin n → Circle, ‖linftyToL1Torus' n (a₁ * (b₁ - b₂)) ζ‖ ∂(torusCircleMeasure n)) ≤
          ∫ ζ : Fin n → Circle, ‖a₁‖ * ‖(linftyToL1Torus' n b₁ - linftyToL1Torus' n b₂) ζ‖
            ∂(torusCircleMeasure n) :=
      integral_mono_ae ((Lp.memLp _).integrable le_rfl).norm
        (((Lp.memLp _).integrable le_rfl).norm.const_mul _) (hae.trans_le hae2)
    have hcm :
        (∫ ζ : Fin n → Circle, ‖a₁‖ * ‖(linftyToL1Torus' n b₁ - linftyToL1Torus' n b₂) ζ‖
            ∂(torusCircleMeasure n)) =
          ‖a₁‖ * ∫ ζ : Fin n → Circle, ‖(linftyToL1Torus' n b₁ - linftyToL1Torus' n b₂) ζ‖
            ∂(torusCircleMeasure n) :=
      integral_const_mul _ _
    calc ∫ ζ : Fin n → Circle, ‖linftyToL1Torus' n (a₁ * (b₁ - b₂)) ζ‖ ∂(torusCircleMeasure n)
        ≤ ∫ ζ : Fin n → Circle, ‖a₁‖ * ‖(linftyToL1Torus' n b₁ - linftyToL1Torus' n b₂) ζ‖
            ∂(torusCircleMeasure n) := hle
      _ = ‖a₁‖ * ∫ ζ : Fin n → Circle, ‖(linftyToL1Torus' n b₁ - linftyToL1Torus' n b₂) ζ‖
            ∂(torusCircleMeasure n) := hcm
      _ = ‖a₁‖ * ‖linftyToL1Torus' n b₁ - linftyToL1Torus' n b₂‖ := by
          rw [L1.norm_eq_integral_norm]
  have h2 : ‖linftyToL1Torus' n ((a₁ - a₂) * b₂)‖ ≤
      ‖b₂‖ * ‖linftyToL1Torus' n a₁ - linftyToL1Torus' n a₂‖ := by
    rw [L1.norm_eq_integral_norm]
    have hae : (fun ζ : Fin n → Circle ↦ ‖linftyToL1Torus' n ((a₁ - a₂) * b₂) ζ‖)
        =ᵐ[torusCircleMeasure n]
        fun ζ : Fin n → Circle ↦ ‖b₂ ζ‖ * ‖(linftyToL1Torus' n a₁ - linftyToL1Torus' n a₂) ζ‖ := by
      filter_upwards [coeFn_linftyToL1Torus' n ((a₁ - a₂) * b₂),
        Lp.coeFn_mul (a₁ - a₂) b₂, Lp.coeFn_sub a₁ a₂,
        Lp.coeFn_sub (linftyToL1Torus' n a₁) (linftyToL1Torus' n a₂),
        coeFn_linftyToL1Torus' n a₁, coeFn_linftyToL1Torus' n a₂] with ζ hA hB hC hD hE hF
      have hA' : linftyToL1Torus' n ((a₁ - a₂) * b₂) ζ = ((a₁ - a₂) * b₂) ζ := hA
      have hB' : ((a₁ - a₂) * b₂) ζ = (a₁ - a₂) ζ * b₂ ζ := hB
      have hC' : (a₁ - a₂) ζ = a₁ ζ - a₂ ζ := hC
      have hD' : (linftyToL1Torus' n a₁ - linftyToL1Torus' n a₂) ζ =
          linftyToL1Torus' n a₁ ζ - linftyToL1Torus' n a₂ ζ := hD
      have hE' : linftyToL1Torus' n a₁ ζ = a₁ ζ := hE
      have hF' : linftyToL1Torus' n a₂ ζ = a₂ ζ := hF
      rw [hA', hB', norm_mul, mul_comm, hC', hD', hE', hF']
    have hae2 :
        (fun ζ : Fin n → Circle ↦
            ‖b₂ ζ‖ * ‖(linftyToL1Torus' n a₁ - linftyToL1Torus' n a₂) ζ‖)
        ≤ᵐ[torusCircleMeasure n]
        fun ζ : Fin n → Circle ↦ ‖b₂‖ * ‖(linftyToL1Torus' n a₁ - linftyToL1Torus' n a₂) ζ‖ := by
      filter_upwards [coeFn_norm_le_norm_torus b₂] with ζ hζ
      have hζ' : ‖b₂ ζ‖ ≤ ‖b₂‖ := hζ
      exact mul_le_mul_of_nonneg_right hζ' (norm_nonneg _)
    have hle :
        (∫ ζ : Fin n → Circle, ‖linftyToL1Torus' n ((a₁ - a₂) * b₂) ζ‖ ∂(torusCircleMeasure n)) ≤
          ∫ ζ : Fin n → Circle, ‖b₂‖ * ‖(linftyToL1Torus' n a₁ - linftyToL1Torus' n a₂) ζ‖
            ∂(torusCircleMeasure n) :=
      integral_mono_ae ((Lp.memLp _).integrable le_rfl).norm
        (((Lp.memLp _).integrable le_rfl).norm.const_mul _) (hae.trans_le hae2)
    have hcm :
        (∫ ζ : Fin n → Circle, ‖b₂‖ * ‖(linftyToL1Torus' n a₁ - linftyToL1Torus' n a₂) ζ‖
            ∂(torusCircleMeasure n)) =
          ‖b₂‖ * ∫ ζ : Fin n → Circle, ‖(linftyToL1Torus' n a₁ - linftyToL1Torus' n a₂) ζ‖
            ∂(torusCircleMeasure n) :=
      integral_const_mul _ _
    calc ∫ ζ : Fin n → Circle, ‖linftyToL1Torus' n ((a₁ - a₂) * b₂) ζ‖ ∂(torusCircleMeasure n)
        ≤ ∫ ζ : Fin n → Circle, ‖b₂‖ * ‖(linftyToL1Torus' n a₁ - linftyToL1Torus' n a₂) ζ‖
            ∂(torusCircleMeasure n) := hle
      _ = ‖b₂‖ * ∫ ζ : Fin n → Circle, ‖(linftyToL1Torus' n a₁ - linftyToL1Torus' n a₂) ζ‖
            ∂(torusCircleMeasure n) := hcm
      _ = ‖b₂‖ * ‖linftyToL1Torus' n a₁ - linftyToL1Torus' n a₂‖ := by
          rw [L1.norm_eq_integral_norm]
  have hsplit : linftyToL1Torus' n (a₁ * b₁) - linftyToL1Torus' n (a₂ * b₂) =
      linftyToL1Torus' n (a₁ * (b₁ - b₂)) + linftyToL1Torus' n ((a₁ - a₂) * b₂) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (linftyToL1Torus' n (a₁ * b₁)) (linftyToL1Torus' n (a₂ * b₂)),
      Lp.coeFn_add (linftyToL1Torus' n (a₁ * (b₁ - b₂))) (linftyToL1Torus' n ((a₁ - a₂) * b₂)),
      coeFn_linftyToL1Torus' n (a₁ * b₁), coeFn_linftyToL1Torus' n (a₂ * b₂),
      coeFn_linftyToL1Torus' n (a₁ * (b₁ - b₂)), coeFn_linftyToL1Torus' n ((a₁ - a₂) * b₂),
      Lp.coeFn_mul a₁ b₁, Lp.coeFn_mul a₂ b₂,
      Lp.coeFn_mul a₁ (b₁ - b₂), Lp.coeFn_mul (a₁ - a₂) b₂,
      Lp.coeFn_sub b₁ b₂, Lp.coeFn_sub a₁ a₂]
      with ζ hA hB hC hD hE hF hG hH hI hJ hK hL
    have hA' : (linftyToL1Torus' n (a₁ * b₁) - linftyToL1Torus' n (a₂ * b₂)) ζ =
        linftyToL1Torus' n (a₁ * b₁) ζ - linftyToL1Torus' n (a₂ * b₂) ζ := hA
    have hB' :
        (linftyToL1Torus' n (a₁ * (b₁ - b₂)) + linftyToL1Torus' n ((a₁ - a₂) * b₂)) ζ =
          linftyToL1Torus' n (a₁ * (b₁ - b₂)) ζ + linftyToL1Torus' n ((a₁ - a₂) * b₂) ζ := hB
    have hC' : linftyToL1Torus' n (a₁ * b₁) ζ = (a₁ * b₁) ζ := hC
    have hD' : linftyToL1Torus' n (a₂ * b₂) ζ = (a₂ * b₂) ζ := hD
    have hE' : linftyToL1Torus' n (a₁ * (b₁ - b₂)) ζ = (a₁ * (b₁ - b₂)) ζ := hE
    have hF' : linftyToL1Torus' n ((a₁ - a₂) * b₂) ζ = ((a₁ - a₂) * b₂) ζ := hF
    have hG' : (a₁ * b₁) ζ = a₁ ζ * b₁ ζ := hG
    have hH' : (a₂ * b₂) ζ = a₂ ζ * b₂ ζ := hH
    have hI' : (a₁ * (b₁ - b₂)) ζ = a₁ ζ * (b₁ - b₂) ζ := hI
    have hJ' : ((a₁ - a₂) * b₂) ζ = (a₁ - a₂) ζ * b₂ ζ := hJ
    have hK' : (b₁ - b₂) ζ = b₁ ζ - b₂ ζ := hK
    have hL' : (a₁ - a₂) ζ = a₁ ζ - a₂ ζ := hL
    rw [hA', hB', hC', hD', hE', hF', hG', hH', hI', hJ', hK', hL']
    ring
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

private lemma polydiskHarmonicBoundaryLinearIsometry_one (n : ℕ) :
    polydiskHarmonicBoundaryLinearIsometry n (hInftyPolydiskToBoundedNHarmonic n 1) = 1 := by
  refine eq_of_integral_polydiskPoissonKernelCircle_mul_eq fun z ↦ ?_
  have hae : (fun ζ : Fin n → Circle ↦
      (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
        (1 : Lp ℂ ∞ (torusCircleMeasure n)) ζ)
      =ᵐ[torusCircleMeasure n]
      fun ζ : Fin n → Circle ↦
        (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) := by
    filter_upwards [Lp.coeFn_one (E := ℂ) (μ := torusCircleMeasure n)] with ζ hζ
    have hζ' : (1 : Lp ℂ ∞ (torusCircleMeasure n)) ζ = 1 := hζ
    rw [hζ', mul_one]
  refine Eq.trans ?_ (integral_congr_ae hae).symm
  rw [integral_polydiskPoissonKernelCircle_mul_boundaryLinearIsometry]
  have h1 : (hInftyPolydiskToBoundedNHarmonic n 1).1 z = 1 := by
    rw [coe_hInftyPolydiskToBoundedNHarmonic]
    rfl
  rw [h1]
  change (1 : ℂ) = ∫ ζ : Fin n → Circle,
    Complex.ofRealCLM (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)))
    ∂(torusCircleMeasure n)
  rw [Complex.ofRealCLM.integral_comp_comm (integrable_polydiskPoissonKernelCircle_real z),
    integral_polydiskPoissonKernelCircle_real z]
  rfl

/-- **Isometric algebra homomorphism
$H^\infty(\mathbb{D}^n) \hookrightarrow L^\infty(\mathbb{T}^n)$** (polydisk remark at lines
285--287 of `arXiv:2511.16489v1`): mapping $f \in H^\infty(\mathbb{D}^n)$ to its unique radial
boundary function $f^* \in L^\infty(\mathbb{T}^n)$ is an isometric $\mathbb{C}$-algebra
homomorphism. -/
def hInftyPolydiskBoundaryHom (n : ℕ) :
    HInftyAlg (ball (0 : Fin n → ℂ) 1) →ₐ[ℂ] Lp ℂ ∞ (torusCircleMeasure n) where
  toFun f := polydiskHarmonicBoundaryLinearIsometry n (hInftyPolydiskToBoundedNHarmonic n f)
  map_one' := polydiskHarmonicBoundaryLinearIsometry_one n
  map_mul' f g := by
    let uf := hInftyPolydiskToBoundedNHarmonic n f
    let ug := hInftyPolydiskToBoundedNHarmonic n g
    let ufg := hInftyPolydiskToBoundedNHarmonic n (f * g)
    let fstar := polydiskHarmonicBoundaryLinearIsometry n uf
    let gstar := polydiskHarmonicBoundaryLinearIsometry n ug
    let fgstar := polydiskHarmonicBoundaryLinearIsometry n ufg
    have hlim_fg : Tendsto (fun r : ℝ ↦ linftyToL1Torus' n (polydiskRadialSliceLinfty n ufg r))
        (𝓝[<] 1) (𝓝 (linftyToL1Torus' n fgstar)) :=
      tendsto_linftyToL1Torus_radialSliceLinfty ufg
    have hlim_prod : Tendsto
        (fun r : ℝ ↦
          linftyToL1Torus' n
            (polydiskRadialSliceLinfty n uf r * polydiskRadialSliceLinfty n ug r))
        (𝓝[<] 1) (𝓝 (linftyToL1Torus' n (fstar * gstar))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbound : Tendsto
          (fun r : ℝ ↦
            ‖uf‖ *
                ‖linftyToL1Torus' n (polydiskRadialSliceLinfty n ug r) - linftyToL1Torus' n gstar‖ +
              ‖gstar‖ *
                ‖linftyToL1Torus' n (polydiskRadialSliceLinfty n uf r) - linftyToL1Torus' n fstar‖)
          (𝓝[<] 1) (𝓝 (‖uf‖ * 0 + ‖gstar‖ * 0)) := by
        refine ((tendsto_const_nhds (x := ‖uf‖)).mul
          (tendsto_iff_norm_sub_tendsto_zero.mp
            (tendsto_linftyToL1Torus_radialSliceLinfty ug))).add
          ((tendsto_const_nhds (x := ‖gstar‖)).mul
            (tendsto_iff_norm_sub_tendsto_zero.mp
              (tendsto_linftyToL1Torus_radialSliceLinfty uf)))
      rw [mul_zero, mul_zero, add_zero] at hbound
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun r ↦ ?_) hbound
      refine (norm_linftyToL1Torus_mul_sub_le
        (polydiskRadialSliceLinfty n uf r) fstar (polydiskRadialSliceLinfty n ug r) gstar).trans
        ?_
      have hle := mul_le_mul_of_nonneg_right (norm_polydiskRadialSliceLinfty_le n uf r)
        (norm_nonneg (linftyToL1Torus' n (polydiskRadialSliceLinfty n ug r) -
          linftyToL1Torus' n gstar))
      linarith
    have hlim_fg' : Tendsto
        (fun r : ℝ ↦
          linftyToL1Torus' n
            (polydiskRadialSliceLinfty n uf r * polydiskRadialSliceLinfty n ug r))
        (𝓝[<] 1) (𝓝 (linftyToL1Torus' n fgstar)) := by
      refine hlim_fg.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      have habs : |r| < 1 := abs_lt.mpr ⟨by linarith [hr.1], hr.2⟩
      rw [polydiskRadialSliceLinfty_hInfty_mul f g habs]
    have h_l1_eq : linftyToL1Torus' n fgstar = linftyToL1Torus' n (fstar * gstar) :=
      tendsto_nhds_unique hlim_fg' hlim_prod
    exact sub_eq_zero.mp (linftyToL1Torus_eq_zero_iff'.mp (by
      rw [← sub_eq_zero] at h_l1_eq
      apply Lp.ext
      filter_upwards [coeFn_linftyToL1Torus' n (fgstar - fstar * gstar),
        Lp.coeFn_sub (linftyToL1Torus' n fgstar) (linftyToL1Torus' n (fstar * gstar)),
        coeFn_linftyToL1Torus' n fgstar, coeFn_linftyToL1Torus' n (fstar * gstar),
        Lp.coeFn_sub fgstar (fstar * gstar),
        Lp.coeFn_zero (E := ℂ) (p := 1) (μ := torusCircleMeasure n),
        Lp.coeFn_zero (E := ℂ) (p := ∞) (μ := torusCircleMeasure n)]
        with ζ h1 h2 h3 h4 h5 h6 h7
      have hval : (linftyToL1Torus' n fgstar - linftyToL1Torus' n (fstar * gstar)) ζ =
          (0 : Lp ℂ 1 (torusCircleMeasure n)) ζ := by rw [h_l1_eq]
      rw [h2, Pi.sub_apply, h3, h4, h6, Pi.zero_apply] at hval
      rw [h1, h5, Pi.sub_apply]
      exact hval.trans h7.symm))
  map_zero' := by
    rw [map_zero (hInftyPolydiskToBoundedNHarmonic n), map_zero]
  map_add' f g := by
    rw [map_add (hInftyPolydiskToBoundedNHarmonic n), map_add]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, map_smul,
      polydiskHarmonicBoundaryLinearIsometry_one]

/-- Explicit definition of `hInftyPolydiskBoundaryHom`. -/
theorem hInftyPolydiskBoundaryHom_def (n : ℕ) (f : HInftyAlg (ball (0 : Fin n → ℂ) 1)) :
    hInftyPolydiskBoundaryHom n f =
      polydiskHarmonicBoundaryLinearIsometry n (hInftyPolydiskToBoundedNHarmonic n f) := by
  rw [hInftyPolydiskBoundaryHom]
  rfl

/-- Polydisk Poisson integral representation for `hInftyPolydiskBoundaryHom n f`. -/
@[simp]
theorem integral_polydiskPoissonKernelCircle_mul_hInftyPolydiskBoundaryHom (n : ℕ)
    (f : HInftyAlg (ball (0 : Fin n → ℂ) 1)) (z : ball (0 : Fin n → ℂ) 1) :
    (∫ ζ : Fin n → Circle,
        (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
          hInftyPolydiskBoundaryHom n f ζ
          ∂(torusCircleMeasure n)) = f.1 z := by
  rw [hInftyPolydiskBoundaryHom_def,
    integral_polydiskPoissonKernelCircle_mul_boundaryLinearIsometry,
    coe_hInftyPolydiskToBoundedNHarmonic]

/-- Norm preservation of `hInftyPolydiskBoundaryHom`:
$\|f^*\|_{L^\infty(\mathbb{T}^n)} = \|f\|_{H^\infty(\mathbb{D}^n)}$. -/
@[simp]
theorem norm_hInftyPolydiskBoundaryHom (n : ℕ) (f : HInftyAlg (ball (0 : Fin n → ℂ) 1)) :
    ‖hInftyPolydiskBoundaryHom n f‖ = ‖f‖ := by
  rw [hInftyPolydiskBoundaryHom_def]
  exact ((polydiskHarmonicBoundaryLinearIsometry n).norm_map
    (hInftyPolydiskToBoundedNHarmonic n f)).trans
    ((hInftyPolydiskToBoundedNHarmonic n).norm_map f)

/-- `hInftyPolydiskBoundaryHom n` is a global isometry
$H^\infty(\mathbb{D}^n) \to L^\infty(\mathbb{T}^n)$. -/
theorem isometry_hInftyPolydiskBoundaryHom (n : ℕ) :
    Isometry (hInftyPolydiskBoundaryHom n) :=
  AddMonoidHomClass.isometry_of_norm (hInftyPolydiskBoundaryHom n)
    (norm_hInftyPolydiskBoundaryHom n)

/-- Injectivity of `hInftyPolydiskBoundaryHom n`. -/
theorem injective_hInftyPolydiskBoundaryHom (n : ℕ) :
    Function.Injective (hInftyPolydiskBoundaryHom n) :=
  (isometry_hInftyPolydiskBoundaryHom n).injective

/-- Complete polydisk boundary representation and isometric embedding theorem for
$H^\infty(\mathbb{D}^n)$: every $f \in H^\infty(\mathbb{D}^n)$ admits a unique boundary
representative $f^* = \mathrm{hInftyPolydiskBoundaryHom}\,n\,f \in L^\infty(\mathbb{T}^n)$
reproducing $f$ on $\mathbb{D}^n$ via the polydisk Poisson integral, and
`hInftyPolydiskBoundaryHom n` is an isometric $\mathbb{C}$-algebra homomorphism. -/
theorem existsUnique_boundaryLinfty_of_hInftyPolydisk (n : ℕ)
    (f : HInftyAlg (ball (0 : Fin n → ℂ) 1)) :
    (∃! fstar : Lp ℂ ∞ (torusCircleMeasure n),
      ∀ z : ball (0 : Fin n → ℂ) 1,
        f.1 z =
          ∫ ζ : Fin n → Circle,
            (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
              fstar ζ
            ∂(torusCircleMeasure n)) ∧
      (∀ z : ball (0 : Fin n → ℂ) 1,
        f.1 z =
          ∫ ζ : Fin n → Circle,
            (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
              hInftyPolydiskBoundaryHom n f ζ
            ∂(torusCircleMeasure n)) ∧
      Isometry (hInftyPolydiskBoundaryHom n) :=
  ⟨⟨hInftyPolydiskBoundaryHom n f,
      fun z ↦ (integral_polydiskPoissonKernelCircle_mul_hInftyPolydiskBoundaryHom n f z).symm,
      fun _ hg ↦ eq_of_integral_polydiskPoissonKernelCircle_mul_eq fun z ↦
        (hg z).symm.trans
          (integral_polydiskPoissonKernelCircle_mul_hInftyPolydiskBoundaryHom n f z).symm⟩,
    fun z ↦ (integral_polydiskPoissonKernelCircle_mul_hInftyPolydiskBoundaryHom n f z).symm,
    isometry_hInftyPolydiskBoundaryHom n⟩

/-- **Polydisk Lemma 1 (`DifferentiableOn` form)**: if $\varepsilon > 0$ and
$f : \mathbb{C}^n \to \mathbb{C}$ is holomorphic on the open polydisk $D(0, 1 + \varepsilon)^n$,
then for every $z \in \mathbb{D}^n$,
$f(z) = \int_{\mathbb{T}^n} P_z(\zeta) f(\zeta)\,d\sigma_n(\zeta)$. -/
theorem polydisk_holomorphic_poissonIntegral_of_differentiableOn_ball_one_add {n : ℕ}
    {ε : ℝ} (hε : 0 < ε) {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : Fin n → ℂ) (1 + ε)))
    (z : ball (0 : Fin n → ℂ) 1) :
    f z.1 =
      ∫ ζ : Fin n → Circle,
        (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
          f (fun i ↦ (ζ i : ℂ))
        ∂(torusCircleMeasure n) := by
  have hcl_sub : closedBall (0 : Fin n → ℂ) 1 ⊆ ball (0 : Fin n → ℂ) (1 + ε) :=
    closedBall_subset_ball (by linarith)
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : Fin n → ℂ) 1).exists_bound_of_continuousOn
      (hf.continuousOn.mono hcl_sub)
  let F : HInftyAlg (ball (0 : Fin n → ℂ) 1) :=
    HInftyAlg.of (ball (0 : Fin n → ℂ) 1) (hf.mono (ball_subset_ball (by linarith)))
      fun w hw ↦ hC w (Metric.ball_subset_closedBall hw)
  have hz_norm : ‖z.1‖ < 1 := mem_ball_zero_iff.mp z.2
  let r₀ : ℝ := (‖z.1‖ + 1) / 2
  have hr₀_gt : ‖z.1‖ < r₀ := by dsimp [r₀]; linarith
  have hr₀_lt : r₀ < 1 := by dsimp [r₀]; linarith
  have hr₀_pos : 0 < r₀ := (norm_nonneg z.1).trans_lt hr₀_gt
  let q₀ : ℝ := ‖z.1‖ / r₀
  have hq₀_lt : q₀ < 1 := (div_lt_one hr₀_pos).mpr hr₀_gt
  have h1q₀ : 0 < 1 - q₀ := sub_pos.mpr hq₀_lt
  let M : ℝ := ((1 : ℝ) / (1 - q₀) ^ 2) ^ n * max C 0
  let G : ℝ → (Fin n → Circle) → ℂ := fun ρ ζ ↦
    (polydiskPoissonKernelCircle n (((ρ⁻¹ : ℝ) : ℂ) • z.1)
      (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
      f ((ρ : ℂ) • (fun i ↦ (ζ i : ℂ)))
  have h_meas : ∀ᶠ ρ : ℝ in 𝓝[<] 1,
      AEStronglyMeasurable (G ρ) (torusCircleMeasure n) := by
    filter_upwards [Ioo_mem_nhdsLT hr₀_lt] with ρ hρ
    have hinv_mem : ((ρ⁻¹ : ℝ) : ℂ) • z.1 ∈ ball (0 : Fin n → ℂ) 1 :=
      inv_smul_mem_polydisk (hr₀_gt.trans hρ.1)
    have habs : |ρ| < 1 := abs_lt.mpr ⟨by linarith [hr₀_pos, hρ.1], hρ.2⟩
    have hcontK : Continuous fun ζ : Fin n → Circle ↦
        (polydiskPoissonKernelCircle n (((ρ⁻¹ : ℝ) : ℂ) • z.1)
          (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) :=
      continuous_ofReal.comp (continuous_polydiskPoissonKernelCircle hinv_mem)
    have hcontF : Continuous fun ζ : Fin n → Circle ↦
        f ((ρ : ℂ) • (fun i ↦ (ζ i : ℂ))) :=
      hf.continuousOn.comp_continuous
        ((continuous_const (y := (ρ : ℂ))).smul (continuous_pi fun i ↦
          continuous_subtype_val.comp (continuous_apply i)))
        fun ζ ↦ ball_subset_ball (by linarith) (real_smul_circle_mem_polydisk' habs ζ)
    exact (hcontK.mul hcontF).aestronglyMeasurable
  have h_bound : ∀ᶠ ρ : ℝ in 𝓝[<] 1,
      ∀ᵐ ζ : Fin n → Circle ∂(torusCircleMeasure n), ‖G ρ ζ‖ ≤ M := by
    filter_upwards [Ioo_mem_nhdsLT hr₀_lt] with ρ hρ
    refine Eventually.of_forall fun ζ ↦ ?_
    have hρ_pos : 0 < ρ := hr₀_pos.trans hρ.1
    have hinv_mem : ((ρ⁻¹ : ℝ) : ℂ) • z.1 ∈ ball (0 : Fin n → ℂ) 1 :=
      inv_smul_mem_polydisk (hr₀_gt.trans hρ.1)
    have hker_nn : 0 ≤ polydiskPoissonKernelCircle n (((ρ⁻¹ : ℝ) : ℂ) • z.1)
        (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) :=
      polydiskPoissonKernelCircle_nonneg (mem_polydisk_iff.mp hinv_mem) _
    have hdisk_nn : ∀ i : Fin n,
        0 ≤ diskPoissonKernelCircle ((((ρ⁻¹ : ℝ) : ℂ) • z.1) i) (ζ i) := fun i ↦ by
      rw [diskPoissonKernelCircle_def]
      have hi_norm : ‖(((ρ⁻¹ : ℝ) : ℂ) • z.1) i‖ < 1 :=
        mem_ball_zero_iff.mp (mem_polydisk_iff.mp hinv_mem i)
      exact div_nonneg (by nlinarith [norm_nonneg ((((ρ⁻¹ : ℝ) : ℂ) • z.1) i), hi_norm])
        (sq_nonneg _)
    have hker_le : polydiskPoissonKernelCircle n (((ρ⁻¹ : ℝ) : ℂ) • z.1)
        (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) ≤ ((1 : ℝ) / (1 - q₀) ^ 2) ^ n := by
      rw [polydiskPoissonKernelCircle_eq_prod_disk']
      have hterm : ∀ i : Fin n,
          diskPoissonKernelCircle ((((ρ⁻¹ : ℝ) : ℂ) • z.1) i) (ζ i) ≤
            (1 : ℝ) / (1 - q₀) ^ 2 := by
        intro i
        rw [diskPoissonKernelCircle_def]
        have hzi : ‖(((ρ⁻¹ : ℝ) : ℂ) • z.1) i‖ ≤ q₀ := by
          rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le), ← div_eq_inv_mul]
          exact div_le_div₀ (norm_nonneg z.1) (norm_le_pi_norm z.1 i) hr₀_pos hρ.1.le
        have hnum_le : 1 - ‖(((ρ⁻¹ : ℝ) : ℂ) • z.1) i‖ ^ 2 ≤ 1 := by
          linarith [sq_nonneg ‖(((ρ⁻¹ : ℝ) : ℂ) • z.1) i‖]
        have hden_ge : (1 - q₀) ^ 2 ≤ ‖(ζ i : ℂ) - (((ρ⁻¹ : ℝ) : ℂ) • z.1) i‖ ^ 2 := by
          have hrev : 1 - q₀ ≤ ‖(ζ i : ℂ) - (((ρ⁻¹ : ℝ) : ℂ) • z.1) i‖ := by
            calc 1 - q₀ ≤ ‖(ζ i : ℂ)‖ - ‖(((ρ⁻¹ : ℝ) : ℂ) • z.1) i‖ := by
                  rw [Circle.norm_coe]; linarith
              _ ≤ ‖(ζ i : ℂ) - (((ρ⁻¹ : ℝ) : ℂ) • z.1) i‖ := norm_sub_norm_le _ _
          exact pow_le_pow_left₀ h1q₀.le hrev 2
        rw [div_eq_mul_inv, one_div]
        simpa using mul_le_mul hnum_le (inv_anti₀ (sq_pos_of_pos h1q₀) hden_ge)
          (inv_nonneg.mpr (sq_nonneg _)) zero_le_one
      have hprod :
          (∏ i : Fin n, diskPoissonKernelCircle ((((ρ⁻¹ : ℝ) : ℂ) • z.1) i) (ζ i)) ≤
            ∏ _i : Fin n, ((1 : ℝ) / (1 - q₀) ^ 2) := by
        have hnn_rhs : (0 : ℝ) ≤ (1 : ℝ) / (1 - q₀) ^ 2 := by positivity
        have hnn_prod : ∀ s : Finset (Fin n),
            (∏ i ∈ s, diskPoissonKernelCircle ((((ρ⁻¹ : ℝ) : ℂ) • z.1) i) (ζ i)) ≤
              ∏ _i ∈ s, ((1 : ℝ) / (1 - q₀) ^ 2) := by
          intro s
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            exact mul_le_mul (hterm a) ih
              (Finset.prod_nonneg fun i _ ↦ hdisk_nn i) hnn_rhs
        exact hnn_prod Finset.univ
      simpa using hprod
    have hcl_mem : (ρ : ℂ) • (fun i : Fin n ↦ (ζ i : ℂ)) ∈ closedBall (0 : Fin n → ℂ) 1 := by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hρ_pos.le, Circle.norm_coe, mul_one]
      exact hρ.2.le
    dsimp only [G, M]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hker_nn]
    exact mul_le_mul hker_le ((hC _ hcl_mem).trans (le_max_left C 0))
      (norm_nonneg _) (by positivity)
  have h_lim : ∀ᵐ ζ : Fin n → Circle ∂(torusCircleMeasure n),
      Tendsto (fun ρ : ℝ ↦ G ρ ζ) (𝓝[<] 1)
        (𝓝 ((polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
          f (fun i ↦ (ζ i : ℂ)))) := by
    refine Eventually.of_forall fun ζ ↦ ?_
    have hker_tendsto : Tendsto
        (fun ρ : ℝ ↦
          (polydiskPoissonKernelCircle n (((ρ⁻¹ : ℝ) : ℂ) • z.1)
            (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ))
        (𝓝[<] 1)
        (𝓝 (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ)) := by
      let H : (Fin n → ℂ) → ℝ := fun w ↦ ∏ i : Fin n, diskPoissonKernelCircle (w i) (ζ i)
      have hH_cont : ContinuousAt H z.1 := by
        have hH_on : ContinuousOn H (ball (0 : Fin n → ℂ) 1) := by
          refine continuousOn_finsetProd Finset.univ fun i _ ↦ ?_
          have hsub : ContinuousOn (fun w : Fin n → ℂ ↦ (ζ i : ℂ) - w i)
              (ball (0 : Fin n → ℂ) 1) :=
            (continuous_const.sub (continuous_apply i)).continuousOn
          have hnum : ContinuousOn (fun w : Fin n → ℂ ↦ 1 - ‖w i‖ ^ 2)
              (ball (0 : Fin n → ℂ) 1) :=
            (continuous_const.sub ((continuous_apply i).norm.pow 2)).continuousOn
          have hdiv : ContinuousOn
              (fun w : Fin n → ℂ ↦ (1 - ‖w i‖ ^ 2) / ‖(ζ i : ℂ) - w i‖ ^ 2)
              (ball (0 : Fin n → ℂ) 1) := by
            refine hnum.div (hsub.norm.pow 2) fun w hw ↦ ?_
            refine pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun heq ↦ ?_))
            have hnorm : ‖(ζ i : ℂ)‖ = ‖w i‖ := congrArg norm heq
            rw [Circle.norm_coe] at hnorm
            linarith [mem_ball_zero_iff.mp (mem_polydisk_iff.mp hw i)]
          simpa only [diskPoissonKernelCircle_def] using hdiv
        exact hH_on.continuousAt (isOpen_ball.mem_nhds z.2)
      have harg : Tendsto (fun ρ : ℝ ↦ (((ρ⁻¹ : ℝ) : ℂ) • z.1)) (𝓝[<] 1) (𝓝 z.1) := by
        have hcont_arg : ContinuousAt (fun ρ : ℝ ↦ (((ρ⁻¹ : ℝ) : ℂ) • z.1)) 1 :=
          (Complex.continuous_ofReal.continuousAt.comp
            (continuousAt_inv₀ one_ne_zero)).smul continuousAt_const
        simpa using hcont_arg.tendsto.mono_left nhdsWithin_le_nhds
      have hcomp : Tendsto (fun ρ : ℝ ↦ (H (((ρ⁻¹ : ℝ) : ℂ) • z.1) : ℂ))
          (𝓝[<] 1) (𝓝 (H z.1 : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp (hH_cont.tendsto.comp harg)
      have hlim_eq : (H z.1 : ℂ) =
          (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) := by
        simp only [H, polydiskPoissonKernelCircle_eq_prod_disk']
      rw [hlim_eq] at hcomp
      exact hcomp.congr fun ρ ↦ by
        simp only [H, polydiskPoissonKernelCircle_eq_prod_disk']
    have hf_tendsto : Tendsto (fun ρ : ℝ ↦ f ((ρ : ℂ) • (fun i ↦ (ζ i : ℂ))))
        (𝓝[<] 1) (𝓝 (f (fun i ↦ (ζ i : ℂ)))) := by
      have hζ_mem : (fun i : Fin n ↦ (ζ i : ℂ)) ∈ ball (0 : Fin n → ℂ) (1 + ε) := by
        refine hcl_sub ?_
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        rw [Circle.norm_coe]
      have hf_at : ContinuousAt f (fun i ↦ (ζ i : ℂ)) :=
        hf.continuousOn.continuousAt (isOpen_ball.mem_nhds hζ_mem)
      have harg : Tendsto (fun ρ : ℝ ↦ (ρ : ℂ) • (fun i ↦ (ζ i : ℂ)))
          (𝓝[<] 1) (𝓝 (fun i ↦ (ζ i : ℂ))) := by
        have hcont_arg : ContinuousAt (fun ρ : ℝ ↦ (ρ : ℂ) • (fun i ↦ (ζ i : ℂ))) 1 :=
          (Complex.continuous_ofReal.continuousAt).smul continuousAt_const
        simpa using hcont_arg.tendsto.mono_left nhdsWithin_le_nhds
      exact hf_at.tendsto.comp harg
    exact hker_tendsto.mul hf_tendsto
  have hint_lim : Tendsto
      (fun ρ : ℝ ↦ ∫ ζ : Fin n → Circle, G ρ ζ ∂(torusCircleMeasure n))
      (𝓝[<] 1)
      (𝓝 (∫ ζ : Fin n → Circle,
        (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
          f (fun i ↦ (ζ i : ℂ))
        ∂(torusCircleMeasure n))) :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (F := G) (bound := fun _ ↦ M) h_meas h_bound (integrable_const M) h_lim
  have hconst_lim : Tendsto
      (fun ρ : ℝ ↦ ∫ ζ : Fin n → Circle, G ρ ζ ∂(torusCircleMeasure n))
      (𝓝[<] 1) (𝓝 (f z.1)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hr₀_lt] with ρ hρ
    have hrad := polydisk_hInfty_radial_dilation_integral F z (hr₀_gt.trans hρ.1) hρ.2
    have hFz : F.1 z = f z.1 := HInftyAlg.of_apply _ _ _ z
    rw [hFz] at hrad
    refine hrad.trans (integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_))
    dsimp only [G]
    rw [HInftyAlg.of_apply]
  exact tendsto_nhds_unique hconst_lim hint_lim

/-- **Polydisk Lemma 1 (`AnalyticOnNhd` form)**: if $\varepsilon > 0$ and
$f : \mathbb{C}^n \to \mathbb{C}$ is complex-analytic on the open polydisk $D(0, 1 +
\varepsilon)^n$,
then for every $z \in \mathbb{D}^n$,
$f(z) = \int_{\mathbb{T}^n} P_z(\zeta) f(\zeta)\,d\sigma_n(\zeta)$. -/
theorem polydisk_holomorphic_poissonIntegral_of_analyticOnNhd_ball_one_add {n : ℕ}
    {ε : ℝ} (hε : 0 < ε) {f : (Fin n → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : Fin n → ℂ) (1 + ε)))
    (z : ball (0 : Fin n → ℂ) 1) :
    f z.1 =
      ∫ ζ : Fin n → Circle,
        (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
          f (fun i ↦ (ζ i : ℂ))
        ∂(torusCircleMeasure n) :=
  polydisk_holomorphic_poissonIntegral_of_differentiableOn_ball_one_add hε hf.differentiableOn z

private lemma integral_diskPoissonKernelCircle_mul_coe (w : ball (0 : ℂ) 1) :
    (∫ η : Circle, (diskPoissonKernelCircle w.1 η : ℂ) * (η : ℂ) ∂(uniformSphereMeasure ℂ)) =
      w.1 := by
  let r : ℝ := ‖w.1‖
  let σ : ℝ := Complex.arg w.1
  have hr0 : 0 ≤ r := norm_nonneg w.1
  have hr1 : r < 1 := mem_ball_zero_iff.mp w.2
  have hw : (r : ℂ) * exp ((σ : ℂ) * I) = w.1 := norm_mul_exp_arg_mul_I w.1
  have hform := holomorphic_poissonIntegral_of_differentiableOn_ball_one_add zero_lt_one
    (f := id) differentiable_id.differentiableOn hr0 hr1 σ
  dsimp only [id_eq] at hform
  rw [integral_uniformSphereMeasure_eq_intervalIntegral_complex]
  conv_lhs =>
    arg 2; arg 1; ext t
    rw [← hw, Circle.coe_exp, diskPoissonKernelCircle_exp_eq_unitDiskPoissonKernel r σ t, mul_comm]
  exact hform.symm.trans hw

private lemma integral_diskPoissonKernelCircle_coe (w : ball (0 : ℂ) 1) :
    (∫ η : Circle, (diskPoissonKernelCircle w.1 η : ℂ) ∂(uniformSphereMeasure ℂ)) = 1 := by
  have hw : (‖w.1‖ : ℂ) * exp ((Complex.arg w.1 : ℂ) * I) = w.1 := norm_mul_exp_arg_mul_I w.1
  have hform := holomorphic_poissonIntegral_of_differentiableOn_ball_one_add zero_lt_one
    (f := fun _ : ℂ ↦ (1 : ℂ)) (differentiableOn_const 1)
    (norm_nonneg w.1) (mem_ball_zero_iff.mp w.2) (Complex.arg w.1)
  rw [integral_uniformSphereMeasure_eq_intervalIntegral_complex]
  conv_lhs =>
    arg 2; arg 1; ext t
    rw [← hw, diskPoissonKernelCircle_exp_eq_unitDiskPoissonKernel, ← one_mul
      (unitDiskPoissonKernel ‖w.1‖ (Complex.arg w.1 - t) : ℂ)]
  exact hform.symm

/-- Explicit boundary value of the $j$-th coordinate function
$z \mapsto z_j \in H^\infty(\mathbb{D}^n)$ under `hInftyPolydiskBoundaryHom n`: it equals the
$L^\infty(\mathbb{T}^n)$ class of the continuous coordinate projection $\zeta \mapsto \zeta_j$. -/
theorem hInftyPolydiskBoundaryHom_coord (n : ℕ) (j : Fin n) :
    hInftyPolydiskBoundaryHom n (HInftyAlg.coord isBounded_ball j) =
      ContinuousMap.toLp ∞ (torusCircleMeasure n) ℂ
        ⟨fun ζ : Fin n → Circle ↦ (ζ j : ℂ),
          continuous_subtype_val.comp (continuous_apply j)⟩ := by
  let coordCont : C(Fin n → Circle, ℂ) :=
    ⟨fun ζ : Fin n → Circle ↦ (ζ j : ℂ), continuous_subtype_val.comp (continuous_apply j)⟩
  let G : Lp ℂ ∞ (torusCircleMeasure n) :=
    ContinuousMap.toLp ∞ (torusCircleMeasure n) ℂ coordCont
  change hInftyPolydiskBoundaryHom n (HInftyAlg.coord isBounded_ball j) = G
  refine eq_of_integral_polydiskPoissonKernelCircle_mul_eq fun z ↦ ?_
  rw [integral_polydiskPoissonKernelCircle_mul_hInftyPolydiskBoundaryHom,
    HInftyAlg.coord_apply]
  have hae : (fun ζ : Fin n → Circle ↦
      (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) * G ζ)
      =ᵐ[torusCircleMeasure n]
      fun ζ : Fin n → Circle ↦
        ∏ i : Fin n,
          (if i = j then (diskPoissonKernelCircle (z.1 i) (ζ i) : ℂ) * (ζ i : ℂ)
          else (diskPoissonKernelCircle (z.1 i) (ζ i) : ℂ)) := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) (torusCircleMeasure n) coordCont]
      with ζ hζ
    have hζ' : G ζ = (ζ j : ℂ) := hζ
    rw [hζ', polydiskPoissonKernelCircle_eq_prod_disk', Complex.ofReal_prod]
    symm
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ (diskPoissonKernelCircle (z.1 i) (ζ i) : ℂ))
        (Finset.mem_univ j)]
    simp only [↓reduceIte]
    have hrest :
        (∏ x ∈ Finset.univ.erase j,
            if x = j then (diskPoissonKernelCircle (z.1 x) (ζ x) : ℂ) * (ζ x : ℂ)
            else (diskPoissonKernelCircle (z.1 x) (ζ x) : ℂ)) =
          ∏ x ∈ Finset.univ.erase j, (diskPoissonKernelCircle (z.1 x) (ζ x) : ℂ) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp only [(Finset.mem_erase.mp hi).1, ↓reduceIte]
    rw [hrest]
    ring
  rw [integral_congr_ae hae, torusCircleMeasure_def]
  have hprod_int :
      (∫ x : Fin n → Circle,
          ∏ i : Fin n,
            (if i = j then (diskPoissonKernelCircle (z.1 i) (x i) : ℂ) * (x i : ℂ)
            else (diskPoissonKernelCircle (z.1 i) (x i) : ℂ))
          ∂(Measure.pi fun _ : Fin n ↦ (uniformSphereMeasure ℂ : Measure Circle))) =
        ∏ i : Fin n,
          ∫ η : Circle,
            (if i = j then (diskPoissonKernelCircle (z.1 i) η : ℂ) * (η : ℂ)
            else (diskPoissonKernelCircle (z.1 i) η : ℂ))
          ∂(uniformSphereMeasure ℂ) :=
    @MeasureTheory.integral_fintype_prod_eq_prod ℂ (Fin n) _ _
      (fun _ : Fin n ↦ Circle)
      (fun i (η : Circle) ↦
        if i = j then (diskPoissonKernelCircle (z.1 i) η : ℂ) * (η : ℂ)
        else (diskPoissonKernelCircle (z.1 i) η : ℂ))
      _
      (fun _ : Fin n ↦ (uniformSphereMeasure ℂ : Measure Circle))
      (fun _ ↦ (inferInstance : SigmaFinite (uniformSphereMeasure ℂ)))
  refine Eq.trans ?_ hprod_int.symm
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [↓reduceIte]
  have h1 :
      (∫ η : Circle, (diskPoissonKernelCircle (z.1 j) η : ℂ) * (η : ℂ)
          ∂(uniformSphereMeasure ℂ)) = z.1 j :=
    integral_diskPoissonKernelCircle_mul_coe ⟨z.1 j, mem_polydisk_iff.mp z.2 j⟩
  have h2 :
      (∏ x ∈ Finset.univ.erase j,
          ∫ η : Circle,
            (if x = j then (diskPoissonKernelCircle (z.1 x) η : ℂ) * (η : ℂ)
            else (diskPoissonKernelCircle (z.1 x) η : ℂ))
            ∂(uniformSphereMeasure ℂ)) = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    simp only [(Finset.mem_erase.mp hi).1, ↓reduceIte]
    exact integral_diskPoissonKernelCircle_coe ⟨z.1 i, mem_polydisk_iff.mp z.2 i⟩
  rw [h1, h2, mul_one]

/-- Non-vacuity witness on the bidisk $\mathbb{D}^2$: `hInftyPolydiskBoundaryHom 2` maps the two
coordinate functions $z_0, z_1 \in H^\infty(\mathbb{D}^2)$ to the corresponding coordinate
projections in $L^\infty(\mathbb{T}^2)$ of norm $1$, and separates them. -/
theorem polydiskBoundaryHom_two_witness :
    hInftyPolydiskBoundaryHom 2 (HInftyAlg.coord isBounded_ball 0) =
        ContinuousMap.toLp ∞ (torusCircleMeasure 2) ℂ
          ⟨fun ζ : Fin 2 → Circle ↦ (ζ 0 : ℂ),
            continuous_subtype_val.comp (continuous_apply 0)⟩ ∧
      hInftyPolydiskBoundaryHom 2 (HInftyAlg.coord isBounded_ball 1) =
        ContinuousMap.toLp ∞ (torusCircleMeasure 2) ℂ
          ⟨fun ζ : Fin 2 → Circle ↦ (ζ 1 : ℂ),
            continuous_subtype_val.comp (continuous_apply 1)⟩ ∧
      ‖hInftyPolydiskBoundaryHom 2 (HInftyAlg.coord isBounded_ball 0)‖ = 1 ∧
      hInftyPolydiskBoundaryHom 2 (HInftyAlg.coord isBounded_ball 0) ≠
        hInftyPolydiskBoundaryHom 2 (HInftyAlg.coord isBounded_ball 1) := by
  refine ⟨hInftyPolydiskBoundaryHom_coord 2 0, hInftyPolydiskBoundaryHom_coord 2 1, ?_, ?_⟩
  · rw [norm_hInftyPolydiskBoundaryHom]
    refine le_antisymm ?_ ?_
    · refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun z ↦ ?_
      have hz0 := HInftyAlg.coord_apply (G := ball (0 : Fin 2 → ℂ) 1) isBounded_ball 0 z
      change ‖(HInftyAlg.coord (G := ball (0 : Fin 2 → ℂ) 1) isBounded_ball 0).1 z‖ ≤ 1
      rw [hz0]
      exact (norm_le_pi_norm z.1 0).trans (mem_ball_zero_iff.mp z.2).le
    · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      let r : ℝ := max (1 - ε / 2) 0
      have hr0 : 0 ≤ r := le_max_right _ _
      have hr1 : r < 1 := max_lt (by linarith) zero_lt_one
      let z : ball (0 : Fin 2 → ℂ) 1 := ⟨fun _ ↦ (r : ℂ), by
        rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]
        intro _
        rw [norm_real, Real.norm_of_nonneg hr0]
        exact hr1⟩
      have hle : r ≤ ‖HInftyAlg.coord (G := ball (0 : Fin 2 → ℂ) 1) isBounded_ball 0‖ := by
        have hcoe := BoundedContinuousFunction.norm_coe_le_norm
          (HInftyAlg.coord (G := ball (0 : Fin 2 → ℂ) 1) isBounded_ball 0).1 z
        have hz0 := HInftyAlg.coord_apply (G := ball (0 : Fin 2 → ℂ) 1) isBounded_ball 0 z
        change ‖(HInftyAlg.coord (G := ball (0 : Fin 2 → ℂ) 1) isBounded_ball 0).1 z‖ ≤ _ at hcoe
        rw [hz0] at hcoe
        simpa [z, norm_real, Real.norm_of_nonneg hr0] using hcoe
      have h1e : 1 - ε / 2 ≤ r := le_max_left (1 - ε / 2) 0
      linarith
  · intro heq
    have hcoord := injective_hInftyPolydiskBoundaryHom 2 heq
    let z : ball (0 : Fin 2 → ℂ) 1 :=
      ⟨fun i : Fin 2 ↦ if i = 0 then (1 / 2 : ℂ) else 0, by
        rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]
        intro i
        fin_cases i <;> norm_num⟩
    have hval := congrArg (fun f : HInftyAlg (ball (0 : Fin 2 → ℂ) 1) ↦ f.1 z) hcoord
    change (HInftyAlg.coord (G := ball (0 : Fin 2 → ℂ) 1) isBounded_ball 0).1 z =
      (HInftyAlg.coord (G := ball (0 : Fin 2 → ℂ) 1) isBounded_ball 1).1 z at hval
    rw [HInftyAlg.coord_apply, HInftyAlg.coord_apply] at hval
    simp [z] at hval

end Papers.arxiv_2511_16489
