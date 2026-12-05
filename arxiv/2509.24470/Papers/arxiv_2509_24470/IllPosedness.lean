module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Duc Trong, Bui Thanh Duy, Nguyen Dang
   Minh, "A Source Identification Problem for the Bi-Parabolic Equation Containing a
   Poly-harmonic Operator", arXiv:2509.24470 (arXiv:2509.24470v1),
   https://arxiv.org/abs/2509.24470, DOI: https://doi.org/10.1016/j.bulsci.2025.103736.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24470.PolyharmonicOp
public import Papers.arxiv_2509_24470.ErrorDecomposition
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Bi-Parabolic PDE Reduction and Hadamard Ill-Posedness

Formalizes `𝔄² = (-Δ)^{2σ}` on `D(𝔄²) ⊆ L²(ℝ^d)`, the strong `L²`-valued bi-parabolic problem
`u_{tt} + 2 𝔄 u_t + 𝔄² u = ψ(t) f`, its Duhamel trajectory and reduction to `𝐊_ψ f = h`, and
Hadamard ill-posedness under standard Lean axioms for `arXiv:2509.24470v1`.

## Source correspondence
`DDT-source_bulletin-Duy-04-09-20h30.tex` (`arXiv:2509.24470v1`):
* Bi-parabolic problem `\label{P1}`–`\label{in-final con}` and reduction `\label{exact-solution}` /
  `\label{1exact-solution}`: Section 1 (80–113), Section 2 (160–176), Section 3 (423–430).
* Hadamard instability and `\label{ill-posed}` parts (a), (b), (c): Section 2 (177–420).
-/

public section
noncomputable section
namespace Papers.arxiv_2509_24470
open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology ComplexInnerProductSpace
local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "L2(" d ")" => Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))
local notation "ℱ[" d "]" => unitaryFourier d
local notation "ℱ⁻¹[" d "]" => unitaryFourierInv d

/-! ### 1. Iterated poly-harmonic domain and operator `𝔄²` -/
private lemma norm_rpow_two_mul_mul_self {d : ℕ} (σ : ℝ) (z : E(d)) :
    (‖z‖ ^ (2 * σ)) * (‖z‖ ^ (2 * σ)) = ‖z‖ ^ (4 * σ) := by
  rcases eq_or_ne σ 0 with rfl | hσ; · simp
  rcases eq_or_ne z 0 with rfl | hz
  · rw [norm_zero, Real.zero_rpow (mul_ne_zero two_ne_zero hσ), zero_mul,
      Real.zero_rpow (mul_ne_zero (by norm_num) hσ)]
  · rw [← Real.rpow_add (norm_pos_iff.mpr hz)]; congr 1; ring
private lemma memLp_realMul_of_bound {d : ℕ} {a : E(d) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (ha_m : AEStronglyMeasurable (fun z ↦ (a z : ℂ)) volume) (ha_b : ∀ z, |a z| ≤ C)
    {g : E(d) → ℂ} (hg : MemLp g 2 volume) : MemLp (fun z ↦ (a z : ℂ) * g z) 2 volume := by
  refine (hg.const_mul (C : ℂ)).of_le (ha_m.mul hg.aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg hC]; exact mul_le_mul_of_nonneg_right (ha_b z) (norm_nonneg _)
private lemma mem_fracLaplacianDom_of_ae_mul {d : ℕ} {α : ℝ} {w f : L2(d)} {a : E(d) → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (ha_m : AEStronglyMeasurable (fun z ↦ (a z : ℂ)) volume) (ha_b : ∀ z, |a z| ≤ C)
    (hf : f ∈ fracLaplacianDom d α) (hw : ⇑(ℱ[d] w) =ᵐ[volume] fun z ↦ (a z : ℂ) * ⇑(ℱ[d] f) z) :
    w ∈ fracLaplacianDom d α := by
  rw [mem_fracLaplacianDom_iff] at hf ⊢; refine (memLp_realMul_of_bound hC ha_m ha_b hf).ae_eq ?_
  filter_upwards [hw] with z hz; rw [hz, Complex.real_smul, Complex.real_smul]; ring

/-- Domain `D(𝔄²) ⊆ L²(ℝ^d; ℂ)` of the iterated poly-harmonic operator `𝔄² = (-Δ)^{2σ}`. -/
def fracBiLaplacianDom (d : ℕ) (σ : ℝ) : Submodule ℂ L2(d) := fracLaplacianDom d (2 * σ)

/-- Definitional characterization of membership in `fracBiLaplacianDom`. -/
theorem mem_fracBiLaplacianDom_iff (d : ℕ) (σ : ℝ) (u : L2(d)) : u ∈ fracBiLaplacianDom d σ ↔
    MemLp (fun z ↦ (‖z‖ ^ (4 * σ) : ℝ) • (ℱ[d] u : E(d) → ℂ) z) 2 volume := by
  rw [fracBiLaplacianDom, mem_fracLaplacianDom_iff, show 2 * (2 * σ) = 4 * σ by ring]

/-- Every `u ∈ D(𝔄²)` lies in `D(𝔄)`. -/
theorem mem_fracLaplacianDom_of_mem_fracBiLaplacianDom {d : ℕ} {σ : ℝ} {u : L2(d)}
    (hu : u ∈ fracBiLaplacianDom d σ) : u ∈ fracLaplacianDom d σ := by
  rw [mem_fracBiLaplacianDom_iff] at hu; rw [mem_fracLaplacianDom_iff]
  refine ((Lp.memLp (ℱ[d] u)).add hu).of_le ((continuous_norm.measurable.pow_const
    (2 * σ)).aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)) (ae_of_all _ fun z ↦ ?_)
  have hle : ‖z‖ ^ (2 * σ) ≤ 1 + ‖z‖ ^ (4 * σ) := by
    rw [← norm_rpow_two_mul_mul_self σ z]; nlinarith [sq_nonneg (‖z‖ ^ (2 * σ) - 1 / 2)]
  rw [Pi.add_apply, show (ℱ[d] u : E(d) → ℂ) z + (‖z‖ ^ (4 * σ) : ℝ) • (ℱ[d] u : E(d) → ℂ) z =
      (1 + ‖z‖ ^ (4 * σ) : ℝ) • (ℱ[d] u : E(d) → ℂ) z by rw [add_smul, one_smul], norm_smul,
    norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _),
    Real.norm_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

/-- If `u ∈ D(𝔄²)`, then `𝔄 u` lies in `D(𝔄)`. -/
theorem fracLaplacian_mem_fracLaplacianDom_of_mem_fracBiLaplacianDom {d : ℕ} {σ : ℝ} {u : L2(d)}
    (hu : u ∈ fracBiLaplacianDom d σ) : fracLaplacian d σ u
      (mem_fracLaplacianDom_of_mem_fracBiLaplacianDom hu) ∈ fracLaplacianDom d σ := by
  rw [mem_fracLaplacianDom_iff]; refine ((mem_fracBiLaplacianDom_iff d σ u).mp hu).ae_eq ?_
  filter_upwards [unitaryFourier_fracLaplacian d σ u
    (mem_fracLaplacianDom_of_mem_fracBiLaplacianDom hu)] with z hz
  rw [hz, smul_smul, norm_rpow_two_mul_mul_self]

/-- Characterization of `D(𝔄²)` as `{u ∈ D(𝔄) | 𝔄 u ∈ D(𝔄)}`. -/
theorem mem_fracBiLaplacianDom_iff_exists (d : ℕ) (σ : ℝ) (u : L2(d)) : u ∈ fracBiLaplacianDom d σ ↔
    ∃ hu : u ∈ fracLaplacianDom d σ, fracLaplacian d σ u hu ∈ fracLaplacianDom d σ := by
  refine ⟨fun hu ↦ ⟨mem_fracLaplacianDom_of_mem_fracBiLaplacianDom hu,
    fracLaplacian_mem_fracLaplacianDom_of_mem_fracBiLaplacianDom hu⟩, fun ⟨hu1, hu2⟩ ↦ ?_⟩
  rw [mem_fracLaplacianDom_iff] at hu2; rw [mem_fracBiLaplacianDom_iff]; refine hu2.ae_eq ?_
  filter_upwards [unitaryFourier_fracLaplacian d σ u hu1] with z hz
  rw [hz, smul_smul, norm_rpow_two_mul_mul_self]

/-- For `σ ≥ 0`, `D(𝔄²)` coincides with `H^{4σ}(ℝ^d)`. -/
theorem mem_fracBiLaplacianDom_iff_memSobolevHs {d : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) (u : L2(d)) :
    u ∈ fracBiLaplacianDom d σ ↔ MemSobolevHs d (4 * σ) u := by
  rw [fracBiLaplacianDom, mem_fracLaplacianDom_iff_memSobolevHs (mul_nonneg zero_le_two hσ),
    show 2 * (2 * σ) = 4 * σ by ring]

/-- The iterated poly-harmonic operator `𝔄² u = 𝔄(𝔄 u)` on `D(𝔄²) ⊆ L²(ℝ^d; ℂ)`. -/
def fracBiLaplacian (d : ℕ) (σ : ℝ) (u : L2(d)) (hu : u ∈ fracBiLaplacianDom d σ) : L2(d) :=
  fracLaplacian d σ (fracLaplacian d σ u (mem_fracLaplacianDom_of_mem_fracBiLaplacianDom hu))
    (fracLaplacian_mem_fracLaplacianDom_of_mem_fracBiLaplacianDom hu)

/-- Definitional expansion of `fracBiLaplacian` as `𝔄(𝔄 u)`. -/
theorem fracBiLaplacian_def (d : ℕ) (σ : ℝ) (u : L2(d)) (hu : u ∈ fracBiLaplacianDom d σ) :
    fracBiLaplacian d σ u hu = fracLaplacian d σ
      (fracLaplacian d σ u (mem_fracLaplacianDom_of_mem_fracBiLaplacianDom hu))
      (fracLaplacian_mem_fracLaplacianDom_of_mem_fracBiLaplacianDom hu) := by rw [fracBiLaplacian]

/-- Fourier-side symbol of `fracBiLaplacian`: `ℱ(𝔄² u)(z) = ‖z‖^{4σ} ℱ u(z)` a.e. -/
theorem unitaryFourier_fracBiLaplacian (d : ℕ) (σ : ℝ) (u : L2(d))
    (hu : u ∈ fracBiLaplacianDom d σ) : ⇑(ℱ[d] (fracBiLaplacian d σ u hu)) =ᵐ[volume]
      fun z ↦ (‖z‖ ^ (4 * σ) : ℝ) • (ℱ[d] u : E(d) → ℂ) z := by
  rw [fracBiLaplacian_def]; filter_upwards [unitaryFourier_fracLaplacian d σ _
      (fracLaplacian_mem_fracLaplacianDom_of_mem_fracBiLaplacianDom hu),
    unitaryFourier_fracLaplacian d σ u (mem_fracLaplacianDom_of_mem_fracBiLaplacianDom hu)]
    with z h1 h2; rw [h1, h2, smul_smul, norm_rpow_two_mul_mul_self]
private lemma unitaryFourier_pdeResidual {d : ℕ} {σ : ℝ} (c : ℂ) (f ut ut' : L2(d))
    (hu2 : ut ∈ fracBiLaplacianDom d σ) (hu1 : ut' ∈ fracLaplacianDom d σ) :
    ⇑(ℱ[d] (c • f - fracBiLaplacian d σ ut hu2 - (2 : ℂ) • fracLaplacian d σ ut' hu1)) =ᵐ[volume]
      fun z ↦ c * ⇑(ℱ[d] f) z - (((‖z‖ ^ (2 * σ)) ^ 2 : ℝ) : ℂ) * ⇑(ℱ[d] ut) z -
        (2 : ℂ) * ((‖z‖ ^ (2 * σ) : ℝ) : ℂ) * ⇑(ℱ[d] ut') z := by
  rw [map_sub, map_sub, map_smul, map_smul]
  let q1 := c • ℱ[d] f; let q2 := ℱ[d] (fracBiLaplacian d σ ut hu2)
  let q3 := (2 : ℂ) • ℱ[d] (fracLaplacian d σ ut' hu1)
  filter_upwards [Lp.coeFn_sub (q1 - q2) q3, Lp.coeFn_sub q1 q2, Lp.coeFn_smul c (ℱ[d] f),
    Lp.coeFn_smul (2 : ℂ) (ℱ[d] (fracLaplacian d σ ut' hu1)), unitaryFourier_fracBiLaplacian d σ ut
    hu2, unitaryFourier_fracLaplacian d σ ut' hu1] with z hs1 hs2 hm1 hm2 hf2 hf1
  dsimp only [q1, q2, q3] at hs1 hs2; rw [hs1, Pi.sub_apply, hs2, Pi.sub_apply, hm1, Pi.smul_apply,
    hm2, Pi.smul_apply, hf2, hf1, Complex.real_smul, Complex.real_smul, smul_eq_mul, smul_eq_mul,
    ← norm_rpow_two_mul_mul_self, ← sq]; push_cast; ring

/-! ### 2. Duhamel trajectory and strong bi-parabolic PDE reduction -/

/-- Time-parametrized Duhamel trajectory `u(t) = ℱ⁻¹(H_{ψ,t}(‖z‖^{2σ}) ℱ f)` in `L²(ℝ^d; ℂ)`. -/
def duhamelCurve (d : ℕ) (σ : ℝ) (ψ : ℝ → ℝ) (f : L2(d)) (t : ℝ) : L2(d) := forwardOp d σ t ψ f

/-- Definitional expansion of `duhamelCurve`. -/
theorem duhamelCurve_def (d : ℕ) (σ : ℝ) (ψ : ℝ → ℝ) (f : L2(d)) (t : ℝ) :
    duhamelCurve d σ ψ f t = forwardOp d σ t ψ f := by rw [duhamelCurve]

/-- Initial condition `duhamelCurve d σ ψ f 0 = 0`. -/
@[simp] theorem duhamelCurve_zero (d : ℕ) (σ : ℝ) (ψ : ℝ → ℝ) (f : L2(d)) :
    duhamelCurve d σ ψ f 0 = 0 := (ℱ[d]).injective <| Lp.ext <| by
  rw [duhamelCurve_def, map_zero]
  filter_upwards [unitaryFourier_forwardOp d σ 0 ψ f, Lp.coeFn_zero ℂ 2 (volume : Measure E(d))]
    with z hz h0; rw [hz, h0]; simp [biParabolicKernel_def]

/-- Evaluation of `duhamelCurve` at the final time `T` recovers `forwardOp d σ T ψ f`. -/
theorem duhamelCurve_at_final (d : ℕ) (σ T : ℝ) (ψ : ℝ → ℝ) (f : L2(d)) :
    duhamelCurve d σ ψ f T = forwardOp d σ T ψ f := by rw [duhamelCurve_def]

/-- Fourier-side formula for `duhamelCurve` at time `t`. -/
theorem unitaryFourier_duhamelCurve (d : ℕ) (σ : ℝ) (ψ : ℝ → ℝ) (f : L2(d)) (t : ℝ) :
    ⇑(ℱ[d] (duhamelCurve d σ ψ f t)) =ᵐ[volume]
      fun z ↦ (biParabolicKernel t ψ (‖z‖ ^ (2 * σ)) : ℂ) * (ℱ[d] f : E(d) → ℂ) z :=
  duhamelCurve_def d σ ψ f t ▸ unitaryFourier_forwardOp d σ t ψ f

/-- Strong `L²`-valued bi-parabolic PDE solution predicate on `[0, T]`. -/
def IsBiParabolicSolution (d : ℕ) (σ T : ℝ) (ψ : ℝ → ℝ) (f h : L2(d)) (u : ℝ → L2(d)) : Prop :=
  ContinuousOn u (Set.Icc 0 T) ∧ u 0 = 0 ∧ u T = h ∧ ∃ u' : ℝ → L2(d),
    ContinuousOn u' (Set.Icc 0 T) ∧ u' 0 = 0 ∧
    (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt u (u' t) (Set.Icc 0 T) t) ∧ ∀ t ∈ Set.Ioo 0 T,
      ∃ (hu2 : u t ∈ fracBiLaplacianDom d σ) (hu1 : u' t ∈ fracLaplacianDom d σ) (u'' : L2(d)),
        HasDerivAt u' u'' t ∧ u'' + (2 : ℂ) • fracLaplacian d σ (u' t) hu1 +
          fracBiLaplacian d σ (u t) hu2 = (ψ t : ℂ) • f

/-- Definitional unfolding of `IsBiParabolicSolution`. -/
theorem isBiParabolicSolution_iff (d : ℕ) (σ T : ℝ) (ψ : ℝ → ℝ) (f h : L2(d)) (u : ℝ → L2(d)) :
    IsBiParabolicSolution d σ T ψ f h u ↔ ContinuousOn u (Set.Icc 0 T) ∧ u 0 = 0 ∧ u T = h ∧
      ∃ u' : ℝ → L2(d), ContinuousOn u' (Set.Icc 0 T) ∧ u' 0 = 0 ∧
        (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt u (u' t) (Set.Icc 0 T) t) ∧ ∀ t ∈ Set.Ioo 0 T,
          ∃ (hu2 : u t ∈ fracBiLaplacianDom d σ) (hu1 : u' t ∈ fracLaplacianDom d σ) (u'' : L2(d)),
            HasDerivAt u' u'' t ∧ u'' + (2 : ℂ) • fracLaplacian d σ (u' t) hu1 +
              fracBiLaplacian d σ (u t) hu2 = (ψ t : ℂ) • f := Iff.rfl
private lemma hasDerivWithinAt_of_unitaryFourier_ae {d : ℕ} {T : ℝ} {U U' : ℝ → L2(d)}
    {Φ Φ' : ℝ → E(d) → ℂ} {B : E(d) → ℝ} (hB : MemLp B 2 volume) (hB_nn : ∀ z, 0 ≤ B z)
    (hU : ∀ t ∈ Set.Icc 0 T, ⇑(ℱ[d] (U t)) =ᵐ[volume] Φ t)
    (hU' : ∀ t ∈ Set.Icc 0 T, ⇑(ℱ[d] (U' t)) =ᵐ[volume] Φ' t) (hderiv : ∀ᵐ z ∂volume,
      ∀ r ∈ Set.Icc 0 T, HasDerivWithinAt (fun s ↦ Φ s z) (Φ' r z) (Set.Icc 0 T) r ∧
        ‖Φ' r z‖ ≤ B z) : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt U (U' t) (Set.Icc 0 T) t :=
  fun t ht ↦ by
    rw [hasDerivWithinAt_iff_tendsto_slope]; refine tendsto_iff_seq_tendsto.mpr fun sSeq hsSeq ↦ ?_
    have hev : ∀ᶠ n in atTop, sSeq n ∈ Set.Icc 0 T \ {t} := hsSeq.eventually self_mem_nhdsWithin
    have hae_s : ∀ᵐ z ∂volume, ∀ n : ℕ, sSeq n ∈ Set.Icc 0 T \ {t} →
        (ℱ[d] (slope U t (sSeq n)) : E(d) → ℂ) z = slope (fun s ↦ Φ s z) t (sSeq n) :=
      ae_all_iff.mpr fun n ↦ by
        by_cases hm : sSeq n ∈ Set.Icc 0 T \ {t}
        · let c : ℂ := ((sSeq n - t)⁻¹ : ℝ)
          rw [show ℱ[d] (slope U t (sSeq n)) = c • (ℱ[d] (U (sSeq n)) - ℱ[d] (U t)) by
            rw [slope_def_module, ← algebraMap_smul ℂ ((sSeq n - t)⁻¹ : ℝ), map_smul, map_sub]; rfl]
          filter_upwards [Lp.coeFn_smul c (ℱ[d] (U (sSeq n)) - ℱ[d] (U t)),
            Lp.coeFn_sub (ℱ[d] (U (sSeq n))) (ℱ[d] (U t)), hU (sSeq n) hm.1, hU t ht] with z h1 h2
            h3 h4 _; rw [h1, Pi.smul_apply, h2, Pi.sub_apply, h3, h4, slope_def_module]
          exact (Complex.coe_smul _ _).symm
        · exact ae_of_all _ fun _ hc ↦ (hm hc).elim
    suffices hconv : Tendsto (fun n ↦ ℱ[d] (slope U t (sSeq n))) atTop (𝓝 (ℱ[d] (U' t))) by
      simpa only [Function.comp_def, unitaryFourierInv_unitaryFourier] using
        ((ℱ⁻¹[d]).continuous.tendsto _).comp hconv
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto ENNReal.ofNat_ne_top
      (Eventually.of_forall fun _ ↦ Lp.aestronglyMeasurable _) hB (C := 2) (hev.mono fun n hn ↦ ?_)
      (by filter_upwards [hae_s, hU' t ht, hderiv] with z hsz hUtz hdz; rw [hUtz]
          exact ((hasDerivWithinAt_iff_tendsto_slope.mp (hdz t ht).1).comp hsSeq).congr'
            (hev.mono fun n hn ↦ (hsz n hn).symm))
    filter_upwards [hae_s, hU' t ht, hderiv] with z hsz hUtz hdz
    have hmvt := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr ↦ (hdz r hr).1) (fun r hr ↦ (hdz r hr).2) ht hn.1
    have hne : ‖sSeq n - t‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn.2)
    have hsl : ‖slope (fun s ↦ Φ s z) t (sSeq n)‖ ≤ B z := by
      rw [slope_def_module, norm_smul, Real.norm_eq_abs, abs_inv, ← Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr (norm_nonneg _))).trans_eq
        (by field_simp [hne])
    rw [hsz n hn, hUtz, ENNReal.coe_ofNat]
    simpa only [← ofReal_norm, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat] using
      ENNReal.ofReal_le_ofReal (show ‖slope (fun s ↦ Φ s z) t (sSeq n) - Φ' t z‖ ≤ 2 * ‖B z‖ by
        rw [Real.norm_of_nonneg (hB_nn z)]
        linarith [norm_sub_le (slope (fun s ↦ Φ s z) t (sSeq n)) (Φ' t z), (hdz t ht).2])
private abbrev IsFreqCut {d : ℕ} (σ : ℝ) (n : ℕ) (w : L2(d)) : Prop :=
  ∀ᵐ z ∂volume, ¬ (‖z‖ ^ (2 * σ) ≤ n) → (w : E(d) → ℂ) z = 0
private def fwdPsiA (T t ν : ℝ) : ℝ := (1 + (T - t) * ν) * Real.exp (-(T - t) * ν)
private def fwdPsiA' (T t ν : ℝ) : ℝ := (T - t) * ν ^ 2 * Real.exp (-(T - t) * ν)
private def fwdPsiB (T t ν : ℝ) : ℝ := (T - t) * Real.exp (-(T - t) * ν)
private def fwdPsiB' (T t ν : ℝ) : ℝ := (-1 + (T - t) * ν) * Real.exp (-(T - t) * ν)
private lemma forward_fubini_eq {d : ℕ} {σ T : ℝ} (hT : 0 < T) {ψ : ℝ → ℝ}
    (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume) (w f : L2(d)) :
    (∫ t in (0 : ℝ)..T, ∫ z : E(d), (fwdPsiB T t (‖z‖ ^ (2 * σ)) : ℂ) *
      ((ψ t : ℂ) * (starRingEnd ℂ ((w : E(d) → ℂ) z) * (ℱ[d] f : E(d) → ℂ) z))) =
      inner ℂ w (ℱ[d] (forwardOp d σ T ψ f)) := by
  let μt := volume.restrict (Set.Ioo 0 T)
  let F (t : ℝ) (z : E(d)) : ℂ := (fwdPsiB T t (‖z‖ ^ (2 * σ)) : ℂ) *
    ((ψ t : ℂ) * (starRingEnd ℂ ((w : E(d) → ℂ) z) * (ℱ[d] f : E(d) → ℂ) z))
  rw [intervalIntegral.integral_of_le hT.le, ← restrict_Ioo_eq_restrict_Ioc]
  have hwF : Integrable (fun z : E(d) ↦ starRingEnd ℂ (⇑w z) * ⇑(ℱ[d] f) z) volume :=
    (L2.integrable_inner w (ℱ[d] f)).congr (ae_of_all _ fun _ ↦ mul_comm _ _)
  have hΨu : Continuous (Function.uncurry (fwdPsiB T)) := by
    unfold Function.uncurry fwdPsiB; fun_prop
  have hΨ_m : AEStronglyMeasurable (fun p : ℝ × E(d) ↦ (fwdPsiB T p.1 (‖p.2‖ ^ (2 * σ)) : ℂ))
      (μt.prod volume) := (Complex.continuous_ofReal.measurable.comp (hΨu.measurable.comp
    (measurable_fst.prodMk ((continuous_norm.measurable.pow_const (2 * σ)).comp
      measurable_snd)))).aestronglyMeasurable
  have hF_int : Integrable (Function.uncurry F) (μt.prod volume) := by
    refine ((Integrable.ofReal (𝕜 := ℂ) hψ).mul_prod hwF).bdd_mul (c := T) hΨ_m ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae
      (ae_restrict_mem measurableSet_Ioo)] with ⟨t, z⟩ ht
    have hsub : 0 ≤ T - t := sub_nonneg.mpr ht.2.le
    rw [Complex.norm_real, Real.norm_eq_abs, fwdPsiB, abs_mul, abs_of_nonneg hsub,
      abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_right hsub (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hsub) (Real.rpow_nonneg (norm_nonneg z) _)))).trans (sub_le_self T ht.1.le)
  have hswap := integral_integral_swap (μ := μt) (ν := volume) (f := F) hF_int
  dsimp only [μt, F] at hswap; rw [hswap, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [unitaryFourier_forwardOp d σ T ψ f] with z hz
  let c : ℂ := starRingEnd ℂ ((w : E(d) → ℂ) z) * (ℱ[d] f : E(d) → ℂ) z
  have hpull : (∫ t in Set.Ioo 0 T, (fwdPsiB T t (‖z‖ ^ (2 * σ)) : ℂ) * ((ψ t : ℂ) * c)) =
      c * ((biParabolicKernel T ψ (‖z‖ ^ (2 * σ)) : ℝ) : ℂ) := by
    rw [biParabolicKernel_def, show (fun t ↦ (fwdPsiB T t (‖z‖ ^ (2 * σ)) : ℂ) * ((ψ t : ℂ) * c)) =
      fun t ↦ c * ((Real.exp (-(T - t) * (‖z‖ ^ (2 * σ))) * (T - t) * ψ t : ℝ) : ℂ)
      by ext t; simp only [fwdPsiB]; push_cast; ring, integral_const_mul]
    exact congrArg _ integral_ofReal
  change _ = inner ℂ _ _; rw [hpull, hz, RCLike.inner_apply]; dsimp only [c]; ring
private lemma memLp_cutoff_symbol {d : ℕ} {σ : ℝ} {n : ℕ} {w : L2(d)} (hw : IsFreqCut σ n w)
    {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ) :
    MemLp (fun z : E(d) ↦ (Ψ (‖z‖ ^ (2 * σ)) : ℂ) * (w : E(d) → ℂ) z) 2 volume := by
  obtain ⟨C₀, hC₀⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := n)).exists_bound_of_continuousOn hΨ.continuousOn
  refine ((Lp.memLp w).const_mul ((max 0 C₀ : ℝ) : ℂ)).of_le (((Complex.continuous_ofReal
    ).measurable.comp (hΨ.measurable.comp (continuous_norm.measurable.pow_const (2 * σ)))
    ).aestronglyMeasurable.mul (Lp.aestronglyMeasurable w)) ?_
  filter_upwards [hw] with z hzw; by_cases hz : ‖z‖ ^ (2 * σ) ≤ n
  · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg (le_max_left 0 C₀)]
    exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _ ▸ hC₀ _
      ⟨Real.rpow_nonneg (norm_nonneg z) _, hz⟩).trans (le_max_right 0 C₀)) (norm_nonneg _)
  · simp [hzw hz]
private def cutoffTestVec {d : ℕ} {σ : ℝ} {n : ℕ} {w : L2(d)} (hw : IsFreqCut σ n w)
    {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ) : L2(d) := ℱ⁻¹[d] ((memLp_cutoff_symbol hw hΨ).toLp _)
private lemma unitaryFourier_cutoffTestVec {d : ℕ} {σ : ℝ} {n : ℕ} {w : L2(d)}
    (hw : IsFreqCut σ n w) {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ) :
    ⇑(ℱ[d] (cutoffTestVec hw hΨ)) =ᵐ[volume] fun z ↦ (Ψ (‖z‖ ^ (2 * σ)) : ℂ) * ⇑w z := by
  simpa only [cutoffTestVec, unitaryFourier_unitaryFourierInv] using
    (memLp_cutoff_symbol hw hΨ).coeFn_toLp
private lemma hasDerivWithinAt_cutoffTestVec {d : ℕ} {σ T : ℝ} {n : ℕ} {w : L2(d)}
    (hw : IsFreqCut σ n w) (Ψ Ψ' : ℝ → ℝ → ℝ) (hΨc : ∀ t, Continuous (Ψ t))
    (hΨ'c : ∀ t, Continuous (Ψ' t)) (hΨu : Continuous (Function.uncurry Ψ'))
    (hd : ∀ r ν, HasDerivAt (fun s ↦ Ψ s ν) (Ψ' r ν) r) :
    ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (fun s ↦ cutoffTestVec hw (hΨc s))
      (cutoffTestVec hw (hΨ'c t)) (Set.Icc 0 T) t := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_Icc (a := (0 : ℝ)) (b := n))
    ).exists_bound_of_continuousOn hΨu.continuousOn
  refine hasDerivWithinAt_of_unitaryFourier_ae (B := fun z ↦ max 0 M * ‖(w : E(d) → ℂ) z‖)
    ((Lp.memLp w).norm.const_mul (max 0 M)) (fun _ ↦ by positivity)
    (fun s _ ↦ unitaryFourier_cutoffTestVec hw (hΨc s))
    (fun s _ ↦ unitaryFourier_cutoffTestVec hw (hΨ'c s)) ?_
  filter_upwards [hw] with z hzw r hr
  refine ⟨((hd r (‖z‖ ^ (2 * σ))).hasDerivWithinAt.ofReal_comp).mul_const _, ?_⟩
  by_cases hz : ‖z‖ ^ (2 * σ) ≤ n
  · rw [norm_mul, Complex.norm_real]; exact mul_le_mul_of_nonneg_right ((hM (r, ‖z‖ ^ (2 * σ))
      ⟨hr, Real.rpow_nonneg (norm_nonneg z) _, hz⟩).trans (le_max_right 0 M)) (norm_nonneg _)
  · simp [hzw hz]
private lemma forward_energy_deriv_eq {d : ℕ} {σ T t c : ℝ} {w vA vA' vB vB' ut ut' u'' f : L2(d)}
    (hu2 : ut ∈ fracBiLaplacianDom d σ) (hu1 : ut' ∈ fracLaplacianDom d σ)
    (hpde : u'' + (2 : ℂ) • fracLaplacian d σ ut' hu1 + fracBiLaplacian d σ ut hu2 = (c : ℂ) • f)
    (hA : ⇑(ℱ[d] vA) =ᵐ[volume] fun z ↦ (fwdPsiA T t (‖z‖ ^ (2 * σ)) : ℂ) * ⇑w z)
    (hA' : ⇑(ℱ[d] vA') =ᵐ[volume] fun z ↦ (fwdPsiA' T t (‖z‖ ^ (2 * σ)) : ℂ) * ⇑w z)
    (hB : ⇑(ℱ[d] vB) =ᵐ[volume] fun z ↦ (fwdPsiB T t (‖z‖ ^ (2 * σ)) : ℂ) * ⇑w z)
    (hB' : ⇑(ℱ[d] vB') =ᵐ[volume] fun z ↦ (fwdPsiB' T t (‖z‖ ^ (2 * σ)) : ℂ) * ⇑w z) :
    (inner ℂ vA ut' + inner ℂ vA' ut) + (inner ℂ vB u'' + inner ℂ vB' ut') =
      (c : ℂ) * inner ℂ vB f := by
  have hi (x y : L2(d)) := L2.integrable_inner (𝕜 := ℂ) x y
  rw [eq_sub_of_add_eq (eq_sub_of_add_eq hpde), ← inner_unitaryFourier d vA,
    ← inner_unitaryFourier d vA', ← inner_unitaryFourier d vB, ← inner_unitaryFourier d vB',
    ← inner_unitaryFourier d vB f, L2.inner_def, L2.inner_def, L2.inner_def, L2.inner_def,
    L2.inner_def, ← integral_add (hi _ _) (hi _ _), ← integral_add (hi _ _) (hi _ _),
    ← integral_add ((hi _ _).fun_add (hi _ _)) ((hi _ _).fun_add (hi _ _)), ← integral_const_mul]
  refine integral_congr_ae ?_; filter_upwards [hA, hA', hB, hB',
    unitaryFourier_pdeResidual (c : ℂ) f ut ut' hu2 hu1] with z zA zA' zB zB' hres
  rw [zA, zA', zB, zB', hres]; simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal,
    fwdPsiA, fwdPsiA', fwdPsiB, fwdPsiB']; push_cast; ring
private lemma forward_test_inner_eq {d : ℕ} {σ T : ℝ} (hT : 0 < T) {ψ : ℝ → ℝ}
    (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume) {f h : L2(d)} {u : ℝ → L2(d)}
    (hsol : IsBiParabolicSolution d σ T ψ f h u) {n : ℕ} {w : L2(d)} (hw : IsFreqCut σ n w) :
    inner ℂ w (ℱ[d] h) = inner ℂ w (ℱ[d] (forwardOp d σ T ψ f)) := by
  rcases hsol with ⟨hu_cont, hu0, huT, u', hu'_cont, hu'0, hu_deriv, hu'_pde⟩
  have hAc (t) : Continuous (fwdPsiA T t) := by unfold fwdPsiA; fun_prop
  have hA'c (t) : Continuous (fwdPsiA' T t) := by unfold fwdPsiA'; fun_prop
  have hBc (t) : Continuous (fwdPsiB T t) := by unfold fwdPsiB; fun_prop
  have hB'c (t) : Continuous (fwdPsiB' T t) := by unfold fwdPsiB'; fun_prop
  let vA (t) := cutoffTestVec hw (hAc t); let vA' (t) := cutoffTestVec hw (hA'c t)
  let vB (t) := cutoffTestVec hw (hBc t); let vB' (t) := cutoffTestVec hw (hB'c t)
  have hlin (r ν : ℝ) : HasDerivAt (fun s ↦ (T - s) * ν) (-ν) r :=
    (((hasDerivAt_const r T).sub (hasDerivAt_id' r)).mul_const ν).congr_deriv (by ring)
  have hexp_r (r ν : ℝ) : HasDerivAt (fun s ↦ Real.exp (-(T - s) * ν)) (ν * Real.exp (-(T - r) * ν))
      r := ((((hasDerivAt_const r T).sub (hasDerivAt_id' r)).neg.mul_const ν).exp).congr_deriv
    (by dsimp; ring)
  have hvA_dw : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt vA (vA' t) (Set.Icc 0 T) t :=
    hasDerivWithinAt_cutoffTestVec hw (fwdPsiA T) (fwdPsiA' T) hAc hA'c
      (by unfold Function.uncurry fwdPsiA'; fun_prop) fun r ν ↦ ((((hasDerivAt_const r (1 : ℝ)).add
        (hlin r ν)).fun_mul (hexp_r r ν)).congr_deriv (by dsimp [fwdPsiA']; ring))
  have hvB_dw : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt vB (vB' t) (Set.Icc 0 T) t :=
    hasDerivWithinAt_cutoffTestVec hw (fwdPsiB T) (fwdPsiB' T) hBc hB'c
      (by unfold Function.uncurry fwdPsiB'; fun_prop) fun r ν ↦ ((((hasDerivAt_const r T).sub
        (hasDerivAt_id' r)).fun_mul (hexp_r r ν)).congr_deriv (by dsimp [fwdPsiB']; ring))
  have hvA_cont : ContinuousOn vA (Set.Icc 0 T) := fun t ht ↦ (hvA_dw t ht).continuousWithinAt
  have hvB_cont : ContinuousOn vB (Set.Icc 0 T) := fun t ht ↦ (hvB_dw t ht).continuousWithinAt
  let E (t : ℝ) : ℂ := inner ℂ (vA t) (u t) + inner ℂ (vB t) (u' t)
  have hE_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt E ((ψ t : ℂ) * inner ℂ (vB t) f) t := fun t ht ↦ by
    have ht_cc := Set.Ioo_subset_Icc_self ht; have hnhds := Icc_mem_nhds ht.1 ht.2
    obtain ⟨hu2, hu1, u'', hu''_d, hpde⟩ := hu'_pde t ht
    exact ((((hvA_dw t ht_cc).hasDerivAt hnhds).inner ℂ ((hu_deriv t ht_cc).hasDerivAt hnhds)).add
      (((hvB_dw t ht_cc).hasDerivAt hnhds).inner ℂ hu''_d)).congr_deriv (forward_energy_deriv_eq hu2
      hu1 hpde (unitaryFourier_cutoffTestVec hw (hAc t)) (unitaryFourier_cutoffTestVec hw (hA'c t))
      (unitaryFourier_cutoffTestVec hw (hBc t)) (unitaryFourier_cutoffTestVec hw (hB'c t)))
  have hcont_in : ContinuousOn (fun t ↦ inner ℂ (vB t) f) (Set.Icc 0 T) :=
    hvB_cont.inner continuousOn_const
  have hE_int : IntervalIntegrable (fun t ↦ (ψ t : ℂ) * inner ℂ (vB t) f) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr <|
      IntegrableOn.mul_continuousOn_of_subset (Integrable.ofReal (𝕜 := ℂ) hψ) hcont_in
        measurableSet_Ioo isCompact_Icc Set.Ioo_subset_Icc_self
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
    ((hvA_cont.inner hu_cont).add (hvB_cont.inner hu'_cont)) hE_deriv hE_int
  have hvBT : vB T = 0 := (ℱ[d]).injective <| Lp.ext <| by
    rw [map_zero]; filter_upwards [unitaryFourier_cutoffTestVec hw (hBc T),
      Lp.coeFn_zero ℂ 2 (volume : Measure E(d))] with z hz h0; rw [hz, h0]; simp [fwdPsiB]
  have hvAT : ℱ[d] (vA T) = w := Lp.ext <| by
    filter_upwards [unitaryFourier_cutoffTestVec hw (hAc T)] with z hz; rw [hz]; simp [fwdPsiA]
  rw [show E 0 = 0 by simp [E, hu0, hu'0], sub_zero, show E T = inner ℂ w (ℱ[d] h) by
    rw [show E T = inner ℂ (vA T) (u T) + inner ℂ (vB T) (u' T) from rfl, huT, hvBT,
      inner_zero_left, add_zero, ← inner_unitaryFourier d (vA T) h, hvAT]] at hftc
  have hin_eq (t : ℝ) : (ψ t : ℂ) * inner ℂ (vB t) f = ∫ z, (fwdPsiB T t (‖z‖ ^ (2 * σ)) : ℂ) *
      ((ψ t : ℂ) * (starRingEnd ℂ ((w : E(d) → ℂ) z) * (ℱ[d] f : E(d) → ℂ) z)) := by
    rw [← inner_unitaryFourier d (vB t) f, L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_; filter_upwards [unitaryFourier_cutoffTestVec hw (hBc t)] with z hz
    rw [hz, RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring
  simp_rw [hin_eq] at hftc; exact hftc.symm.trans (forward_fubini_eq hT hψ w f)

/-- Forward PDE-to-multiplier reduction: every strong solution `u` with `0 < T` and `ψ ∈ L¹(0, T)`
satisfies `forwardOp d σ T ψ f = h`. -/
theorem forwardOp_eq_of_isBiParabolicSolution {d : ℕ} {σ T : ℝ} (hT : 0 < T) {ψ : ℝ → ℝ}
    (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume) {f h : L2(d)} {u : ℝ → L2(d)}
    (hsol : IsBiParabolicSolution d σ T ψ f h u) : forwardOp d σ T ψ f = h := by
  let g := ℱ[d] (forwardOp d σ T ψ f - h); let S (n : ℕ) : Set E(d) := {z | ‖z‖ ^ (2 * σ) ≤ n}
  suffices hg0 : g = 0 from sub_eq_zero.mp ((ℱ[d]).injective (hg0.trans (map_zero _).symm))
  have hw_mem (n : ℕ) : MemLp ((S n).indicator fun z ↦ (g : E(d) → ℂ) z) 2 volume :=
    MemLp.indicator (((continuous_norm.measurable.pow_const (2 * σ))
      measurableSet_Iic).nullMeasurableSet) (Lp.memLp g)
  have hw0 (n : ℕ) : (hw_mem n).toLp _ = 0 := inner_self_eq_zero.mp <| by
    let wLp : L2(d) := (hw_mem n).toLp _
    have heq := forward_test_inner_eq hT hψ hsol (n := n) (w := wLp)
      (by filter_upwards [(hw_mem n).coeFn_toLp] with z hz hn; rw [hz, Set.indicator_of_notMem hn])
    refine (?_ : inner ℂ wLp wLp = inner ℂ wLp g).trans ?_
    · rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [(hw_mem n).coeFn_toLp] with z hz; dsimp only [wLp]; rw [hz]
      by_cases hm : z ∈ S n <;> simp [hm]
    · rw [show g = ℱ[d] (forwardOp d σ T ψ f) - ℱ[d] h from map_sub _ _ _, inner_sub_right, heq,
        sub_self]
  let z0 := Lp.coeFn_zero ℂ 2 (volume : Measure E(d)); refine Lp.ext ?_
  filter_upwards [ae_all_iff.mpr fun n ↦ ((hw_mem n).coeFn_toLp).symm.trans (hw0 n ▸ z0), z0]
    with z hz h0; obtain ⟨n, hn⟩ := exists_nat_ge (‖z‖ ^ (2 * σ))
  exact (Set.indicator_of_mem (s := S n) hn _).symm.trans ((hz n).trans h0.symm)

/-! ### 3. Converse strong solution existence for `duhamelCurve` -/

private def duhamelVelExt (T : ℝ) (ψ : ℝ → ℝ) (t ν : ℝ) : ℝ :=
  (1 - t * ν) * Real.exp (-t * ν) * (∫ s in (0 : ℝ)..t, Real.exp (s * ν) * ψ (max 0 (min T s))) +
    ν * Real.exp (-t * ν) * (∫ s in (0 : ℝ)..t, s * Real.exp (s * ν) * ψ (max 0 (min T s)))
private lemma continuous_clampComp {T : ℝ} (hT : 0 < T) {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Set.Icc 0 T)) : Continuous fun s ↦ ψ (max 0 (min T s)) :=
  hψ.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
    fun _ ↦ ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
private lemma scalar_duhamel_hasDerivWithinAt {T : ℝ} (hT : 0 < T) {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Set.Icc 0 T)) {M : ℝ} (hM : ∀ s ∈ Set.Icc 0 T, |ψ s| ≤ M)
    (hM_nn : 0 ≤ M) {ν : ℝ} (hν : 0 ≤ ν) :
    (∀ r ∈ Set.Icc 0 T, |biParabolicKernel r ψ ν| ≤ T ^ 2 * M) ∧
    (∀ r ∈ Set.Icc 0 T, HasDerivWithinAt (fun t ↦ biParabolicKernel t ψ ν)
      (duhamelVelExt T ψ r ν) (Set.Icc 0 T) r ∧ |duhamelVelExt T ψ r ν| ≤ T * M) ∧
    (∀ r ∈ Set.Icc 0 T, HasDerivWithinAt (fun t ↦ duhamelVelExt T ψ t ν)
      (ψ r - 2 * ν * duhamelVelExt T ψ r ν - ν ^ 2 * biParabolicKernel r ψ ν) (Set.Icc 0 T) r ∧
      |ψ r - 2 * ν * duhamelVelExt T ψ r ν - ν ^ 2 * biParabolicKernel r ψ ν| ≤
        M * (1 + 2 * T * ν + T ^ 2 * ν ^ 2)) := by
  let ψExt (s) := ψ (max 0 (min T s)); have hψExt_c : Continuous ψExt := continuous_clampComp hT hψ
  have hψExt_eq (s) (hs : s ∈ Set.Icc 0 T) : ψExt s = ψ s := by
    simp only [ψExt, min_eq_right hs.2, max_eq_right hs.1]
  let I₀ (t : ℝ) := ∫ s in (0 : ℝ)..t, Real.exp (s * ν) * ψExt s
  let I₁ (t : ℝ) := ∫ s in (0 : ℝ)..t, s * Real.exp (s * ν) * ψExt s
  have hI₀_d (t) : HasDerivAt I₀ (Real.exp (t * ν) * ψExt t) t :=
    (Continuous.integral_hasStrictDerivAt (by fun_prop) 0 t).hasDerivAt
  have hI₁_d (t) : HasDerivAt I₁ (t * Real.exp (t * ν) * ψExt t) t :=
    (Continuous.integral_hasStrictDerivAt (by fun_prop) 0 t).hasDerivAt
  let Y₀ (t : ℝ) := t * Real.exp (-t * ν) * I₀ t - Real.exp (-t * ν) * I₁ t
  have hlin_int (a b t) (ht : t ∈ Set.Icc 0 T) : a * Real.exp (-t * ν) * I₀ t +
      b * Real.exp (-t * ν) * I₁ t = ∫ s in (0 : ℝ)..t, (a + b * s) * Real.exp (-(t - s) * ν) *
        ψ s := by
    simp only [I₀, I₁, intervalIntegral.integral_of_le ht.1, ← integral_const_mul]
    rw [← integral_add (Continuous.integrableOn_Ioc (by fun_prop))
      (Continuous.integrableOn_Ioc (by fun_prop))]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      rw [hψExt_eq s ⟨hs.1.le, hs.2.trans ht.2⟩, show -(t - s) * ν = -t * ν + s * ν by ring,
        Real.exp_add]; ring
  have hY₀_eq : ∀ t ∈ Set.Icc 0 T, biParabolicKernel t ψ ν = Y₀ t := fun t ht ↦ by
    rw [biParabolicKernel_eq_intervalIntegral ht.1, show Y₀ t = t * Real.exp (-t * ν) * I₀ t +
      (-1) * Real.exp (-t * ν) * I₁ t by dsimp [Y₀]; ring, hlin_int t (-1) t ht]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hY₁_int (t) (ht : t ∈ Set.Icc 0 T) : duhamelVelExt T ψ t ν =
      ∫ s in (0 : ℝ)..t, (1 - (t - s) * ν) * Real.exp (-(t - s) * ν) * ψ s :=
    (hlin_int (1 - t * ν) ν t ht).trans (intervalIntegral.integral_congr fun _ _ ↦ by ring)
  have hexp_d (t) : HasDerivAt (fun r ↦ Real.exp (-r * ν)) (-ν * Real.exp (-t * ν)) t :=
    (((hasDerivAt_id' t).neg.mul_const ν).exp).congr_deriv (by dsimp; ring)
  have hY₀_d (r) : HasDerivAt Y₀ (duhamelVelExt T ψ r ν) r :=
    ((((hasDerivAt_id' r).fun_mul (hexp_d r)).fun_mul (hI₀_d r)).sub ((hexp_d r).fun_mul
      (hI₁_d r))).congr_deriv (by dsimp only [duhamelVelExt, I₀, I₁, ψExt]; ring)
  have hY₁_d (r) : HasDerivAt (fun t ↦ duhamelVelExt T ψ t ν)
      (ψExt r - 2 * ν * duhamelVelExt T ψ r ν - ν ^ 2 * Y₀ r) r := by
    have hlin : HasDerivAt (fun s ↦ 1 - s * ν) (-ν) r :=
      ((hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id' r).mul_const ν)).congr_deriv (by ring)
    refine (((hlin.fun_mul (hexp_d r)).fun_mul (hI₀_d r)).add
      (((hexp_d r).const_mul ν).fun_mul (hI₁_d r))).congr_deriv ?_
    have hc : Real.exp (-r * ν) * Real.exp (r * ν) = 1 := by rw [← Real.exp_add]; simp [neg_mul]
    dsimp only [Y₀, duhamelVelExt, I₀, I₁, ψExt]; linear_combination (ψ (max 0 (min T r))) * hc
  have hb_int (K : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hK : ∀ x ∈ Set.Icc 0 T, |K x| ≤ C) (r)
      (hr : r ∈ Set.Icc 0 T) : |∫ s in (0 : ℝ)..r, K (r - s) * ψ s| ≤ T * (C * M) := by
    rw [← Real.norm_eq_abs]; refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C * M)
      fun s hs ↦ ?_).trans ?_
    · rw [Set.uIoc_of_le hr.1] at hs; rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hK (r - s) ⟨sub_nonneg.mpr hs.2, by linarith [hs.1, hr.2]⟩)
        (hM s ⟨hs.1.le, hs.2.trans hr.2⟩) (abs_nonneg _) hC
    · rw [sub_zero, abs_of_nonneg hr.1, mul_comm (C * M) r]
      exact mul_le_mul_of_nonneg_right hr.2 (mul_nonneg hC hM_nn)
  have hb_Y₀ (r) (hr : r ∈ Set.Icc 0 T) : |biParabolicKernel r ψ ν| ≤ T ^ 2 * M := by
    rw [biParabolicKernel_eq_intervalIntegral hr.1]
    refine (hb_int (fun x ↦ Real.exp (-x * ν) * x) T hT.le (fun x hx ↦ ?_) r hr).trans_eq (by ring)
    rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hx.1]
    exact (mul_le_mul (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hx.1) hν)) hx.2 hx.1 zero_le_one).trans_eq (one_mul T)
  have hb_Y₁ (r) (hr : r ∈ Set.Icc 0 T) : |duhamelVelExt T ψ r ν| ≤ T * M := by
    rw [hY₁_int r hr]; refine (hb_int (fun x ↦ (1 - x * ν) * Real.exp (-x * ν)) 1 zero_le_one
      (fun x hx ↦ ?_) r hr).trans_eq (by ring)
    have hab : |1 - x * ν| ≤ 1 + x * ν := by
      simpa [abs_of_nonneg (mul_nonneg hx.1 hν)] using abs_sub (1 : ℝ) (x * ν)
    have h1 : |1 - x * ν| ≤ Real.exp (x * ν) := by linarith [Real.add_one_le_exp (x * ν)]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul h1 le_rfl (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add, show x * ν + -x * ν = 0 by ring, Real.exp_zero])
  refine ⟨hb_Y₀, fun r hr ↦ ⟨(hY₀_d r).hasDerivWithinAt.congr hY₀_eq (hY₀_eq r hr), hb_Y₁ r hr⟩,
    fun r hr ↦ ⟨(hY₁_d r).hasDerivWithinAt.congr_deriv (by rw [hψExt_eq r hr, hY₀_eq r hr]), ?_⟩⟩
  have h1 := hM r hr; have h2' := mul_le_mul_of_nonneg_left (hb_Y₁ r hr) (abs_nonneg (2 * ν))
  have h3' := mul_le_mul_of_nonneg_left (hb_Y₀ r hr) (abs_nonneg (ν ^ 2))
  rw [← abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * ν)] at h2'
  rw [← abs_mul, abs_of_nonneg (sq_nonneg ν)] at h3'
  linarith [abs_sub (ψ r - 2 * ν * duhamelVelExt T ψ r ν) (ν ^ 2 * biParabolicKernel r ψ ν),
    abs_sub (ψ r) (2 * ν * duhamelVelExt T ψ r ν)]

/-- Converse strong PDE existence: for `0 < T`, `0 ≤ σ`, continuous `ψ` on `[0, T]`, and
`f ∈ H^{4σ}(ℝ^d)`, `duhamelCurve d σ ψ f` is a strong `L²`-valued bi-parabolic solution. -/
theorem isBiParabolicSolution_duhamelCurve {d : ℕ} {σ T : ℝ} (hT : 0 < T) (hσ : 0 ≤ σ)
    {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Set.Icc 0 T)) {f : L2(d)} (hf : MemSobolevHs d (4 * σ) f) :
    IsBiParabolicSolution d σ T ψ f (forwardOp d σ T ψ f) (duhamelCurve d σ ψ f) := by classical
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ; let M := max 0 M₀
  have hM (s) (hs : s ∈ Set.Icc 0 T) : |ψ s| ≤ M :=
    (Real.norm_eq_abs _ ▸ hM₀ s hs).trans (le_max_right 0 M₀)
  have hsc (z : E(d)) := scalar_duhamel_hasDerivWithinAt hT hψ hM (le_max_left 0 M₀)
    (Real.rpow_nonneg (norm_nonneg z) (2 * σ))
  have hf_dom2 : f ∈ fracBiLaplacianDom d σ := (mem_fracBiLaplacianDom_iff_memSobolevHs hσ f).mpr hf
  have hf_dom1 : f ∈ fracLaplacianDom d σ := mem_fracLaplacianDom_of_mem_fracBiLaplacianDom hf_dom2
  let ψExt (s) := ψ (max 0 (min T s)); have hψExt_c : Continuous ψExt := continuous_clampComp hT hψ
  have hvel_asm (t) : AEStronglyMeasurable
      (fun z : E(d) ↦ (duhamelVelExt T ψ t (‖z‖ ^ (2 * σ)) : ℂ)) volume := by
    have hc0 : Continuous fun ν : ℝ ↦ ∫ s in (0 : ℝ)..t, Real.exp (s * ν) * ψExt s :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (by unfold Function.uncurry; fun_prop) 0 t
    have hc1 : Continuous fun ν : ℝ ↦ ∫ s in (0 : ℝ)..t, s * Real.exp (s * ν) * ψExt s :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (by unfold Function.uncurry; fun_prop) 0 t
    dsimp only [ψExt] at hc0 hc1; have hc : Continuous (duhamelVelExt T ψ t) := by
      unfold duhamelVelExt; fun_prop
    exact (Complex.continuous_ofReal.measurable.comp
      (hc.measurable.comp (continuous_norm.measurable.pow_const (2 * σ)))).aestronglyMeasurable
  have hvel_memLp {t} (ht : t ∈ Set.Icc 0 T) : MemLp (fun z : E(d) ↦
      (duhamelVelExt T ψ t (‖z‖ ^ (2 * σ)) : ℂ) * ⇑(ℱ[d] f) z) 2 volume :=
    memLp_realMul_of_bound (C := T * M) (by positivity) (hvel_asm t)
      (fun z ↦ ((hsc z).2.1 t ht).2) (Lp.memLp (ℱ[d] f))
  let u := duhamelCurve d σ ψ f
  let u' (t : ℝ) : L2(d) := if ht : t ∈ Set.Icc 0 T then ℱ⁻¹[d] ((hvel_memLp ht).toLp _) else 0
  have hu'_coe {t} (ht : t ∈ Set.Icc 0 T) : ⇑(ℱ[d] (u' t)) =ᵐ[volume]
      fun z ↦ (duhamelVelExt T ψ t (‖z‖ ^ (2 * σ)) : ℂ) * ⇑(ℱ[d] f) z := by
    simpa only [u', dite_eq_left_of_eq_true (eq_true ht), unitaryFourier_unitaryFourierInv] using
      (hvel_memLp ht).coeFn_toLp
  have hu_dw : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt u (u' t) (Set.Icc 0 T) t :=
    hasDerivWithinAt_of_unitaryFourier_ae (B := fun z ↦ T * M * ‖⇑(ℱ[d] f) z‖)
      ((Lp.memLp (ℱ[d] f)).norm.const_mul (T * M)) (fun _ ↦ by positivity)
      (fun s _ ↦ unitaryFourier_duhamelCurve d σ ψ f s) (fun _ hs ↦ hu'_coe hs)
      (ae_of_all _ fun z r hr ↦ ⟨((hsc z).2.1 r hr).1.ofReal_comp.mul_const _, by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((hsc z).2.1 r hr).2 (norm_nonneg _)⟩)
  have hu_dom2 {t} (ht : t ∈ Set.Icc 0 T) : u t ∈ fracBiLaplacianDom d σ :=
    mem_fracLaplacianDom_of_ae_mul (by positivity)
      (memLp_biParabolicKernelSymbol d σ t ψ).aestronglyMeasurable (fun z ↦ (hsc z).1 t ht)
      hf_dom2 (unitaryFourier_duhamelCurve d σ ψ f t)
  have hu'_dom1 {t} (ht : t ∈ Set.Icc 0 T) : u' t ∈ fracLaplacianDom d σ :=
    mem_fracLaplacianDom_of_ae_mul (by positivity) (hvel_asm t) (fun z ↦ ((hsc z).2.1 t ht).2)
      hf_dom1 (hu'_coe ht)
  let u''Fun (t : ℝ) : L2(d) := if ht : t ∈ Set.Icc 0 T then (ψ t : ℂ) • f -
    fracBiLaplacian d σ (u t) (hu_dom2 ht) - (2 : ℂ) • fracLaplacian d σ (u' t) (hu'_dom1 ht) else 0
  have hu'_dw : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt u' (u''Fun t) (Set.Icc 0 T) t := by
    let B₂ (z : E(d)) : ℝ := M * ‖⇑(ℱ[d] f) z‖ + (2 * M * T) * ‖(‖z‖ ^ (2 * σ) : ℝ) • ⇑(ℱ[d] f) z‖ +
      (M * T ^ 2) * ‖(‖z‖ ^ (4 * σ) : ℝ) • ⇑(ℱ[d] f) z‖
    have hB₂ : MemLp B₂ 2 volume := (((Lp.memLp (ℱ[d] f)).norm.const_mul M).add
      (((mem_fracLaplacianDom_iff d σ f).mp hf_dom1).norm.const_mul (2 * M * T))).add
      (((mem_fracBiLaplacianDom_iff d σ f).mp hf_dom2).norm.const_mul (M * T ^ 2))
    refine hasDerivWithinAt_of_unitaryFourier_ae (Φ' := fun s z ↦
      ((ψ s - 2 * ‖z‖ ^ (2 * σ) * duhamelVelExt T ψ s (‖z‖ ^ (2 * σ)) -
        (‖z‖ ^ (2 * σ)) ^ 2 * biParabolicKernel s ψ (‖z‖ ^ (2 * σ)) : ℝ) : ℂ) * ⇑(ℱ[d] f) z) hB₂
      (fun _ ↦ by positivity) (fun _ hs ↦ hu'_coe hs) (fun s hs ↦ ?_)
      (ae_of_all _ fun z r hr ↦ ⟨((hsc z).2.2 r hr).1.ofReal_comp.mul_const _, by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, show B₂ z = M * (1 + 2 * T *
          ‖z‖ ^ (2 * σ) + T ^ 2 * (‖z‖ ^ (2 * σ)) ^ 2) * ‖⇑(ℱ[d] f) z‖ by
            simp only [B₂, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _),
              sq, norm_rpow_two_mul_mul_self]; ring]
        exact mul_le_mul_of_nonneg_right ((hsc z).2.2 r hr).2 (norm_nonneg _)⟩)
    simp only [u''Fun, dite_eq_left_of_eq_true (eq_true hs)]
    filter_upwards [unitaryFourier_pdeResidual (ψ s : ℂ) f (u s) (u' s) (hu_dom2 hs) (hu'_dom1 hs),
      hu'_coe hs, unitaryFourier_duhamelCurve d σ ψ f s] with z hres h6 h8
    rw [hres, h6, show u s = duhamelCurve d σ ψ f s from rfl, h8]; push_cast; ring
  have hu'0 : u' 0 = 0 := (ℱ[d]).injective <| Lp.ext <| by
    rw [map_zero]; filter_upwards [hu'_coe ⟨le_rfl, hT.le⟩,
      Lp.coeFn_zero ℂ 2 (volume : Measure E(d))] with z hz h0; rw [hz, h0]; simp [duhamelVelExt]
  refine ⟨fun t ht ↦ (hu_dw t ht).continuousWithinAt, duhamelCurve_zero d σ ψ f,
    duhamelCurve_at_final d σ T ψ f, u', fun t ht ↦ (hu'_dw t ht).continuousWithinAt, hu'0,
    hu_dw, fun t ht ↦ ?_⟩
  have htc := Set.Ioo_subset_Icc_self ht
  refine ⟨hu_dom2 htc, hu'_dom1 htc, u''Fun t, (hu'_dw t htc).hasDerivAt (Icc_mem_nhds ht.1 ht.2),
    by simp only [u''Fun, u, htc, ↓reduceDIte]; abel⟩

/-! ### 4. Hadamard instability and exact Fourier solvability -/

/-- Hadamard instability of `𝐊_ψ f = h` on `L²(ℝ^d; ℂ)`. -/
def IsHadamardUnstable (d : ℕ) (σ T : ℝ) (ψ : ℝ → ℝ) : Prop := ∃ (f : L2(d)) (fSeq : ℕ → L2(d)),
  Tendsto (fun n ↦ forwardOp d σ T ψ (fSeq n)) atTop (𝓝 (forwardOp d σ T ψ f)) ∧
    ¬ Tendsto fSeq atTop (𝓝 f)

/-- Definitional characterization of `IsHadamardUnstable`. -/
@[simp] theorem isHadamardUnstable_iff (d : ℕ) (σ T : ℝ) (ψ : ℝ → ℝ) :
    IsHadamardUnstable d σ T ψ ↔ ∃ (f : L2(d)) (fSeq : ℕ → L2(d)),
      Tendsto (fun n ↦ forwardOp d σ T ψ (fSeq n)) atTop (𝓝 (forwardOp d σ T ψ f)) ∧
        ¬ Tendsto fSeq atTop (𝓝 f) := Iff.rfl

/-- Piecewise frequency quotient `ℱ h(z) / H_ψ(‖z‖^{2σ})` off `freqZeroSet` and `0` on it. -/
def exactSourceFreq (d : ℕ) (σ T : ℝ) (ψ : ℝ → ℝ) (h : L2(d)) : E(d) → ℂ :=
  (freqZeroSet d σ T ψ)ᶜ.indicator fun z ↦
    (ℱ[d] h : E(d) → ℂ) z / (biParabolicKernel T ψ (‖z‖ ^ (2 * σ)) : ℂ)

/-- Definitional expansion of `exactSourceFreq`. -/
theorem exactSourceFreq_def (d : ℕ) (σ T : ℝ) (ψ : ℝ → ℝ) (h : L2(d)) :
    exactSourceFreq d σ T ψ h = (freqZeroSet d σ T ψ)ᶜ.indicator fun z ↦
      (ℱ[d] h : E(d) → ℂ) z / (biParabolicKernel T ψ (‖z‖ ^ (2 * σ)) : ℂ) := by rw [exactSourceFreq]

/-- Characterization of `MemLp (exactSourceFreq d σ T ψ h) 2 volume`. -/
theorem memLp_exactSourceFreq_iff (d : ℕ) (σ T : ℝ) (ψ : ℝ → ℝ) (h : L2(d)) :
    MemLp (exactSourceFreq d σ T ψ h) 2 volume ↔ IntegrableOn (fun z ↦ ‖(ℱ[d] h : E(d) → ℂ) z /
      (biParabolicKernel T ψ (‖z‖ ^ (2 * σ)) : ℂ)‖ ^ 2) ((freqZeroSet d σ T ψ)ᶜ) volume := by
  have hasm : AEStronglyMeasurable (exactSourceFreq d σ T ψ h) volume := by
    rw [show exactSourceFreq d σ T ψ h = (freqZeroSet d σ T ψ)ᶜ.indicator fun z ↦
      ⇑(ℱ[d] h) z * ((biParabolicKernel T ψ (‖z‖ ^ (2 * σ)) : ℂ))⁻¹ by
      ext z; simp [exactSourceFreq_def, div_eq_mul_inv]]
    exact ((Lp.aestronglyMeasurable _).mul (measurable_inv.comp_aemeasurable
      (memLp_biParabolicKernelSymbol d σ T ψ).aestronglyMeasurable.aemeasurable
      ).aestronglyMeasurable).indicator (measurableSet_freqZeroSet d σ T ψ).compl
  rw [memLp_two_iff_integrable_sq_norm hasm, show (fun z ↦ ‖exactSourceFreq d σ T ψ h z‖ ^ 2) =
    (freqZeroSet d σ T ψ)ᶜ.indicator fun z ↦ ‖⇑(ℱ[d] h) z /
      (biParabolicKernel T ψ (‖z‖ ^ (2 * σ)) : ℂ)‖ ^ 2 by
        ext z; rw [exactSourceFreq_def]; by_cases hz : z ∈ (freqZeroSet d σ T ψ)ᶜ <;> simp [hz],
    integrable_indicator_iff (measurableSet_freqZeroSet d σ T ψ).compl]

/-- Explicit inverse-Fourier solution formula for `forwardOp d σ T ψ f = h`. -/
theorem forwardOp_unitaryFourierInv_exactSourceFreq (d : ℕ) (σ T : ℝ) (ψ : ℝ → ℝ) (h : L2(d))
    (hzero : ∀ᵐ z ∂volume, z ∈ freqZeroSet d σ T ψ → (ℱ[d] h : E(d) → ℂ) z = 0)
    (hint : IntegrableOn (fun z ↦ ‖(ℱ[d] h : E(d) → ℂ) z /
      (biParabolicKernel T ψ (‖z‖ ^ (2 * σ)) : ℂ)‖ ^ 2) ((freqZeroSet d σ T ψ)ᶜ) volume) :
    forwardOp d σ T ψ (ℱ⁻¹[d] (((memLp_exactSourceFreq_iff d σ T ψ h).mpr hint).toLp _)) = h := by
  set hm := (memLp_exactSourceFreq_iff d σ T ψ h).mpr hint; refine (ℱ[d]).injective <| Lp.ext ?_
  filter_upwards [unitaryFourier_forwardOp d σ T ψ _,
    unitaryFourier_unitaryFourierInv d (hm.toLp _) ▸ hm.coeFn_toLp, hzero] with z hF hto hz0
  rw [hF, hto, exactSourceFreq_def]; by_cases hz : z ∈ freqZeroSet d σ T ψ
  · rw [Set.indicator_of_notMem (show z ∉ (freqZeroSet d σ T ψ)ᶜ from fun hc ↦ hc hz),
      mul_zero, hz0 hz]
  · rw [Set.indicator_of_mem (show z ∈ (freqZeroSet d σ T ψ)ᶜ from hz), mul_div_cancel₀ _
      (Complex.ofReal_ne_zero.mpr ((mem_freqZeroSet_iff d σ T ψ z).not.mp hz))]

/-- Necessary and sufficient Fourier conditions for existence of `f` with `forwardOp = h`. -/
theorem exists_forwardOp_eq_iff (d : ℕ) (σ T : ℝ) (ψ : ℝ → ℝ) (h : L2(d)) :
    (∃ f : L2(d), forwardOp d σ T ψ f = h) ↔
      (∀ᵐ z ∂volume, z ∈ freqZeroSet d σ T ψ → (ℱ[d] h : E(d) → ℂ) z = 0) ∧ IntegrableOn (fun z ↦
        ‖(ℱ[d] h : E(d) → ℂ) z / (biParabolicKernel T ψ (‖z‖ ^ (2 * σ)) : ℂ)‖ ^ 2)
          ((freqZeroSet d σ T ψ)ᶜ) volume := by
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨hz, hi⟩ ↦
    ⟨_, forwardOp_unitaryFourierInv_exactSourceFreq d σ T ψ h hz hi⟩⟩
  subst hf; have hF := unitaryFourier_forwardOp d σ T ψ f
  refine ⟨?_, (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp
      (Lp.memLp (ℱ[d] f))).integrableOn).congr_fun_ae ?_⟩
  · filter_upwards [hF] with z hz hm; rw [hz, (mem_freqZeroSet_iff d σ T ψ z).mp hm]; simp
  · filter_upwards [ae_restrict_of_ae hF, ae_restrict_mem (measurableSet_freqZeroSet d σ T ψ).compl]
      with z hz hnot; rw [hz, mul_div_cancel_left₀ _
        (Complex.ofReal_ne_zero.mpr ((mem_freqZeroSet_iff d σ T ψ z).not.mp hnot))]

/-- Exact a.e. Fourier quotient formula `ℱ f(z) = ℱ h(z) / H_ψ(‖z‖^{2σ})` when `m(N_ψ) > 0`. -/
theorem ae_unitaryFourier_eq_div_of_forwardOp_eq {d : ℕ} (hd : 1 ≤ d) {σ T : ℝ} (hT : 0 < T)
    (hσ : 0 < σ) {ψ : ℝ → ℝ} (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume)
    (hpos : 0 < volume (supportTimeSet T ψ)) {f h : L2(d)} (hsol : forwardOp d σ T ψ f = h) :
    ⇑(ℱ[d] f) =ᵐ[volume] fun z ↦
      (ℱ[d] h : E(d) → ℂ) z / (biParabolicKernel T ψ (‖z‖ ^ (2 * σ)) : ℂ) := by
  filter_upwards [hsol ▸ unitaryFourier_forwardOp d σ T ψ f,
    ae_biParabolicKernel_ne_zero hd hT hσ hψ hpos] with z hz hne
  rw [hz, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hne)]

/-- Strong bi-parabolic PDE solutions with `m(N_ψ) > 0` satisfy the exact Fourier formula a.e. -/
theorem ae_unitaryFourier_eq_div_of_isBiParabolicSolution {d : ℕ} (hd : 1 ≤ d) {σ T : ℝ}
    (hT : 0 < T) (hσ : 0 < σ) {ψ : ℝ → ℝ} (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume)
    (hpos : 0 < volume (supportTimeSet T ψ)) {f h : L2(d)} {u : ℝ → L2(d)}
    (hsol : IsBiParabolicSolution d σ T ψ f h u) :
    (∀ᵐ z : E(d) ∂volume, biParabolicKernel T ψ (‖z‖ ^ (2 * σ)) ≠ 0) ∧ (⇑(ℱ[d] f) =ᵐ[volume]
      fun z ↦ (ℱ[d] h : E(d) → ℂ) z / (biParabolicKernel T ψ (‖z‖ ^ (2 * σ)) : ℂ)) :=
  ⟨ae_biParabolicKernel_ne_zero hd hT hσ hψ hpos, ae_unitaryFourier_eq_div_of_forwardOp_eq hd hT hσ
    hψ hpos (forwardOp_eq_of_isBiParabolicSolution hT hψ hsol)⟩

/-- Injectivity of `forwardOp d σ T ψ` on `L²(ℝ^d; ℂ)` when `m(N_ψ) > 0`. -/
theorem forwardOp_injective {d : ℕ} (hd : 1 ≤ d) {σ T : ℝ} (hT : 0 < T) (hσ : 0 < σ)
    {ψ : ℝ → ℝ} (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume)
    (hpos : 0 < volume (supportTimeSet T ψ)) : Function.Injective (forwardOp d σ T ψ) :=
  fun _ _ heq ↦ (ℱ[d]).injective (Lp.ext ((ae_unitaryFourier_eq_div_of_forwardOp_eq hd hT hσ hψ
    hpos heq).trans (ae_unitaryFourier_eq_div_of_forwardOp_eq hd hT hσ hψ hpos rfl).symm))

/-- Uniqueness of solutions in `L²(ℝ^d; ℂ)` to `forwardOp d σ T ψ f = h` when `m(N_ψ) > 0`. -/
theorem subsingleton_setOf_forwardOp_eq {d : ℕ} (hd : 1 ≤ d) {σ T : ℝ} (hT : 0 < T) (hσ : 0 < σ)
    {ψ : ℝ → ℝ} (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume)
    (hpos : 0 < volume (supportTimeSet T ψ)) (h : L2(d)) :
    {f | forwardOp d σ T ψ f = h}.Subsingleton :=
  fun _ hf₁ _ hf₂ ↦ forwardOp_injective hd hT hσ hψ hpos (hf₁.trans hf₂.symm)
private lemma exists_ball_subset_freqSublevelSet {d : ℕ} (hd : 1 ≤ d) {σ T : ℝ} (hT : 0 < T)
    (hσ : 0 < σ) {ψ : ℝ → ℝ} (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume) {β : ℝ} (hβ : 0 < β) :
    ∃ z₀ : E(d), Metric.ball z₀ 1 ⊆ freqSublevelSet d σ T ψ β := by
  have hlim := (tendsto_biParabolicKernel_atTop_zero_of_integrableOn hT hψ).abs
  rw [abs_zero] at hlim; obtain ⟨r, hr⟩ := eventually_atTop.mp (hlim.eventually (ge_mem_nhds hβ))
  let ρ := (max 1 r) ^ (1 / (2 * σ)); let z₀ : E(d) := EuclideanSpace.single ⟨0, hd⟩ (ρ + 2)
  have hz₀ : ‖z₀‖ = ρ + 2 := by rw [PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
  refine ⟨z₀, fun z hz ↦ ?_⟩; rw [Metric.mem_ball, dist_eq_norm_sub'] at hz
  have hpow : max 1 r ≤ ‖z‖ ^ (2 * σ) := (by rw [← Real.rpow_mul (zero_le_one.trans
    (le_max_left 1 r)), one_div_mul_cancel (by positivity), Real.rpow_one] : max 1 r = ρ ^ (2 * σ)
    ).le.trans (Real.rpow_le_rpow (by positivity) (by linarith [norm_sub_norm_le z₀ z, hz₀])
      (by positivity))
  exact (mem_freqSublevelSet_iff ..).mpr (hr _ ((le_max_right 1 r).trans hpow))

/-- Positive `d`-dimensional Lebesgue measure `m_d(π_ψ(β)) > 0` for every `β > 0`. -/
theorem volume_freqSublevelSet_pos {d : ℕ} (hd : 1 ≤ d) {σ T : ℝ} (hT : 0 < T) (hσ : 0 < σ)
    {ψ : ℝ → ℝ} (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume) {β : ℝ} (hβ : 0 < β) :
    0 < volume (freqSublevelSet d σ T ψ β) :=
  let ⟨z₀, hz₀⟩ := exists_ball_subset_freqSublevelSet hd hT hσ hψ hβ
  (Metric.measure_ball_pos volume z₀ zero_lt_one).trans_le (measure_mono hz₀)

/-- Quantitative Hadamard instability: `forwardOp d σ T ψ (fSeq n) → 0` while `‖fSeq n‖ → ∞`. -/
theorem exists_seq_forwardOp_tendsto_zero_and_norm_tendsto_atTop {d : ℕ} (hd : 1 ≤ d)
    {σ T : ℝ} (hT : 0 < T) (hσ : 0 < σ) {ψ : ℝ → ℝ} (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume) :
    ∃ fSeq : ℕ → L2(d), Tendsto (fun n ↦ forwardOp d σ T ψ (fSeq n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ‖fSeq n‖) atTop atTop := by
  choose zSeq hzSeq using fun n : ℕ ↦
    exists_ball_subset_freqSublevelSet hd hT hσ hψ (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ))
  let A (n) : Set E(d) := Metric.ball (zSeq n) 1; have hA_fin (n) : volume (A n) ≠ ⊤ :=
    measure_ball_lt_top.ne
  let c (n : ℕ) : ℂ := ((Real.sqrt ((n + 1 : ℝ) / volume.real (A n)) : ℝ) : ℂ)
  let FSeq (n) : L2(d) := indicatorConstLp 2 measurableSet_ball (hA_fin n) (c n)
  let fSeq (n) := ℱ⁻¹[d] (FSeq n)
  have hnorm_f (n : ℕ) : ‖fSeq n‖ = Real.sqrt (n + 1 : ℝ) := by
    have hv : 0 < volume.real (A n) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos _ (zSeq n) zero_lt_one).ne' (hA_fin n)
    rw [norm_unitaryFourierInv, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofNat, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
    dsimp only [A] at hv ⊢; rw [div_mul_cancel₀ _ hv.ne']
  have hnorm_Kf (n : ℕ) : ‖forwardOp d σ T ψ (fSeq n)‖ ≤ (Real.sqrt (n + 1 : ℝ))⁻¹ := by
    have hF : ⇑(FSeq n) =ᵐ[volume] (A n).indicator fun _ ↦ c n := indicatorConstLp_coeFn
    let scR : ℝ := 1 / (n + 1 : ℝ); let sc : ℂ := (scR : ℂ)
    have hle : ‖ℱ[d] (forwardOp d σ T ψ (fSeq n))‖ ≤ ‖sc • FSeq n‖ := by
      rw [Lp.norm_def, Lp.norm_def]; refine ENNReal.toReal_mono
        (Lp.memLp (sc • FSeq n)).eLpNorm_lt_top.ne (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
      filter_upwards [unitaryFourier_forwardOp d σ T ψ (fSeq n), unitaryFourier_unitaryFourierInv d
        (FSeq n) ▸ hF, Lp.coeFn_smul sc (FSeq n), hF] with z h1 h2 hsm h3
      rw [hsm, Pi.smul_apply, h1, h2, h3, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ scR)]
      by_cases hz : z ∈ A n
      · exact mul_le_mul_of_nonneg_right ((mem_freqSublevelSet_iff ..).mp (hzSeq n hz))
          (norm_nonneg _)
      · simp [Set.indicator_of_notMem hz]
    rw [← norm_unitaryFourier d]; refine hle.trans_eq ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ scR),
      ← norm_unitaryFourierInv d (FSeq n), hnorm_f n]
    have hpos : (0 : ℝ) < Real.sqrt (n + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
    dsimp only [scR]; field_simp [hpos.ne']; rw [Real.sq_sqrt (by positivity)]
  have hsqrt_top : Tendsto (fun n : ℕ ↦ Real.sqrt (n + 1 : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact ⟨fSeq, tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ by simpa using hnorm_Kf n) (tendsto_inv_atTop_zero.comp hsqrt_top)),
    by simpa only [hnorm_f] using hsqrt_top⟩

/-- Hadamard instability of `𝐊_ψ f = h` on `L²(ℝ^d; ℂ)` for `ψ ∈ L¹(0, T)`. -/
theorem isHadamardUnstable_forwardOp {d : ℕ} (hd : 1 ≤ d) {σ T : ℝ} (hT : 0 < T) (hσ : 0 < σ)
    {ψ : ℝ → ℝ} (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume) : IsHadamardUnstable d σ T ψ := by
  obtain ⟨fSeq, hKf, hnorm⟩ := exists_seq_forwardOp_tendsto_zero_and_norm_tendsto_atTop hd hT hσ hψ
  exact ⟨0, fSeq, by simpa using hKf,
    fun h0 ↦ not_tendsto_nhds_of_tendsto_atTop hnorm 0 (by simpa using h0.norm)⟩

/-- Combined uniqueness, positive sublevel measure, and Hadamard instability when `m(N_ψ) > 0`. -/
theorem injective_and_isHadamardUnstable_forwardOp {d : ℕ} (hd : 1 ≤ d) {σ T : ℝ} (hT : 0 < T)
    (hσ : 0 < σ) {ψ : ℝ → ℝ} (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume)
    (hpos : 0 < volume (supportTimeSet T ψ)) : Function.Injective (forwardOp d σ T ψ) ∧
      (∀ β > 0, 0 < volume (freqSublevelSet d σ T ψ β)) ∧ IsHadamardUnstable d σ T ψ :=
  ⟨forwardOp_injective hd hT hσ hψ hpos, fun _ hβ ↦ volume_freqSublevelSet_pos hd hT hσ hψ hβ,
    isHadamardUnstable_forwardOp hd hT hσ hψ⟩

end Papers.arxiv_2509_24470
end
