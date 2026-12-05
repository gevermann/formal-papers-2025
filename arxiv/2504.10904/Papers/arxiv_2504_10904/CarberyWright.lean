module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Penghui Yao, Mingnan Zhao, "A Pseudorandom
   Generator for Functions of Low-Degree Polynomial Threshold Functions", arXiv:2504.10904,
   https://arxiv.org/abs/2504.10904. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_10904.CarberyWright1D
import CslibFrontier.Foundations.Probability.Gaussian.ConvexCap
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic

/-!
# Multivariate Gaussian Carbery–Wright Anticoncentration (`lem:anti`)

Formalizes **Lemma 2.7** (`lem_anti`, `preliminary.tex:113-118`) unconditionally under standard
Lean axioms via finite-step Lovász–Simonovits localization and Prékopa–Leindler marginal
log-concavity, reducing to `carbery_wright_1d`:

* **Lemma 2.7** (`lem_anti`): for any degree-`≤ d` multivariate polynomial `p : ℝ^n → ℝ`
  (`d ≥ 1`) with `‖p‖₂ = 1` and `ε > 0`,
  `Pr_{y ~ 𝒩(0,1)^n}[|p(y)| ≤ ε] ≤ 500000 · d · ε^{1/d}`.
-/

public section

open MeasureTheory ProbabilityTheory MvPolynomial Polynomial Finset Real Set Filter Topology
open scoped BigOperators ENNReal NNReal Nat

namespace Papers.arxiv_2504_10904

/-! ### 3. Marginal Log-Concavity of Truncated Standard Gaussian & Bisection Localization -/

private theorem logConcave_gaussianPDF_std : TauCeti.LogConcave (gaussianPDF 0 1) := by
  have hfn : gaussianPDF 0 1 =
      fun x : ℝ ↦ ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) *
        ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)) := by
    ext x
    rw [gaussianPDF_def, gaussianPDFReal_def, ← ENNReal.ofReal_mul (by positivity)]
    simp only [Real.norm_eq_abs, sq_abs, mul_one, sub_zero, NNReal.coe_one]
    congr 3; ring
  rw [hfn]
  exact (TauCeti.logConcave_const _).mul
    (TauCeti.logConcave_ofReal_exp_neg_mul_sq_norm (by norm_num))

private theorem hasPrekopaLeindler_gaussianReal_std {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (gaussianReal 0 1).HasPrekopaLeindler θ := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  exact (TauCeti.Real.hasPrekopaLeindler_volume h0 h1).withDensity h0 h1
    (measurable_gaussianPDF 0 1) logConcave_gaussianPDF_std

/-- Marginal of `γ_n|_{K}` along a unit direction `w` shifted by `x₀` has a measurable log-concave
probability density `ρ` on `ℝ` when `K` is measurable, convex, and has positive Gaussian measure. -/
private theorem exists_logConcave_marginal_of_convex {n : ℕ} (hn : 1 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKm : MeasurableSet K) (hKc : Convex ℝ K)
    (hKpos : 0 < stdGaussian (EuclideanSpace ℝ (Fin n)) K)
    (x₀ w : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖ = 1) :
    ∃ ρ : ℝ → ℝ≥0∞, Measurable ρ ∧ TauCeti.LogConcave ρ ∧ ∫⁻ t : ℝ, ρ t = 1 ∧
      ((stdGaussian (EuclideanSpace ℝ (Fin n)) K)⁻¹ •
        (stdGaussian (EuclideanSpace ℝ (Fin n))).restrict K).map
          (fun y ↦ inner ℝ w (y - x₀)) = volume.withDensity ρ := by
  let E := EuclideanSpace ℝ (Fin n)
  let γ : Measure E := stdGaussian E
  have hKlt : γ K < ∞ := measure_lt_top γ K
  have hKne0 : γ K ≠ 0 := ne_of_gt hKpos
  have hKneTop : γ K ≠ ∞ := ne_of_lt hKlt
  -- Extend `w` to an orthonormal basis `b` of `E` with `b 0 = w`.
  let i₀ : Fin n := ⟨0, hn⟩
  have hcard : Module.finrank ℝ E = Fintype.card (Fin n) := by
    simp [E]
  have horth : Orthonormal ℝ (({i₀} : Set (Fin n)).domRestrict (fun _ : Fin n ↦ w)) := by
    rw [orthonormal_iff_ite]
    intro ⟨a, ha⟩ ⟨b, hb⟩
    have ha' : a = i₀ := Set.mem_singleton_iff.mp ha
    have hb' : b = i₀ := Set.mem_singleton_iff.mp hb
    have hab : (⟨a, ha⟩ : ({i₀} : Set (Fin n))) = ⟨b, hb⟩ := Subtype.ext (ha'.trans hb'.symm)
    simp [hab, hw]
  obtain ⟨b, hb0⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
  have hbw : b i₀ = w := hb0 i₀ (Set.mem_singleton i₀)
  -- Continuous linear equivalence `Φ : E ≃L[ℝ] (Fin n → ℝ)` via `x ↦ (i ↦ ⟪b i, x⟫)`.
  let Φ : E ≃L[ℝ] (Fin n → ℝ) :=
    (b.repr.toContinuousLinearEquiv).trans (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ))
  have hΦ_apply : ∀ (y : E) (i : Fin n), Φ y i = inner ℝ (b i) y := fun y i ↦ by
    simp [Φ, OrthonormalBasis.repr_apply_apply]
  have hΦ_map : γ.map Φ = Measure.pi fun _ : Fin n ↦ gaussianReal 0 1 := by
    have h1 := ProbabilityTheory.stdGaussian_map_inner_pi (E := E) (u := b)
      (fun i ↦ b.orthonormal.1 i) (fun i j hij ↦ by simp [b.orthonormal.2 hij])
    convert h1 using 2; ext y i; exact hΦ_apply y i
  -- Split `Fin n` as `Fin (m + 1)` via `e0 : (Fin n → ℝ) ≃L[ℝ] ℝ × (Fin (n - 1) → ℝ)`.
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  let e0 : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
  have he0_lin : ∀ (a b' : ℝ) (u v : Fin (m + 1) → ℝ),
      e0 (a • u + b' • v) = a • e0 u + b' • e0 v := fun a b' u v ↦ by
    ext
    · simp [e0]
    · simp [e0, Fin.tail]
  have he0_map : (Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1).map e0 =
      (gaussianReal 0 1).prod (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ gaussianReal 0 1) 0).map_eq
  let Ψ : E ≃ᵐ ℝ × (Fin m → ℝ) := Φ.toHomeomorph.toMeasurableEquiv.trans e0
  have hΨ_fst : ∀ y : E, (Ψ y).1 = inner ℝ w y := fun y ↦ by
    change (e0 (Φ y)).1 = inner ℝ w y
    have h0 : (0 : Fin (m + 1)) = i₀ := rfl
    simp [e0, h0, hΦ_apply, hbw]
  have hΨ_map : γ.map Ψ =
    (gaussianReal 0 1).prod (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) := by
    have hcomp : (Ψ : E → ℝ × (Fin m → ℝ)) = e0 ∘ Φ := rfl
    rw [hcomp, ← Measure.map_map e0.measurable Φ.continuous.measurable, hΦ_map, he0_map]
  set ν : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
  let K'' : Set (ℝ × (Fin m → ℝ)) := Ψ '' K
  have hK''_meas : MeasurableSet K'' := Ψ.measurableSet_image.mpr hKm
  have hK''_conv : Convex ℝ K'' := by
    intro p hp q hq a b' ha hb' hab
    rcases hp with ⟨x, hx, rfl⟩; rcases hq with ⟨y, hy, rfl⟩
    refine ⟨a • x + b' • y, hKc hx hy ha hb' hab, ?_⟩
    change e0 (Φ (a • x + b' • y)) = a • e0 (Φ x) + b' • e0 (Φ y)
    rw [map_add, map_smul, map_smul, he0_lin]
  set s₀ : ℝ := inner ℝ w x₀
  let ρ : ℝ → ℝ≥0∞ := fun u ↦ (γ K)⁻¹ *
    (gaussianPDF 0 1 (u + s₀) * ν (Prod.mk (u + s₀) ⁻¹' K''))
  have hslice_meas : Measurable (fun t : ℝ ↦ ν (Prod.mk t ⁻¹' K'')) := by
    have heq : (fun t : ℝ ↦ ν (Prod.mk t ⁻¹' K'')) =
        fun t : ℝ ↦ ∫⁻ z : Fin m → ℝ, K''.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, z) ∂ν := by
      ext t
      rw [← lintegral_indicator_one (measurable_prodMk_left hK''_meas)]
      exact lintegral_congr fun z ↦ by by_cases hz : (t, z) ∈ K'' <;> simp [hz]
    rw [heq]
    exact (measurable_const.indicator hK''_meas).lintegral_prod_right'
  have hρ_meas : Measurable ρ := by
    refine measurable_const.mul ?_
    exact ((measurable_gaussianPDF 0 1).comp (measurable_id.add measurable_const)).mul
      (hslice_meas.comp (measurable_id.add measurable_const))
  have hslice_lc : TauCeti.LogConcave (fun t : ℝ ↦ ν (Prod.mk t ⁻¹' K'')) :=
    hK''_conv.logConcave_measure_preimage_prodMk
      (fun _ h0 h1 ↦ Measure.HasPrekopaLeindler.pi fun _ ↦
        hasPrekopaLeindler_gaussianReal_std h0 h1)
      hK''_meas
  have hρ_lc : TauCeti.LogConcave ρ := by
    refine (TauCeti.logConcave_const _).mul ?_
    have hprod : TauCeti.LogConcave (fun t : ℝ ↦ gaussianPDF 0 1 t * ν (Prod.mk t ⁻¹' K'')) :=
      logConcave_gaussianPDF_std.mul hslice_lc
    simpa only [one_mul] using logConcave_comp_affine hprod 1 s₀
  -- Verify pushforward identity!
  have hpush : ((γ K)⁻¹ • γ.restrict K).map (fun y ↦ inner ℝ w (y - x₀)) =
      volume.withDensity ρ := by
    refine Measure.ext fun s hs ↦ ?_
    have hmap_lin : Measurable (fun y : E ↦ inner ℝ w (y - x₀)) :=
      (continuous_const.inner (continuous_id.sub continuous_const)).measurable
    rw [Measure.map_apply hmap_lin hs, smul_apply, smul_eq_mul,
      Measure.restrict_apply (hmap_lin hs),
      withDensity_apply _ hs]
    have hpre_eq : (fun y : E ↦ inner ℝ w (y - x₀)) ⁻¹' s ∩ K =
        Ψ ⁻¹' ((Prod.fst ⁻¹' ((· - s₀) ⁻¹' s)) ∩ K'') := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_preimage, hΨ_fst, inner_sub_right, s₀, K'']
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ⟨y, h2, rfl⟩⟩, fun ⟨h1, ⟨z, hz, hzy⟩⟩ ↦ ⟨h1,
        (Ψ.injective hzy) ▸ hz⟩⟩
    have hset_m : MeasurableSet ((Prod.fst ⁻¹' ((· - s₀) ⁻¹' s)) ∩ K'') :=
      (measurable_fst ((measurable_id.sub measurable_const) hs)).inter hK''_meas
    rw [hpre_eq, ← Measure.map_apply Ψ.measurable hset_m, hΨ_map, Measure.prod_apply hset_m]
    have hslice_eq : ∀ t : ℝ,
        ν (Prod.mk t ⁻¹' (Prod.fst ⁻¹' ((· - s₀) ⁻¹' s) ∩ K'')) =
          ((· - s₀) ⁻¹' s).indicator (fun t ↦ ν (Prod.mk t ⁻¹' K'')) t := fun t ↦ by
      by_cases ht : t - s₀ ∈ s
      · simp only [Set.indicator_of_mem (show t ∈ (· - s₀) ⁻¹' s from ht)]
        congr 1; ext z; simp [ht]
      · simp only [Set.indicator_of_notMem (show t ∉ (· - s₀) ⁻¹' s from ht)]
        have : Prod.mk t ⁻¹' (Prod.fst ⁻¹' ((· - s₀) ⁻¹' s) ∩ K'') = ∅ := by ext z; simp [ht]
        rw [this, measure_empty]
    simp_rw [hslice_eq]
    have hsub_m : Measurable (fun x : ℝ ↦ x - s₀) := measurable_id.sub measurable_const
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1)
        (hslice_meas.indicator (hsub_m hs))]
    have hshift := lintegral_add_right_eq_self (μ := volume)
      (fun t : ℝ ↦ gaussianPDF 0 1 t * ((· -
        s₀) ⁻¹' s).indicator (fun r ↦ ν (Prod.mk r ⁻¹' K'')) t) s₀
    simp only [Pi.mul_apply]
    have hmeas_shift : Measurable (fun x : ℝ ↦ gaussianPDF 0 1 (x + s₀) *
        ((· - s₀) ⁻¹' s).indicator (fun r ↦ ν (Prod.mk r ⁻¹' K'')) (x + s₀)) :=
      ((measurable_gaussianPDF 0 1).comp (measurable_id.add measurable_const)).mul
        ((hslice_meas.indicator (hsub_m hs)).comp (measurable_id.add measurable_const))
    rw [← hshift, ← lintegral_const_mul _ hmeas_shift, ← lintegral_indicator hs]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ s <;> simp [ρ, hu, add_sub_cancel_right]
  have hρ_prob : ∫⁻ t : ℝ, ρ t = 1 := by
    have h1 := congrArg (fun m : Measure ℝ ↦ m Set.univ) hpush
    have hmap_lin : Measurable (fun y : E ↦ inner ℝ w (y - x₀)) :=
      (continuous_const.inner (continuous_id.sub continuous_const)).measurable
    simp only [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h1
    rw [← h1, Measure.map_apply hmap_lin MeasurableSet.univ, Set.preimage_univ,
      smul_apply, smul_eq_mul, Measure.restrict_apply_univ, ENNReal.inv_mul_cancel hKne0 hKneTop]
  exact ⟨ρ, hρ_meas, hρ_lc, hρ_prob, hpush⟩

/-- Rotating hyperplane bisection step: given a compact convex body `K ⊆ E` with `γ(K) > 0`,
continuous functions `g₁, g₂ : E → ℝ` with `∫_K g₁ > 0` and `∫_K g₂ > 0`, and any base point `q₀`
plus orthonormal pair `(u, v)`, there exists `θ ∈ [0, π]` and a halfspace `H` bounded by
`{y | ⟪cos θ • u + sin θ • v, y - q₀⟫ = 0}` such that `K' = K ∩ H` satisfies `∫_{K'} g₁ > 0` and
`∫_{K'} g₂ > 0` (and `γ(K') > 0`). -/
private theorem exists_bisect_halfspace {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKcomp : IsCompact K) (hKc : Convex ℝ K)
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hI₁ : 0 < ∫ y in K, g₁ y ∂stdGaussian (EuclideanSpace ℝ (Fin n)))
    (hI₂ : 0 < ∫ y in K, g₂ y ∂stdGaussian (EuclideanSpace ℝ (Fin n)))
    (q₀ u v : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0) :
    ∃ (θ : ℝ) (sgn : Bool),
      let z := Real.cos θ • u + Real.sin θ • v
      let H := if sgn then {y | 0 ≤ inner ℝ z (y - q₀)} else {y | inner ℝ z (y - q₀) ≤ 0}
      IsCompact (K ∩ H) ∧ Convex ℝ (K ∩ H) ∧
      0 < ∫ y in K ∩ H, g₁ y ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ∧
      0 < ∫ y in K ∩ H, g₂ y ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let γ : Measure E := stdGaussian E
  have hKm : MeasurableSet K := hKcomp.measurableSet
  -- Any hyperplane `{y | ⟪z, y - q₀⟫ = 0}` with `‖z‖ = 1` has `γ`-measure 0.
  have hz_norm : ∀ θ : ℝ, ‖Real.cos θ • u + Real.sin θ • v‖ = 1 := fun θ ↦ by
    have hsq : ‖Real.cos θ • u + Real.sin θ • v‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, hu, hv, mul_one, mul_one,
        inner_smul_left, inner_smul_right, huv]
      simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (Real.cos θ • u + Real.sin θ • v)]
  have hhyper_null : ∀ θ : ℝ,
      γ {y : E | inner ℝ (Real.cos θ • u + Real.sin θ • v) (y - q₀) = 0} = 0 := fun θ ↦ by
    let z := Real.cos θ • u + Real.sin θ • v
    have hpre : {y : E | inner ℝ z (y - q₀) = 0} =
      (fun y : E ↦ inner ℝ z y) ⁻¹' {inner ℝ z q₀} := by
      ext y; simp [inner_sub_right, sub_eq_zero]
    have hm : Measurable (fun y : E ↦ inner ℝ z y) :=
      (continuous_const.inner continuous_id).measurable
    rw [hpre, ← Measure.map_apply hm (measurableSet_singleton _),
      ProbabilityTheory.stdGaussian_map_inner]
    have hne : (‖z‖₊ ^ 2 : ℝ≥0) ≠ 0 := by
      rw [ne_eq, pow_eq_zero_iff two_ne_zero, ← NNReal.coe_eq_zero, coe_nnNorm, hz_norm θ]
      exact one_ne_zero
    exact gaussianReal_absolutelyContinuous 0 hne (volume_singleton (a := inner ℝ z q₀))
  let Hpos : ℝ → Set E := fun θ ↦ {y : E | 0 ≤ inner ℝ (Real.cos θ • u + Real.sin θ • v) (y - q₀)}
  let Hneg : ℝ → Set E := fun θ ↦ {y : E | inner ℝ (Real.cos θ • u + Real.sin θ • v) (y - q₀) ≤ 0}
  have hHpos_cl : ∀ θ, IsClosed (Hpos θ) := fun θ ↦
    isClosed_le continuous_const (continuous_const.inner (continuous_id.sub continuous_const))
  have hHneg_cl : ∀ θ, IsClosed (Hneg θ) := fun θ ↦
    isClosed_le (continuous_const.inner (continuous_id.sub continuous_const)) continuous_const
  have hHpos_conv : ∀ θ, Convex ℝ (Hpos θ) := fun θ x hx y hy a b ha hb _ ↦ by
    dsimp only [Hpos, Set.mem_ofPred_eq] at hx hy ⊢
    have hlin : a • x + b • y - q₀ = a • (x - q₀) + b • (y - q₀) := by
      calc a • x + b • y - q₀ = a • x + b • y - (a + b) • q₀ := by
            have : a + b = 1 := ‹_›; rw [this, one_smul]
        _ = a • (x - q₀) + b • (y - q₀) := by module
    rw [hlin, inner_add_right, inner_smul_right, inner_smul_right]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hHneg_conv : ∀ θ, Convex ℝ (Hneg θ) := fun θ x hx y hy a b ha hb hab ↦ by
    dsimp only [Hneg, Set.mem_ofPred_eq] at hx hy ⊢
    have hlin : a • x + b • y - q₀ = a • (x - q₀) + b • (y - q₀) := by
      calc a • x + b • y - q₀ = a • x + b • y - (a + b) • q₀ := by rw [hab, one_smul]
        _ = a • (x - q₀) + b • (y - q₀) := by module
    rw [hlin, inner_add_right, inner_smul_right, inner_smul_right]
    nlinarith
  -- Boundedness of `g₁, g₂` on compact `K` gives `IntegrableOn`.
  have hg₁_int : IntegrableOn g₁ K γ := hg₁.continuousOn.integrableOn_compact hKcomp
  have hg₂_int : IntegrableOn g₂ K γ := hg₂.continuousOn.integrableOn_compact hKcomp
  obtain ⟨M₁, hM₁⟩ := hKcomp.exists_bound_of_continuousOn hg₁.continuousOn
  -- Define `Φ(θ) = ∫_{K ∩ Hpos θ} g₁ dγ` and show it is continuous by DCT.
  let Φ : ℝ → ℝ := fun θ ↦ ∫ y in K ∩ Hpos θ, g₁ y ∂γ
  have hsplit_int : ∀ (g : E → ℝ), IntegrableOn g K γ → ∀ θ : ℝ,
      (∫ y in K ∩ Hpos θ, g y ∂γ) + (∫ y in K ∩ Hneg θ, g y ∂γ) = ∫ y in K, g y ∂γ := by
    intro g hg θ
    have h1 : (K ∩ Hpos θ) ∪ (K ∩ Hneg θ) = K := by
      ext y
      simp only [Set.mem_union, Set.mem_inter_iff]
      refine ⟨fun h ↦ h.elim And.left And.left, fun hK ↦ ?_⟩
      rcases le_total 0 (inner ℝ (Real.cos θ • u + Real.sin θ • v) (y - q₀)) with h | h
      · exact Or.inl ⟨hK, h⟩
      · exact Or.inr ⟨hK, h⟩
    have hdisj : AEDisjoint γ (K ∩ Hpos θ) (K ∩ Hneg θ) := by
      refine measure_mono_null (fun y hy ↦ ?_) (hhyper_null θ)
      exact le_antisymm hy.2.2 hy.1.2
    rw [← setIntegral_union₀ hdisj (hKm.inter (hHneg_cl θ).measurableSet).nullMeasurableSet
      (hg.mono_set Set.inter_subset_left) (hg.mono_set Set.inter_subset_left), h1]
  have hΦ_cont : Continuous Φ := by
    rw [continuous_iff_continuousAt]
    intro θ₀
    have hfn : ∀ θ : ℝ, Φ θ = ∫ y in K, (Hpos θ).indicator g₁ y ∂γ := fun θ ↦
      (setIntegral_indicator (hHpos_cl θ).measurableSet).symm
    have hΦ_eq : Φ = fun θ ↦ ∫ y in K, (Hpos θ).indicator g₁ y ∂γ := funext hfn
    rw [hΦ_eq]
    refine continuousAt_of_dominated (bound := fun _ ↦ max M₁ 0)
      (Eventually.of_forall fun θ ↦ (hg₁.aestronglyMeasurable.indicator (hHpos_cl θ).measurableSet))
      (Eventually.of_forall fun θ ↦ ae_restrict_of_forall_mem hKm fun y hy ↦ by
        by_cases h : y ∈ Hpos θ
        · rw [Set.indicator_of_mem h]; exact (hM₁ y hy).trans (le_max_left _ _)
        · rw [Set.indicator_of_notMem h, norm_zero]; exact le_max_right _ _)
      (integrableOn_const (measure_ne_top γ K)) ?_
    have hae : ∀ᵐ y ∂(γ.restrict K),
        inner ℝ (Real.cos θ₀ • u + Real.sin θ₀ • v) (y - q₀) ≠ 0 := by
      rw [ae_restrict_iff' hKm]
      filter_upwards [compl_mem_ae_iff.mpr (hhyper_null θ₀)] with y hy _
      exact hy
    filter_upwards [hae] with y hy
    have hcont_y : Continuous (fun θ : ℝ ↦ inner ℝ (Real.cos θ • u + Real.sin θ • v) (y - q₀)) :=
      ((Real.continuous_cos.smul continuous_const).add
        (Real.continuous_sin.smul continuous_const)).inner continuous_const
    rcases lt_or_gt_of_ne hy with hlt | hgt
    · have hy0 : y ∉ Hpos θ₀ := not_le.mpr hlt
      have hev : ∀ᶠ θ in 𝓝 θ₀, y ∉ Hpos θ := by
        filter_upwards [hcont_y.continuousAt.eventually (Iio_mem_nhds hlt)] with θ hθ
        exact not_le.mpr hθ
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with θ hθ
      rw [Set.indicator_of_notMem hθ, Set.indicator_of_notMem hy0]
    · have hy0 : y ∈ Hpos θ₀ := le_of_lt hgt
      have hev : ∀ᶠ θ in 𝓝 θ₀, y ∈ Hpos θ := by
        filter_upwards [hcont_y.continuousAt.eventually (Ioi_mem_nhds hgt)] with θ hθ
        exact le_of_lt hθ
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with θ hθ
      rw [Set.indicator_of_mem hθ, Set.indicator_of_mem hy0]
  have hΦ_pi : Φ Real.pi = (∫ y in K, g₁ y ∂γ) - Φ 0 := by
    have hHpi : Hpos Real.pi = Hneg 0 := by
      ext y; simp [Hpos, Hneg, Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero,
        inner_neg_left]
    have hs := hsplit_int g₁ hg₁_int 0
    dsimp only [Φ]; rw [hHpi]; linarith
  -- Apply IVT to `Φ` on `[0, π]` to hit `(1/2) ∫_K g₁`!
  have hhalf_mem : (1 / 2 : ℝ) * (∫ y in K, g₁ y ∂γ) ∈ Set.uIcc (Φ 0) (Φ Real.pi) := by
    rw [hΦ_pi]
    rcases le_total (Φ 0) ((∫ y in K, g₁ y ∂γ) - Φ 0) with h | h
    · rw [Set.uIcc_of_le h]; exact ⟨by linarith, by linarith⟩
    · rw [Set.uIcc_of_ge h]; exact ⟨by linarith, by linarith⟩
  obtain ⟨θ, _, hθ⟩ := intermediate_value_uIcc hΦ_cont.continuousOn hhalf_mem
  have hpos₁ : 0 < ∫ y in K ∩ Hpos θ, g₁ y ∂γ := by dsimp only [Φ] at hθ; linarith
  have hneg₁ : 0 < ∫ y in K ∩ Hneg θ, g₁ y ∂γ := by
    have := hsplit_int g₁ hg₁_int θ; dsimp only [Φ] at hθ; linarith
  have hsplit₂ := hsplit_int g₂ hg₂_int θ
  by_cases hpos₂ : 0 < ∫ y in K ∩ Hpos θ, g₂ y ∂γ
  · exact ⟨θ, true, hKcomp.inter_right (hHpos_cl θ), hKc.inter (hHpos_conv θ), hpos₁, hpos₂⟩
  · exact ⟨θ, false, hKcomp.inter_right (hHneg_cl θ), hKc.inter (hHneg_conv θ), hneg₁,
      by simp only [Bool.false_eq_true, ↓reduceIte]; linarith⟩

/-- One step of the Lovász–Simonovits bisection recursion, extracted as a top-level definition to
keep `whnf` fast in `lem_anti`. -/
private noncomputable def bisectStep {n : ℕ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (q₀ v₁ v₂ : EuclideanSpace ℝ (Fin n))
    (st : {K : Set (EuclideanSpace ℝ (Fin n)) // IsCompact K ∧ Convex ℝ K ∧
      0 < ∫ y in K, g₁ y ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ∧
      0 < ∫ y in K, g₂ y ∂stdGaussian (EuclideanSpace ℝ (Fin n))}) :
    {K : Set (EuclideanSpace ℝ (Fin n)) // IsCompact K ∧ Convex ℝ K ∧
      0 < ∫ y in K, g₁ y ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ∧
      0 < ∫ y in K, g₂ y ∂stdGaussian (EuclideanSpace ℝ (Fin n))} :=
  if h1 : v₁ ≠ 0 then
    let u := ‖v₁‖⁻¹ • v₁
    let w := v₂ - inner ℝ u v₂ • u
    if h2 : w ≠ 0 then
      let v := ‖w‖⁻¹ • w
      have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h1)]
      have hv : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h2)]
      have huv : inner ℝ u v = 0 := by
        dsimp only [v]
        rw [inner_smul_right,
          show inner ℝ u w = 0 from by
            dsimp only [w]
            rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow,
              mul_one, sub_self],
          mul_zero]
      have hex := exists_bisect_halfspace st.2.1 st.2.2.1 hg₁ hg₂
        st.2.2.2.1 st.2.2.2.2 q₀ u v hu hv huv
      let θ := hex.choose
      let sgn := hex.choose_spec.choose
      let z := Real.cos θ • u + Real.sin θ • v
      let H := if sgn then {y | 0 ≤ inner ℝ z (y - q₀)} else {y | inner ℝ z (y - q₀) ≤ 0}
      ⟨st.1 ∩ H, hex.choose_spec.choose_spec⟩
    else st
  else st

private theorem bisectStep_subset {n : ℕ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (q₀ v₁ v₂ : EuclideanSpace ℝ (Fin n))
    (st : {K : Set (EuclideanSpace ℝ (Fin n)) // IsCompact K ∧ Convex ℝ K ∧
      0 < ∫ y in K, g₁ y ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ∧
      0 < ∫ y in K, g₂ y ∂stdGaussian (EuclideanSpace ℝ (Fin n))}) :
    (bisectStep hg₁ hg₂ q₀ v₁ v₂ st).1 ⊆ st.1 := by
  by_cases h1 : v₁ ≠ 0
  · unfold bisectStep
    rw [dite_eq_left h1]
    dsimp only
    by_cases h2 : v₂ - inner ℝ (‖v₁‖⁻¹ • v₁) v₂ • (‖v₁‖⁻¹ • v₁) ≠ 0
    · rw [dite_eq_left h2]; exact Set.inter_subset_left
    · rw [dite_eq_right h2]
  · unfold bisectStep; rw [dite_eq_right h1]

private theorem bisectStep_spec {n : ℕ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (q₀ v₁ v₂ : EuclideanSpace ℝ (Fin n))
    (h1 : v₁ ≠ 0) (h2 : v₂ - inner ℝ (‖v₁‖⁻¹ • v₁) v₂ • (‖v₁‖⁻¹ • v₁) ≠ 0)
    (st : {K : Set (EuclideanSpace ℝ (Fin n)) // IsCompact K ∧ Convex ℝ K ∧
      0 < ∫ y in K, g₁ y ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ∧
      0 < ∫ y in K, g₂ y ∂stdGaussian (EuclideanSpace ℝ (Fin n))}) :
    let u := ‖v₁‖⁻¹ • v₁
    let w := v₂ - inner ℝ u v₂ • u
    let v := ‖w‖⁻¹ • w
    ∃ (θ : ℝ) (sgn : Bool),
      let z := Real.cos θ • u + Real.sin θ • v
      (bisectStep hg₁ hg₂ q₀ v₁ v₂ st).1 ⊆
        (if sgn then {y | 0 ≤ inner ℝ z (y - q₀)} else {y | inner ℝ z (y - q₀) ≤ 0}) := by
  dsimp only
  unfold bisectStep
  rw [dite_eq_left h1]
  dsimp only
  rw [dite_eq_left h2]
  exact ⟨_, _, Set.inter_subset_right⟩

/-- Final 1D-reduction contradiction for `lem_anti`, factored out to keep elaboration fast. -/
private theorem contradict_carbery_wright_1d {n d : ℕ} (hn_pos : 0 < n) (hd : 1 ≤ d)
    (p : MvPolynomial (Fin n) ℝ)
    {ε α : ℝ} (hε : 0 < ε) (hα_def : α = 500000 * (d : ℝ) * ε ^ (1 / (d : ℝ)))
    (q : ℝ[X]) (hq_deg : q.natDegree ≤ d)
    (x₀ w : EuclideanSpace ℝ (Fin n)) (hw_norm : ‖w‖ = 1)
    (hq_eval : ∀ t : ℝ, q.eval t = MvPolynomial.eval (WithLp.ofLp (x₀ + t • w)) p)
    (Kfin : Set (EuclideanSpace ℝ (Fin n))) (hKfin_comp : IsCompact Kfin)
    (hKfin_conv : Convex ℝ Kfin)
    (χ : ℝ → ℝ) (hχ_cont : Continuous χ) (hχ_le_one : ∀ u, χ u ≤ 1)
    (hχ_le_ind : ∀ u, χ u ≤ Set.indicator {t : ℝ | |t| ≤ 3 * ε / 2} (fun _ ↦ (1 : ℝ)) u)
    (hI1 : 0 < ∫ y in Kfin, (χ (MvPolynomial.eval (WithLp.ofLp y) p) - α)
      ∂stdGaussian (EuclideanSpace ℝ (Fin n)))
    (hI2 : 0 < ∫ y in Kfin, (MvPolynomial.eval (WithLp.ofLp y) p ^ 2 - 1 / 2)
      ∂stdGaussian (EuclideanSpace ℝ (Fin n)))
    (hclose1 : ∀ y ∈ Kfin,
      |MvPolynomial.eval (WithLp.ofLp y) p -
        MvPolynomial.eval (WithLp.ofLp (x₀ + inner ℝ w (y - x₀) • w)) p| < ε / 2)
    (hclose2 : ∀ y ∈ Kfin,
      |MvPolynomial.eval (WithLp.ofLp y) p ^ 2 -
        MvPolynomial.eval (WithLp.ofLp (x₀ + inner ℝ w (y - x₀) • w)) p ^ 2| < 1 / 4) :
    False := by
  let E := EuclideanSpace ℝ (Fin n)
  let γ : Measure E := stdGaussian E
  let pE : E → ℝ := fun y ↦ MvPolynomial.eval (WithLp.ofLp y) p
  let proj : E → E := fun y ↦ x₀ + inner ℝ w (y - x₀) • w
  have hpE_cont : Continuous pE :=
    (MvPolynomial.continuous_eval p).comp (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ))
  have hproj_cont : Continuous proj := by unfold proj; fun_prop
  have hKfin_meas : MeasurableSet Kfin := hKfin_comp.measurableSet
  have hKfin_pos : 0 < γ Kfin := by
    by_contra h0
    have hzero : γ Kfin = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    have hI := hI1
    rw [Measure.restrict_eq_zero.mpr hzero, integral_zero_measure] at hI
    exact lt_irrefl 0 hI
  have hKfin_real_pos : 0 < γ.real Kfin :=
    ENNReal.toReal_pos (ne_of_gt hKfin_pos) (measure_ne_top γ Kfin)
  obtain ⟨ρ, hρm, hρ_lc, hρ_prob, hpush⟩ :=
    exists_logConcave_marginal_of_convex hn_pos hKfin_meas hKfin_conv hKfin_pos x₀ w hw_norm
  let μ_K : Measure E := (γ Kfin)⁻¹ • γ.restrict Kfin
  have hμK_prob : IsProbabilityMeasure μ_K := ⟨by
    simp only [μ_K, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel (ne_of_gt hKfin_pos) (measure_ne_top γ Kfin)⟩
  have hproj_meas : Measurable (fun y : E ↦ inner ℝ w (y - x₀)) :=
    (continuous_const.inner (continuous_id.sub continuous_const)).measurable
  have hq_sq_cont : Continuous (fun t : ℝ ↦ (q.eval t) ^ 2) := (continuous_pow 2).comp q.continuous
  have hL2_gt : (1 / 4 : ℝ) < ∫ t : ℝ, (q.eval t) ^ 2 ∂(volume.withDensity ρ) := by
    rw [← hpush, integral_map hproj_meas.aemeasurable hq_sq_cont.aestronglyMeasurable]
    simp_rw [hq_eval]
    have hdiff_pt : ∀ y ∈ Kfin, pE y ^ 2 - 1 / 4 ≤ pE (proj y) ^ 2 := fun y hy ↦ by
      linarith [(abs_lt.mp (hclose2 y hy)).2]
    have hint1 : Integrable (fun y : E ↦ pE y ^ 2 - 1 / 4) μ_K :=
      (((hpE_cont.pow 2).sub continuous_const).continuousOn.integrableOn_compact
        hKfin_comp).smul_measure (ENNReal.inv_ne_top.mpr (ne_of_gt hKfin_pos))
    have hint2 : Integrable (fun y : E ↦ pE (proj y) ^ 2) μ_K :=
      (((hpE_cont.comp hproj_cont).pow 2).continuousOn.integrableOn_compact
        hKfin_comp).smul_measure (ENNReal.inv_ne_top.mpr (ne_of_gt hKfin_pos))
    have hae : ∀ᵐ y ∂μ_K, pE y ^ 2 - 1 / 4 ≤ pE (proj y) ^ 2 :=
      ae_iff.mpr (by
        rw [show μ_K = (γ Kfin)⁻¹ • γ.restrict Kfin from rfl, smul_apply, smul_eq_mul,
          ae_iff.mp (ae_restrict_of_forall_mem hKfin_meas hdiff_pt), mul_zero])
    have hmono := integral_mono_ae hint1 hint2 hae
    have hlhs : (1 / 4 : ℝ) < ∫ y : E, (pE y ^ 2 - 1 / 4) ∂μ_K := by
      have heq : ∫ y : E, (pE y ^ 2 - 1 / 4) ∂μ_K =
          (γ.real Kfin)⁻¹ * (∫ y in Kfin, (pE y ^ 2 - 1 / 2) ∂γ) + 1 / 4 := by
        dsimp only [μ_K]
        rw [integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def, smul_eq_mul]
        have hsub1 : ∫ y in Kfin, (pE y ^ 2 - 1 / 4) ∂γ =
            (∫ y in Kfin, (pE y ^ 2 - 1 / 2) ∂γ) + (1 / 4) * γ.real Kfin := by
          have hc1 : IntegrableOn (fun y : E ↦ pE y ^ 2 - 1 / 2) Kfin γ :=
            ((hpE_cont.pow 2).sub continuous_const).continuousOn.integrableOn_compact hKfin_comp
          have hc2 : IntegrableOn (fun _ : E ↦ (1 / 4 : ℝ)) Kfin γ :=
            integrableOn_const (measure_ne_top γ Kfin)
          have hsum := integral_add hc1 hc2
          rw [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ,
            ← measureReal_def, mul_comm (γ.real Kfin)] at hsum
          rw [← hsum]
          refine setIntegral_congr_fun hKfin_meas fun y _ ↦ by ring
        rw [hsub1, mul_add, mul_left_comm, inv_mul_cancel₀ hKfin_real_pos.ne', mul_one]
      rw [heq]; have : 0 < (γ.real Kfin)⁻¹ * ∫ y in Kfin, (pE y ^ 2 - 1 / 2) ∂γ := by positivity
      linarith
    exact hlhs.trans_le hmono
  have hprob_gt : α < (volume.withDensity ρ).real {t : ℝ | |q.eval t| ≤ 2 * ε} := by
    have hm2 : MeasurableSet {t : ℝ | |q.eval t| ≤ 2 * ε} :=
      (isClosed_le q.continuous.abs continuous_const).measurableSet
    rw [← hpush, measureReal_def, Measure.map_apply hproj_meas hm2, ← measureReal_def]
    have hpt : ∀ y ∈ Kfin, χ (pE y) ≤
        Set.indicator ((fun y : E ↦ inner ℝ w (y - x₀)) ⁻¹' {t : ℝ | |q.eval t| ≤ 2 * ε})
          (fun _ ↦ (1 : ℝ)) y := fun y hy ↦ by
      by_cases hsmall : |pE y| ≤ 3 * ε / 2
      · have h1 := hclose1 y hy
        have hq_le : |q.eval (inner ℝ w (y - x₀))| ≤ 2 * ε := by
          rw [hq_eval]
          have : |pE (proj y)| ≤ |pE y| + |pE y - pE (proj y)| := by
            linarith [abs_sub_abs_le_abs_sub (pE (proj y)) (pE y),
              abs_sub_comm (pE (proj y)) (pE y)]
          linarith
        rw [Set.indicator_of_mem (by simpa using hq_le)]
        exact hχ_le_one (pE y)
      · have h0 : χ (pE y) ≤ 0 := by
          have := hχ_le_ind (pE y)
          rwa [Set.indicator_of_notMem hsmall] at this
        exact h0.trans (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    have hint_χ : Integrable (fun y : E ↦ χ (pE y)) μ_K :=
      ((hχ_cont.comp hpE_cont).continuousOn.integrableOn_compact hKfin_comp).smul_measure
        (ENNReal.inv_ne_top.mpr (ne_of_gt hKfin_pos))
    have hint_ind : Integrable (Set.indicator
        ((fun y : E ↦ inner ℝ w (y - x₀)) ⁻¹' {t : ℝ | |q.eval t| ≤ 2 * ε})
        (fun _ ↦ (1 : ℝ))) μ_K :=
      (integrable_const (1 : ℝ)).indicator (hproj_meas hm2)
    have hae : ∀ᵐ y ∂μ_K, χ (pE y) ≤
        Set.indicator ((fun y : E ↦ inner ℝ w (y - x₀)) ⁻¹' {t : ℝ | |q.eval t| ≤ 2 * ε})
          (fun _ ↦ (1 : ℝ)) y :=
      ae_iff.mpr (by
        rw [show μ_K = (γ Kfin)⁻¹ • γ.restrict Kfin from rfl, smul_apply, smul_eq_mul,
          ae_iff.mp (ae_restrict_of_forall_mem hKfin_meas hpt), mul_zero])
    have hmono := integral_mono_ae hint_χ hint_ind hae
    rw [integral_indicator_const _ (hproj_meas hm2), smul_eq_mul, mul_one] at hmono
    have hχ_gt : α < ∫ y : E, χ (pE y) ∂μ_K := by
      have heq : ∫ y : E, χ (pE y) ∂μ_K =
          (γ.real Kfin)⁻¹ * (∫ y in Kfin, (χ (pE y) - α) ∂γ) + α := by
        dsimp only [μ_K]
        rw [integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def, smul_eq_mul]
        have hsub1 : ∫ y in Kfin, χ (pE y) ∂γ =
            (∫ y in Kfin, (χ (pE y) - α) ∂γ) + α * γ.real Kfin := by
          have hc1 : IntegrableOn (fun y : E ↦ χ (pE y) - α) Kfin γ :=
            ((hχ_cont.comp hpE_cont).sub continuous_const).continuousOn.integrableOn_compact
              hKfin_comp
          have hc2 : IntegrableOn (fun _ : E ↦ α) Kfin γ :=
            integrableOn_const (measure_ne_top γ Kfin)
          have hsum := integral_add hc1 hc2
          rw [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ,
            ← measureReal_def, mul_comm (γ.real Kfin)] at hsum
          rw [← hsum]
          refine setIntegral_congr_fun hKfin_meas fun y _ ↦ by ring
        rw [hsub1, mul_add, mul_left_comm, inv_mul_cancel₀ hKfin_real_pos.ne', mul_one]
      rw [heq]; have : 0 < (γ.real Kfin)⁻¹ * ∫ y in Kfin, (χ (pE y) - α) ∂γ := by positivity
      linarith
    exact hχ_gt.trans_le hmono
  have hnorm_gt : (1 / 2 : ℝ) < Real.sqrt (∫ t : ℝ, (q.eval t) ^ 2 ∂(volume.withDensity ρ)) := by
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) hL2_gt
  have hcw := carbery_wright_1d hρm hρ_lc hρ_prob hd q hq_deg (by positivity : 0 < 2 * ε)
    (by linarith)
  have hcw_le : 56160 * (d : ℝ) *
      (2 * ε / Real.sqrt (∫ t : ℝ, (q.eval t) ^ 2 ∂(volume.withDensity ρ))) ^ (1 / (d : ℝ)) ≤
        α := by
    have hdiv : 2 * ε / Real.sqrt (∫ t : ℝ, (q.eval t) ^ 2 ∂(volume.withDensity ρ)) ≤ 4 * ε := by
      rw [div_le_iff₀ (by linarith)]
      have : 2 * ε = 4 * ε * (1 / 2) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hnorm_gt.le (by positivity)
    have h4pow : (4 : ℝ) ^ (1 / (d : ℝ)) ≤ 4 := by
      calc (4 : ℝ) ^ (1 / (d : ℝ)) ≤ (4 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (div_le_one_of_le₀ (by exact_mod_cast hd) (by positivity))
        _ = 4 := Real.rpow_one 4
    rw [hα_def]
    calc 56160 * (d : ℝ) *
            (2 * ε / Real.sqrt (∫ t : ℝ, (q.eval t) ^ 2 ∂(volume.withDensity ρ))) ^ (1 / (d : ℝ))
        ≤ 56160 * (d : ℝ) * (4 * ε) ^ (1 / (d : ℝ)) := by gcongr
      _ = 56160 * (d : ℝ) * ((4 : ℝ) ^ (1 / (d : ℝ)) * ε ^ (1 / (d : ℝ))) := by
          rw [Real.mul_rpow (by norm_num) hε.le]
      _ ≤ 56160 * (d : ℝ) * (4 * ε ^ (1 / (d : ℝ))) := by gcongr
      _ ≤ 500000 * (d : ℝ) * ε ^ (1 / (d : ℝ)) := by
          have : (0 : ℝ) ≤ (d : ℝ) * ε ^ (1 / (d : ℝ)) := by positivity
          linarith
  linarith

/-- **Lemma 2.7** (`lem:anti`, Carbery–Wright anticoncentration, `preliminary.tex:113-118`):
for any multivariate polynomial `p : ℝ^n → ℝ` of degree `≤ d` (`d ≥ 1`) with Gaussian `L²` norm
`‖p‖₂ = 1` and any `ε > 0`, `Pr_{y ~ 𝒩(0,1)^n}[|p(y)| ≤ ε] ≤ 500000 · d · ε^{1/d}`. -/
theorem lem_anti {n d : ℕ} (hd : 1 ≤ d) (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ d)
    (hp2 : gaussL2Norm p = 1) {ε : ℝ} (hε : 0 < ε) :
    (stdGaussPi n).real {y : Fin n → ℝ | |MvPolynomial.eval y p| ≤ ε} ≤
      500000 * (d : ℝ) * ε ^ (1 / (d : ℝ)) := by
  classical
  set α : ℝ := 500000 * (d : ℝ) * ε ^ (1 / (d : ℝ))
  have hα_pos : 0 < α := by positivity
  by_cases hα1 : 1 ≤ α
  · exact ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans hα1
  have hα_lt1 : α < 1 := not_le.mp hα1
  -- Case `n = 0`: `p` is constant with `|p| = 1`; if `ε ≥ 1` then `α ≥ 500000 ≥ 1`, else empty!
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hc : ∀ y : Fin 0 → ℝ, |MvPolynomial.eval y p| = 1 := by
      have hsq : (MvPolynomial.eval (fun i : Fin 0 ↦ i.elim0) p) ^ 2 = 1 := by
        have h1 : gaussL2Norm p ^ 2 = 1 := by rw [hp2]; norm_num
        rw [gaussL2Norm_sq] at h1
        have hconst : ∀ y : Fin 0 → ℝ, (MvPolynomial.eval y p) ^ 2 =
            (MvPolynomial.eval (fun i : Fin 0 ↦ i.elim0) p) ^ 2 := fun y ↦ by
          have hy : y = fun i : Fin 0 ↦ i.elim0 := funext fun i ↦ i.elim0
          rw [hy]
        simp_rw [hconst] at h1
        rwa [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
      intro y
      have hy : y = fun i : Fin 0 ↦ i.elim0 := funext fun i ↦ i.elim0
      rw [hy, ← Real.sqrt_sq_eq_abs, hsq, Real.sqrt_one]
    have hε_lt1 : ε < 1 := by
      by_contra hge
      have h1 : (1 : ℝ) ≤ ε ^ (1 / (d : ℝ)) := Real.one_le_rpow (not_lt.mp hge) (by positivity)
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have : 1 ≤ α := by dsimp only [α]; nlinarith
      linarith
    have hempty : {y : Fin 0 → ℝ | |MvPolynomial.eval y p| ≤ ε} = ∅ := by
      ext y; simp [hc y, not_le.mpr hε_lt1]
    rw [hempty, measureReal_empty]; exact hα_pos.le
  -- Transport to `E = EuclideanSpace ℝ (Fin n)` with `γ = stdGaussian E`.
  let E := EuclideanSpace ℝ (Fin n)
  let γ : Measure E := stdGaussian E
  let pE : E → ℝ := fun y ↦ MvPolynomial.eval (WithLp.ofLp y) p
  have hpE_cont : Continuous pE :=
    (MvPolynomial.continuous_eval p).comp (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ))
  have hpE_sq_cont : Continuous (fun y : E ↦ pE y ^ 2) := (continuous_pow 2).comp hpE_cont
  have hmp : MeasurePreserving (WithLp.toLp 2 : (Fin n → ℝ) → E) (stdGaussPi n) γ :=
    measurePreserving_toLp_pi_gaussianReal (Fin n)
  have hS_meas_pi : MeasurableSet {y : Fin n → ℝ | |MvPolynomial.eval y p| ≤ ε} :=
    (isClosed_le (MvPolynomial.continuous_eval p).abs continuous_const).measurableSet
  have hS_meas_E : MeasurableSet {y : E | |pE y| ≤ ε} :=
    (isClosed_le hpE_cont.abs continuous_const).measurableSet
  have hprob_eq : (stdGaussPi n).real {y : Fin n → ℝ | |MvPolynomial.eval y p| ≤ ε} =
      γ.real {y : E | |pE y| ≤ ε} := by
    rw [measureReal_def, measureReal_def, ← hmp.map_eq,
      Measure.map_apply (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable hS_meas_E]
    rfl
  have hpE_sq_int : Integrable (fun y : E ↦ pE y ^ 2) γ := by
    rw [← hmp.map_eq, integrable_map_measure hpE_sq_cont.aestronglyMeasurable
      (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.aemeasurable]
    simpa [Function.comp_def, pE, sq] using integrable_eval_stdGaussPi (p * p)
  have hpE_L2 : ∫ y : E, pE y ^ 2 ∂γ = 1 := by
    rw [← hmp.map_eq, integral_map
      (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.aemeasurable
      hpE_sq_cont.aestronglyMeasurable]
    have h1 : gaussL2Norm p ^ 2 = 1 := by rw [hp2]; norm_num
    rwa [gaussL2Norm_sq] at h1
  rw [hprob_eq]
  -- Case `n = 1`: direct from `carbery_wright_1d`!
  by_cases hn1 : n = 1
  · subst hn1
    let q : ℝ[X] := MvPolynomial.eval₂Hom Polynomial.C (fun _ : Fin 1 ↦ Polynomial.X) p
    have hq_eval_gen : ∀ (r : MvPolynomial (Fin 1) ℝ) (t : ℝ),
        (MvPolynomial.eval₂Hom Polynomial.C (fun _ : Fin 1 ↦ Polynomial.X) r).eval t =
          MvPolynomial.eval (fun _ : Fin 1 ↦ t) r := fun r t ↦ by
      induction r using MvPolynomial.induction_on with
      | C a => simp
      | add p₁ p₂ h₁ h₂ => rw [map_add, Polynomial.eval_add, map_add, h₁, h₂]
      | mul_X p₁ i h₁ =>
        rw [map_mul, Polynomial.eval_mul, map_mul, h₁, MvPolynomial.eval₂Hom_X',
          Polynomial.eval_X, MvPolynomial.eval_X]
    have hq_eval : ∀ t : ℝ, q.eval t = MvPolynomial.eval (fun _ : Fin 1 ↦ t) p := hq_eval_gen p
    have hq_deg : q.natDegree ≤ d := by
      have h1 : q = ∑ s ∈ p.support, Polynomial.C (p.coeff s) * Polynomial.X ^ (s 0) := by
        dsimp only [q]
        conv_lhs => rw [MvPolynomial.as_sum p]
        rw [map_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fin.prod_univ_one]
      rw [h1]
      refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun s hs ↦ ?_)
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_X_pow]
      have := (MvPolynomial.le_totalDegree hs).trans hp
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_one] at this
    have h1d_map : (stdGaussPi 1).map (fun y : Fin 1 → ℝ ↦ y 0) = gaussianReal 0 1 := by
      simpa [stdGaussPi_eq_pi] using
        (MeasureTheory.measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0).map_eq
    have hprob1 : γ.real {y : E | |pE y| ≤ ε} =
        (volume.withDensity (gaussianPDF 0 1)).real {t : ℝ | |q.eval t| ≤ ε} := by
      rw [← hprob_eq, ← gaussianReal_of_var_ne_zero 0 one_ne_zero, ← h1d_map,
        measureReal_def, measureReal_def,
        Measure.map_apply (measurable_pi_apply 0)
          (isClosed_le q.continuous.abs continuous_const).measurableSet]
      congr 2; ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hq_eval]
      have hy : y = fun _ : Fin 1 ↦ y 0 := funext fun i ↦ by rw [Fin.eq_zero i]
      conv_lhs => rw [hy]
    have hq_sq_cont : Continuous (fun t : ℝ ↦ (q.eval t) ^ 2) :=
      (continuous_pow 2).comp q.continuous
    have hL2_1 : ∫ t : ℝ, (q.eval t) ^ 2 ∂(volume.withDensity (gaussianPDF 0 1)) = 1 := by
      rw [← gaussianReal_of_var_ne_zero 0 one_ne_zero, ← h1d_map,
        integral_map (measurable_pi_apply 0).aemeasurable hq_sq_cont.aestronglyMeasurable]
      have hfn : (fun y : Fin 1 → ℝ ↦ (q.eval (y 0)) ^ 2) =
          fun y ↦ (MvPolynomial.eval y p) ^ 2 := by
        ext y; rw [hq_eval]
        have hy : y = fun _ : Fin 1 ↦ y 0 := funext fun i ↦ by rw [Fin.eq_zero i]
        conv_rhs => rw [hy]
      rw [hfn]
      have h1 : gaussL2Norm p ^ 2 = 1 := by rw [hp2]; norm_num
      rwa [gaussL2Norm_sq] at h1
    rw [hprob1]
    have hgauss_prob : ∫⁻ t : ℝ, gaussianPDF 0 1 t = 1 := by
      simp
    have hcw := carbery_wright_1d (measurable_gaussianPDF 0 1) logConcave_gaussianPDF_std
      hgauss_prob hd q hq_deg hε (by rw [hL2_1, Real.sqrt_one]; exact one_pos)
    rw [hL2_1, Real.sqrt_one, div_one] at hcw
    exact hcw.trans (by dsimp only [α]; gcongr; norm_num)
  -- Case `n ≥ 2`: finite-step Lovász–Simonovits bisection localization!
  have hn2 : 2 ≤ n := by omega
  by_contra hcontra
  have hgt_α : α < γ.real {y : E | |pE y| ≤ ε} := not_le.mp hcontra
  -- Continuous ramp `χ` with `1_{{|u| ≤ ε}} ≤ χ(u) ≤ 1_{{|u| ≤ 3ε/2}}`.
  let χ : ℝ → ℝ := fun u ↦ max 0 (min 1 ((3 * ε / 2 - |u|) / (ε / 2)))
  have hχ_cont : Continuous χ :=
    continuous_const.max (continuous_const.min
      (((continuous_const.sub continuous_abs).div_const (ε / 2))))
  have hχ_ge : ∀ u : ℝ, Set.indicator {t : ℝ | |t| ≤ ε} (fun _ ↦ (1 : ℝ)) u ≤ χ u := fun u ↦ by
    by_cases hu : |u| ≤ ε
    · rw [Set.indicator_of_mem hu]
      have h1 : (1 : ℝ) ≤ (3 * ε / 2 - |u|) / (ε / 2) := by
        rw [one_le_div (by positivity)]; linarith
      simp [χ, min_eq_left h1]
    · rw [Set.indicator_of_notMem hu]; exact le_max_left _ _
  have hχ_le_ind : ∀ u : ℝ, χ u ≤ Set.indicator {t : ℝ | |t| ≤ 3 * ε / 2} (fun _ ↦ (1 : ℝ)) u := by
    intro u
    by_cases hu : |u| ≤ 3 * ε / 2
    · rw [Set.indicator_of_mem hu]; exact max_le (by norm_num) (min_le_left _ _)
    · rw [Set.indicator_of_notMem hu]
      have hneg : (3 * ε / 2 - |u|) / (ε / 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [not_le.mp hu]) (by positivity)
      exact max_le le_rfl ((min_le_right _ _).trans hneg)
  let g₁ : E → ℝ := fun y ↦ χ (pE y) - α
  let g₂ : E → ℝ := fun y ↦ pE y ^ 2 - 1 / 2
  have hg₁_cont : Continuous g₁ := (hχ_cont.comp hpE_cont).sub continuous_const
  have hg₂_cont : Continuous g₂ := (hpE_cont.pow 2).sub continuous_const
  have hχ_int : Integrable (fun y : E ↦ χ (pE y)) γ := by
    refine Integrable.of_bound (hχ_cont.comp hpE_cont).aestronglyMeasurable 1
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le (by norm_num) (min_le_left _ _)
  have hg₁_int : Integrable g₁ γ := hχ_int.sub (integrable_const α)
  have hg₂_int : Integrable g₂ γ := hpE_sq_int.sub (integrable_const (1 / 2 : ℝ))
  have hg₁_pos_univ : 0 < ∫ y : E, g₁ y ∂γ := by
    have h1 : γ.real {y : E | |pE y| ≤ ε} ≤ ∫ y : E, χ (pE y) ∂γ := by
      have hind_int : Integrable (Set.indicator {y : E | |pE y| ≤ ε} (fun _ ↦ (1 : ℝ))) γ :=
        (integrable_const (1 : ℝ)).indicator hS_meas_E
      calc γ.real {y : E | |pE y| ≤ ε}
          = ∫ y : E, Set.indicator {y : E | |pE y| ≤ ε} (fun _ ↦ (1 : ℝ)) y ∂γ := by
            rw [integral_indicator_const _ hS_meas_E, smul_eq_mul, mul_one]
        _ ≤ ∫ y : E, χ (pE y) ∂γ := integral_mono hind_int hχ_int fun y ↦ by
            by_cases hy : |pE y| ≤ ε
            · simpa [hy] using hχ_ge (pE y)
            · simpa [hy] using hχ_ge (pE y)
    rw [show ∫ y : E, g₁ y ∂γ = (∫ y : E, χ (pE y) ∂γ) - α by
      rw [integral_sub hχ_int (integrable_const α), integral_const, probReal_univ,
        smul_eq_mul, one_mul]]
    linarith
  have hg₂_pos_univ : 0 < ∫ y : E, g₂ y ∂γ := by
    rw [show ∫ y : E, g₂ y ∂γ = (∫ y : E, pE y ^ 2 ∂γ) - 1 / 2 by
      rw [integral_sub hpE_sq_int (integrable_const _), integral_const, probReal_univ,
        smul_eq_mul, one_mul], hpE_L2]
    norm_num
  -- Choose a closed ball `K₀ = Metric.closedBall 0 R₀` where BOTH integrals are strictly positive!
  have htend_ball : ∀ (g : E → ℝ), Integrable g γ →
      Tendsto (fun R : ℕ ↦ ∫ y in Metric.closedBall (0 : E) (R : ℝ), g y ∂γ) atTop
        (𝓝 (∫ y : E, g y ∂γ)) := by
    intro g hg
    have hrew : ∀ R : ℕ, ∫ y in Metric.closedBall (0 : E) (R : ℝ), g y ∂γ =
        ∫ y : E, (Metric.closedBall (0 : E) (R : ℝ)).indicator g y ∂γ := fun R ↦
      (integral_indicator Metric.isClosed_closedBall.measurableSet).symm
    simp_rw [hrew]
    refine tendsto_integral_of_dominated_convergence (fun y ↦ ‖g y‖)
      (fun R ↦ hg.aestronglyMeasurable.indicator Metric.isClosed_closedBall.measurableSet)
      hg.norm (fun R ↦ Eventually.of_forall fun y ↦ ?_) (Eventually.of_forall fun y ↦ ?_)
    · by_cases hy : y ∈ Metric.closedBall (0 : E) (R : ℝ)
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy, norm_zero]; exact norm_nonneg _
    · refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil ‖y‖) fun R hR ↦ ?_
      have hy : y ∈ Metric.closedBall (0 : E) (R : ℝ) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (Nat.le_ceil ‖y‖).trans (by exact_mod_cast hR)
      exact Set.indicator_of_mem hy g
  obtain ⟨R₀, hR₀_1, hR₀_2⟩ : ∃ R₀ : ℕ,
      0 < ∫ y in Metric.closedBall (0 : E) (R₀ : ℝ), g₁ y ∂γ ∧
      0 < ∫ y in Metric.closedBall (0 : E) (R₀ : ℝ), g₂ y ∂γ := by
    have hev1 := (htend_ball g₁ hg₁_int).eventually (Ioi_mem_nhds hg₁_pos_univ)
    have hev2 := (htend_ball g₂ hg₂_int).eventually (Ioi_mem_nhds hg₂_pos_univ)
    rcases (hev1.and hev2).exists with ⟨R₀, h1, h2⟩
    exact ⟨R₀, h1, h2⟩
  let K₀ : Set E := Metric.closedBall (0 : E) (R₀ : ℝ)
  have hK₀_comp : IsCompact K₀ := isCompact_closedBall 0 (R₀ : ℝ)
  have hK₀_conv : Convex ℝ K₀ := convex_closedBall 0 (R₀ : ℝ)
  -- Enumerate all rational triples `(q₀, q₁, q₂) ∈ (Fin n → ℚ)³`.
  let Q3 := (Fin n → ℚ) × (Fin n → ℚ) × (Fin n → ℚ)
  have hQ3_count : Countable Q3 := inferInstance
  have hQ3_nonempty : Nonempty Q3 := ⟨(0, 0, 0)⟩
  let enum : ℕ → Q3 := (exists_surjective_nat Q3).choose
  have henum_surj : Function.Surjective enum := (exists_surjective_nat Q3).choose_spec
  let toE : (Fin n → ℚ) → E := fun q ↦ WithLp.toLp 2 (fun i ↦ (q i : ℝ))
  -- Build the nested sequence `K : ℕ → Set E` by recursion via `bisectStep`!
  let State := {K : Set E // IsCompact K ∧ Convex ℝ K ∧
    0 < ∫ y in K, g₁ y ∂γ ∧ 0 < ∫ y in K, g₂ y ∂γ}
  let step : ℕ → State → State := fun m st ↦
    let trip := enum m
    bisectStep hg₁_cont hg₂_cont (toE trip.1) (toE trip.2.1) (toE trip.2.2) st
  let seq : ℕ → State := Nat.rec ⟨K₀, hK₀_comp, hK₀_conv, hR₀_1, hR₀_2⟩ step
  have hseq_anti : Antitone (fun m ↦ (seq m).1) := antitone_nat_of_succ_le fun m ↦
    bisectStep_subset hg₁_cont hg₂_cont _ _ _ (seq m)
  have hseq_ne : ∀ m, (seq m).1.Nonempty := fun m ↦ by
    by_contra hempty
    have h0 := (seq m).2.2.2.1
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, Measure.restrict_empty,
      integral_zero_measure] at h0
    exact lt_irrefl 0 h0
  let L_inf : Set E := ⋂ m : ℕ, (seq m).1
  have hL_ne : L_inf.Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun m ↦ (seq m).1) (fun m ↦ hseq_anti (Nat.le_succ m)) hseq_ne
      (seq 0).2.1 (fun m ↦ (seq m).2.1.isClosed)
  -- Show no three points of `L_inf` can be non-collinear!
  have hcollinear : ∀ a b c : E, a ∈ L_inf → b ∈ L_inf → c ∈ L_inf →
      ∃ t₁ t₂ : ℝ, (t₁ ≠ 0 ∨ t₂ ≠ 0) ∧ t₁ • (b - a) + t₂ • (c - a) = 0 := by
    intro a b c ha hb hc
    by_contra hli
    push Not at hli
    have hba_ne : b - a ≠ 0 := fun h ↦ hli 1 0 (Or.inl one_ne_zero) (by simp [h])
    let xmid : E := ((1 : ℝ) / 3) • (a + b + c)
    let e₁ : E := ‖b - a‖⁻¹ • (b - a)
    have he₁ : ‖e₁‖ = 1 := by simp [e₁, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hba_ne)]
    let c₁ : ℝ := inner ℝ e₁ (c - a)
    let w0 : E := (c - a) - c₁ • e₁
    have hw0_ne : w0 ≠ 0 := by
      intro h0
      have h1 : c - a = c₁ • e₁ := sub_eq_zero.mp h0
      have h2 : c - a = (c₁ * ‖b - a‖⁻¹) • (b - a) := by
        rw [h1]; dsimp only [e₁]; rw [smul_smul]
      exact hli (-(c₁ * ‖b - a‖⁻¹)) 1 (Or.inr one_ne_zero)
        (by rw [h2, one_smul, ← add_smul, neg_add_cancel, zero_smul])
    let e₂ : E := ‖w0‖⁻¹ • w0
    have he₂ : ‖e₂‖ = 1 := by simp [e₂, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0_ne)]
    have he12 : inner ℝ e₁ e₂ = 0 := by
      have hw0_orth : inner ℝ e₁ w0 = 0 := by
        dsimp only [w0]
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he₁, one_pow, mul_one]
        exact sub_self c₁
      dsimp only [e₂]
      rw [inner_smul_right, hw0_orth, mul_zero]
    -- On `[0, 2π]`, `θ ↦ min (⟪z(θ), a - xmid⟫) (min (⟪z(θ), b - xmid⟫) (⟪z(θ), c - xmid⟫))` is `<
    -- 0`!
    let fmin : ℝ → ℝ := fun θ ↦
      let z := Real.cos θ • e₁ + Real.sin θ • e₂
      min (inner ℝ z (a - xmid)) (min (inner ℝ z (b - xmid)) (inner ℝ z (c - xmid)))
    have hfmin_cont : Continuous fmin := by
      have hz : Continuous (fun θ : ℝ ↦ Real.cos θ • e₁ + Real.sin θ • e₂) :=
        (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
      exact (hz.inner continuous_const).min
        ((hz.inner continuous_const).min (hz.inner continuous_const))
    have hfmin_neg : ∀ θ : ℝ, fmin θ < 0 := by
      intro θ
      let z := Real.cos θ • e₁ + Real.sin θ • e₂
      have hsum0 : inner ℝ z (a - xmid) + inner ℝ z (b - xmid) + inner ℝ z (c - xmid) = 0 := by
        rw [← inner_add_right, ← inner_add_right]
        have : (a - xmid) + (b - xmid) + (c - xmid) = 0 := by dsimp only [xmid]; module
        rw [this, inner_zero_right]
      by_contra hge
      have hnn := not_lt.mp hge
      have ha0 : 0 ≤ inner ℝ z (a - xmid) := hnn.trans (min_le_left _ _)
      have hb0 : 0 ≤ inner ℝ z (b - xmid) := hnn.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hc0 : 0 ≤ inner ℝ z (c - xmid) := hnn.trans ((min_le_right _ _).trans (min_le_right _ _))
      have ha_eq : inner ℝ z (a - xmid) = 0 := by linarith
      have hb_eq : inner ℝ z (b - xmid) = 0 := by linarith
      have hc_eq : inner ℝ z (c - xmid) = 0 := by linarith
      have hba_z : inner ℝ z (b - a) = 0 := by
        rw [show b - a = (b - xmid) - (a - xmid) by abel, inner_sub_right, hb_eq, ha_eq, sub_zero]
      have hca_z : inner ℝ z (c - a) = 0 := by
        rw [show c - a = (c - xmid) - (a - xmid) by abel, inner_sub_right, hc_eq, ha_eq, sub_zero]
      have hze1_0 : inner ℝ z e₁ = 0 := by
        change inner ℝ z (‖b - a‖⁻¹ • (b - a)) = 0
        rw [inner_smul_right, hba_z, mul_zero]
      have horth_comb : ∀ (x y : E) (s t : ℝ), ‖x‖ = 1 → ‖y‖ = 1 → inner ℝ x y = 0 →
          inner ℝ (s • x + t • y) x = s ∧ inner ℝ (s • x + t • y) y = t := fun x y s t hx hy hxy ↦
        ⟨by rw [inner_add_left, inner_smul_left, inner_smul_left]
            simp [hx, real_inner_comm, hxy],
         by rw [inner_add_left, inner_smul_left, inner_smul_left]
            simp [hy, hxy]⟩
      have hcomb := horth_comb e₁ e₂ (Real.cos θ) (Real.sin θ) he₁ he₂ he12
      have hcos0 : Real.cos θ = 0 := by linarith [hcomb.1]
      have hsin0 : Real.sin θ = 0 := by
        have hzw0 : inner ℝ z w0 = 0 := by
          change inner ℝ z ((c - a) - c₁ • e₁) = 0
          rw [inner_sub_right, inner_smul_right, hca_z, hze1_0, mul_zero, sub_zero]
        have hze2_0 : inner ℝ z e₂ = 0 := by
          change inner ℝ z (‖w0‖⁻¹ • w0) = 0
          rw [inner_smul_right, hzw0, mul_zero]
        linarith [hcomb.2]
      have := Real.sin_sq_add_cos_sq θ
      rw [hsin0, hcos0] at this; norm_num at this
    obtain ⟨θ_max, _, hθ_max⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_isMaxOn
      ⟨0, le_rfl, by positivity⟩ hfmin_cont.continuousOn
    set r : ℝ := -fmin θ_max
    have hr_pos : 0 < r := neg_pos.mpr (hfmin_neg θ_max)
    have hfmin_le : ∀ θ : ℝ, fmin θ ≤ -r := fun θ ↦ by
      -- Periodicity of `cos, sin` by `2π`.
      set k' : ℤ := Int.floor (θ / (2 * Real.pi))
      set θ' : ℝ := θ - k' * (2 * Real.pi)
      have hmem : θ' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
        have h1 := Int.floor_le (θ / (2 * Real.pi))
        have h2 := Int.lt_floor_add_one (θ / (2 * Real.pi))
        have h2pi : 0 < 2 * Real.pi := by positivity
        rw [le_div_iff₀ h2pi] at h1
        rw [div_lt_iff₀ h2pi] at h2
        exact ⟨by dsimp only [θ']; linarith, by dsimp only [θ']; linarith⟩
      have hper : fmin θ = fmin θ' := by
        dsimp only [fmin, θ']
        rw [Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
      rw [hper]; exact (hθ_max hmem).trans (by dsimp only [r]; linarith)
    -- Approximate `xmid, e₁, e₂` by rationals!
    have hrat_approx : ∀ (x : E) {δ : ℝ}, 0 < δ → ∃ q : Fin n → ℚ, ‖toE q - x‖ < δ := by
      intro x δ hδ
      have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
      have hcoord : ∀ i : Fin n, ∃ r : ℚ, |(r : ℝ) - x.ofLp i| < δ / (n : ℝ) := fun i ↦ by
        obtain ⟨r, hr1, hr2⟩ :=
          exists_rat_btwn (show x.ofLp i - δ / (n : ℝ) < x.ofLp i + δ / (n : ℝ) by
          have : (0 : ℝ) < δ / (n : ℝ) := by positivity
          linarith)
        exact ⟨r, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
      choose q hq using hcoord
      refine ⟨q, ?_⟩
      rw [EuclideanSpace.norm_eq]
      have hsum : ∑ i : Fin n, ‖(toE q - x).ofLp i‖ ^ 2 < δ ^ 2 := by
        calc ∑ i : Fin n, ‖(toE q - x).ofLp i‖ ^ 2
            < ∑ _i : Fin n, (δ / (n : ℝ)) ^ 2 := by
              refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
              have hi : ‖(toE q - x).ofLp i‖ = |(q i : ℝ) - x.ofLp i| := rfl
              rw [hi]; exact pow_lt_pow_left₀ (hq i) (abs_nonneg _) two_ne_zero
          _ = (n : ℝ) * (δ / (n : ℝ)) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ δ ^ 2 := by
              have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
              have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
              rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
              nlinarith [sq_nonneg δ]
      exact (Real.sqrt_lt' hδ).mpr hsum
    set M_pts : ℝ := 1 + max ‖a - xmid‖ (max ‖b - xmid‖ ‖c - xmid‖)
    have hM_pts_pos : 0 < M_pts := by positivity
    set δ₀ : ℝ := min (1 / 16) (r / (48 * M_pts))
    have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by positivity)
    obtain ⟨q₀, hq₀⟩ := hrat_approx xmid hδ₀_pos
    obtain ⟨q₁, hq₁⟩ := hrat_approx e₁ hδ₀_pos
    obtain ⟨q₂, hq₂⟩ := hrat_approx e₂ hδ₀_pos
    obtain ⟨m, hm⟩ := henum_surj (q₀, q₁, q₂)
    let v₁ := toE q₁
    let v₂ := toE q₂
    have hv₁_norm : 7 / 8 < ‖v₁‖ ∧ ‖v₁‖ < 9 / 8 := by
      have h1 := norm_sub_norm_le v₁ e₁
      have h2 := norm_sub_norm_le e₁ v₁
      rw [norm_sub_rev] at h2
      have hδ8 : δ₀ ≤ 1 / 16 := min_le_left _ _
      rw [he₁] at h1 h2; exact ⟨by linarith, by linarith⟩
    have hv₁_ne : v₁ ≠ 0 := norm_ne_zero_iff.mp (by linarith [hv₁_norm.1])
    let u := ‖v₁‖⁻¹ • v₁
    have hu_norm : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₁_ne)]
    have hu_diff : ‖u - e₁‖ < 3 * δ₀ := by
      have h1 : u - e₁ = ‖v₁‖⁻¹ • (v₁ - e₁) + (‖v₁‖⁻¹ - 1) • e₁ := by
        dsimp only [u]; module
      rw [h1]
      calc ‖‖v₁‖⁻¹ • (v₁ - e₁) + (‖v₁‖⁻¹ - 1) • e₁‖
          ≤ ‖‖v₁‖⁻¹ • (v₁ - e₁)‖ + ‖(‖v₁‖⁻¹ - 1) • e₁‖ := norm_add_le _ _
        _ = ‖v₁‖⁻¹ * ‖v₁ - e₁‖ + |‖v₁‖⁻¹ - 1| * 1 := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr (by linarith [hv₁_norm.1])),
              Real.norm_eq_abs, he₁]
        _ = ‖v₁‖⁻¹ * ‖v₁ - e₁‖ + ‖v₁‖⁻¹ * |1 - ‖v₁‖| := by
            rw [mul_one, show ‖v₁‖⁻¹ - 1 =
              ‖v₁‖⁻¹ * (1 - ‖v₁‖) by field_simp [ne_of_gt (by linarith [hv₁_norm.1] : 0 < ‖v₁‖)],
              abs_mul, abs_of_pos (inv_pos.mpr (by linarith [hv₁_norm.1]))]
        _ < (8 / 7 : ℝ) * δ₀ + (8 / 7 : ℝ) * δ₀ := by
            have hinv : ‖v₁‖⁻¹ < 8 / 7 := by
              rw [inv_lt_comm₀ (by linarith [hv₁_norm.1]) (by norm_num)]; linarith [hv₁_norm.1]
            have habs : |1 - ‖v₁‖| < δ₀ := by
              rw [abs_lt]; constructor <;> linarith [norm_sub_norm_le v₁ e₁, norm_sub_norm_le e₁ v₁,
                norm_sub_rev e₁ v₁, he₁]
            have hlt1 : ‖v₁‖⁻¹ * ‖v₁ - e₁‖ < (8 / 7 : ℝ) * δ₀ := by
              calc ‖v₁‖⁻¹ * ‖v₁ - e₁‖ < ‖v₁‖⁻¹ * δ₀ :=
                mul_lt_mul_of_pos_left hq₁ (inv_pos.mpr (by linarith [hv₁_norm.1]))
                _ < (8 / 7 : ℝ) * δ₀ := mul_lt_mul_of_pos_right hinv hδ₀_pos
            have hlt2 : ‖v₁‖⁻¹ * |1 - ‖v₁‖| < (8 / 7 : ℝ) * δ₀ := by
              calc ‖v₁‖⁻¹ * |1 - ‖v₁‖| < ‖v₁‖⁻¹ * δ₀ :=
                mul_lt_mul_of_pos_left habs (inv_pos.mpr (by linarith [hv₁_norm.1]))
                _ < (8 / 7 : ℝ) * δ₀ := mul_lt_mul_of_pos_right hinv hδ₀_pos
            linarith
        _ ≤ 3 * δ₀ := by linarith
    let w := v₂ - inner ℝ u v₂ • u
    have hw_diff : ‖w - e₂‖ < 5 * δ₀ := by
      have hinner_bd : |inner ℝ u v₂| < 4 * δ₀ := by
        have h1 : inner ℝ u v₂ = inner ℝ (u - e₁) e₂ + inner ℝ u (v₂ - e₂) := by
          rw [inner_sub_left, inner_sub_right, he12, sub_zero]; ring
        rw [h1]
        calc |inner ℝ (u - e₁) e₂ + inner ℝ u (v₂ - e₂)|
            ≤ |inner ℝ (u - e₁) e₂| + |inner ℝ u (v₂ - e₂)| := abs_add_le _ _
          _ ≤ ‖u - e₁‖ * ‖e₂‖ + ‖u‖ * ‖v₂ - e₂‖ :=
              add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
          _ < 3 * δ₀ + δ₀ := by rw [he₂, hu_norm, mul_one, one_mul]; linarith
          _ = 4 * δ₀ := by ring
      calc ‖w - e₂‖ = ‖(v₂ - e₂) - inner ℝ u v₂ • u‖ := by dsimp only [w]; congr 1; abel
        _ ≤ ‖v₂ - e₂‖ + ‖inner ℝ u v₂ • u‖ := norm_sub_le _ _
        _ = ‖v₂ - e₂‖ + |inner ℝ u v₂| * 1 := by rw [norm_smul, Real.norm_eq_abs, hu_norm]
        _ < δ₀ + 4 * δ₀ := by linarith
        _ = 5 * δ₀ := by ring
    have hsub_comm : ∀ x y : E, ‖x‖ - ‖y‖ ≤ ‖y - x‖ := fun x y ↦ by
      rw [norm_sub_rev]; exact norm_sub_norm_le x y
    have hw_norm : 1 / 2 < ‖w‖ := by
      have h1 : ‖e₂‖ - ‖w‖ ≤ ‖w - e₂‖ := hsub_comm e₂ w
      rw [he₂] at h1
      have hδ16 : δ₀ ≤ 1 / 16 := min_le_left _ _
      linarith
    have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    let v := ‖w‖⁻¹ • w
    have hv_norm : ‖v‖ = 1 := by
      simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
    have hv_diff : ‖v - e₂‖ < 20 * δ₀ := by
      have h1 : v - e₂ = ‖w‖⁻¹ • (w - e₂) + (‖w‖⁻¹ - 1) • e₂ := by dsimp only [v]; module
      rw [h1]
      have hinv : ‖w‖⁻¹ < 2 := by rw [inv_lt_comm₀ (by linarith) (by norm_num)]; linarith
      have habs : |1 - ‖w‖| < 5 * δ₀ := by
        have h1' : ‖w‖ - ‖e₂‖ ≤ ‖w - e₂‖ := norm_sub_norm_le w e₂
        have h2' : ‖e₂‖ - ‖w‖ ≤ ‖w - e₂‖ := hsub_comm e₂ w
        rw [he₂] at h1' h2'
        rw [abs_lt]; constructor <;> linarith
      calc ‖‖w‖⁻¹ • (w - e₂) + (‖w‖⁻¹ - 1) • e₂‖
          ≤ ‖‖w‖⁻¹ • (w - e₂)‖ + ‖(‖w‖⁻¹ - 1) • e₂‖ := norm_add_le _ _
        _ = ‖w‖⁻¹ * ‖w - e₂‖ + ‖w‖⁻¹ * |1 - ‖w‖| := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith)),
              Real.norm_eq_abs, he₂, mul_one,
              show ‖w‖⁻¹ - 1 = ‖w‖⁻¹ * (1 - ‖w‖) by field_simp [ne_of_gt (by linarith : 0 < ‖w‖)],
              abs_mul, abs_of_pos (inv_pos.mpr (by linarith))]
        _ < 2 * (5 * δ₀) + 2 * (5 * δ₀) := by
            have hlt1 : ‖w‖⁻¹ * ‖w - e₂‖ < 2 * (5 * δ₀) := by
              calc ‖w‖⁻¹ * ‖w - e₂‖ < ‖w‖⁻¹ * (5 * δ₀) :=
                mul_lt_mul_of_pos_left hw_diff (inv_pos.mpr (by linarith))
                _ < 2 * (5 * δ₀) := mul_lt_mul_of_pos_right hinv (by positivity)
            have hlt2 : ‖w‖⁻¹ * |1 - ‖w‖| < 2 * (5 * δ₀) := by
              calc ‖w‖⁻¹ * |1 - ‖w‖| < ‖w‖⁻¹ * (5 * δ₀) :=
                mul_lt_mul_of_pos_left habs (inv_pos.mpr (by linarith))
                _ < 2 * (5 * δ₀) := mul_lt_mul_of_pos_right hinv (by positivity)
            linarith
        _ = 20 * δ₀ := by ring
    -- At step `m`, `seq (m + 1) ⊆ H` separates `{a, b, c}`!
    have hpert : ∀ (θ : ℝ) (p' : E), p' ∈ ({a, b, c} : Set E) →
        |inner ℝ (Real.cos θ • u + Real.sin θ • v) (p' - toE q₀) -
          inner ℝ (Real.cos θ • e₁ + Real.sin θ • e₂) (p' - xmid)| < r := by
      intro θ p' hp'
      let z := Real.cos θ • u + Real.sin θ • v
      let z₀ := Real.cos θ • e₁ + Real.sin θ • e₂
      have hz_diff : ‖z - z₀‖ < 23 * δ₀ := by
        have h1 : z - z₀ = Real.cos θ • (u - e₁) + Real.sin θ • (v - e₂) := by
          dsimp only [z, z₀]; module
        rw [h1]
        have hcu : ‖Real.cos θ • (u - e₁)‖ = |Real.cos θ| * ‖u - e₁‖ := by
          rw [norm_smul, Real.norm_eq_abs]
        have hsv : ‖Real.sin θ • (v - e₂)‖ = |Real.sin θ| * ‖v - e₂‖ := by
          rw [norm_smul, Real.norm_eq_abs]
        calc ‖Real.cos θ • (u - e₁) + Real.sin θ • (v - e₂)‖
            ≤ ‖Real.cos θ • (u - e₁)‖ + ‖Real.sin θ • (v - e₂)‖ := norm_add_le _ _
          _ = |Real.cos θ| * ‖u - e₁‖ + |Real.sin θ| * ‖v - e₂‖ := by rw [hcu, hsv]
          _ ≤ 1 * ‖u - e₁‖ + 1 * ‖v - e₂‖ :=
              add_le_add (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one θ) (norm_nonneg _))
                (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one θ) (norm_nonneg _))
          _ < 23 * δ₀ := by linarith
      have hz_norm1 : ‖z‖ ≤ 2 := by
        have hcu : ‖Real.cos θ • u‖ = |Real.cos θ| := by
          rw [norm_smul, Real.norm_eq_abs, hu_norm, mul_one]
        have hsv : ‖Real.sin θ • v‖ = |Real.sin θ| := by
          rw [norm_smul, Real.norm_eq_abs, hv_norm, mul_one]
        calc ‖z‖ ≤ ‖Real.cos θ • u‖ + ‖Real.sin θ • v‖ := norm_add_le _ _
          _ = |Real.cos θ| + |Real.sin θ| := by rw [hcu, hsv]
          _ ≤ 2 := by linarith [Real.abs_cos_le_one θ, Real.abs_sin_le_one θ]
      have hp'_bd : ‖p' - xmid‖ ≤ M_pts := by
        dsimp only [M_pts]
        rcases hp' with hpa | hpb | hpc
        · rw [hpa]; linarith [le_max_left ‖a - xmid‖ (max ‖b - xmid‖ ‖c - xmid‖)]
        · rw [hpb]
          linarith [le_trans (le_max_left ‖b - xmid‖ ‖c - xmid‖) (le_max_right ‖a - xmid‖ _)]
        · rw [hpc]
          linarith [le_trans (le_max_right ‖b - xmid‖ ‖c - xmid‖) (le_max_right ‖a - xmid‖ _)]
      have hdecomp : inner ℝ z (p' - toE q₀) - inner ℝ z₀ (p' - xmid) =
          inner ℝ (z - z₀) (p' - xmid) - inner ℝ z (toE q₀ - xmid) := by
        simp only [inner_sub_left, inner_sub_right]; ring
      rw [hdecomp]
      calc |inner ℝ (z - z₀) (p' - xmid) - inner ℝ z (toE q₀ - xmid)|
          ≤ |inner ℝ (z - z₀) (p' - xmid)| + |inner ℝ z (toE q₀ - xmid)| := abs_sub _ _
        _ ≤ ‖z - z₀‖ * ‖p' - xmid‖ + ‖z‖ * ‖toE q₀ - xmid‖ :=
            add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
        _ < (23 * δ₀) * M_pts + 2 * δ₀ := by
            have h1 : ‖z - z₀‖ * ‖p' - xmid‖ < (23 * δ₀) * M_pts := by
              calc ‖z - z₀‖ * ‖p' - xmid‖ ≤ ‖z - z₀‖ * M_pts :=
                    mul_le_mul_of_nonneg_left hp'_bd (norm_nonneg _)
                _ < (23 * δ₀) * M_pts := mul_lt_mul_of_pos_right hz_diff hM_pts_pos
            have h2 : ‖z‖ * ‖toE q₀ - xmid‖ < 2 * δ₀ := by
              calc ‖z‖ * ‖toE q₀ - xmid‖ ≤ 2 * ‖toE q₀ - xmid‖ :=
                    mul_le_mul_of_nonneg_right hz_norm1 (norm_nonneg _)
                _ < 2 * δ₀ := mul_lt_mul_of_pos_left hq₀ (by norm_num)
            linarith
        _ ≤ 25 * δ₀ * M_pts := by
            have hM1 : 1 ≤ M_pts := by
              dsimp only [M_pts]
              linarith [le_max_left ‖a - xmid‖ (max ‖b - xmid‖ ‖c - xmid‖), norm_nonneg (a - xmid)]
            have h2le : 2 * δ₀ ≤ 2 * δ₀ * M_pts := by
              simpa [mul_one] using mul_le_mul_of_nonneg_left hM1 (by positivity : 0 ≤ 2 * δ₀)
            linarith
        _ < r := by
            have hδr : δ₀ ≤ r / (48 * M_pts) := min_le_right _ _
            have : 25 * δ₀ * M_pts ≤ 25 * (r / (48 * M_pts)) * M_pts := by gcongr
            have hsimp : 25 * (r / (48 * M_pts)) * M_pts = (25 / 48 : ℝ) * r := by
              field_simp [hM_pts_pos.ne']
            linarith
    -- Unpack `step m (seq m)` cleanly via `bisectStep_spec`!
    have ha_m1 : a ∈ (bisectStep hg₁_cont hg₂_cont (toE q₀) v₁ v₂ (seq m)).1 := by
      have h := Set.mem_iInter.mp ha (m + 1)
      change a ∈ (step m (seq m)).1 at h
      dsimp only [step] at h; rw [hm] at h; exact h
    have hb_m1 : b ∈ (bisectStep hg₁_cont hg₂_cont (toE q₀) v₁ v₂ (seq m)).1 := by
      have h := Set.mem_iInter.mp hb (m + 1)
      change b ∈ (step m (seq m)).1 at h
      dsimp only [step] at h; rw [hm] at h; exact h
    have hc_m1 : c ∈ (bisectStep hg₁_cont hg₂_cont (toE q₀) v₁ v₂ (seq m)).1 := by
      have h := Set.mem_iInter.mp hc (m + 1)
      change c ∈ (step m (seq m)).1 at h
      dsimp only [step] at h; rw [hm] at h; exact h
    obtain ⟨θ, sgn, hsub_H⟩ :=
      bisectStep_spec hg₁_cont hg₂_cont (toE q₀) v₁ v₂ hv₁_ne hw_ne (seq m)
    cases sgn with
    | true =>
      have ha' : 0 ≤ inner ℝ (Real.cos θ • u + Real.sin θ • v) (a - toE q₀) := by
        simpa using hsub_H ha_m1
      have hb' : 0 ≤ inner ℝ (Real.cos θ • u + Real.sin θ • v) (b - toE q₀) := by
        simpa using hsub_H hb_m1
      have hc' : 0 ≤ inner ℝ (Real.cos θ • u + Real.sin θ • v) (c - toE q₀) := by
        simpa using hsub_H hc_m1
      have hmin_le := hfmin_le θ
      dsimp only [fmin] at hmin_le
      have hpa := (abs_lt.mp (hpert θ a (Or.inl rfl))).2
      have hpb := (abs_lt.mp (hpert θ b (Or.inr (Or.inl rfl)))).2
      have hpc := (abs_lt.mp (hpert θ c (Or.inr (Or.inr rfl)))).2
      rcases le_total (inner ℝ (Real.cos θ • e₁ + Real.sin θ • e₂) (a - xmid))
        (min (inner ℝ (Real.cos θ • e₁ + Real.sin θ • e₂) (b - xmid))
          (inner ℝ (Real.cos θ • e₁ + Real.sin θ • e₂) (c - xmid))) with h1 | h1
      · rw [min_eq_left h1] at hmin_le; linarith
      · rw [min_eq_right h1] at hmin_le
        rcases le_total (inner ℝ (Real.cos θ • e₁ + Real.sin θ • e₂) (b - xmid))
          (inner ℝ (Real.cos θ • e₁ + Real.sin θ • e₂) (c - xmid)) with h2 | h2
        · rw [min_eq_left h2] at hmin_le; linarith
        · rw [min_eq_right h2] at hmin_le; linarith
    | false =>
      have ha' : inner ℝ (Real.cos θ • u + Real.sin θ • v) (a - toE q₀) ≤ 0 := by
        simpa using hsub_H ha_m1
      have hb' : inner ℝ (Real.cos θ • u + Real.sin θ • v) (b - toE q₀) ≤ 0 := by
        simpa using hsub_H hb_m1
      have hc' : inner ℝ (Real.cos θ • u + Real.sin θ • v) (c - toE q₀) ≤ 0 := by
        simpa using hsub_H hc_m1
      have hmin_le := hfmin_le (θ + Real.pi)
      dsimp only [fmin] at hmin_le
      simp only [Real.cos_add_pi, Real.sin_add_pi, neg_smul, ← neg_add, inner_neg_left] at hmin_le
      have hpa := (abs_lt.mp (hpert θ a (Or.inl rfl))).1
      have hpb := (abs_lt.mp (hpert θ b (Or.inr (Or.inl rfl)))).1
      have hpc := (abs_lt.mp (hpert θ c (Or.inr (Or.inr rfl)))).1
      rcases le_total (-inner ℝ (Real.cos θ • e₁ + Real.sin θ • e₂) (a - xmid))
        (min (-inner ℝ (Real.cos θ • e₁ + Real.sin θ • e₂) (b - xmid))
          (-inner ℝ (Real.cos θ • e₁ + Real.sin θ • e₂) (c - xmid))) with h1 | h1
      · rw [min_eq_left h1] at hmin_le; linarith
      · rw [min_eq_right h1] at hmin_le
        rcases le_total (-inner ℝ (Real.cos θ • e₁ + Real.sin θ • e₂) (b - xmid))
          (-inner ℝ (Real.cos θ • e₁ + Real.sin θ • e₂) (c - xmid)) with h2 | h2
        · rw [min_eq_left h2] at hmin_le; linarith
        · rw [min_eq_right h2] at hmin_le; linarith
  -- Hence `L_inf` lies on a single line `x₀ + ℝ • w` with `‖w‖ = 1`!
  obtain ⟨x₀, hx₀⟩ := hL_ne
  obtain ⟨w, hw_norm, hL_line⟩ : ∃ w : E, ‖w‖ = 1 ∧
    ∀ y ∈ L_inf, y = x₀ + inner ℝ w (y - x₀) • w := by
    by_cases h1 : ∃ x₁ ∈ L_inf, x₁ ≠ x₀
    · rcases h1 with ⟨x₁, hx₁, hne⟩
      let w : E := ‖x₁ - x₀‖⁻¹ • (x₁ - x₀)
      have hw : ‖w‖ = 1 := by
        simp [w, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))]
      refine ⟨w, hw, fun y hy ↦ ?_⟩
      obtain ⟨t₁, t₂, ht12, hlin⟩ := hcollinear x₀ x₁ y hx₀ hx₁ hy
      have ht₂ : t₂ ≠ 0 := by
        intro h0; subst h0
        have ht₁ : t₁ ≠ 0 := ht12.resolve_right (not_not.mpr rfl)
        rw [zero_smul, add_zero] at hlin
        exact sub_ne_zero.mpr hne ((smul_eq_zero.mp hlin).resolve_left ht₁)
      have hyt : y - x₀ = (-(t₁ / t₂) * ‖x₁ - x₀‖) • w := by
        have h1' : y - x₀ = (-(t₁ / t₂)) • (x₁ - x₀) := by
          have : t₂ • (y - x₀) = (-t₁) • (x₁ - x₀) := by
            rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hlin
          have h2 := congrArg (fun v : E ↦ t₂⁻¹ • v) this
          simp only [smul_smul, inv_mul_cancel₀ ht₂, one_smul] at h2
          rw [h2]; congr 1; ring
        rw [h1']; dsimp only [w]
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)),
          mul_one]
      have hcoeff : inner ℝ w (y - x₀) = -(t₁ / t₂) * ‖x₁ - x₀‖ := by
        rw [hyt, inner_smul_right, real_inner_self_eq_norm_sq, hw, one_pow, mul_one]
      rw [hcoeff, ← hyt]; abel
    · push Not at h1
      let w : E := WithLp.toLp 2 (fun i : Fin n ↦ if i.1 = 0 then (1 : ℝ) else 0)
      have hw : ‖w‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        have hsum : ∑ i : Fin n, ‖w.ofLp i‖ ^ 2 = 1 := by
          rw [Finset.sum_eq_single (⟨0, hn_pos⟩ : Fin n)]
          · simp [w]
          · intro i _ hi; simp [w, Fin.val_ne_of_ne hi]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum, Real.sqrt_one]
      refine ⟨w, hw, fun y hy ↦ ?_⟩
      rw [h1 y hy]; simp
  -- Define 1D restriction polynomial `q(t) = p(x₀ + t • w)` of degree `≤ d`.
  let q : ℝ[X] := MvPolynomial.aeval (fun i : Fin n ↦
    Polynomial.C (x₀.ofLp i) + Polynomial.C (w.ofLp i) * Polynomial.X) p
  have hq_eval_gen : ∀ (r : MvPolynomial (Fin n) ℝ) (t : ℝ),
      (MvPolynomial.aeval (fun i : Fin n ↦
        Polynomial.C (x₀.ofLp i) + Polynomial.C (w.ofLp i) * Polynomial.X) r).eval t =
        MvPolynomial.eval (WithLp.ofLp (x₀ + t • w)) r := fun r t ↦ by
    induction r using MvPolynomial.induction_on with
    | C a => simp
    | add p₁ p₂ h₁ h₂ => rw [map_add, Polynomial.eval_add, map_add, h₁, h₂]
    | mul_X p₁ i h₁ =>
      have hcoord : (x₀ + t • w).ofLp i = x₀.ofLp i + t * w.ofLp i := rfl
      simp only [map_mul, Polynomial.eval_mul, h₁, MvPolynomial.aeval_X, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X, MvPolynomial.eval_X, hcoord]
      ring
  have hq_eval : ∀ t : ℝ, q.eval t = pE (x₀ + t • w) := hq_eval_gen p
  have hq_deg : q.natDegree ≤ d := by
    have h1 : q = ∑ s ∈ p.support, Polynomial.C (p.coeff s) *
        ∏ i : Fin n, (Polynomial.C (x₀.ofLp i) +
          Polynomial.C (w.ofLp i) * Polynomial.X) ^ (s i) := by
      dsimp only [q]
      conv_lhs => rw [MvPolynomial.as_sum p]
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Polynomial.smul_eq_C_mul,
        mul_one, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    rw [h1]
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun s hs ↦ ?_)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
    calc ∑ i : Fin n, ((Polynomial.C (x₀.ofLp i) +
      Polynomial.C (w.ofLp i) * Polynomial.X) ^ s i).natDegree
        ≤ ∑ i : Fin n, s i := by
          refine Finset.sum_le_sum fun i _ ↦ (Polynomial.natDegree_pow_le).trans ?_
          have hlin : (Polynomial.C (x₀.ofLp i) +
            Polynomial.C (w.ofLp i) * Polynomial.X).natDegree ≤ 1 :=
            (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
              ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
          exact (Nat.mul_le_mul_left _ hlin).trans (by simp)
      _ = s.sum fun _ e ↦ e := by rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      _ ≤ d := (MvPolynomial.le_totalDegree hs).trans hp
  -- By uniform continuity on a compact ball containing `K₀` and its line projections, find `δ > 0`.
  let proj : E → E := fun y ↦ x₀ + inner ℝ w (y - x₀) • w
  have hproj_cont : Continuous proj := by
    unfold proj
    fun_prop
  let B_big : Set E := Metric.closedBall (0 : E) (2 * (R₀ : ℝ) + 2 * ‖x₀‖ + 1)
  have hB_big_comp : IsCompact B_big := isCompact_closedBall _ _
  have hK₀_in_B : ∀ y ∈ K₀, y ∈ B_big ∧ proj y ∈ B_big := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    refine ⟨by rw [Metric.mem_closedBall, dist_zero_right]; linarith [norm_nonneg x₀], ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖x₀ + inner ℝ w (y - x₀) • w‖
        ≤ ‖x₀‖ + |inner ℝ w (y - x₀)| * ‖w‖ :=
          (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs])
      _ ≤ ‖x₀‖ + (‖w‖ * ‖y - x₀‖) * ‖w‖ := by gcongr; exact abs_real_inner_le_norm _ _
      _ = ‖x₀‖ + ‖y - x₀‖ := by rw [hw_norm, one_mul, mul_one]
      _ ≤ ‖x₀‖ + (‖y‖ + ‖x₀‖) := by gcongr; exact norm_sub_le _ _
      _ ≤ 2 * (R₀ : ℝ) + 2 * ‖x₀‖ + 1 := by linarith
  have huc1 : UniformContinuousOn pE B_big :=
    hB_big_comp.uniformContinuousOn_of_continuous hpE_cont.continuousOn
  have huc2 : UniformContinuousOn (fun y ↦ pE y ^ 2) B_big :=
    hB_big_comp.uniformContinuousOn_of_continuous (hpE_cont.pow 2).continuousOn
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp huc1 (ε / 2) (by positivity)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.uniformContinuousOn_iff.mp huc2 (1 / 4) (by norm_num)
  set δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  -- Open tube `U = {y | ‖y - proj y‖ < δ}` contains `L_inf`, so some finite `seq m₀ ⊆ U`!
  let U : Set E := {y : E | ‖y - proj y‖ < δ}
  have hU_open : IsOpen U := isOpen_lt (continuous_id.sub hproj_cont).norm continuous_const
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, (seq m₀).1 ⊆ U := by
    by_contra hno; push Not at hno
    have hne' : ∀ m, ((seq m).1 \ U).Nonempty := fun m ↦ Set.sdiff_nonempty.mpr (hno m)
    have hcomp0 : IsCompact ((seq 0).1 \ U) := (seq 0).2.1.diff hU_open
    have hclosed : ∀ m, IsClosed ((seq m).1 \ U) := fun m ↦ (seq m).2.1.isClosed.sdiff hU_open
    have hinter := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun m ↦ (seq m).1 \ U) (fun m ↦ Set.sdiff_subset_sdiff_left (hseq_anti (Nat.le_succ m)))
      hne' hcomp0 hclosed
    rcases hinter with ⟨y, hy⟩
    have hyL : y ∈ L_inf := Set.mem_iInter.mpr fun m ↦ (Set.mem_iInter.mp hy m).1
    have hyU : y ∉ U := (Set.mem_iInter.mp hy 0).2
    apply hyU
    have hy_eq := hL_line y hyL
    change ‖y - proj y‖ < δ
    rw [show y - proj y = 0 from sub_eq_zero.mpr hy_eq, norm_zero]
    exact hδ_pos
  -- Invoke `contradict_carbery_wright_1d` on `Kfin := (seq m₀).1`!
  have hKfin_sub : (seq m₀).1 ⊆ K₀ := hseq_anti (Nat.zero_le m₀)
  exact contradict_carbery_wright_1d hn_pos hd p hε rfl q hq_deg x₀ w hw_norm hq_eval
    (seq m₀).1 (seq m₀).2.1 (seq m₀).2.2.1 χ hχ_cont
    (fun _ ↦ max_le (by norm_num) (min_le_left _ _)) hχ_le_ind
    (seq m₀).2.2.2.1 (seq m₀).2.2.2.2
    (fun y hy ↦ by
      have hdist : dist y (proj y) < δ₁ := by
        rw [dist_eq_norm]; exact lt_of_lt_of_le (hm₀ hy) (min_le_left _ _)
      have hB := hK₀_in_B y (hKfin_sub hy)
      simpa only [Real.dist_eq, pE, proj] using hδ₁ y hB.1 (proj y) hB.2 hdist)
    (fun y hy ↦ by
      have hdist : dist y (proj y) < δ₂ := by
        rw [dist_eq_norm]; exact lt_of_lt_of_le (hm₀ hy) (min_le_right _ _)
      have hB := hK₀_in_B y (hKfin_sub hy)
      simpa only [Real.dist_eq, pE, proj] using hδ₂ y hB.1 (proj y) hB.2 hdist)

end Papers.arxiv_2504_10904
