module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Snježana Maksimović, "Asymptotic results
   for the distributional fractional Stockwell and fractional wavelet transforms",
   arXiv:2509.17909v1, https://arxiv.org/abs/2509.17909. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_17909/README.md.
-/

public import PaperLib.Analysis.Distribution.SchwartzSpace.Nuclear
public import Papers.arxiv_2509_17909.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Quasiasymptotics, Banach–Steinhaus Equicontinuity, and Parametric Tempered Integrals

This module develops the functional-analytic and asymptotic prerequisites for `arXiv:2509.17909v1`
under standard Lean axioms:

1. **Banach–Steinhaus equicontinuity on `𝓢(ℝ, ℂ)`**: Since `𝓢(ℝ, ℂ)` is a Fréchet space
   (`SchwartzMap.isFrechetSpace`), hence Baire and barrelled (`IsFrechetSpace.barrelledSpace`),
   any pointwise bounded family in `𝓢'(ℝ, ℂ)` is uniformly bounded by a single finite supremum of
   Schwartz seminorms (`exists_finset_seminorm_bound_of_pointwise_bounded`). Moreover, any family
   `T : ℝ → 𝓢'(ℝ, ℂ)` converging pointwise as `ε → 0⁺` or `λ → +∞` is uniformly bounded by a
   finite supremum of Schwartz seminorms near the limit
   (`exists_pos_finset_seminorm_bound_of_tendsto_zero`,
   `exists_atTop_finset_seminorm_bound_of_tendsto`) and defines a continuous linear limit
   functional in `𝓢'(ℝ, ℂ)` (`temperedDistributionOfTendsto`).
2. **Strong convergence of chirp, modulation, and translation perturbations in `𝓢(ℝ, ℂ)`**:
   `chirpCLM a ψ → ψ` as `a → 0` (`tendsto_chirpCLM_zero`), `modulateCLM a ψ → ψ` as `a → 0`
   (`tendsto_modulateCLM_zero`), and `SchwartzMap.compSubConstCLM ℂ a ψ → ψ` as `a → 0`
   (`tendsto_compSubConstCLM_zero`).
3. **Lemma 2.1**: Both the forward direction (`lemma_2_1_forward`) and the converse
   direction under local boundedness in `𝓢'(ℝ, ℂ)` (`lemma_2_1_converse`, `lemma_2_1_iff`) hold
   unconditionally on `𝓢'(ℝ, ℂ)`.
4. **Parametric Bochner integral commutation with `f ∈ 𝓢'(ℝ, ℂ)`**: Via `Seminorm.LocalCompletion`,
   if `Φ : α → 𝓢(ℝ, ℂ)` is continuous on a second-countable Borel space and every Schwartz
   seminorm `p ↦ SchwartzMap.seminorm ℂ k n (Φ p)` is integrable, then for any `ψ : 𝓢(ℝ, ℂ)`
   representing the pointwise integral `ψ t = ∫ p, Φ p t ∂μ`, we have
   `f ψ = ∫ p, f (Φ p) ∂μ` (`tempered_apply_of_pointwise_integral`).

## Main declarations

* `exists_finset_seminorm_bound`: finite-seminorm bound for a single `f : 𝓢'(ℝ, ℂ)`.
* `exists_finset_seminorm_bound_of_pointwise_bounded`: Banach–Steinhaus uniform seminorm bound.
* `temperedDistributionOfTendsto`: Banach–Steinhaus limit functional in `𝓢'(ℝ, ℂ)`.
* `exists_pos_finset_seminorm_bound_of_tendsto_zero`: Baire–Banach–Steinhaus local uniform bound
  near `0⁺`.
* `exists_atTop_finset_seminorm_bound_of_tendsto`: Baire–Banach–Steinhaus uniform bound near `+∞`.
* `tendsto_chirpCLM_zero`, `tendsto_modulateCLM_zero`, `tendsto_compSubConstCLM_zero`:
  strong convergence of chirp, modulation, and translation perturbations in `𝓢(ℝ, ℂ)`.
* `lemma_2_1_forward`, `lemma_2_1_converse`, `lemma_2_1_iff`: Lemma 2.1.
* `tempered_apply_of_pointwise_integral`: commutation of `f : 𝓢'(ℝ, ℂ)` with Bochner integrals.
* `hasQuasiasymptoticAtZero_div_const`, `hasQuasiasymptoticAtTop_div_const`: positive-dilation
  rules for quasiasymptotics.

## Source correspondence

* `Asymptotic_results_FRST_and_FRWT.tex` (`arXiv:2509.17909v1`):
  * Lemma 2.1 (`\label{l1}`, lines 184–199): `lemma_2_1_forward`, `lemma_2_1_converse`,
    `lemma_2_1_iff`.

## Formalization Notes

None in Section 2 (`Lemma 2.1` holds unconditionally on `𝓢'(ℝ, ℂ)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_17909

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff NNReal Pointwise SchwartzMap Topology

/-! ### 1. Seminorm bounds and Banach–Steinhaus equicontinuity on `𝓢(ℝ, ℂ)` -/

/-- Every tempered distribution `f : 𝓢'(ℝ, ℂ)` is bounded by a finite supremum of Schwartz
seminorms. -/
theorem exists_finset_seminorm_bound (f : 𝓢'(ℝ, ℂ)) :
    ∃ (I : Finset (ℕ × ℕ)) (C : ℝ≥0), ∀ ψ : 𝓢(ℝ, ℂ),
      ‖f ψ‖ ≤ (C : ℝ) * (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) ψ := by
  let q : Seminorm ℂ 𝓢(ℝ, ℂ) := (normSeminorm ℂ ℂ).comp f.toLinearMap
  have hq : Continuous q := continuous_norm.comp f.continuous
  obtain ⟨I, C, _, hle⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ ℝ ℂ) q hq
  exact ⟨I, C, fun ψ ↦ hle ψ⟩

/-- **Banach–Steinhaus uniform seminorm bound on `𝓢(ℝ, ℂ)`**: any family `T : ι → 𝓢'(ℝ, ℂ)` that
is pointwise bounded on `S : Set ι` is uniformly bounded on `S` by a single finite supremum of
Schwartz seminorms. -/
theorem exists_finset_seminorm_bound_of_pointwise_bounded {ι : Type*} {S : Set ι}
    {T : ι → 𝓢'(ℝ, ℂ)} (hbdd : ∀ ψ : 𝓢(ℝ, ℂ), ∃ M : ℝ, ∀ i ∈ S, ‖T i ψ‖ ≤ M) :
    ∃ (I : Finset (ℕ × ℕ)) (C : ℝ≥0), ∀ i ∈ S, ∀ ψ : 𝓢(ℝ, ℂ),
      ‖T i ψ‖ ≤ (C : ℝ) * (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) ψ := by
  have hfrechet : IsFrechetSpace ℂ 𝓢(ℝ, ℂ) := SchwartzMap.isFrechetSpace
  have hbarrel : BarrelledSpace ℂ 𝓢(ℝ, ℂ) := hfrechet.barrelledSpace
  let F : S → 𝓢(ℝ, ℂ) →L[ℂ] ℂ := fun j ↦ (T j.1 : 𝓢(ℝ, ℂ) →L[ℂ] ℂ)
  have hpoint : ∀ (_ : Unit) (ψ : 𝓢(ℝ, ℂ)),
      BddAbove (range fun j : S ↦ normSeminorm ℂ ℂ (F j ψ)) := by
    intro _ ψ
    obtain ⟨M, hM⟩ := hbdd ψ
    exact ⟨M, by rintro _ ⟨j, rfl⟩; exact hM j.1 j.2⟩
  have hequi : UniformEquicontinuous ((↑) ∘ F) :=
    (norm_withSeminorms ℂ ℂ).banach_steinhaus hpoint
  have hequi_lin : UniformEquicontinuous ((↑) ∘ (ContinuousLinearMap.toLinearMap ∘ F)) := hequi
  rw [(norm_withSeminorms ℂ ℂ).uniformEquicontinuous_iff_exists_continuous_seminorm
    (ContinuousLinearMap.toLinearMap ∘ F)] at hequi_lin
  obtain ⟨p, hp_cont, hp_le⟩ := hequi_lin ()
  obtain ⟨I, C, _, hIC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ ℝ ℂ) p hp_cont
  exact ⟨I, C, fun i hi ψ ↦ (hp_le ⟨i, hi⟩ ψ).trans (hIC ψ)⟩

/-- **Banach–Steinhaus limit theorem on `𝓢'(ℝ, ℂ)`**: any pointwise convergent family along a
countably generated nontrivial filter defines a continuous linear functional in `𝓢'(ℝ, ℂ)`. -/
theorem temperedDistributionOfTendsto {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    [l.NeBot] (T : α → 𝓢'(ℝ, ℂ)) {u : 𝓢(ℝ, ℂ) → ℂ}
    (htend : ∀ ψ : 𝓢(ℝ, ℂ), Tendsto (fun a ↦ T a ψ) l (𝓝 (u ψ))) :
    ∃ U : 𝓢'(ℝ, ℂ), ∀ ψ : 𝓢(ℝ, ℂ), U ψ = u ψ := by
  have hfrechet : IsFrechetSpace ℂ 𝓢(ℝ, ℂ) := SchwartzMap.isFrechetSpace
  have hbarrel : BarrelledSpace ℂ 𝓢(ℝ, ℂ) := hfrechet.barrelledSpace
  let G : α → 𝓢(ℝ, ℂ) →L[ℂ] ℂ := fun a ↦ (T a : 𝓢(ℝ, ℂ) →L[ℂ] ℂ)
  have hpi : Tendsto (fun a ψ ↦ G a ψ) l (𝓝 u) := tendsto_pi_nhds.mpr htend
  let U₀ : 𝓢(ℝ, ℂ) →L[ℂ] ℂ := continuousLinearMapOfTendsto G hpi
  refine ⟨ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(ℝ, ℂ) ℂ U₀,
    fun ψ ↦ ?_⟩
  rfl

/-- **Baire–Banach–Steinhaus local equicontinuity near `0⁺`**: if `T ε ψ` converges as `ε → 0⁺`
for every `ψ ∈ 𝓢(ℝ, ℂ)`, then there exist `ε₀ ∈ (0, 1)` and a finite supremum of Schwartz
seminorms uniformly bounding `T ε` for all `ε ∈ (0, ε₀)`. -/
theorem exists_pos_finset_seminorm_bound_of_tendsto_zero {T : ℝ → 𝓢'(ℝ, ℂ)}
    (htend : ∀ ψ : 𝓢(ℝ, ℂ), ∃ z : ℂ, Tendsto (fun ε ↦ T ε ψ) (𝓝[>] (0 : ℝ)) (𝓝 z)) :
    ∃ (ε₀ : ℝ), 0 < ε₀ ∧ ε₀ < 1 ∧ ∃ (I : Finset (ℕ × ℕ)) (C : ℝ≥0),
      ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ ψ : 𝓢(ℝ, ℂ),
        ‖T ε ψ‖ ≤ (C : ℝ) * (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) ψ := by
  have hfrechet : IsFrechetSpace ℂ 𝓢(ℝ, ℂ) := SchwartzMap.isFrechetSpace
  have hbaire : BaireSpace 𝓢(ℝ, ℂ) := hfrechet.baireSpace
  let A : ℕ × ℕ → Set 𝓢(ℝ, ℂ) := fun nm ↦
    {ψ : 𝓢(ℝ, ℂ) | ∀ ε ∈ Ioo (0 : ℝ) (1 / ((nm.1 : ℝ) + 2)), ‖T ε ψ‖ ≤ nm.2 + 1}
  have hclosed : ∀ nm : ℕ × ℕ, IsClosed (A nm) := fun nm ↦ by
    have heq : A nm = ⋂ ε : Ioo (0 : ℝ) (1 / ((nm.1 : ℝ) + 2)),
        {ψ : 𝓢(ℝ, ℂ) | ‖T ε.1 ψ‖ ≤ (nm.2 : ℝ) + 1} := by
      ext ψ; simp [A]
    rw [heq]
    exact isClosed_iInter fun ε ↦
      isClosed_le (continuous_norm.comp (T ε.1).continuous) continuous_const
  have hcover : (⋃ nm : ℕ × ℕ, A nm) = univ := by
    refine eq_univ_of_forall fun ψ ↦ ?_
    obtain ⟨z, hz⟩ := htend ψ
    have hball : ∀ᶠ ε in 𝓝[>] (0 : ℝ), dist (T ε ψ) z < 1 :=
      Metric.tendsto_nhds.mp hz 1 one_pos
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hball
    obtain ⟨δ, hδ_pos, hδ⟩ := hball
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    obtain ⟨M, hM⟩ := exists_nat_ge (‖z‖ + 1)
    refine mem_iUnion.mpr ⟨(N, M), fun ε hε ↦ ?_⟩
    have hε_lt_δ : ε < δ := by
      have hN2 : 1 / δ < (N : ℝ) + 2 := by linarith
      have h1 : 1 / ((N : ℝ) + 2) < δ := (div_lt_iff₀ (by positivity)).mpr
        ((div_lt_iff₀ hδ_pos).mp hN2 |>.trans_eq (mul_comm _ _))
      exact hε.2.trans h1
    have hdist : dist ε 0 < δ := by simpa [Real.dist_eq, abs_of_pos hε.1] using hε_lt_δ
    have hlt1 : ‖T ε ψ - z‖ < 1 := by simpa [dist_eq_norm] using hδ hdist hε.1
    calc ‖T ε ψ‖ = ‖(T ε ψ - z) + z‖ := by abel_nf
      _ ≤ ‖T ε ψ - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ 1 + ‖z‖ := by linarith
      _ ≤ (M : ℝ) + 1 := by linarith
  obtain ⟨⟨N, M⟩, ψ₀, hψ₀⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  let ε₀ : ℝ := 1 / ((N : ℝ) + 2)
  have hε₀_pos : 0 < ε₀ := by positivity
  have hε₀_lt : ε₀ < 1 := by
    dsimp [ε₀]
    rw [div_lt_one (by positivity)]
    linarith
  have hnhds : A (N, M) ∈ 𝓝 ψ₀ := mem_interior_iff_mem_nhds.mp hψ₀
  have hψ₀_mem : ψ₀ ∈ A (N, M) := interior_subset hψ₀
  rw [← map_add_left_nhds_zero] at hnhds
  have hpre : (fun y : 𝓢(ℝ, ℂ) ↦ ψ₀ + y) ⁻¹' A (N, M) ∈ 𝓝 (0 : 𝓢(ℝ, ℂ)) :=
    Filter.mem_map.mp hnhds
  have hbasis := (schwartz_withSeminorms ℂ ℝ ℂ).mem_nhds_iff 0
    ((fun y : 𝓢(ℝ, ℂ) ↦ ψ₀ + y) ⁻¹' A (N, M))
  obtain ⟨I, r, hr_pos, hr_sub⟩ := hbasis.mp hpre
  have hpoint_bdd : ∀ ψ : 𝓢(ℝ, ℂ), ∃ B : ℝ, ∀ ε ∈ Ioo (0 : ℝ) ε₀, ‖T ε ψ‖ ≤ B := by
    intro ψ
    let s := (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) ψ
    let R : ℝ := s + 1
    have hR_pos : 0 < R := by linarith [apply_nonneg (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) ψ]
    let c : ℝ := r / (2 * R)
    have hc_pos : 0 < c := by positivity
    have hc_mem : (c : ℂ) • ψ ∈ (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)).ball 0 r := by
      rw [Seminorm.mem_ball_zero, map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
      dsimp [c, R]
      have hs_nonneg : 0 ≤ s := apply_nonneg _ _
      calc r / (2 * (s + 1)) * s ≤ r / (2 * (s + 1)) * (s + 1) := by gcongr; linarith
        _ = r / 2 := by field_simp
        _ < r := by linarith
    have hshift_mem : ψ₀ + (c : ℂ) • ψ ∈ A (N, M) := hr_sub hc_mem
    refine ⟨(2 * ((M : ℝ) + 1)) / c, fun ε hε ↦ ?_⟩
    have h1 : ‖T ε (ψ₀ + (c : ℂ) • ψ)‖ ≤ (M : ℝ) + 1 := hshift_mem ε hε
    have h2 : ‖T ε ψ₀‖ ≤ (M : ℝ) + 1 := hψ₀_mem ε hε
    have h3 : c * ‖T ε ψ‖ ≤ 2 * ((M : ℝ) + 1) := by
      calc c * ‖T ε ψ‖ = ‖(c : ℂ) * T ε ψ‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
        _ = ‖T ε (ψ₀ + (c : ℂ) • ψ) - T ε ψ₀‖ := by
            rw [map_add, map_smul, smul_eq_mul, add_sub_cancel_left]
        _ ≤ ‖T ε (ψ₀ + (c : ℂ) • ψ)‖ + ‖T ε ψ₀‖ := norm_sub_le _ _
        _ ≤ 2 * ((M : ℝ) + 1) := by linarith
    exact (le_div_iff₀' hc_pos).mpr h3
  obtain ⟨J, C, hJC⟩ := exists_finset_seminorm_bound_of_pointwise_bounded hpoint_bdd
  exact ⟨ε₀, hε₀_pos, hε₀_lt, J, C, hJC⟩

/-- **Baire–Banach–Steinhaus local equicontinuity near `+∞`**: if `T lam ψ` converges as
`lam → +∞` for every `ψ ∈ 𝓢(ℝ, ℂ)`, then there exist `R₀ > 0` and a finite supremum of Schwartz
seminorms uniformly bounding `T lam` for all `lam ≥ R₀`. -/
theorem exists_atTop_finset_seminorm_bound_of_tendsto {T : ℝ → 𝓢'(ℝ, ℂ)}
    (htend : ∀ ψ : 𝓢(ℝ, ℂ), ∃ z : ℂ, Tendsto (fun lam ↦ T lam ψ) atTop (𝓝 z)) :
    ∃ (R₀ : ℝ), 0 < R₀ ∧ ∃ (I : Finset (ℕ × ℕ)) (C : ℝ≥0),
      ∀ lam : ℝ, R₀ ≤ lam → ∀ ψ : 𝓢(ℝ, ℂ),
        ‖T lam ψ‖ ≤ (C : ℝ) * (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) ψ := by
  have h1 : ∀ ψ : 𝓢(ℝ, ℂ), ∃ z : ℂ,
      Tendsto (fun ε : ℝ ↦ (if ε = 0 then 0 else T ε⁻¹) ψ) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    intro ψ
    obtain ⟨z, hz⟩ := htend ψ
    refine ⟨z, (hz.comp tendsto_inv_nhdsGT_zero).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp [hε.out.ne']
  obtain ⟨ε₀, hε₀_pos, _, I, C, hIC⟩ := exists_pos_finset_seminorm_bound_of_tendsto_zero h1
  refine ⟨2 / ε₀, by positivity, I, C, fun lam hlam ψ ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam
  have hε_pos : 0 < lam⁻¹ := inv_pos.mpr hlam_pos
  have hε_lt : lam⁻¹ < ε₀ := by
    have h3 : 1 / ε₀ < lam := lt_of_lt_of_le (by gcongr; norm_num) hlam
    exact (inv_lt_comm₀ hε₀_pos hlam_pos).mp (by simpa [one_div] using h3)
  have hbound := hIC lam⁻¹ ⟨hε_pos, hε_lt⟩ ψ
  simpa [hε_pos.ne', inv_inv] using hbound

/-! ### 2. Strong convergence of chirp, modulation, and translation perturbations in `𝓢(ℝ, ℂ)` -/

/-- Elementary bound `‖exp (i θ) - 1‖ ≤ |θ|` for real `θ`. -/
private theorem norm_cexp_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  have h := Complex.norm_exp_I_mul_ofReal_sub_one θ
  rw [norm_mul, Real.norm_ofNat, Real.norm_eq_abs] at h
  calc ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖
      = 2 * |Real.sin (θ / 2)| := h
    _ ≤ 2 * |θ / 2| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by positivity)
    _ = |θ| := by rw [abs_div, Nat.abs_ofNat]; ring

/-- General Schwartz convergence criterion for smooth multipliers converging to `1`: if `w a` has
temperate growth and `iteratedDeriv j (w a - 1)` is bounded by `K_j * |a| * (1 + |t|)^{d_j}` for
`|a| ≤ 1`, then `SchwartzMap.smulLeftCLM ℂ (w a) ψ → ψ` in `𝓢(ℝ, ℂ)` as `a → 0`. -/
private theorem tendsto_smulLeftCLM_one_of_deriv_bound {w : ℝ → ℝ → ℂ}
    (htg : ∀ a : ℝ, (w a).HasTemperateGrowth)
    (hbound : ∀ j : ℕ, ∃ (d : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ a : ℝ, |a| ≤ 1 → ∀ t : ℝ,
      ‖iteratedDeriv j (fun s : ℝ ↦ w a s - 1) t‖ ≤ K * |a| * (1 + |t|) ^ d)
    (ψ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun a : ℝ ↦ SchwartzMap.smulLeftCLM ℂ (w a) ψ) (𝓝 0) (𝓝 ψ) := by
  rw [(schwartz_withSeminorms ℂ ℝ ℂ).tendsto_nhds _ ψ]
  rintro ⟨k, n⟩ ε hε_pos
  choose d K hK0 hK using hbound
  let D : ℕ := k + (Finset.range (n + 1)).sup d
  let Sψ : ℝ := 2 ^ D *
    ((Finset.Iic (D, n)).sup (fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2)) ψ
  have hSψ_nonneg : 0 ≤ Sψ :=
    mul_nonneg (by positivity) (apply_nonneg _ _)
  let M : ℝ := ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * K j * Sψ
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ by
    have := hK0 j; positivity
  let δ : ℝ := min 1 (ε / (M + 1))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε_pos (by positivity))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with a ha
  have ha_lt : |a| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using ha
  have ha_le1 : |a| ≤ 1 := (ha_lt.trans_le (min_le_left _ _)).le
  have hsemi_le : SchwartzMap.seminorm ℂ k n (SchwartzMap.smulLeftCLM ℂ (w a) ψ - ψ) ≤
      M * |a| := by
    refine SchwartzMap.seminorm_le_bound' ℂ k n _ (mul_nonneg hM_nonneg (abs_nonneg a)) fun t ↦ ?_
    have hfun : (⇑(SchwartzMap.smulLeftCLM ℂ (w a) ψ - ψ) : ℝ → ℂ) =
        (fun s : ℝ ↦ w a s - 1) * (ψ : ℝ → ℂ) := by
      ext s
      simp only [Pi.mul_apply, sub_apply,
        SchwartzMap.smulLeftCLM_apply_apply (htg a), smul_eq_mul]
      ring
    rw [hfun]
    have hw_smooth : ContDiff ℝ ∞ (fun s : ℝ ↦ w a s - 1) := (htg a).1.sub contDiff_const
    have hleib := iteratedDeriv_mul (n := n) (x := t)
      (hw_smooth.contDiffAt.of_le (by simp)) ((ψ.smooth n).contDiffAt)
    rw [hleib]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hdj_le : k + d j ≤ D := by
      have hsup : d j ≤ (Finset.range (n + 1)).sup d := Finset.le_sup hj
      dsimp [D]; omega
    have hψ_bound : (1 + |t|) ^ (k + d j) * ‖iteratedDeriv (n - j) ψ t‖ ≤ Sψ := by
      have h1 := ψ.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (D, n))
        (k := k + d j) (n := n - j) hdj_le (Nat.sub_le n j) t
      simpa [Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Sψ] using h1
    have hw_bound := hK j a ha_le1 t
    have hchoose : ‖((n.choose j : ℕ) : ℂ)‖ = (n.choose j : ℝ) := by
      simp
    rw [norm_mul, norm_mul, hchoose]
    have htk : |t| ^ k ≤ (1 + |t|) ^ k := by gcongr; linarith [abs_nonneg t]
    calc |t| ^ k * ((n.choose j : ℝ) * ‖iteratedDeriv j (fun s : ℝ ↦ w a s - 1) t‖ *
            ‖iteratedDeriv (n - j) ψ t‖)
        ≤ (1 + |t|) ^ k * ((n.choose j : ℝ) * (K j * |a| * (1 + |t|) ^ d j) *
            ‖iteratedDeriv (n - j) ψ t‖) := by
          gcongr
      _ = (n.choose j : ℝ) * K j *
          ((1 + |t|) ^ (k + d j) * ‖iteratedDeriv (n - j) ψ t‖) * |a| := by
          rw [pow_add]; ring
      _ ≤ (n.choose j : ℝ) * K j * Sψ * |a| := by
          have := hK0 j
          gcongr
  calc schwartzSeminormFamily ℂ ℝ ℂ (k, n) (SchwartzMap.smulLeftCLM ℂ (w a) ψ - ψ)
      ≤ M * |a| := hsemi_le
    _ ≤ M * δ := mul_le_mul_of_nonneg_left ha_lt.le hM_nonneg
    _ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM_nonneg
    _ = ε * (M / (M + 1)) := by ring
    _ < ε * 1 := by
        gcongr
        rw [div_lt_one (by positivity)]
        linarith
    _ = ε := mul_one ε

/-- Strong convergence `modulateCLM a ψ → ψ` in `𝓢(ℝ, ℂ)` as `a → 0`. -/
theorem tendsto_modulateCLM_zero (ψ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun a : ℝ ↦ modulateCLM a ψ) (𝓝 0) (𝓝 ψ) := by
  simp_rw [modulateCLM_def]
  refine tendsto_smulLeftCLM_one_of_deriv_bound hasTemperateGrowth_modulate (fun j ↦ ?_) ψ
  cases j with
  | zero =>
    refine ⟨1, 1, zero_le_one, fun a _ t ↦ ?_⟩
    simp only [iteratedDeriv_zero, pow_one]
    have hexp : Complex.I * (a : ℂ) * (t : ℂ) = Complex.I * ((a * t : ℝ) : ℂ) := by
      push_cast; ring
    rw [hexp]
    refine (norm_cexp_I_mul_sub_one_le _).trans ?_
    rw [abs_mul]
    calc |a| * |t| ≤ |a| * (1 + |t|) := by gcongr; linarith [abs_nonneg t]
      _ = 1 * |a| * (1 + |t|) := by ring
  | succ m =>
    refine ⟨0, 1, zero_le_one, fun a ha t ↦ ?_⟩
    have hderiv : ∀ r : ℕ, ∀ s : ℝ,
        iteratedDeriv r (fun u : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (u : ℂ))) s =
          (Complex.I * (a : ℂ)) ^ r * Complex.exp (Complex.I * (a : ℂ) * (s : ℂ)) := by
      intro r
      induction r with
      | zero => intro s; simp
      | succ r ihr =>
        intro s
        rw [iteratedDeriv_succ, funext ihr]
        have hd : HasDerivAt
            (fun u : ℝ ↦ (Complex.I * (a : ℂ)) ^ r *
              Complex.exp (Complex.I * (a : ℂ) * (u : ℂ)))
            ((Complex.I * (a : ℂ)) ^ r *
              (Complex.exp (Complex.I * (a : ℂ) * (s : ℂ)) * (Complex.I * (a : ℂ) * 1))) s := by
          have hr1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 s := by
            simpa using (hasDerivAt_id (s : ℂ)).comp_ofReal
          exact ((hr1.const_mul (Complex.I * (a : ℂ))).cexp).const_mul _
        rw [hd.deriv, pow_succ]
        ring
    have hsub : iteratedDeriv (m + 1)
        (fun s : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (s : ℂ)) - 1) t =
        iteratedDeriv (m + 1)
          (fun s : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (s : ℂ))) t := by
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      congr 1; ext s
      have hr1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 s := by
        simpa using (hasDerivAt_id (s : ℂ)).comp_ofReal
      have he := (hr1.const_mul (Complex.I * (a : ℂ))).cexp
      have he_sub : HasDerivAt
          (fun u : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (u : ℂ)) - 1)
          (Complex.exp (Complex.I * (a : ℂ) * (s : ℂ)) * (Complex.I * (a : ℂ) * 1) - 0) s :=
        he.sub (hasDerivAt_const s (1 : ℂ))
      rw [he_sub.deriv, he.deriv, sub_zero]
    rw [hsub, hderiv (m + 1) t, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, pow_zero, mul_one, one_mul]
    have hexp1 : ‖Complex.exp (Complex.I * (a : ℂ) * (t : ℂ))‖ = 1 := by
      have hz : Complex.I * (a : ℂ) * (t : ℂ) = Complex.I * ((a * t : ℝ) : ℂ) := by
        push_cast; ring
      rw [hz, Complex.norm_exp_I_mul_ofReal]
    rw [hexp1, mul_one, pow_succ']
    calc |a| * |a| ^ m ≤ |a| * 1 ^ m := by gcongr
      _ = |a| := by simp

/-- Strong convergence `chirpCLM a ψ → ψ` in `𝓢(ℝ, ℂ)` as `a → 0`. -/
theorem tendsto_chirpCLM_zero (ψ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun a : ℝ ↦ chirpCLM a ψ) (𝓝 0) (𝓝 ψ) := by
  have hchirp_deriv_one (a s : ℝ) :
      HasDerivAt (chirpFun a) (Complex.I * (a : ℂ) * (s : ℂ) * chirpFun a s) s := by
    have hquad : HasDerivAt (fun r : ℝ ↦ Complex.I * (a : ℂ) * (r : ℂ) ^ 2 / 2)
        (Complex.I * (a : ℂ) * (s : ℂ)) s := by
      have hr : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 s := by
        simpa using (hasDerivAt_id (s : ℂ)).comp_ofReal
      have hr2 : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * (r : ℂ)) (1 * (s : ℂ) + (s : ℂ) * 1) s :=
        hr.mul hr
      have hm := (hr2.const_mul (Complex.I * (a : ℂ))).div_const (2 : ℂ)
      have hfun_eq : (fun r : ℝ ↦ Complex.I * (a : ℂ) * ((r : ℂ) * (r : ℂ)) / 2) =
          fun r : ℝ ↦ Complex.I * (a : ℂ) * (r : ℂ) ^ 2 / 2 := by
        ext r; ring
      have hval_eq : Complex.I * (a : ℂ) * (1 * (s : ℂ) + (s : ℂ) * 1) / 2 =
          Complex.I * (a : ℂ) * (s : ℂ) := by ring
      rwa [hfun_eq, hval_eq] at hm
    have hexp := hquad.cexp
    have hfun_c : (fun r : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (r : ℂ) ^ 2 / 2)) =
        chirpFun a := funext fun r ↦ (chirpFun_apply a r).symm
    have hval_c : Complex.exp (Complex.I * (a : ℂ) * (s : ℂ) ^ 2 / 2) *
        (Complex.I * (a : ℂ) * (s : ℂ)) =
        Complex.I * (a : ℂ) * (s : ℂ) * chirpFun a s := by
      rw [chirpFun_apply]; ring
    rwa [hfun_c, hval_c] at hexp
  have hlin_bound (a t : ℝ) (i : ℕ) :
      ‖iteratedDeriv i (fun s : ℝ ↦ Complex.I * (a : ℂ) * (s : ℂ)) t‖ ≤
        (if i ≤ 1 then |a| * (1 + |t|) else 0) := by
    rcases i with _ | _ | k
    · simp only [Nat.zero_le, ↓reduceIte, iteratedDeriv_zero, norm_mul, Complex.norm_I,
        one_mul, Complex.norm_real, Real.norm_eq_abs]
      gcongr; linarith [abs_nonneg t]
    · simp only [le_refl, ↓reduceIte]
      rw [iteratedDeriv_succ, iteratedDeriv_zero]
      have hr : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 t := by
        simpa using (hasDerivAt_id (t : ℂ)).comp_ofReal
      have hlin := hr.const_mul (Complex.I * (a : ℂ))
      have hfun_l : (fun r : ℝ ↦ Complex.I * (a : ℂ) * (r : ℂ)) =
          fun r : ℝ ↦ (Complex.I * (a : ℂ)) * (r : ℂ) := rfl
      rw [hfun_l, hlin.deriv, mul_one, norm_mul, Complex.norm_I,
        one_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |a| = |a| * 1 := (mul_one _).symm
        _ ≤ |a| * (1 + |t|) := by gcongr; linarith [abs_nonneg t]
    · have hnot : ¬ (k + 1 + 1 ≤ 1) := by omega
      simp only [hnot, ↓reduceIte]
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      have hd1 : deriv (fun s : ℝ ↦ Complex.I * (a : ℂ) * (s : ℂ)) =
          fun _ : ℝ ↦ Complex.I * (a : ℂ) := by
        ext s
        have hr : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 s := by
          simpa using (hasDerivAt_id (s : ℂ)).comp_ofReal
        exact (hr.const_mul (Complex.I * (a : ℂ))).deriv.trans (mul_one _)
      have hd2 : deriv (deriv (fun s : ℝ ↦ Complex.I * (a : ℂ) * (s : ℂ))) = 0 := by
        rw [hd1]; ext s; simp
      rw [hd2]; simp
  have hlin_smooth (a : ℝ) : ContDiff ℝ ∞ (fun s : ℝ ↦ Complex.I * (a : ℂ) * (s : ℂ)) :=
    contDiff_const.mul Complex.ofRealCLM.contDiff
  have hchirp_all : ∀ N : ℕ, ∃ B ≥ 0, ∀ m ≤ N, ∀ a : ℝ, |a| ≤ 1 → ∀ t : ℝ,
      ‖iteratedDeriv m (chirpFun a) t‖ ≤ B * (1 + |t|) ^ m := by
    intro N
    induction N with
    | zero =>
      refine ⟨1, zero_le_one, fun m hm a _ t ↦ ?_⟩
      obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
      simp
    | succ N ihN =>
      obtain ⟨B, hB0, hB⟩ := ihN
      refine ⟨2 * ((N : ℝ) + 1) * (B + 1), by positivity, fun m hm a ha t ↦ ?_⟩
      rcases Nat.of_le_succ hm with hmN | rfl
      · refine (hB m hmN a ha t).trans ?_
        have h1 : B ≤ 2 * ((N : ℝ) + 1) * (B + 1) := by nlinarith
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
      · rw [iteratedDeriv_succ']
        have hd : deriv (chirpFun a) =
            fun s : ℝ ↦ (Complex.I * (a : ℂ) * (s : ℂ)) * chirpFun a s :=
          funext fun s ↦ (hchirp_deriv_one a s).deriv
        rw [hd]
        have hf1 : ContDiff ℝ ∞ (fun s : ℝ ↦ Complex.I * (a : ℂ) * (s : ℂ)) := hlin_smooth a
        have hf2 : ContDiff ℝ ∞ (chirpFun a) := (hasTemperateGrowth_chirpFun a).1
        have hmul := iteratedDeriv_mul (n := N) (x := t)
          (hf1.contDiffAt.of_le (by simp)) (hf2.contDiffAt.of_le (by simp))
        change ‖iteratedDeriv N ((fun s : ℝ ↦ Complex.I * (a : ℂ) * (s : ℂ)) * chirpFun a) t‖ ≤ _
        rw [hmul]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ i ∈ Finset.range (N + 1),
              ‖(N.choose i : ℂ) *
                iteratedDeriv i (fun s : ℝ ↦ Complex.I * (a : ℂ) * (s : ℂ)) t *
                iteratedDeriv (N - i) (chirpFun a) t‖
            ≤ ∑ i ∈ Finset.range (N + 1),
              (if i ≤ 1 then ((N : ℝ) + 1) * B * (1 + |t|) ^ (N + 1) else 0) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [norm_mul, norm_mul]
              have hchoose : ‖((N.choose i : ℕ) : ℂ)‖ = (N.choose i : ℝ) := by simp
              rw [hchoose]
              by_cases hi1 : i ≤ 1
              · simp only [hi1, ↓reduceIte]
                have hci : (N.choose i : ℝ) ≤ (N : ℝ) + 1 := by
                  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi1 with rfl | rfl <;> simp
                have hli : ‖iteratedDeriv i (fun s : ℝ ↦ Complex.I * (a : ℂ) * (s : ℂ)) t‖ ≤
                    1 + |t| := by
                  have h0 := hlin_bound a t i
                  simp only [hi1, ↓reduceIte] at h0
                  exact h0.trans (by calc |a| * (1 + |t|) ≤ 1 * (1 + |t|) := by gcongr
                    _ = 1 + |t| := one_mul _)
                have hci_chirp : ‖iteratedDeriv (N - i) (chirpFun a) t‖ ≤ B * (1 + |t|) ^ N := by
                  refine (hB (N - i) (Nat.sub_le N i) a ha t).trans ?_
                  gcongr
                  · linarith [abs_nonneg t]
                  · exact Nat.sub_le N i
                calc (N.choose i : ℝ) *
                      ‖iteratedDeriv i (fun s : ℝ ↦ Complex.I * (a : ℂ) * (s : ℂ)) t‖ *
                      ‖iteratedDeriv (N - i) (chirpFun a) t‖
                    ≤ ((N : ℝ) + 1) * (1 + |t|) * (B * (1 + |t|) ^ N) := by gcongr
                  _ = ((N : ℝ) + 1) * B * (1 + |t|) ^ (N + 1) := by rw [pow_succ']; ring
              · simp only [hi1, ↓reduceIte]
                have h0 := hlin_bound a t i
                simp only [hi1, ↓reduceIte] at h0
                have hzero : ‖iteratedDeriv i (fun s : ℝ ↦ Complex.I * (a : ℂ) * (s : ℂ)) t‖ = 0 :=
                  le_antisymm h0 (norm_nonneg _)
                rw [hzero, mul_zero, zero_mul]
          _ ≤ ∑ _i ∈ Finset.range 2, ((N : ℝ) + 1) * B * (1 + |t|) ^ (N + 1) := by
              rw [← Finset.sum_filter]
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_)
                (fun _ _ _ ↦ by positivity)
              simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
              omega
          _ = 2 * (((N : ℝ) + 1) * B) * (1 + |t|) ^ (N + 1) := by
              simp; ring
          _ ≤ 2 * ((N : ℝ) + 1) * (B + 1) * (1 + |t|) ^ (N + 1) := by
              have hcoef : 2 * (((N : ℝ) + 1) * B) ≤ 2 * ((N : ℝ) + 1) * (B + 1) := by nlinarith
              exact mul_le_mul_of_nonneg_right hcoef (by positivity)
  simp_rw [chirpCLM_def]
  refine tendsto_smulLeftCLM_one_of_deriv_bound hasTemperateGrowth_chirpFun (fun j ↦ ?_) ψ
  cases j with
  | zero =>
    refine ⟨2, 1 / 2, by positivity, fun a _ t ↦ ?_⟩
    simp only [iteratedDeriv_zero, chirpFun_apply]
    have hexp : Complex.I * (a : ℂ) * (t : ℂ) ^ 2 / 2 =
        Complex.I * ((a * t ^ 2 / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hexp]
    refine (norm_cexp_I_mul_sub_one_le _).trans ?_
    rw [abs_div, abs_mul, abs_pow, Nat.abs_ofNat]
    have ht2 : |t| ^ 2 ≤ (1 + |t|) ^ 2 := by gcongr; linarith [abs_nonneg t]
    calc |a| * |t| ^ 2 / 2 = (1 / 2 : ℝ) * |a| * |t| ^ 2 := by ring
      _ ≤ (1 / 2 : ℝ) * |a| * (1 + |t|) ^ 2 := by gcongr
  | succ N =>
    obtain ⟨B, hB0, hB⟩ := hchirp_all N
    refine ⟨N + 1, 2 * ((N : ℝ) + 1) * B, by positivity, fun a ha t ↦ ?_⟩
    rw [iteratedDeriv_succ']
    have hd_sub : deriv (fun s : ℝ ↦ chirpFun a s - 1) =
        fun s : ℝ ↦ (Complex.I * (a : ℂ) * (s : ℂ)) * chirpFun a s := by
      ext s
      have he_sub : HasDerivAt (fun u : ℝ ↦ chirpFun a u - 1)
          (Complex.I * (a : ℂ) * (s : ℂ) * chirpFun a s - 0) s :=
        (hchirp_deriv_one a s).sub (hasDerivAt_const s (1 : ℂ))
      exact he_sub.deriv.trans (sub_zero _)
    rw [hd_sub]
    have hf1 : ContDiff ℝ ∞ (fun s : ℝ ↦ Complex.I * (a : ℂ) * (s : ℂ)) := hlin_smooth a
    have hf2 : ContDiff ℝ ∞ (chirpFun a) := (hasTemperateGrowth_chirpFun a).1
    have hmul := iteratedDeriv_mul (n := N) (x := t)
      (hf1.contDiffAt.of_le (by simp)) (hf2.contDiffAt.of_le (by simp))
    change ‖iteratedDeriv N ((fun s : ℝ ↦ Complex.I * (a : ℂ) * (s : ℂ)) * chirpFun a) t‖ ≤ _
    rw [hmul]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ Finset.range (N + 1),
          ‖(N.choose i : ℂ) *
            iteratedDeriv i (fun s : ℝ ↦ Complex.I * (a : ℂ) * (s : ℂ)) t *
            iteratedDeriv (N - i) (chirpFun a) t‖
        ≤ ∑ i ∈ Finset.range (N + 1),
          (if i ≤ 1 then ((N : ℝ) + 1) * B * |a| * (1 + |t|) ^ (N + 1) else 0) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_mul, norm_mul]
          have hchoose : ‖((N.choose i : ℕ) : ℂ)‖ = (N.choose i : ℝ) := by simp
          rw [hchoose]
          by_cases hi1 : i ≤ 1
          · simp only [hi1, ↓reduceIte]
            have hci : (N.choose i : ℝ) ≤ (N : ℝ) + 1 := by
              rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi1 with rfl | rfl <;> simp
            have hli : ‖iteratedDeriv i (fun s : ℝ ↦ Complex.I * (a : ℂ) * (s : ℂ)) t‖ ≤
                |a| * (1 + |t|) := by
              have h0 := hlin_bound a t i
              simpa only [hi1, ↓reduceIte] using h0
            have hci_chirp : ‖iteratedDeriv (N - i) (chirpFun a) t‖ ≤ B * (1 + |t|) ^ N := by
              refine (hB (N - i) (Nat.sub_le N i) a ha t).trans ?_
              gcongr
              · linarith [abs_nonneg t]
              · exact Nat.sub_le N i
            calc (N.choose i : ℝ) *
                  ‖iteratedDeriv i (fun s : ℝ ↦ Complex.I * (a : ℂ) * (s : ℂ)) t‖ *
                  ‖iteratedDeriv (N - i) (chirpFun a) t‖
                ≤ ((N : ℝ) + 1) * (|a| * (1 + |t|)) * (B * (1 + |t|) ^ N) := by gcongr
              _ = ((N : ℝ) + 1) * B * |a| * (1 + |t|) ^ (N + 1) := by rw [pow_succ']; ring
          · simp only [hi1, ↓reduceIte]
            have h0 := hlin_bound a t i
            simp only [hi1, ↓reduceIte] at h0
            have hzero : ‖iteratedDeriv i (fun s : ℝ ↦ Complex.I * (a : ℂ) * (s : ℂ)) t‖ = 0 :=
              le_antisymm h0 (norm_nonneg _)
            rw [hzero, mul_zero, zero_mul]
      _ ≤ ∑ _i ∈ Finset.range 2, ((N : ℝ) + 1) * B * |a| * (1 + |t|) ^ (N + 1) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_)
            (fun _ _ _ ↦ by positivity)
          simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
          omega
      _ = 2 * ((N : ℝ) + 1) * B * |a| * (1 + |t|) ^ (N + 1) := by
          simp; ring

/-- Strong convergence `SchwartzMap.compSubConstCLM ℂ a ψ → ψ` in `𝓢(ℝ, ℂ)` as `a → 0`. -/
theorem tendsto_compSubConstCLM_zero (ψ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun a : ℝ ↦ SchwartzMap.compSubConstCLM ℂ a ψ) (𝓝 0) (𝓝 ψ) := by
  rw [(schwartz_withSeminorms ℂ ℝ ℂ).tendsto_nhds _ ψ]
  rintro ⟨k, n⟩ ε hε_pos
  let Sψ : ℝ := 2 ^ k *
    ((Finset.Iic (k, n + 1)).sup (fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2)) ψ
  have hSψ_nonneg : 0 ≤ Sψ := mul_nonneg (by positivity) (apply_nonneg _ _)
  let M : ℝ := 2 ^ k * Sψ
  have hM_nonneg : 0 ≤ M := by positivity
  let δ : ℝ := min 1 (ε / (M + 1))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε_pos (by positivity))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with a ha
  have ha_lt : |a| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using ha
  have ha_le1 : |a| ≤ 1 := (ha_lt.trans_le (min_le_left _ _)).le
  have hsemi_le : SchwartzMap.seminorm ℂ k n (SchwartzMap.compSubConstCLM ℂ a ψ - ψ) ≤
      M * |a| := by
    refine SchwartzMap.seminorm_le_bound' ℂ k n _ (mul_nonneg hM_nonneg (abs_nonneg a)) fun t ↦ ?_
    have hfun : (⇑(SchwartzMap.compSubConstCLM ℂ a ψ - ψ) : ℝ → ℂ) =
        (fun s : ℝ ↦ ψ (s - a)) - (ψ : ℝ → ℂ) := rfl
    rw [hfun]
    have h1 : ContDiff ℝ n (fun s : ℝ ↦ ψ (s - a)) :=
      (ψ.smooth n).comp (contDiff_id.sub contDiff_const)
    have hsub := iteratedDeriv_sub (n := n) (x := t) h1.contDiffAt (ψ.smooth n).contDiffAt
    rw [hsub]
    have hshift : iteratedDeriv n (fun s : ℝ ↦ ψ (s - a)) t = iteratedDeriv n ψ (t - a) := by
      simpa using congrFun (iteratedDeriv_comp_sub_const n (ψ : ℝ → ℂ) a) t
    rw [hshift]
    let g : ℝ → ℂ := iteratedDeriv n ψ
    have hg_diff : Differentiable ℝ g :=
      (ψ.smooth (n + 1)).differentiable_iteratedDeriv' n
    -- Mean-value bound on `[min t (t - a), max t (t - a)]`:
    let s : Set ℝ := Icc (min t (t - a)) (max t (t - a))
    have hs_conv : Convex ℝ s := convex_Icc _ _
    have ht_mem : t ∈ s := ⟨min_le_left _ _, le_max_left _ _⟩
    have hta_mem : t - a ∈ s := ⟨min_le_right _ _, le_max_right _ _⟩
    have hfderiv_bound : ∀ u ∈ s, ‖fderiv ℝ g u‖ ≤ (2 ^ k / (1 + |t|) ^ k) * Sψ := by
      intro u hu
      rw [← norm_deriv_eq_norm_fderiv]
      have hderiv_eq : deriv g u = iteratedDeriv (n + 1) ψ u := by
        simpa [g] using (congrFun (iteratedDeriv_succ (n := n) (f := (ψ : ℝ → ℂ))) u).symm
      rw [hderiv_eq]
      have hu_bound : (1 + |u|) ^ k * ‖iteratedDeriv (n + 1) ψ u‖ ≤ Sψ := by
        have h0 := ψ.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, n + 1))
          (k := k) (n := n + 1) le_rfl le_rfl u
        simpa [Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Sψ] using h0
      have htu : 1 + |t| ≤ 2 * (1 + |u|) := by
        have hdist_tu : |t - u| ≤ |a| := by
          rcases le_total t (t - a) with hle | hle
          · have hu1 : t ≤ u := (min_eq_left hle) ▸ hu.1
            have hu2 : u ≤ t - a := (max_eq_right hle) ▸ hu.2
            have ha_neg : a ≤ 0 := by linarith
            rw [abs_of_nonpos (by linarith), abs_of_nonpos ha_neg]
            linarith
          · have hu1 : t - a ≤ u := (min_eq_right hle) ▸ hu.1
            have hu2 : u ≤ t := (max_eq_left hle) ▸ hu.2
            have ha_pos : 0 ≤ a := by linarith
            rw [abs_of_nonneg (by linarith), abs_of_nonneg ha_pos]
            linarith
        have htri : |t| ≤ |u| + |t - u| := by
          simpa [sub_add_cancel] using abs_add_le u (t - u)
        have hu_nonneg : 0 ≤ |u| := abs_nonneg u
        linarith
      have hpow_tu : (1 + |t|) ^ k ≤ 2 ^ k * (1 + |u|) ^ k := by
        calc (1 + |t|) ^ k ≤ (2 * (1 + |u|)) ^ k :=
              pow_le_pow_left₀ (by positivity) htu k
          _ = 2 ^ k * (1 + |u|) ^ k := mul_pow _ _ _
      have hpos_t : 0 < (1 + |t|) ^ k := by positivity
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos_t]
      calc ‖iteratedDeriv (n + 1) ψ u‖ * (1 + |t|) ^ k
          ≤ ‖iteratedDeriv (n + 1) ψ u‖ * (2 ^ k * (1 + |u|) ^ k) := by gcongr
        _ = 2 ^ k * ((1 + |u|) ^ k * ‖iteratedDeriv (n + 1) ψ u‖) := by ring
        _ ≤ 2 ^ k * Sψ := by gcongr
    have hmvt := hs_conv.norm_image_sub_le_of_norm_fderiv_le
      (fun u _ ↦ hg_diff.differentiableAt) hfderiv_bound ht_mem hta_mem
    have hnorm_sub : ‖(t - a) - t‖ = |a| := by
      simp [Real.norm_eq_abs]
    rw [hnorm_sub] at hmvt
    have htk : |t| ^ k ≤ (1 + |t|) ^ k := by gcongr; linarith [abs_nonneg t]
    have hpos_t : 0 < (1 + |t|) ^ k := by positivity
    calc |t| ^ k * ‖g (t - a) - g t‖
        ≤ (1 + |t|) ^ k * ((2 ^ k / (1 + |t|) ^ k * Sψ) * |a|) := by gcongr
      _ = M * |a| := by
          dsimp [M]
          field_simp [hpos_t.ne']
  calc schwartzSeminormFamily ℂ ℝ ℂ (k, n) (SchwartzMap.compSubConstCLM ℂ a ψ - ψ)
      ≤ M * |a| := hsemi_le
    _ ≤ M * δ := mul_le_mul_of_nonneg_left ha_lt.le hM_nonneg
    _ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM_nonneg
    _ = ε * (M / (M + 1)) := by ring
    _ < ε * 1 := by
        gcongr
        rw [div_lt_one (by positivity)]
        linarith
    _ = ε := mul_one ε

/-! ### 3. Bilinear convergence under Banach–Steinhaus equicontinuity and Lemma 2.1 -/

/-- General equicontinuous pairing limit: if `T ε ψ → u ψ` as `ε → 0⁺` for every `ψ ∈ 𝓢(ℝ, ℂ)`
and `Φ ε → ψ₀` in `𝓢(ℝ, ℂ)` along a filter `l`, then along the product filter or diagonal we get
uniform convergence on `(0, ε₀)` and diagonal limit `T ε (Φ ε) → u ψ₀`. -/
theorem tendsto_pairing_of_tendsto_zero {T : ℝ → 𝓢'(ℝ, ℂ)} {u : 𝓢(ℝ, ℂ) → ℂ}
    (hT : ∀ ψ : 𝓢(ℝ, ℂ), Tendsto (fun ε ↦ T ε ψ) (𝓝[>] (0 : ℝ)) (𝓝 (u ψ)))
    {Φ : ℝ → 𝓢(ℝ, ℂ)} {ψ₀ : 𝓢(ℝ, ℂ)}
    (hΦ : Tendsto Φ (𝓝[>] (0 : ℝ)) (𝓝 ψ₀)) :
    Tendsto (fun ε ↦ T ε (Φ ε)) (𝓝[>] (0 : ℝ)) (𝓝 (u ψ₀)) := by
  obtain ⟨ε₀, hε₀_pos, _, I, C, hIC⟩ :=
    exists_pos_finset_seminorm_bound_of_tendsto_zero (fun ψ ↦ ⟨u ψ, hT ψ⟩)
  rw [Metric.tendsto_nhds]
  intro r hr_pos
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), dist (T ε ψ₀) (u ψ₀) < r / 2 :=
    Metric.tendsto_nhds.mp (hT ψ₀) (r / 2) (half_pos hr_pos)
  have hcont_semi : Continuous ⇑(I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) :=
    (schwartz_withSeminorms ℂ ℝ ℂ).finset_sups.continuous_seminorm I
  have h2_lim : Tendsto (fun ε ↦ (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (Φ ε - ψ₀))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hsub : Tendsto (fun ε ↦ Φ ε - ψ₀) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hΦ.sub_const ψ₀
    have hc : Tendsto ⇑(I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (𝓝 0) (𝓝 0) := by
      simpa using hcont_semi.tendsto (0 : 𝓢(ℝ, ℂ))
    exact hc.comp hsub
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (Φ ε - ψ₀) < r / (2 * ((C : ℝ) + 1)) :=
    (tendsto_order.mp h2_lim).2 _ (div_pos hr_pos (by positivity))
  have h3 : Ioo (0 : ℝ) ε₀ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hε₀_pos
  filter_upwards [h1, h2, h3] with ε hε1 hε2 hε3
  rw [dist_eq_norm] at hε1 ⊢
  have hdiff : T ε (Φ ε) - u ψ₀ = T ε (Φ ε - ψ₀) + (T ε ψ₀ - u ψ₀) := by
    rw [map_sub]; abel
  rw [hdiff]
  refine (norm_add_le _ _).trans_lt ?_
  have hbound : ‖T ε (Φ ε - ψ₀)‖ < r / 2 := by
    calc ‖T ε (Φ ε - ψ₀)‖
        ≤ (C : ℝ) * (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (Φ ε - ψ₀) := hIC ε hε3 _
      _ ≤ ((C : ℝ) + 1) * (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (Φ ε - ψ₀) := by
          gcongr; linarith
      _ < ((C : ℝ) + 1) * (r / (2 * ((C : ℝ) + 1))) := by gcongr
      _ = r / 2 := by field_simp
  linarith

/-- Two-parameter equicontinuous pairing limit: if `T ε₁ ψ → u ψ` as `ε₁ → 0⁺` for every
`ψ ∈ 𝓢(ℝ, ℂ)` and `Φ ε₂ → ψ₀` in `𝓢(ℝ, ℂ)` as `ε₂ → 0⁺`, then `T ε₁ (Φ ε₂) → u ψ₀` along the
product filter `𝓝[>] 0 ×ˢ 𝓝[>] 0`. -/
theorem tendsto_pairing_prod_nhdsGT_zero {T : ℝ → 𝓢'(ℝ, ℂ)} {u : 𝓢(ℝ, ℂ) → ℂ}
    (hT : ∀ ψ : 𝓢(ℝ, ℂ), Tendsto (fun ε ↦ T ε ψ) (𝓝[>] (0 : ℝ)) (𝓝 (u ψ)))
    {Φ : ℝ → 𝓢(ℝ, ℂ)} {ψ₀ : 𝓢(ℝ, ℂ)}
    (hΦ : Tendsto Φ (𝓝[>] (0 : ℝ)) (𝓝 ψ₀)) :
    Tendsto (fun p : ℝ × ℝ ↦ T p.1 (Φ p.2)) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (u ψ₀)) := by
  obtain ⟨ε₀, hε₀_pos, _, I, C, hIC⟩ :=
    exists_pos_finset_seminorm_bound_of_tendsto_zero (fun ψ ↦ ⟨u ψ, hT ψ⟩)
  rw [Metric.tendsto_nhds]
  intro r hr_pos
  have h1 : ∀ᶠ ε₁ in 𝓝[>] (0 : ℝ), dist (T ε₁ ψ₀) (u ψ₀) < r / 2 :=
    Metric.tendsto_nhds.mp (hT ψ₀) (r / 2) (half_pos hr_pos)
  have hcont_semi : Continuous ⇑(I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) :=
    (schwartz_withSeminorms ℂ ℝ ℂ).finset_sups.continuous_seminorm I
  have h2_lim : Tendsto (fun ε₂ ↦ (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (Φ ε₂ - ψ₀))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hsub : Tendsto (fun ε₂ ↦ Φ ε₂ - ψ₀) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hΦ.sub_const ψ₀
    have hc : Tendsto ⇑(I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (𝓝 0) (𝓝 0) := by
      simpa using hcont_semi.tendsto (0 : 𝓢(ℝ, ℂ))
    exact hc.comp hsub
  have h2 : ∀ᶠ ε₂ in 𝓝[>] (0 : ℝ),
      (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (Φ ε₂ - ψ₀) < r / (2 * ((C : ℝ) + 1)) :=
    (tendsto_order.mp h2_lim).2 _ (div_pos hr_pos (by positivity))
  have h3 : Ioo (0 : ℝ) ε₀ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hε₀_pos
  filter_upwards [(h1.and h3).prod_mk h2] with ⟨ε₁, ε₂⟩ ⟨⟨hε1, hε3⟩, hε2⟩
  rw [dist_eq_norm] at hε1 ⊢
  have hdiff : T ε₁ (Φ ε₂) - u ψ₀ = T ε₁ (Φ ε₂ - ψ₀) + (T ε₁ ψ₀ - u ψ₀) := by
    rw [map_sub]; abel
  rw [hdiff]
  refine (norm_add_le _ _).trans_lt ?_
  have hbound : ‖T ε₁ (Φ ε₂ - ψ₀)‖ < r / 2 := by
    calc ‖T ε₁ (Φ ε₂ - ψ₀)‖
        ≤ (C : ℝ) * (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (Φ ε₂ - ψ₀) := hIC ε₁ hε3 _
      _ ≤ ((C : ℝ) + 1) * (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (Φ ε₂ - ψ₀) := by
          gcongr; linarith
      _ < ((C : ℝ) + 1) * (r / (2 * ((C : ℝ) + 1))) := by gcongr
      _ = r / 2 := by field_simp
  linarith

/-- Scaled tempered distribution family `ε ↦ f(ε ·) / (ε^m L(ε))` in `𝓢'(ℝ, ℂ)`
(defined to be `0` at `ε = 0`). -/
def scaledDistAtZero (f : 𝓢'(ℝ, ℂ)) (m : ℝ) (L : ℝ → ℝ) (ε : ℝ) : 𝓢'(ℝ, ℂ) :=
  if hε : ε = 0 then 0 else (((ε ^ m * L ε)⁻¹ : ℝ) : ℂ) • distDilate ε hε f

@[simp]
theorem scaledDistAtZero_apply_of_ne_zero (f : 𝓢'(ℝ, ℂ)) (m : ℝ) (L : ℝ → ℝ) {ε : ℝ}
    (hε : ε ≠ 0) (ψ : 𝓢(ℝ, ℂ)) :
    scaledDistAtZero f m L ε ψ = (((ε ^ m * L ε)⁻¹ : ℝ) : ℂ) * distDilate ε hε f ψ := by
  simp [scaledDistAtZero, hε]

/-- Intertwining of distributional dilation `distDilate ε` with quadratic chirp multiplication:
multiplying `distDilate ε hε f` by `x ↦ exp(i c (ε x)^2 / 2)` coincides with dilating
`e^{i c x^2 / 2} f` by `ε`. -/
theorem distDilate_smulLeftCLM_chirp (c : ℝ) {ε : ℝ} (hε : ε ≠ 0) (f : 𝓢'(ℝ, ℂ))
    (ψ : 𝓢(ℝ, ℂ)) :
    TemperedDistribution.smulLeftCLM ℂ (chirpFun (c * ε ^ 2)) (distDilate ε hε f) ψ =
      distDilate ε hε (TemperedDistribution.smulLeftCLM ℂ (chirpFun c) f) ψ := by
  simp only [TemperedDistribution.smulLeftCLM_apply_apply, distDilate_apply]
  congr 2
  ext t
  simp only [dilateCLM_apply, dilateFun_apply,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_chirpFun _), smul_eq_mul,
    chirpFun_apply]
  congr 2
  push_cast
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  field_simp [hεC]

/-- Forward chirp-invariance of scaled distributional limits at `0⁺`: if
`⟨f(ε x)/(ε^m L(ε)), ψ(x)⟩` converges as `ε → 0⁺` for every `ψ ∈ 𝓢(ℝ, ℂ)`, then
`⟨e^{i c (ε x)^2 / 2} f(ε x)/(ε^m L(ε)), ψ(x)⟩` converges to the same limit as `ε → 0⁺` for every
`ψ ∈ 𝓢(ℝ, ℂ)` and `c ∈ ℝ`. -/
theorem lemma_2_1_forward (f : 𝓢'(ℝ, ℂ)) (m : ℝ) (L : ℝ → ℝ) (c : ℝ) {u : 𝓢(ℝ, ℂ) → ℂ}
    (hf : ∀ ψ : 𝓢(ℝ, ℂ),
      Tendsto (fun ε : ℝ ↦ scaledDistAtZero f m L ε ψ) (𝓝[>] (0 : ℝ)) (𝓝 (u ψ))) :
    ∀ ψ : 𝓢(ℝ, ℂ),
      Tendsto (fun ε : ℝ ↦
        TemperedDistribution.smulLeftCLM ℂ (chirpFun (c * ε ^ 2))
          (scaledDistAtZero f m L ε) ψ)
        (𝓝[>] (0 : ℝ)) (𝓝 (u ψ)) := by
  intro ψ
  have hparam : Tendsto (fun ε : ℝ ↦ c * ε ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun ε : ℝ ↦ c * ε ^ 2) (𝓝 (0 : ℝ)) (𝓝 (c * 0 ^ 2)) :=
      continuous_const.mul (continuous_pow 2) |>.tendsto 0
    simpa using h0.mono_left nhdsWithin_le_nhds
  have hchirp : Tendsto (fun ε : ℝ ↦ chirpCLM (c * ε ^ 2) ψ) (𝓝[>] (0 : ℝ)) (𝓝 ψ) :=
    (tendsto_chirpCLM_zero ψ).comp hparam
  simp_rw [chirpCLM_def] at hchirp
  exact tendsto_pairing_of_tendsto_zero hf hchirp

/-- Converse chirp-invariance of scaled distributional limits at `0⁺`: if
`⟨e^{i c (ε x)^2 / 2} f(ε x)/(ε^m L(ε)), ψ(x)⟩` converges as `ε → 0⁺` for every `ψ ∈ 𝓢(ℝ, ℂ)`
and `{f(ε ·)/(ε^m L(ε)) : ε ∈ (0, ε₀)}` is pointwise bounded in `𝓢'(ℝ, ℂ)` for some `ε₀ > 0`,
then `⟨f(ε x)/(ε^m L(ε)), ψ(x)⟩` converges to the same limit as `ε → 0⁺` for every `ψ ∈ 𝓢(ℝ, ℂ)`. -/
theorem lemma_2_1_converse (f : 𝓢'(ℝ, ℂ)) (m : ℝ) (L : ℝ → ℝ) (c : ℝ) {u : 𝓢(ℝ, ℂ) → ℂ}
    (hchirp_conv : ∀ ψ : 𝓢(ℝ, ℂ),
      Tendsto (fun ε : ℝ ↦
        TemperedDistribution.smulLeftCLM ℂ (chirpFun (c * ε ^ 2))
          (scaledDistAtZero f m L ε) ψ)
        (𝓝[>] (0 : ℝ)) (𝓝 (u ψ)))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hbdd : ∀ ψ : 𝓢(ℝ, ℂ), ∃ M : ℝ, ∀ ε ∈ Ioo (0 : ℝ) ε₀, ‖scaledDistAtZero f m L ε ψ‖ ≤ M) :
    ∀ ψ : 𝓢(ℝ, ℂ),
      Tendsto (fun ε : ℝ ↦ scaledDistAtZero f m L ε ψ) (𝓝[>] (0 : ℝ)) (𝓝 (u ψ)) := by
  obtain ⟨I, C, hIC⟩ := exists_finset_seminorm_bound_of_pointwise_bounded hbdd
  intro ψ
  rw [Metric.tendsto_nhds]
  intro r hr_pos
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      dist (TemperedDistribution.smulLeftCLM ℂ (chirpFun (c * ε ^ 2))
        (scaledDistAtZero f m L ε) ψ) (u ψ) < r / 2 :=
    Metric.tendsto_nhds.mp (hchirp_conv ψ) (r / 2) (half_pos hr_pos)
  have hcont_semi : Continuous ⇑(I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) :=
    (schwartz_withSeminorms ℂ ℝ ℂ).finset_sups.continuous_seminorm I
  have hparam : Tendsto (fun ε : ℝ ↦ c * ε ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun ε : ℝ ↦ c * ε ^ 2) (𝓝 (0 : ℝ)) (𝓝 (c * 0 ^ 2)) :=
      continuous_const.mul (continuous_pow 2) |>.tendsto 0
    simpa using h0.mono_left nhdsWithin_le_nhds
  have hchirp : Tendsto (fun ε : ℝ ↦ chirpCLM (c * ε ^ 2) ψ - ψ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using ((tendsto_chirpCLM_zero ψ).comp hparam).sub_const ψ
  have h2_lim : Tendsto
      (fun ε : ℝ ↦ (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (chirpCLM (c * ε ^ 2) ψ - ψ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Tendsto ⇑(I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (𝓝 0) (𝓝 0) := by
      simpa using hcont_semi.tendsto (0 : 𝓢(ℝ, ℂ))
    exact hc.comp hchirp
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (chirpCLM (c * ε ^ 2) ψ - ψ) <
        r / (2 * ((C : ℝ) + 1)) :=
    (tendsto_order.mp h2_lim).2 _ (div_pos hr_pos (by positivity))
  filter_upwards [h1, h2, Ioo_mem_nhdsGT hε₀] with ε hε1 hε2 hε3
  rw [dist_eq_norm] at hε1 ⊢
  have heq : scaledDistAtZero f m L ε ψ - u ψ =
      -(scaledDistAtZero f m L ε (chirpCLM (c * ε ^ 2) ψ - ψ)) +
        (TemperedDistribution.smulLeftCLM ℂ (chirpFun (c * ε ^ 2))
          (scaledDistAtZero f m L ε) ψ - u ψ) := by
    rw [TemperedDistribution.smulLeftCLM_apply_apply, ← chirpCLM_def]
    change _ = -(scaledDistAtZero f m L ε (chirpCLM (c * ε ^ 2) ψ - ψ)) +
      (scaledDistAtZero f m L ε (chirpCLM (c * ε ^ 2) ψ) - u ψ)
    rw [map_sub]
    abel
  rw [heq]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_neg]
  have hbound : ‖scaledDistAtZero f m L ε (chirpCLM (c * ε ^ 2) ψ - ψ)‖ < r / 2 := by
    calc ‖scaledDistAtZero f m L ε (chirpCLM (c * ε ^ 2) ψ - ψ)‖
        ≤ (C : ℝ) * (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (chirpCLM (c * ε ^ 2) ψ - ψ) :=
          hIC ε hε3 _
      _ ≤ ((C : ℝ) + 1) *
          (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (chirpCLM (c * ε ^ 2) ψ - ψ) := by
          gcongr; linarith
      _ < ((C : ℝ) + 1) * (r / (2 * ((C : ℝ) + 1))) := by gcongr
      _ = r / 2 := by field_simp
  linarith

/-- Full unconditional equivalence form of **Lemma 2.1**: `f` has quasiasymptotic
behavior `f(ε x) ~ ε^m L(ε) u(x)` at `0` in `𝓢'(ℝ, ℂ)` if and only if `e^{i c x^2 / 2} f` has the
same quasiasymptotic behavior `e^{i c (ε x)^2 / 2} f(ε x) ~ ε^m L(ε) u(x)` at `0` in `𝓢'(ℝ, ℂ)`. -/
theorem lemma_2_1_iff (f u : 𝓢'(ℝ, ℂ)) (m : ℝ) (L : ℝ → ℝ) (c : ℝ) :
    HasQuasiasymptoticAtZero f u 0 m L ↔
      HasQuasiasymptoticAtZero
        (TemperedDistribution.smulLeftCLM ℂ (chirpFun c) f) u 0 m L := by
  have hshift0 (g : 𝓢'(ℝ, ℂ)) : distShift 0 g = g := by
    ext ψ
    simp [distShift_apply]
  simp only [hasQuasiasymptoticAtZero_iff]
  constructor
  · rintro ⟨hL, hf⟩
    refine ⟨hL, ?_⟩
    have hf' : ∀ ψ : 𝓢(ℝ, ℂ),
        Tendsto (fun ε : ℝ ↦ scaledDistAtZero f m L ε ψ) (𝓝[>] (0 : ℝ)) (𝓝 (u ψ)) := by
      intro ψ
      refine (hf ψ).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hne : ε ≠ 0 := hε.out.ne'
      simp [hne, hshift0]
    intro ψ
    refine (lemma_2_1_forward f m L c hf' ψ).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hne : ε ≠ 0 := hε.out.ne'
    simp only [hne, ↓reduceDIte, hshift0, scaledDistAtZero,
      TemperedDistribution.smulLeftCLM_apply_apply, smul_apply, smul_eq_mul]
    have hd := distDilate_smulLeftCLM_chirp c hne f ψ
    rw [TemperedDistribution.smulLeftCLM_apply_apply] at hd
    rw [hd]
  · rintro ⟨hL, hf⟩
    refine ⟨hL, ?_⟩
    let g := TemperedDistribution.smulLeftCLM ℂ (chirpFun c) f
    have hg' : ∀ ψ : 𝓢(ℝ, ℂ),
        Tendsto (fun ε : ℝ ↦ scaledDistAtZero g m L ε ψ) (𝓝[>] (0 : ℝ)) (𝓝 (u ψ)) := by
      intro ψ
      refine (hf ψ).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hne : ε ≠ 0 := hε.out.ne'
      simp [hne, hshift0, g]
    have hback := lemma_2_1_forward g m L (-c) hg'
    intro ψ
    refine (hback ψ).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hne : ε ≠ 0 := hε.out.ne'
    simp only [hne, ↓reduceDIte, hshift0, scaledDistAtZero,
      TemperedDistribution.smulLeftCLM_apply_apply, smul_apply, smul_eq_mul]
    have hd := distDilate_smulLeftCLM_chirp (-c) hne g ψ
    rw [TemperedDistribution.smulLeftCLM_apply_apply] at hd
    rw [hd]
    have hcancel : TemperedDistribution.smulLeftCLM ℂ (chirpFun (-c)) g = f := by
      dsimp [g]
      rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (hasTemperateGrowth_chirpFun c)
        (hasTemperateGrowth_chirpFun (-c))]
      have hmul1 : chirpFun c * chirpFun (-c) = fun _ : ℝ ↦ (1 : ℂ) := by
        ext t; exact chirpFun_mul_chirpFun_neg c t
      rw [hmul1, TemperedDistribution.smulLeftCLM_const, one_smul]
    rw [hcancel]

/-! ### 4. Scaling of quasiasymptotics and parametric Bochner integrals in `𝓢'(ℝ, ℂ)` -/

/-- Positive rescaling of `HasQuasiasymptoticAtZero`: if `f(ε x) ~ ε^m L(ε) u(x)` as `ε → 0⁺` in
`𝓢'(ℝ, ℂ)` and `a > 0`, then `f((ε / a) x) ~ (ε^m L(ε) / a^m) u(x)` as `ε → 0⁺` in `𝓢'(ℝ, ℂ)`. -/
theorem hasQuasiasymptoticAtZero_div_const {f u : 𝓢'(ℝ, ℂ)} {m : ℝ} {L : ℝ → ℝ}
    (hf : HasQuasiasymptoticAtZero f u 0 m L) {a : ℝ} (ha : 0 < a) (ψ : 𝓢(ℝ, ℂ)) :
    Tendsto
      (fun ε : ℝ ↦
        if hε : ε = 0 then 0
        else (((ε ^ m * L ε)⁻¹ : ℝ) : ℂ) *
          distDilate (ε / a) (div_ne_zero hε ha.ne') f ψ)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((((a ^ m)⁻¹ : ℝ) : ℂ) * u ψ)) := by
  obtain ⟨hL, hlim⟩ := (hasQuasiasymptoticAtZero_iff f u 0 m L).mp hf
  have hshift0 : distShift 0 f = f := by ext φ; simp
  have ha_inv_pos : 0 < a⁻¹ := inv_pos.mpr ha
  have hmap : Tendsto (fun ε : ℝ ↦ a⁻¹ * ε) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    have h0 : Tendsto (fun ε : ℝ ↦ a⁻¹ * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Tendsto (fun ε : ℝ ↦ a⁻¹ * ε) (𝓝 (0 : ℝ)) (𝓝 (a⁻¹ * 0)) :=
        (continuous_const.mul continuous_id).tendsto (0 : ℝ)
      simpa using hc.mono_left nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0 ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact mul_pos ha_inv_pos hε
  have hcomp := (hlim ψ).comp hmap
  have hratio : Tendsto (fun ε : ℝ ↦ L (a⁻¹ * ε) / L ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := hL.2 a⁻¹ ha_inv_pos
  have hratioC : Tendsto (fun ε : ℝ ↦ (((a ^ m)⁻¹ * (L (a⁻¹ * ε) / L ε) : ℝ) : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 ((((a ^ m)⁻¹ : ℝ) : ℂ))) := by
    have hr : Tendsto (fun ε : ℝ ↦ (a ^ m)⁻¹ * (L (a⁻¹ * ε) / L ε)) (𝓝[>] (0 : ℝ))
        (𝓝 ((a ^ m)⁻¹ * 1)) := tendsto_const_nhds.mul hratio
    rw [mul_one] at hr
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp hr
  have hprod := hratioC.mul hcomp
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hL.1, hmap.eventually hL.1] with ε hε hL_pos hLa_pos
  have hε_pos : 0 < ε := hε
  have hε_ne : ε ≠ 0 := hε_pos.ne'
  have haε_ne : a⁻¹ * ε ≠ 0 := mul_ne_zero ha_inv_pos.ne' hε_ne
  simp only [Function.comp_apply, hε_ne, haε_ne, ↓reduceDIte, hshift0]
  have hdil : distDilate (a⁻¹ * ε) haε_ne f ψ =
      distDilate (ε / a) (div_ne_zero hε_ne ha.ne') f ψ := by
    have heq_scal : a⁻¹ * ε = ε / a := by ring
    simp only [distDilate_apply]
    congr 1
    · rw [heq_scal]
    · congr 1; ext t; simp [heq_scal]
  rw [hdil]
  have hpow : (a⁻¹ * ε) ^ m = (a ^ m)⁻¹ * ε ^ m := by
    rw [Real.mul_rpow ha_inv_pos.le hε_pos.le, Real.inv_rpow ha.le]
  have hL_ne : L ε ≠ 0 := hL_pos.ne'
  have hLa_ne : L (a⁻¹ * ε) ≠ 0 := hLa_pos.ne'
  have hεm_ne : ε ^ m ≠ 0 := (Real.rpow_pos_of_pos hε_pos m).ne'
  have ham_ne : a ^ m ≠ 0 := (Real.rpow_pos_of_pos ha m).ne'
  have hreal : (a ^ m)⁻¹ * (L (a⁻¹ * ε) / L ε) * ((a⁻¹ * ε) ^ m * L (a⁻¹ * ε))⁻¹ =
      (ε ^ m * L ε)⁻¹ := by
    rw [hpow]
    set X := L (a⁻¹ * ε)
    set Y := L ε
    field_simp [hL_ne, hLa_ne, hεm_ne, ham_ne]
  calc (((a ^ m)⁻¹ * (L (a⁻¹ * ε) / L ε) : ℝ) : ℂ) *
        ((((((a⁻¹ * ε) ^ m * L (a⁻¹ * ε))⁻¹ : ℝ) : ℂ) *
          distDilate (ε / a) (div_ne_zero hε_ne ha.ne') f ψ))
      = ((((a ^ m)⁻¹ * (L (a⁻¹ * ε) / L ε) *
          ((a⁻¹ * ε) ^ m * L (a⁻¹ * ε))⁻¹ : ℝ)) : ℂ) *
          distDilate (ε / a) (div_ne_zero hε_ne ha.ne') f ψ := by
          push_cast; ring
    _ = (((ε ^ m * L ε)⁻¹ : ℝ) : ℂ) *
          distDilate (ε / a) (div_ne_zero hε_ne ha.ne') f ψ := by
          rw [hreal]

/-- Positive rescaling of `HasQuasiasymptoticAtTop`: if `f(λ x) ~ λ^m L(λ) u(x)` as `λ → +∞` in
`𝓢'(ℝ, ℂ)` and `a > 0`, then `f((λ / a) x) ~ (λ^m L(λ) / a^m) u(x)` as `λ → +∞` in `𝓢'(ℝ, ℂ)`. -/
theorem hasQuasiasymptoticAtTop_div_const {f u : 𝓢'(ℝ, ℂ)} {m : ℝ} {L : ℝ → ℝ}
    (hf : HasQuasiasymptoticAtTop f u m L) {a : ℝ} (ha : 0 < a) (ψ : 𝓢(ℝ, ℂ)) :
    Tendsto
      (fun lam : ℝ ↦
        if hlam : lam = 0 then 0
        else (((lam ^ m * L lam)⁻¹ : ℝ) : ℂ) *
          distDilate (lam / a) (div_ne_zero hlam ha.ne') f ψ)
      atTop
      (𝓝 ((((a ^ m)⁻¹ : ℝ) : ℂ) * u ψ)) := by
  obtain ⟨hL, hlim⟩ := (hasQuasiasymptoticAtTop_iff f u m L).mp hf
  have ha_inv_pos : 0 < a⁻¹ := inv_pos.mpr ha
  have hmap : Tendsto (fun lam : ℝ ↦ a⁻¹ * lam) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨a * b, fun lam hlam ↦ by
      calc b = a⁻¹ * (a * b) := by field_simp [ha.ne']
        _ ≤ a⁻¹ * lam := mul_le_mul_of_nonneg_left hlam ha_inv_pos.le⟩
  have hcomp := (hlim ψ).comp hmap
  have hratio : Tendsto (fun lam : ℝ ↦ L (a⁻¹ * lam) / L lam) atTop (𝓝 1) := hL.2 a⁻¹ ha_inv_pos
  have hratioC : Tendsto (fun lam : ℝ ↦ (((a ^ m)⁻¹ * (L (a⁻¹ * lam) / L lam) : ℝ) : ℂ))
      atTop (𝓝 ((((a ^ m)⁻¹ : ℝ) : ℂ))) := by
    have hr : Tendsto (fun lam : ℝ ↦ (a ^ m)⁻¹ * (L (a⁻¹ * lam) / L lam)) atTop
        (𝓝 ((a ^ m)⁻¹ * 1)) := tendsto_const_nhds.mul hratio
    rw [mul_one] at hr
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp hr
  have hprod := hratioC.mul hcomp
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hL.1, hmap.eventually hL.1] with
    lam hlam_pos hL_pos hLa_pos
  have hlam_ne : lam ≠ 0 := hlam_pos.ne'
  have halam_ne : a⁻¹ * lam ≠ 0 := mul_ne_zero ha_inv_pos.ne' hlam_ne
  simp only [Function.comp_apply, hlam_ne, halam_ne, ↓reduceDIte]
  have hdil : distDilate (a⁻¹ * lam) halam_ne f ψ =
      distDilate (lam / a) (div_ne_zero hlam_ne ha.ne') f ψ := by
    have heq_scal : a⁻¹ * lam = lam / a := by ring
    simp only [distDilate_apply]
    congr 1
    · rw [heq_scal]
    · congr 1; ext t; simp [heq_scal]
  rw [hdil]
  have hpow : (a⁻¹ * lam) ^ m = (a ^ m)⁻¹ * lam ^ m := by
    rw [Real.mul_rpow ha_inv_pos.le hlam_pos.le, Real.inv_rpow ha.le]
  have hL_ne : L lam ≠ 0 := hL_pos.ne'
  have hLa_ne : L (a⁻¹ * lam) ≠ 0 := hLa_pos.ne'
  have hlamm_ne : lam ^ m ≠ 0 := (Real.rpow_pos_of_pos hlam_pos m).ne'
  have ham_ne : a ^ m ≠ 0 := (Real.rpow_pos_of_pos ha m).ne'
  have hreal : (a ^ m)⁻¹ * (L (a⁻¹ * lam) / L lam) * ((a⁻¹ * lam) ^ m * L (a⁻¹ * lam))⁻¹ =
      (lam ^ m * L lam)⁻¹ := by
    rw [hpow]
    set X := L (a⁻¹ * lam)
    set Y := L lam
    field_simp [hL_ne, hLa_ne, hlamm_ne, ham_ne]
  calc (((a ^ m)⁻¹ * (L (a⁻¹ * lam) / L lam) : ℝ) : ℂ) *
        ((((((a⁻¹ * lam) ^ m * L (a⁻¹ * lam))⁻¹ : ℝ) : ℂ) *
          distDilate (lam / a) (div_ne_zero hlam_ne ha.ne') f ψ))
      = ((((a ^ m)⁻¹ * (L (a⁻¹ * lam) / L lam) *
          ((a⁻¹ * lam) ^ m * L (a⁻¹ * lam))⁻¹ : ℝ)) : ℂ) *
          distDilate (lam / a) (div_ne_zero hlam_ne ha.ne') f ψ := by
          push_cast; ring
    _ = (((lam ^ m * L lam)⁻¹ : ℝ) : ℂ) *
          distDilate (lam / a) (div_ne_zero hlam_ne ha.ne') f ψ := by
          rw [hreal]

/-- Weighted `n`-th derivative map `𝓢(ℝ, ℂ) →ₗ[ℂ] (ℝ →ᵇ ℂ)` sending `φ` to
`t ↦ (t : ℂ) ^ k * iteratedDeriv n φ t`, bounded by `SchwartzMap.seminorm ℂ k n φ`. -/
private def weightedDeriv1DBCF (k n : ℕ) (φ : 𝓢(ℝ, ℂ)) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun t : ℝ ↦ (t : ℂ) ^ k * iteratedDeriv n φ t,
      ((Complex.continuous_ofReal.pow k).mul
        ((φ.smooth n).continuous_iteratedDeriv' n))⟩
    (2 * SchwartzMap.seminorm ℂ k n φ) fun x y ↦ by
      rw [dist_eq_norm]
      have hpt : ∀ z : ℝ, ‖(z : ℂ) ^ k * iteratedDeriv n φ z‖ ≤ SchwartzMap.seminorm ℂ k n φ :=
        fun z ↦ by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
          exact φ.le_seminorm' ℂ k n z
      calc ‖((x : ℂ) ^ k * iteratedDeriv n φ x) - ((y : ℂ) ^ k * iteratedDeriv n φ y)‖
          ≤ ‖(x : ℂ) ^ k * iteratedDeriv n φ x‖ + ‖(y : ℂ) ^ k * iteratedDeriv n φ y‖ :=
            norm_sub_le _ _
        _ ≤ SchwartzMap.seminorm ℂ k n φ + SchwartzMap.seminorm ℂ k n φ :=
            add_le_add (hpt x) (hpt y)
        _ = 2 * SchwartzMap.seminorm ℂ k n φ := by ring

private theorem norm_weightedDeriv1DBCF_le (k n : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    ‖weightedDeriv1DBCF k n φ‖ ≤ SchwartzMap.seminorm ℂ k n φ := by
  rw [BoundedContinuousFunction.norm_le (apply_nonneg _ _)]
  intro z
  change ‖(z : ℂ) ^ k * iteratedDeriv n φ z‖ ≤ SchwartzMap.seminorm ℂ k n φ
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact φ.le_seminorm' ℂ k n z

private def weightedDeriv1DBCF_LM (k n : ℕ) : 𝓢(ℝ, ℂ) →ₗ[ℂ] ℝ →ᵇ ℂ where
  toFun := weightedDeriv1DBCF k n
  map_add' φ₁ φ₂ := by
    ext t
    change (t : ℂ) ^ k * iteratedDeriv n (⇑(φ₁ + φ₂)) t =
      (t : ℂ) ^ k * iteratedDeriv n φ₁ t + (t : ℂ) ^ k * iteratedDeriv n φ₂ t
    have hadd := iteratedDeriv_add (n := n) (x := t)
      (φ₁.smooth n).contDiffAt (φ₂.smooth n).contDiffAt
    change (t : ℂ) ^ k * iteratedDeriv n (⇑φ₁ + ⇑φ₂) t = _
    rw [hadd, mul_add]
  map_smul' c φ := by
    ext t
    change (t : ℂ) ^ k * iteratedDeriv n (c • ⇑φ) t = c * ((t : ℂ) ^ k * iteratedDeriv n φ t)
    rw [iteratedDeriv_const_smul_field, smul_eq_mul]
    ring

/-- **Parametric Bochner integral commutation with tempered distributions**: let `(α, μ)` be a
second-countable Borel measure space and `Φ : α → 𝓢(ℝ, ℂ)` be continuous on a measurable set `S`
and `0` outside `S`, such that every Schwartz seminorm `p ↦ SchwartzMap.seminorm ℂ k n (Φ p)` is
`μ`-integrable. Then for any `ψ : 𝓢(ℝ, ℂ)` whose iterated derivatives are given by differentiating
under the integral sign (`iteratedDeriv n ψ t = ∫ p, iteratedDeriv n (Φ p) t ∂μ`), and for any
`f : 𝓢'(ℝ, ℂ)`, `p ↦ f (Φ p)` is `μ`-integrable and `f ψ = ∫ p, f (Φ p) ∂μ`. -/
theorem tempered_apply_of_pointwise_integral {α : Type*} [TopologicalSpace α]
    [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α] {μ : Measure α}
    {S : Set α} (hS_meas : MeasurableSet S) {Φ : α → 𝓢(ℝ, ℂ)}
    (hΦ_cont : ContinuousOn Φ S) (hΦ_zero : ∀ p, p ∉ S → Φ p = 0)
    (hΦ_int : ∀ k n : ℕ, Integrable (fun p ↦ SchwartzMap.seminorm ℂ k n (Φ p)) μ)
    {ψ : 𝓢(ℝ, ℂ)}
    (hψ : ∀ (n : ℕ) (t : ℝ), iteratedDeriv n ψ t = ∫ p, iteratedDeriv n (Φ p) t ∂μ)
    (f : 𝓢'(ℝ, ℂ)) :
    Integrable (fun p ↦ f (Φ p)) μ ∧ f ψ = ∫ p, f (Φ p) ∂μ := by
  obtain ⟨I, C, hIC⟩ := exists_finset_seminorm_bound f
  -- Choose `N` so `I ⊆ Finset.Iic (N, N)` and include all `(k, n)` up to `(N, N)`:
  let N : ℕ := I.sup (fun m ↦ max m.1 m.2)
  let J : Finset (ℕ × ℕ) := Finset.Iic (N, N)
  have hIJ : I ⊆ J := fun m hm ↦ by
    rw [Finset.mem_Iic, Prod.mk_le_mk]
    have hle : max m.1 m.2 ≤ N := Finset.le_sup (f := fun m : ℕ × ℕ ↦ max m.1 m.2) hm
    exact ⟨(le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩
  let q : Seminorm ℂ 𝓢(ℝ, ℂ) := J.sup (schwartzSeminormFamily ℂ ℝ ℂ)
  have hq_cont : Continuous ⇑q :=
    (schwartz_withSeminorms ℂ ℝ ℂ).finset_sups.continuous_seminorm J
  have hIq : I.sup (schwartzSeminormFamily ℂ ℝ ℂ) ≤ q := Finset.sup_mono hIJ
  have hf_bound : ∀ φ : 𝓢(ℝ, ℂ), ‖f φ‖ ≤ (C : ℝ) * q φ := fun φ ↦
    (hIC φ).trans (mul_le_mul_of_nonneg_left (hIq φ) C.2)
  -- Isometric linear map `(𝓢(ℝ, ℂ), q) →ₗ[ℂ] Π m : J, (ℝ →ᵇ ℂ)`:
  let E_J := ∀ _m : J, ℝ →ᵇ ℂ
  let ιLM : 𝓢(ℝ, ℂ) →ₗ[ℂ] E_J :=
    LinearMap.pi fun m : J ↦ weightedDeriv1DBCF_LM m.1.1 m.1.2
  have hι_norm : ∀ φ : 𝓢(ℝ, ℂ), ‖ιLM φ‖ = q φ := fun φ ↦ by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (apply_nonneg q φ)]
      intro m
      refine (norm_weightedDeriv1DBCF_le m.1.1 m.1.2 φ).trans ?_
      exact Finset.le_sup (f := schwartzSeminormFamily ℂ ℝ ℂ) m.2 φ
    · refine Seminorm.finset_sup_apply_le (norm_nonneg (ιLM φ)) fun m hm ↦ ?_
      refine φ.seminorm_le_bound' ℂ m.1 m.2 (norm_nonneg (ιLM φ)) fun t ↦ ?_
      have h1 : ‖(ιLM φ ⟨m, hm⟩) t‖ ≤ ‖ιLM φ ⟨m, hm⟩‖ := (ιLM φ ⟨m, hm⟩).norm_coe_le_norm t
      have h2 : ‖ιLM φ ⟨m, hm⟩‖ ≤ ‖ιLM φ‖ := norm_le_pi_norm (ιLM φ) ⟨m, hm⟩
      have h3 : ‖(ιLM φ ⟨m, hm⟩) t‖ = |t| ^ m.1 * ‖iteratedDeriv m.2 φ t‖ := by
        change ‖(t : ℂ) ^ m.1 * iteratedDeriv m.2 φ t‖ = _
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      linarith
  have hι_bound : ∀ φ : 𝓢(ℝ, ℂ), ‖ιLM φ‖ ≤ 1 * q φ := fun φ ↦ by rw [one_mul, hι_norm]
  let ιLift : q.LocalCompletion →L[ℂ] E_J := q.localCompletionLift ιLM 1 hι_bound
  have hιLift_isom : ∀ x : q.LocalCompletion, ‖ιLift x‖ = ‖x‖ := fun x ↦ by
    induction x using q.localCompletionInduction with
    | hclosed => exact isClosed_eq (continuous_norm.comp ιLift.continuous) continuous_norm
    | ih φ =>
      rw [Seminorm.localCompletionLift_apply_toLocalCompletion, Seminorm.norm_toLocalCompletion,
        hι_norm]
  have hιLift_inj : Function.Injective ιLift := fun x y hxy ↦ by
    have h0 : ‖x - y‖ = 0 := by
      rw [← hιLift_isom, map_sub, hxy, sub_self, norm_zero]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  let _ : MeasurableSpace q.LocalCompletion := borel q.LocalCompletion
  have _ : BorelSpace q.LocalCompletion := ⟨rfl⟩
  let fLift : q.LocalCompletion →L[ℂ] ℂ := q.localCompletionLift f.toLinearMap C hf_bound
  let G : α → q.LocalCompletion := fun p ↦ q.toLocalCompletion (Φ p)
  have hπ_cont : Continuous q.toLocalCompletion := q.continuous_toLocalCompletion hq_cont
  have hG_meas : AEStronglyMeasurable G μ := by
    have hG_ind : G = S.indicator (fun p ↦ q.toLocalCompletion (Φ p)) := by
      ext p
      by_cases hp : p ∈ S
      · simp [G, hp]
      · simp [G, hp, hΦ_zero p hp]
    rw [hG_ind, aestronglyMeasurable_indicator_iff hS_meas]
    exact (hπ_cont.comp_continuousOn hΦ_cont).aestronglyMeasurable hS_meas
  have hq_int : Integrable (fun p ↦ q (Φ p)) μ := by
    have hsum_int : Integrable (fun p ↦ ∑ i ∈ J, schwartzSeminormFamily ℂ ℝ ℂ i (Φ p)) μ := by
      have hind : ∀ K : Finset (ℕ × ℕ),
          Integrable (fun p ↦ ∑ i ∈ K, schwartzSeminormFamily ℂ ℝ ℂ i (Φ p)) μ := by
        intro K
        induction K using Finset.induction_on with
        | empty => simp
        | @insert m K hm ih =>
          simp only [Finset.sum_insert hm]
          exact (hΦ_int m.1 m.2).add ih
      exact hind J
    have hq_meas : AEStronglyMeasurable (fun p ↦ q (Φ p)) μ := by
      have heq : (fun p ↦ q (Φ p)) = fun p ↦ ‖G p‖ := by
        ext p; simp [G, Seminorm.norm_toLocalCompletion]
      rw [heq]; exact hG_meas.norm
    refine hsum_int.mono' hq_meas (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (apply_nonneg q _)]
    refine Seminorm.finset_sup_apply_le
      (Finset.sum_nonneg fun i _ ↦ apply_nonneg (schwartzSeminormFamily ℂ ℝ ℂ i) (Φ p))
      fun i hi ↦ Finset.single_le_sum
        (fun j _ ↦ apply_nonneg (schwartzSeminormFamily ℂ ℝ ℂ j) (Φ p)) hi
  have hG_int : Integrable G μ := by
    rw [← integrable_norm_iff hG_meas]
    simpa [G, Seminorm.norm_toLocalCompletion] using hq_int
  have hfLift_eq : ∀ φ : 𝓢(ℝ, ℂ), fLift (q.toLocalCompletion φ) = f φ := fun φ ↦
    q.localCompletionLift_apply_toLocalCompletion f.toLinearMap C hf_bound φ
  have hfG_int : Integrable (fun p ↦ f (Φ p)) μ := by
    have heq : (fun p ↦ f (Φ p)) = fun p ↦ fLift (G p) := by
      ext p; exact (hfLift_eq (Φ p)).symm
    rw [heq]
    exact fLift.integrable_comp hG_int
  refine ⟨hfG_int, ?_⟩
  -- Show `∫ p, G p ∂μ = q.toLocalCompletion ψ` by checking `ιLift` at every `(m : J)` and `t : ℝ`!
  have hG_eq : ∫ p, G p ∂μ = q.toLocalCompletion ψ := by
    apply hιLift_inj
    ext m t
    let ev : E_J →L[ℂ] ℂ :=
      (BoundedContinuousFunction.evalCLM ℂ t).comp (ContinuousLinearMap.proj m)
    have hcomm := (ev.comp ιLift).integral_comp_comm hG_int
    change ev (ιLift (∫ p, G p ∂μ)) = ev (ιLift (q.toLocalCompletion ψ))
    rw [← ContinuousLinearMap.comp_apply, ← hcomm]
    simp only [ContinuousLinearMap.comp_apply, G, ιLift,
      Seminorm.localCompletionLift_apply_toLocalCompletion]
    change ∫ p, (t : ℂ) ^ m.1.1 * iteratedDeriv m.1.2 (Φ p) t ∂μ =
      (t : ℂ) ^ m.1.1 * iteratedDeriv m.1.2 ψ t
    rw [integral_const_mul, hψ m.1.2 t]
  have hf_comm := fLift.integral_comp_comm hG_int
  have hf_eq : (∫ p, f (Φ p) ∂μ) = ∫ p, fLift (G p) ∂μ :=
    integral_congr_ae (.of_forall fun p ↦ (hfLift_eq (Φ p)).symm)
  rw [hf_eq, hf_comm, hG_eq, hfLift_eq ψ]

end Papers.arxiv_2509_17909

