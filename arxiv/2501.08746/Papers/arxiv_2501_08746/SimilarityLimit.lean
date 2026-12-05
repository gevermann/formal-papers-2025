module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, Ernesto A. Borrego
   Rodriguez, Adriana C. Briozzo, Colin Rogers, "A class of moving boundary problems with an
   exponential source term", arXiv:2501.08746v1, https://arxiv.org/abs/2501.08746v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08746.SimilarityDirichlet
public import Papers.arxiv_2501_08746.SimilarityRobin
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Section 3 (Part 3): Large Heat-Transfer Limit `h₀ → +∞` (`arXiv:2501.08746`)

Formalizes Remark 3.5 (`main.tex:791-793`) under standard Lean axioms on top of
`SimilarityDirichlet` and `SimilarityRobin`:
1. Coefficient and transcendental root convergence (`remark_3_5_robin_to_dirichlet_coeff_limit`,
   `remark_3_5_robin_gamma_tendsto_dirichlet_gamma`) and pointwise similarity convergence
   (`remark_3_5_robin_to_dirichlet_similarity_limit`).
2. Joint existence/uniqueness (`existsUnique_dirichlet_and_robinNeumann_similarity`).
3. Full locally uniform `C^{2,1}` convergence (`remark_3_5_robin_to_dirichlet_full`) on `Ioi 0`
   and `(univ : Set ℝ) ×ˢ Ioi 0`, plus a concrete non-vacuity witness (`remark_3_5_nonvacuous`).
-/

public section

noncomputable section

open MeasureTheory Filter Set Real TauCeti.Real
open scoped Topology

namespace Papers.arxiv_2501_08746

/-! ### 1. Remark 3.5: Coefficient, Root, and Pointwise Similarity Limits -/

/-- Remark 3.5 (coefficient and transcendental limit): for `ε = 1`, if `h₀ n → +∞` and
`γ n → γStar` along solutions of the Robin transcendental equation, then `γStar` solves the
Dirichlet transcendental equation and `(C_n, D_n)` converges to the Dirichlet coefficients. -/
theorem remark_3_5_robin_to_dirichlet_coeff_limit
    {L₀ v₀ w_m₀ γStar : ℝ} {h₀ γ : ℕ → ℝ}
    (hh₀ : Tendsto h₀ atTop atTop)
    (hγ : Tendsto γ atTop (𝓝 γStar))
    (hsolve : ∀ n, robinNeumannGammaG v₀ (h₀ n) L₀ (γ n) =
      robinNeumannGammaF w_m₀ L₀ (h₀ n) 1 (γ n)) :
    dirichletGammaG v₀ γStar = dirichletGammaF L₀ w_m₀ γStar ∧
      Tendsto (fun n ↦ robinNeumannCoeffC v₀ (h₀ n) L₀ 1 (γ n)) atTop (𝓝 v₀) ∧
      Tendsto (fun n ↦ robinNeumannCoeffD v₀ (h₀ n) L₀ 1 (γ n)) atTop
        (𝓝 (-L₀ * γStar - v₀ * Real.sqrt Real.pi * erf γStar)) := by
  have h2h₀ : Tendsto (fun n ↦ 2 * h₀ n) atTop atTop := hh₀.const_mul_atTop two_pos
  have hinv : Tendsto (fun n ↦ (2 * h₀ n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp h2h₀
  have hne_ev : ∀ᶠ n in atTop, 2 * h₀ n ≠ 0 :=
    (h2h₀.eventually_gt_atTop 0).mono fun _ h ↦ ne_of_gt h
  have herf : Tendsto (fun n ↦ erf (γ n)) atTop (𝓝 (erf γStar)) :=
    continuous_erf.continuousAt.tendsto.comp hγ
  have hden_lim :
      Tendsto (fun n ↦ Real.sqrt Real.pi * erf (γ n) * (2 * h₀ n)⁻¹ + 1) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n ↦ Real.sqrt Real.pi * erf (γ n) * (2 * h₀ n)⁻¹) atTop (𝓝 0) := by
      simpa using (herf.const_mul (Real.sqrt Real.pi)).mul hinv
    simpa using h1.add tendsto_const_nhds
  have hnumC_lim : Tendsto (fun n ↦ v₀ - L₀ * γ n * (2 * h₀ n)⁻¹) atTop (𝓝 v₀) := by
    have h1 : Tendsto (fun n ↦ L₀ * γ n * (2 * h₀ n)⁻¹) atTop (𝓝 0) := by
      simpa using (hγ.const_mul L₀).mul hinv
    simpa using tendsto_const_nhds.sub h1
  have hG_lim :
      Tendsto (fun n ↦ robinNeumannGammaG v₀ (h₀ n) L₀ (γ n) / (2 * h₀ n)) atTop
        (𝓝 (dirichletGammaG v₀ γStar)) := by
    have hexp : Tendsto (fun n ↦ Real.exp (-(γ n) ^ 2)) atTop (𝓝 (Real.exp (-γStar ^ 2))) :=
      Real.continuous_exp.continuousAt.tendsto.comp ((hγ.pow 2).neg)
    have hlim : Tendsto (fun n ↦ (v₀ - L₀ * γ n * (2 * h₀ n)⁻¹) * Real.exp (-(γ n) ^ 2)) atTop
        (𝓝 (dirichletGammaG v₀ γStar)) := by
      rw [dirichletGammaG_apply]; exact hnumC_lim.mul hexp
    refine hlim.congr' (hne_ev.mono fun n hn ↦ ?_)
    have hh : h₀ n ≠ 0 := right_ne_zero_of_mul hn
    dsimp only; rw [robinNeumannGammaG_apply]; field_simp [hh]
  have hF_lim :
      Tendsto (fun n ↦ robinNeumannGammaF w_m₀ L₀ (h₀ n) 1 (γ n) / (2 * h₀ n)) atTop
        (𝓝 (dirichletGammaF L₀ w_m₀ γStar)) := by
    have hpoly : Tendsto (fun n ↦ w_m₀ + L₀ * (γ n) ^ 2) atTop (𝓝 (w_m₀ + L₀ * γStar ^ 2)) :=
      tendsto_const_nhds.add ((hγ.pow 2).const_mul L₀)
    have hlim : Tendsto (fun n ↦
          (w_m₀ + L₀ * (γ n) ^ 2) * (Real.sqrt Real.pi * erf (γ n) * (2 * h₀ n)⁻¹ + 1)) atTop
        (𝓝 (dirichletGammaF L₀ w_m₀ γStar)) := by
      rw [dirichletGammaF_apply]; simpa [mul_one, add_comm] using hpoly.mul hden_lim
    refine hlim.congr' (hne_ev.mono fun n hn ↦ ?_)
    have hh : h₀ n ≠ 0 := right_ne_zero_of_mul hn
    dsimp only; rw [robinNeumannGammaF_apply]; field_simp [hh]
  have htrans : dirichletGammaG v₀ γStar = dirichletGammaF L₀ w_m₀ γStar := by
    rw [show (fun n ↦ robinNeumannGammaG v₀ (h₀ n) L₀ (γ n) / (2 * h₀ n)) =
        fun n ↦ robinNeumannGammaF w_m₀ L₀ (h₀ n) 1 (γ n) / (2 * h₀ n) from
      funext fun n ↦ by rw [hsolve n]] at hG_lim
    exact tendsto_nhds_unique hG_lim hF_lim
  have hC_lim : Tendsto (fun n ↦ robinNeumannCoeffC v₀ (h₀ n) L₀ 1 (γ n)) atTop (𝓝 v₀) := by
    have hquot : Tendsto (fun n ↦ (v₀ - L₀ * γ n * (2 * h₀ n)⁻¹) /
        (Real.sqrt Real.pi * erf (γ n) * (2 * h₀ n)⁻¹ + 1)) atTop (𝓝 v₀) := by
      have hdiv := hnumC_lim.div hden_lim one_ne_zero
      rwa [div_one] at hdiv
    refine hquot.congr' (hne_ev.mono fun n hn ↦ ?_)
    have hh : h₀ n ≠ 0 := right_ne_zero_of_mul hn
    dsimp only; rw [robinNeumannCoeffC_apply]
    rw [show v₀ - L₀ * γ n * (2 * h₀ n)⁻¹ = (2 * h₀ n * v₀ - L₀ * γ n) / (2 * h₀ n) by
        field_simp [hh],
      show Real.sqrt Real.pi * erf (γ n) * (2 * h₀ n)⁻¹ + 1 =
        (Real.sqrt Real.pi * erf (γ n) + 2 * h₀ n * 1) / (2 * h₀ n) by field_simp [hh],
      div_div_div_cancel_right₀ hn]
  have hD_lim : Tendsto (fun n ↦ robinNeumannCoeffD v₀ (h₀ n) L₀ 1 (γ n)) atTop
      (𝓝 (-L₀ * γStar - v₀ * Real.sqrt Real.pi * erf γStar)) := by
    have hnumD : Tendsto (fun n ↦ -(L₀ * γ n + v₀ * Real.sqrt Real.pi * erf (γ n))) atTop
        (𝓝 (-L₀ * γStar - v₀ * Real.sqrt Real.pi * erf γStar)) := by
      convert ((hγ.const_mul L₀).add (herf.const_mul (v₀ * Real.sqrt Real.pi))).neg using 2
      ring
    have hquot : Tendsto (fun n ↦ -(L₀ * γ n + v₀ * Real.sqrt Real.pi * erf (γ n)) /
        (Real.sqrt Real.pi * erf (γ n) * (2 * h₀ n)⁻¹ + 1)) atTop
        (𝓝 (-L₀ * γStar - v₀ * Real.sqrt Real.pi * erf γStar)) := by
      have hdiv := hnumD.div hden_lim one_ne_zero
      rwa [div_one] at hdiv
    refine hquot.congr' (hne_ev.mono fun n hn ↦ ?_)
    have hh : h₀ n ≠ 0 := right_ne_zero_of_mul hn
    dsimp only; rw [robinNeumannCoeffD_apply]
    rw [show -(L₀ * γ n + v₀ * Real.sqrt Real.pi * erf (γ n)) =
        -(2 * L₀ * γ n * h₀ n * 1 + 2 * h₀ n * v₀ * Real.sqrt Real.pi * erf (γ n)) /
          (2 * h₀ n) by field_simp [hh],
      show Real.sqrt Real.pi * erf (γ n) * (2 * h₀ n)⁻¹ + 1 =
        (Real.sqrt Real.pi * erf (γ n) + 2 * h₀ n * 1) / (2 * h₀ n) by field_simp [hh],
      div_div_div_cancel_right₀ hn]
  exact ⟨htrans, hC_lim, hD_lim⟩

/-- Remark 3.5 (pointwise convergence of similarity solutions): for `ε = 1`, as `h₀ n → +∞`
with `γ n → γStar` solving the Robin transcendental equation, `w^1` and `s^1` converge pointwise
to the Dirichlet similarity solution `(w, s)`. -/
theorem remark_3_5_robin_to_dirichlet_similarity_limit
    {L₀ v₀ w_m₀ γStar : ℝ} {h₀ γ : ℕ → ℝ}
    (hh₀ : Tendsto h₀ atTop atTop)
    (hγ : Tendsto γ atTop (𝓝 γStar))
    (hsolve : ∀ n, robinNeumannGammaG v₀ (h₀ n) L₀ (γ n) =
      robinNeumannGammaF w_m₀ L₀ (h₀ n) 1 (γ n)) :
    dirichletGammaG v₀ γStar = dirichletGammaF L₀ w_m₀ γStar ∧
      (∀ z t, 0 < t →
        Tendsto (fun n ↦ robinNeumannSimilarityW v₀ (h₀ n) L₀ 1 (γ n) z t) atTop
          (𝓝 (dirichletSimilarityW v₀ L₀ γStar z t))) ∧
      (∀ t,
        Tendsto (fun n ↦ robinNeumannSimilarityS (γ n) t) atTop
          (𝓝 (dirichletSimilarityS γStar t))) := by
  obtain ⟨htrans, hC_lim, hD_lim⟩ :=
    remark_3_5_robin_to_dirichlet_coeff_limit hh₀ hγ hsolve
  refine ⟨htrans, ?_, ?_⟩
  · intro z t ht
    rw [show (fun n ↦ robinNeumannSimilarityW v₀ (h₀ n) L₀ 1 (γ n) z t) =
        fun n ↦ 2 * Real.sqrt t *
          (robinNeumannCoeffC v₀ (h₀ n) L₀ 1 (γ n) * similarityBasisPhi (similarityEta z t) +
            robinNeumannCoeffD v₀ (h₀ n) L₀ 1 (γ n) * similarityEta z t) from
      funext fun n ↦ by
        rw [robinNeumannSimilarityW_eq_similarityFuncT v₀ (h₀ n) L₀ 1 (γ n) z ht,
          similarityFuncT_apply],
      dirichletSimilarityW_eq_similarityFuncT v₀ L₀ γStar z ht, similarityFuncT_apply]
    exact ((hC_lim.mul_const _).add (hD_lim.mul_const _)).const_mul (2 * Real.sqrt t)
  · intro t
    rw [show (fun n ↦ robinNeumannSimilarityS (γ n) t) = fun n ↦ 2 * γ n * Real.sqrt t from
      funext fun n ↦ robinNeumannSimilarityS_apply (γ n) t, dirichletSimilarityS_apply]
    exact (hγ.const_mul 2).mul_const (Real.sqrt t)

/-- Automatic convergence of the Robin free-boundary root `γ n` to the unique Dirichlet root
`γStar` as `h₀ n → +∞` for `ε = 1`. -/
theorem remark_3_5_robin_gamma_tendsto_dirichlet_gamma
    {L₀ v₀ w_m₀ γStar : ℝ} {h₀ γ : ℕ → ℝ}
    (hL₀ : 0 < L₀) (hwm₀ : 0 ≤ w_m₀) (hv₀ : w_m₀ < v₀)
    (hγStar_pos : 0 < γStar)
    (hγStar : dirichletGammaG v₀ γStar = dirichletGammaF L₀ w_m₀ γStar)
    (hh₀ : Tendsto h₀ atTop atTop)
    (hγ_pos : ∀ n, 0 < γ n)
    (hsolve : ∀ n, robinNeumannGammaG v₀ (h₀ n) L₀ (γ n) =
      robinNeumannGammaF w_m₀ L₀ (h₀ n) 1 (γ n)) :
    Tendsto γ atTop (𝓝 γStar) := by
  have hv₀_pos : 0 < v₀ := lt_of_le_of_lt hwm₀ hv₀
  let HD : ℝ → ℝ := fun x ↦ dirichletGammaG v₀ x - dirichletGammaF L₀ w_m₀ x
  have hHD_anti : StrictAntiOn HD (Ici 0) := strictAntiOn_dirichletGammaDiff hL₀ hv₀_pos
  have hHD_star : HD γStar = 0 := sub_eq_zero.mpr hγStar
  have hpt_lim : ∀ x : ℝ,
      Tendsto (fun n ↦ (robinNeumannGammaG v₀ (h₀ n) L₀ x -
        robinNeumannGammaF w_m₀ L₀ (h₀ n) 1 x) / (2 * h₀ n)) atTop (𝓝 (HD x)) := by
    intro x
    have h2h₀ : Tendsto (fun n ↦ 2 * h₀ n) atTop atTop := hh₀.const_mul_atTop two_pos
    have hinv : Tendsto (fun n ↦ (2 * h₀ n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp h2h₀
    have hne : ∀ᶠ n in atTop, 2 * h₀ n ≠ 0 :=
      (h2h₀.eventually_gt_atTop 0).mono fun _ h ↦ ne_of_gt h
    have ha : Tendsto (fun n ↦ (v₀ - L₀ * x * (2 * h₀ n)⁻¹) * Real.exp (-x ^ 2)) atTop
        (𝓝 (dirichletGammaG v₀ x)) := by
      rw [dirichletGammaG_apply]
      have hsub : Tendsto (fun n ↦ v₀ - L₀ * x * (2 * h₀ n)⁻¹) atTop (𝓝 v₀) := by
        simpa using tendsto_const_nhds.sub (hinv.const_mul (L₀ * x))
      exact hsub.mul_const (Real.exp (-x ^ 2))
    have hb : Tendsto (fun n ↦
          (w_m₀ + L₀ * x ^ 2) * (Real.sqrt Real.pi * erf x * (2 * h₀ n)⁻¹ + 1)) atTop
        (𝓝 (dirichletGammaF L₀ w_m₀ x)) := by
      rw [dirichletGammaF_apply]
      have hadd : Tendsto (fun n ↦ Real.sqrt Real.pi * erf x * (2 * h₀ n)⁻¹ + 1) atTop (𝓝 1) := by
        simpa using (hinv.const_mul (Real.sqrt Real.pi * erf x)).add tendsto_const_nhds
      simpa [add_comm] using hadd.const_mul (w_m₀ + L₀ * x ^ 2)
    refine (ha.sub hb).congr' (hne.mono fun n hn ↦ ?_)
    have hh : h₀ n ≠ 0 := right_ne_zero_of_mul hn
    dsimp only; rw [robinNeumannGammaG_apply, robinNeumannGammaF_apply]; field_simp [hh]
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let δ' : ℝ := min (δ / 2) (γStar / 2)
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ) (half_pos hγStar_pos)
  let a : ℝ := γStar - δ'
  let b : ℝ := γStar + δ'
  have ha_pos : 0 < a := by have := min_le_right (δ / 2) (γStar / 2); dsimp only [a]; linarith
  have ha_lt : a < γStar := by dsimp only [a]; linarith
  have hb_gt : γStar < b := by dsimp only [b]; linarith
  have hpos_HDa : 0 < HD a := by
    rw [← hHD_star]; exact hHD_anti ha_pos.le hγStar_pos.le ha_lt
  have hneg_HDb : HD b < 0 := by
    rw [← hHD_star]; exact hHD_anti hγStar_pos.le (lt_trans hγStar_pos hb_gt).le hb_gt
  have hev_a := (hpt_lim a).eventually (Ioi_mem_nhds hpos_HDa)
  have hev_b := (hpt_lim b).eventually (Iio_mem_nhds hneg_HDb)
  have hev_h0 : ∀ᶠ n in atTop, 0 < h₀ n := hh₀.eventually_gt_atTop 0
  have hev_cut : ∀ᶠ n in atTop, b < 2 * v₀ * h₀ n / L₀ := by
    have hscale : Tendsto (fun n ↦ 2 * v₀ * h₀ n / L₀) atTop atTop := by
      have hpos : 0 < 2 * v₀ / L₀ := by positivity
      simpa [mul_div_assoc, mul_comm, mul_left_comm, mul_assoc] using hh₀.const_mul_atTop hpos
    exact hscale.eventually_gt_atTop b
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_a.and (hev_b.and (hev_h0.and hev_cut)))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hpos_a, hneg_b, hh₀_pos, hcut_b⟩ := hN n hn
  have h2h₀_pos : 0 < 2 * h₀ n := by positivity
  have hHa : 0 < robinNeumannGammaG v₀ (h₀ n) L₀ a -
      robinNeumannGammaF w_m₀ L₀ (h₀ n) 1 a :=
    (div_pos_iff_of_pos_right h2h₀_pos).mp hpos_a
  have hHb : robinNeumannGammaG v₀ (h₀ n) L₀ b -
      robinNeumannGammaF w_m₀ L₀ (h₀ n) 1 b < 0 := by
    have hmul := mul_neg_of_neg_of_pos hneg_b h2h₀_pos
    rwa [div_mul_cancel₀ _ h2h₀_pos.ne'] at hmul
  have hHγn : robinNeumannGammaG v₀ (h₀ n) L₀ (γ n) -
      robinNeumannGammaF w_m₀ L₀ (h₀ n) 1 (γ n) = 0 := sub_eq_zero.mpr (hsolve n)
  have hγn_lt : γ n < 2 * v₀ * h₀ n / L₀ :=
    robinNeumann_gamma_lt_cutoff hL₀ hh₀_pos hwm₀ zero_le_one (hγ_pos n) (hsolve n)
  have hanti := strictAntiOn_robinNeumannGammaDiff (v₀ := v₀) hL₀ hh₀_pos hwm₀ zero_le_one
  have ha_lt_γn : a < γ n := by
    by_contra hnot; push Not at hnot
    have hle := hanti.antitoneOn ⟨(hγ_pos n).le, hγn_lt.le⟩
      ⟨ha_pos.le, (lt_trans (lt_trans ha_lt hb_gt) hcut_b).le⟩ hnot
    linarith
  have hγn_lt_b : γ n < b := by
    by_contra hnot; push Not at hnot
    have hle := hanti.antitoneOn ⟨(lt_trans hγStar_pos hb_gt).le, hcut_b.le⟩
      ⟨(hγ_pos n).le, hγn_lt.le⟩ hnot
    linarith
  rw [Real.dist_eq, abs_lt]
  have hδ'_le : δ' ≤ δ / 2 := min_le_left _ _
  dsimp only [a, b] at ha_lt_γn hγn_lt_b
  constructor <;> linarith

/-- Concrete joint instantiation of Theorems 3.1 and 3.3 (`L₀ = 1`, `v₀ = 2`, `w_m₀ = 1`,
`h₀ = 1`). -/
theorem existsUnique_dirichlet_and_robinNeumann_similarity (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (∃! p : ℝ × ℝ × ℝ,
      0 < p.2.2 ∧
      IsDirichletSimilarityODESolution 1 2 1 (similarityFuncT p.1 p.2.1) p.2.2 ∧
      IsProblemP1Solution (specialLatentHeat 1) (specialFixedFaceTemp 2)
        (specialMeltingTemp 1) (dirichletSimilarityW 2 1 p.2.2)
        (dirichletSimilarityS p.2.2)) ∧
    (∃! p : ℝ × ℝ × ℝ,
      0 < p.2.2 ∧
      IsRobinNeumannSimilarityODESolution ε 1 2 1 1 (similarityFuncT p.1 p.2.1) p.2.2 ∧
      IsProblemP1StarSolution ε (specialHeatTransfer 1) (specialLatentHeat 1)
        (specialFixedFaceTemp 2) (specialMeltingTemp 1)
        (robinNeumannSimilarityW 2 1 1 ε p.2.2) (robinNeumannSimilarityS p.2.2)) :=
  ⟨theorem_3_1_existsUnique_dirichlet_similarity zero_lt_one zero_le_one (by norm_num),
    theorem_3_3_existsUnique_robinNeumann_similarity zero_lt_one zero_lt_one zero_le_one hε0
      (by linarith)⟩

/-! ### 2. Full Locally Uniform `C^{2,1}` Convergence for Remark 3.5 -/

private theorem tendstoLocallyUniformlyOn_const_mul
    {α : Type*} [TopologicalSpace α] [LocallyCompactSpace α]
    {s : Set α} (hs : IsOpen s) {a : ℕ → ℝ} {a₀ : ℝ}
    (ha : Tendsto a atTop (𝓝 a₀)) {g : α → ℝ} (hg : ContinuousOn g s) :
    TendstoLocallyUniformlyOn (fun n x ↦ a n * g x) (fun x ↦ a₀ * g x) atTop s := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hs]
  intro K hKs hKc
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (hg.mono hKs)
  set M' : ℝ := max M 0 + 1
  have hM'_pos : 0 < M' := by positivity
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp ha (ε / M') (div_pos hε hM'_pos)] with n hn x hx
  rw [Real.dist_eq, show a₀ * g x - a n * g x = (a₀ - a n) * g x by ring, abs_mul]
  have hgn : |g x| ≤ M' := by
    have := hM x hx; rw [Real.norm_eq_abs] at this
    exact le_trans this (by linarith [le_max_left M 0])
  have han : |a₀ - a n| < ε / M' := by simpa [Real.dist_eq, abs_sub_comm] using hn
  calc |a₀ - a n| * |g x|
      ≤ |a₀ - a n| * M' := mul_le_mul_of_nonneg_left hgn (abs_nonneg _)
    _ < (ε / M') * M' := mul_lt_mul_of_pos_right han hM'_pos
    _ = ε := div_mul_cancel₀ ε hM'_pos.ne'

private theorem tendstoLocallyUniformlyOn_linear2
    {α : Type*} [TopologicalSpace α] [LocallyCompactSpace α]
    {s : Set α} (hs : IsOpen s) {a b : ℕ → ℝ} {a₀ b₀ : ℝ}
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    {g h : α → ℝ} (hg : ContinuousOn g s) (hh : ContinuousOn h s) :
    TendstoLocallyUniformlyOn (fun n x ↦ a n * g x + b n * h x)
      (fun x ↦ a₀ * g x + b₀ * h x) atTop s := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hs]
  intro K hKs hKc
  have h1 := (tendstoLocallyUniformlyOn_iff_forall_isCompact hs).mp
    (tendstoLocallyUniformlyOn_const_mul hs ha hg) K hKs hKc
  have h2 := (tendstoLocallyUniformlyOn_iff_forall_isCompact hs).mp
    (tendstoLocallyUniformlyOn_const_mul hs hb hh) K hKs hKc
  rw [Metric.tendstoUniformlyOn_iff] at h1 h2 ⊢
  intro ε hε
  filter_upwards [h1 (ε / 2) (half_pos hε), h2 (ε / 2) (half_pos hε)] with n hn1 hn2 x hx
  have hn1x := hn1 x hx
  have hn2x := hn2 x hx
  rw [Real.dist_eq] at hn1x hn2x ⊢
  have htri := abs_add_le (a₀ * g x - a n * g x) (b₀ * h x - b n * h x)
  have hEq : a₀ * g x + b₀ * h x - (a n * g x + b n * h x) =
      (a₀ * g x - a n * g x) + (b₀ * h x - b n * h x) := by ring
  rw [hEq]; linarith [hn1x, hn2x]

private theorem tendstoLocallyUniformlyOn_congr_on {α : Type*} [TopologicalSpace α]
    {s : Set α} {F G : ℕ → α → ℝ} {f g : α → ℝ}
    (hF : ∀ n, ∀ x ∈ s, F n x = G n x) (hf : ∀ x ∈ s, f x = g x)
    (ht : TendstoLocallyUniformlyOn F f atTop s) :
    TendstoLocallyUniformlyOn G g atTop s := by
  rw [Metric.tendstoLocallyUniformlyOn_iff] at ht ⊢
  intro ε hε x hx
  obtain ⟨t, htn, htu⟩ := ht ε hε x hx
  refine ⟨t ∩ s, inter_mem htn self_mem_nhdsWithin, ?_⟩
  filter_upwards [htu] with n hn y hy
  rw [← hf y hy.2, ← hF n y hy.2]
  exact hn y hy.1

private theorem similarity_partialTime_funcT (A B z : ℝ) {t : ℝ} (ht : 0 < t) :
    partialTime (fun ξ τ ↦ 2 * Real.sqrt τ * similarityFuncT A B (similarityEta ξ τ)) z t =
      (A / Real.sqrt t) * Real.exp (-z ^ 2 / (4 * t)) := by
  rw [similarity_partialTime ht (differentiable_similarityFuncT A B _),
    deriv_similarityFuncT, similarityFuncT_apply, similarityBasisPhi_apply, similarityEta_apply]
  have hsqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  rw [show -(z / (2 * Real.sqrt t)) ^ 2 = -z ^ 2 / (4 * t) by
    rw [div_pow, mul_pow, Real.sq_sqrt ht.le]; ring]
  field_simp [hsqrt_ne]; ring

/-- Remark 3.5 (full convergence theorem for `ε = 1`): under `L₀ > 0`, `0 ≤ w_m₀ < v₀`,
`h₀ n > 0`, and `h₀ n → +∞`, extracts the unique sequence `γ n` of Robin roots and unique
Dirichlet limit `γStar`, proving root/coefficient convergence, pointwise convergence everywhere,
and `TendstoLocallyUniformlyOn` on `Ioi 0` (for `s_n` and `deriv s_n`) and `(univ : Set ℝ) ×ˢ Ioi 0`
(for `w^1_n`, `partialSpace w^1_n`, `partialSpace2 w^1_n`, and `partialTime w^1_n`). -/
theorem remark_3_5_robin_to_dirichlet_full
    {L₀ v₀ w_m₀ : ℝ} {h₀ : ℕ → ℝ}
    (hL₀ : 0 < L₀) (hwm₀ : 0 ≤ w_m₀) (hv₀ : w_m₀ < v₀)
    (hh₀_pos : ∀ n, 0 < h₀ n) (hh₀ : Tendsto h₀ atTop atTop) :
    ∃ (γ : ℕ → ℝ) (γStar : ℝ),
      (∀ n, 0 < γ n ∧
        robinNeumannGammaG v₀ (h₀ n) L₀ (γ n) = robinNeumannGammaF w_m₀ L₀ (h₀ n) 1 (γ n) ∧
        (∀ γ', 0 < γ' ∧
          robinNeumannGammaG v₀ (h₀ n) L₀ γ' = robinNeumannGammaF w_m₀ L₀ (h₀ n) 1 γ' →
          γ' = γ n)) ∧
      (0 < γStar ∧ dirichletGammaG v₀ γStar = dirichletGammaF L₀ w_m₀ γStar ∧
        (∀ γ', 0 < γ' ∧ dirichletGammaG v₀ γ' = dirichletGammaF L₀ w_m₀ γ' →
          γ' = γStar)) ∧
      Tendsto γ atTop (𝓝 γStar) ∧
      Tendsto (fun n ↦ robinNeumannCoeffC v₀ (h₀ n) L₀ 1 (γ n)) atTop (𝓝 v₀) ∧
      Tendsto (fun n ↦ robinNeumannCoeffD v₀ (h₀ n) L₀ 1 (γ n)) atTop
        (𝓝 (-L₀ * γStar - v₀ * Real.sqrt Real.pi * erf γStar)) ∧
      (∀ z t, Tendsto (fun n ↦ robinNeumannSimilarityW v₀ (h₀ n) L₀ 1 (γ n) z t) atTop
        (𝓝 (dirichletSimilarityW v₀ L₀ γStar z t))) ∧
      (∀ t, Tendsto (fun n ↦ robinNeumannSimilarityS (γ n) t) atTop
        (𝓝 (dirichletSimilarityS γStar t))) ∧
      (∀ t, 0 < t → Tendsto (fun n ↦ deriv (robinNeumannSimilarityS (γ n)) t) atTop
        (𝓝 (deriv (dirichletSimilarityS γStar) t))) ∧
      TendstoLocallyUniformlyOn (fun n t ↦ robinNeumannSimilarityS (γ n) t)
        (dirichletSimilarityS γStar) atTop (Ioi 0) ∧
      TendstoLocallyUniformlyOn (fun n t ↦ deriv (robinNeumannSimilarityS (γ n)) t)
        (deriv (dirichletSimilarityS γStar)) atTop (Ioi 0) ∧
      TendstoLocallyUniformlyOn
        (fun n (p : ℝ × ℝ) ↦ robinNeumannSimilarityW v₀ (h₀ n) L₀ 1 (γ n) p.1 p.2)
        (Function.uncurry (dirichletSimilarityW v₀ L₀ γStar)) atTop ((univ : Set ℝ) ×ˢ Ioi 0) ∧
      TendstoLocallyUniformlyOn
        (fun n (p : ℝ × ℝ) ↦ partialSpace (robinNeumannSimilarityW v₀ (h₀ n) L₀ 1 (γ n)) p.1 p.2)
        (Function.uncurry (partialSpace (dirichletSimilarityW v₀ L₀ γStar)))
        atTop ((univ : Set ℝ) ×ˢ Ioi 0) ∧
      TendstoLocallyUniformlyOn
        (fun n (p : ℝ × ℝ) ↦ partialSpace2 (robinNeumannSimilarityW v₀ (h₀ n) L₀ 1 (γ n)) p.1 p.2)
        (Function.uncurry (partialSpace2 (dirichletSimilarityW v₀ L₀ γStar)))
        atTop ((univ : Set ℝ) ×ˢ Ioi 0) ∧
      TendstoLocallyUniformlyOn
        (fun n (p : ℝ × ℝ) ↦ partialTime (robinNeumannSimilarityW v₀ (h₀ n) L₀ 1 (γ n)) p.1 p.2)
        (Function.uncurry (partialTime (dirichletSimilarityW v₀ L₀ γStar)))
        atTop ((univ : Set ℝ) ×ˢ Ioi 0) := by
  have hExRN : ∀ n, ∃! x : ℝ, 0 < x ∧
      robinNeumannGammaG v₀ (h₀ n) L₀ x = robinNeumannGammaF w_m₀ L₀ (h₀ n) 1 x := fun n ↦
    existsUnique_robinNeumann_gamma hL₀ (hh₀_pos n) hwm₀ zero_le_one (by linarith)
  let γ : ℕ → ℝ := fun n ↦ Classical.choose (hExRN n)
  have hγ_spec : ∀ n, (0 < γ n ∧
      robinNeumannGammaG v₀ (h₀ n) L₀ (γ n) = robinNeumannGammaF w_m₀ L₀ (h₀ n) 1 (γ n)) ∧
      (∀ γ', 0 < γ' ∧
        robinNeumannGammaG v₀ (h₀ n) L₀ γ' = robinNeumannGammaF w_m₀ L₀ (h₀ n) 1 γ' →
        γ' = γ n) := fun n ↦ Classical.choose_spec (hExRN n)
  obtain ⟨γStar, ⟨hγStar_pos, hγStar_eq⟩, hγStar_uniq⟩ :=
    existsUnique_dirichlet_gamma hL₀ hwm₀ hv₀
  have hγ_lim : Tendsto γ atTop (𝓝 γStar) :=
    remark_3_5_robin_gamma_tendsto_dirichlet_gamma hL₀ hwm₀ hv₀ hγStar_pos hγStar_eq hh₀
      (fun n ↦ (hγ_spec n).1.1) (fun n ↦ (hγ_spec n).1.2)
  obtain ⟨_, hC_lim, hD_lim⟩ :=
    remark_3_5_robin_to_dirichlet_coeff_limit hh₀ hγ_lim (fun n ↦ (hγ_spec n).1.2)
  obtain ⟨_, hw_pt_pos, hs_pt⟩ :=
    remark_3_5_robin_to_dirichlet_similarity_limit hh₀ hγ_lim (fun n ↦ (hγ_spec n).1.2)
  let B : ℝ := -L₀ * γStar - v₀ * Real.sqrt Real.pi * erf γStar
  let C : ℕ → ℝ := fun n ↦ robinNeumannCoeffC v₀ (h₀ n) L₀ 1 (γ n)
  let D : ℕ → ℝ := fun n ↦ robinNeumannCoeffD v₀ (h₀ n) L₀ 1 (γ n)
  have hw_pt_all : ∀ z t, Tendsto (fun n ↦ robinNeumannSimilarityW v₀ (h₀ n) L₀ 1 (γ n) z t)
      atTop (𝓝 (dirichletSimilarityW v₀ L₀ γStar z t)) := by
    intro z t
    by_cases ht : 0 < t
    · exact hw_pt_pos z t ht
    · have hrt0 : Real.sqrt t = 0 := Real.sqrt_eq_zero_of_nonpos (le_of_not_gt ht)
      have h_eq_rn : ∀ n, robinNeumannSimilarityW v₀ (h₀ n) L₀ 1 (γ n) z t = D n * z := by
        intro n
        dsimp only [D]
        rw [robinNeumannSimilarityW_apply, hrt0, robinNeumannCoeffD_apply]
        simp only [mul_zero, zero_mul, zero_div, zero_sub]
        ring
      have h_eq_dir : dirichletSimilarityW v₀ L₀ γStar z t = B * z := by
        rw [dirichletSimilarityW_apply, hrt0]
        simp only [mul_zero, zero_mul, div_zero, erf_zero, zero_add]
        dsimp only [B]; ring
      rw [show (fun n ↦ robinNeumannSimilarityW v₀ (h₀ n) L₀ 1 (γ n) z t) = fun n ↦ D n * z from
        funext h_eq_rn, h_eq_dir]
      exact hD_lim.mul_const z
  have hs'_pt : ∀ t, 0 < t → Tendsto (fun n ↦ deriv (robinNeumannSimilarityS (γ n)) t) atTop
      (𝓝 (deriv (dirichletSimilarityS γStar) t)) := by
    intro t ht
    rw [show (fun n ↦ deriv (robinNeumannSimilarityS (γ n)) t) = fun n ↦ γ n / Real.sqrt t from
      funext fun n ↦ deriv_robinNeumannSimilarityS (γ n) ht,
      deriv_dirichletSimilarityS γStar ht]
    exact hγ_lim.div_const (Real.sqrt t)
  have hS_open : IsOpen ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_univ.prod isOpen_Ioi
  have hsqrt_c : ContinuousOn (fun t : ℝ ↦ Real.sqrt t) (Ioi 0) := continuous_sqrt.continuousOn
  have hinv_sqrt_c : ContinuousOn (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (Ioi 0) :=
    hsqrt_c.inv₀ fun t (ht : 0 < t) ↦ (Real.sqrt_pos.mpr ht).ne'
  have hs_luf : TendstoLocallyUniformlyOn (fun n t ↦ robinNeumannSimilarityS (γ n) t)
      (dirichletSimilarityS γStar) atTop (Ioi 0) :=
    tendstoLocallyUniformlyOn_congr_on
      (fun n t _ ↦ by rw [robinNeumannSimilarityS_apply, mul_assoc])
      (fun t _ ↦ by rw [dirichletSimilarityS_apply, mul_assoc])
      (tendstoLocallyUniformlyOn_const_mul isOpen_Ioi (hγ_lim.const_mul 2) hsqrt_c)
  have hs'_luf : TendstoLocallyUniformlyOn (fun n t ↦ deriv (robinNeumannSimilarityS (γ n)) t)
      (deriv (dirichletSimilarityS γStar)) atTop (Ioi 0) :=
    tendstoLocallyUniformlyOn_congr_on
      (fun n t (ht : 0 < t) ↦ by rw [deriv_robinNeumannSimilarityS (γ n) ht, div_eq_mul_inv])
      (fun t (ht : 0 < t) ↦ by rw [deriv_dirichletSimilarityS γStar ht, div_eq_mul_inv])
      (tendstoLocallyUniformlyOn_const_mul isOpen_Ioi hγ_lim hinv_sqrt_c)
  have hη_c : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 / (2 * Real.sqrt p.2))
      ((univ : Set ℝ) ×ˢ Ioi 0) :=
    continuousOn_fst.div ((continuous_sqrt.comp continuous_snd).continuousOn.const_mul 2)
      fun p hp ↦ mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hp.2).ne'
  have hΦ_c : ContinuousOn (fun p : ℝ × ℝ ↦
      2 * Real.sqrt p.2 * similarityBasisPhi (p.1 / (2 * Real.sqrt p.2)))
      ((univ : Set ℝ) ×ˢ Ioi 0) := by
    have hΦ : Continuous similarityBasisPhi :=
      continuous_iff_continuousAt.mpr fun η ↦ (hasDerivAt_similarityBasisPhi η).continuousAt
    exact ((continuous_sqrt.comp continuous_snd).continuousOn.const_mul 2).mul
      (hΦ.continuousOn.comp hη_c (mapsTo_univ _ _))
  have herf_c : ContinuousOn (fun p : ℝ × ℝ ↦ Real.sqrt Real.pi * erf (p.1 / (2 * Real.sqrt p.2)))
      ((univ : Set ℝ) ×ˢ Ioi 0) :=
    (continuous_erf.continuousOn.comp hη_c (mapsTo_univ _ _)).const_mul (Real.sqrt Real.pi)
  have hker_c : ContinuousOn (fun p : ℝ × ℝ ↦
      (1 / Real.sqrt p.2) * Real.exp (-p.1 ^ 2 / (4 * p.2))) ((univ : Set ℝ) ×ˢ Ioi 0) := by
    refine ContinuousOn.mul ?_ ?_
    · exact continuousOn_const.div (continuous_sqrt.comp continuous_snd).continuousOn
        fun p hp ↦ (Real.sqrt_pos.mpr hp.2).ne'
    · refine Real.continuous_exp.continuousOn.comp ?_ (mapsTo_univ _ _)
      exact ((continuous_pow 2).comp continuous_fst).continuousOn.neg.div
        (continuous_snd.const_mul 4).continuousOn fun p hp ↦ (mul_pos (by norm_num) hp.2).ne'
  have hw_luf : TendstoLocallyUniformlyOn
      (fun n (p : ℝ × ℝ) ↦ robinNeumannSimilarityW v₀ (h₀ n) L₀ 1 (γ n) p.1 p.2)
      (Function.uncurry (dirichletSimilarityW v₀ L₀ γStar)) atTop ((univ : Set ℝ) ×ˢ Ioi 0) :=
    tendstoLocallyUniformlyOn_congr_on
      (fun n p hp ↦ by
        have ht : 0 < p.2 := hp.2
        rw [robinNeumannSimilarityW_eq_similarityFuncT v₀ (h₀ n) L₀ 1 (γ n) p.1 ht,
          similarityFuncT_apply, similarityEta_apply]
        have hrt : Real.sqrt p.2 ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
        field_simp [hrt])
      (fun p hp ↦ by
        have ht : 0 < p.2 := hp.2
        dsimp only [Function.uncurry]
        rw [dirichletSimilarityW_eq_similarityFuncT v₀ L₀ γStar p.1 ht,
          similarityFuncT_apply, similarityEta_apply]
        have hrt : Real.sqrt p.2 ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
        field_simp [hrt])
      (tendstoLocallyUniformlyOn_linear2 hS_open hC_lim hD_lim hΦ_c continuous_fst.continuousOn)
  have hwz_luf : TendstoLocallyUniformlyOn
      (fun n (p : ℝ × ℝ) ↦ partialSpace (robinNeumannSimilarityW v₀ (h₀ n) L₀ 1 (γ n)) p.1 p.2)
      (Function.uncurry (partialSpace (dirichletSimilarityW v₀ L₀ γStar)))
      atTop ((univ : Set ℝ) ×ˢ Ioi 0) :=
    tendstoLocallyUniformlyOn_congr_on
      (fun n p hp ↦ by
        rw [robinNeumannSimilarityW_partialSpace v₀ (h₀ n) L₀ 1 (γ n) p.1 hp.2]
        ring)
      (fun p hp ↦ by
        dsimp only [Function.uncurry]
        rw [dirichletSimilarityW_partialSpace v₀ L₀ γStar p.1 hp.2]; ring)
      (tendstoLocallyUniformlyOn_linear2 hS_open hC_lim hD_lim herf_c
        (continuousOn_const (c := 1)))
  have hwzz_luf : TendstoLocallyUniformlyOn
      (fun n (p : ℝ × ℝ) ↦ partialSpace2 (robinNeumannSimilarityW v₀ (h₀ n) L₀ 1 (γ n)) p.1 p.2)
      (Function.uncurry (partialSpace2 (dirichletSimilarityW v₀ L₀ γStar)))
      atTop ((univ : Set ℝ) ×ˢ Ioi 0) :=
    tendstoLocallyUniformlyOn_congr_on
      (fun n p hp ↦ by
        rw [robinNeumannSimilarityW_partialSpace2 v₀ (h₀ n) L₀ 1 (γ n) p.1 hp.2]
        ring)
      (fun p hp ↦ by
        dsimp only [Function.uncurry]
        rw [dirichletSimilarityW_partialSpace2 v₀ L₀ γStar p.1 hp.2]; ring)
      (tendstoLocallyUniformlyOn_const_mul hS_open hC_lim hker_c)
  have hwt_luf : TendstoLocallyUniformlyOn
      (fun n (p : ℝ × ℝ) ↦ partialTime (robinNeumannSimilarityW v₀ (h₀ n) L₀ 1 (γ n)) p.1 p.2)
      (Function.uncurry (partialTime (dirichletSimilarityW v₀ L₀ γStar)))
      atTop ((univ : Set ℝ) ×ˢ Ioi 0) :=
    tendstoLocallyUniformlyOn_congr_on
      (fun n p hp ↦ by
        have ht : 0 < p.2 := hp.2
        rw [partialTime_congr_nhds (v := fun ξ τ ↦ 2 * Real.sqrt τ *
            similarityFuncT (C n) (D n) (similarityEta ξ τ))
            (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioi 0, isOpen_Ioi.mem_nhds ht,
              fun τ hτ ↦ robinNeumannSimilarityW_eq_similarityFuncT v₀ (h₀ n) L₀ 1 (γ n) p.1 hτ⟩),
          similarity_partialTime_funcT (C n) (D n) p.1 ht]; ring)
      (fun p hp ↦ by
        have ht : 0 < p.2 := hp.2
        dsimp only [Function.uncurry]
        rw [partialTime_congr_nhds (v := fun ξ τ ↦ 2 * Real.sqrt τ *
            similarityFuncT v₀ B (similarityEta ξ τ))
            (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioi 0, isOpen_Ioi.mem_nhds ht,
              fun τ hτ ↦ dirichletSimilarityW_eq_similarityFuncT v₀ L₀ γStar p.1 hτ⟩),
          similarity_partialTime_funcT v₀ B p.1 ht]; ring)
      (tendstoLocallyUniformlyOn_const_mul hS_open hC_lim hker_c)
  exact ⟨γ, γStar, fun n ↦ ⟨(hγ_spec n).1.1, (hγ_spec n).1.2, (hγ_spec n).2⟩,
    ⟨hγStar_pos, hγStar_eq, hγStar_uniq⟩, hγ_lim, hC_lim, hD_lim,
    hw_pt_all, hs_pt, hs'_pt, hs_luf, hs'_luf, hw_luf, hwz_luf, hwzz_luf, hwt_luf⟩

/-- Concrete non-vacuity witness for Remark 3.5 (`h₀ n = n + 1`, `L₀ = 1`, `w_m₀ = 1`, `v₀ = 2`).
-/
theorem remark_3_5_nonvacuous :
    ∃ (γ : ℕ → ℝ) (γStar : ℝ),
      (∀ n, 0 < γ n ∧
        robinNeumannGammaG 2 ((n : ℝ) + 1) 1 (γ n) =
          robinNeumannGammaF 1 1 ((n : ℝ) + 1) 1 (γ n)) ∧
      (0 < γStar ∧ dirichletGammaG 2 γStar = dirichletGammaF 1 1 γStar) ∧
      Tendsto γ atTop (𝓝 γStar) ∧
      Tendsto (fun n : ℕ ↦ robinNeumannCoeffC 2 ((n : ℝ) + 1) 1 1 (γ n)) atTop (𝓝 2) ∧
      TendstoLocallyUniformlyOn (fun n t ↦ robinNeumannSimilarityS (γ n) t)
        (dirichletSimilarityS γStar) atTop (Ioi 0) ∧
      TendstoLocallyUniformlyOn
        (fun (n : ℕ) (p : ℝ × ℝ) ↦ robinNeumannSimilarityW 2 ((n : ℝ) + 1) 1 1 (γ n) p.1 p.2)
        (Function.uncurry (dirichletSimilarityW 2 1 γStar)) atTop ((univ : Set ℝ) ×ˢ Ioi 0) := by
  have hh₀_pos : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n ↦ by positivity
  have hh₀_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  obtain ⟨γ, γStar, hγ, hγStar, hγ_lim, hC_lim, _, _, _, _, hs_luf, _, hw_luf, _⟩ :=
    remark_3_5_robin_to_dirichlet_full (L₀ := 1) (v₀ := 2) (w_m₀ := 1)
      one_pos zero_le_one (by norm_num) hh₀_pos hh₀_lim
  exact ⟨γ, γStar, fun n ↦ ⟨(hγ n).1, (hγ n).2.1⟩, ⟨hγStar.1, hγStar.2.1⟩,
    hγ_lim, hC_lim, hs_luf, hw_luf⟩

end Papers.arxiv_2501_08746

end
