module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wilten Nicola, "The Coupling Strength Is a Scale
Parameter in Threshold Power-Law Reservoirs and Does Not Influence Training Accuracy",
arXiv:2512.01006 (v1), https://arxiv.org/abs/2512.01006. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2512_01006/README.md.
-/

public import Papers.arxiv_2512_01006.Scaling

import PaperLib.Analysis.ODE.PeanoDissipative
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Sharpness and Bifurcation Contrasts: ReLU (`k = 1`) and Sigmoidal `tanh`

This module formalizes the sharp boundary contrasts accompanying the scale-parameter conjugacy of
non-ReLU threshold power-law reservoirs (`Papers.arxiv_2512_01006.Scaling`), following Wilten
Nicola, *The Coupling Strength Is a Scale Parameter in Threshold Power-Law Reservoirs and Does Not
Influence Training Accuracy* (`arXiv:2512.01006v1`):

1. **ReLU boundary ($k = 1$)**: on the single-neuron unit-weight network
   `Matrix.of ![![(1 : ℝ)]]` ($\dot{z} = -z + g \max(z, 0)$), the origin is forward Lyapunov stable
   with basin $\mathbb{R}^1$ for $g < 1$ and unstable with proper basin for $g > 1$, yielding a
   stability bifurcation across positive couplings.
2. **Sigmoidal ($\tanh$) rate networks**: for $\dot{\bm{z}} = -\bm{z} + g\,\bm{\omega}\tanh(\bm{z})$
   on `Matrix.of ![![(1 : ℝ)]]`, global solutions on $\mathbb{R}$ exist uniquely for every weight
   matrix and initial state, $\bm{z} = 0$ is the unique equilibrium and is forward Lyapunov stable
   for $g < 1$ (with unique equilibrium for all $g \le 1$), whereas for $g > 1$ a strictly positive
   equilibrium emerges, $\bm{z} = 0$ loses forward Lyapunov stability, and every solution starting
   at a strictly positive activity remains positive and converges to the positive equilibrium.

## Main declarations

- **ReLU (`k = 1`) stability and basin bifurcation**:
  - `Papers.arxiv_2512_01006.isLyapunovStableReservoirEq_relu_zero_of_lt_one`,
    `Papers.arxiv_2512_01006.reservoirBasinOfAttraction_relu_zero_of_lt_one`: forward Lyapunov
    stability and global basin $\mathbb{R}^1$ of the origin at $k = 1$ for $g < 1$.
  - `Papers.arxiv_2512_01006.not_isLyapunovStableReservoirEq_relu_zero_of_one_lt`,
    `Papers.arxiv_2512_01006.reservoirBasinOfAttraction_relu_zero_ne_univ_of_one_lt`: instability
    and non-universal basin of the origin at $k = 1$ for $g > 1$.
  - `Papers.arxiv_2512_01006.exists_relu_stability_bifurcation`: existence of $g_1, g_2 > 0$
    exhibiting a stability bifurcation at $k = 1$.
- **Sigmoidal ($\tanh$) equilibrium and stability bifurcations**:
  - `Papers.arxiv_2512_01006.tanhReservoirVecField`,
    `Papers.arxiv_2512_01006.continuous_tanhReservoirVecField`: vector field
    $-\bm{z} + g\,\bm{\omega}\tanh(\bm{z})$ and its continuity.
  - `Papers.arxiv_2512_01006.tanhReservoirVecField_eq_zero_iff_of_le_one`,
    `Papers.arxiv_2512_01006.exists_pos_tanhReservoirVecField_eq_zero_of_one_lt`,
    `Papers.arxiv_2512_01006.exists_tanh_equilibrium_bifurcation`: uniqueness of the zero
    equilibrium for $g \le 1$ and emergence of a positive equilibrium for $g > 1$.
  - `Papers.arxiv_2512_01006.IsTanhReservoirSolOn`,
    `Papers.arxiv_2512_01006.IsTanhReservoirSol`,
    `Papers.arxiv_2512_01006.existsUnique_isTanhReservoirSol`: local and global $\tanh$ reservoir
    solutions and global existence and uniqueness on $\mathbb{R}$.
  - `Papers.arxiv_2512_01006.IsLyapunovStableTanhEq`,
    `Papers.arxiv_2512_01006.isLyapunovStableTanhEq_zero_of_lt_one`,
    `Papers.arxiv_2512_01006.not_isLyapunovStableTanhEq_zero_of_one_lt`,
    `Papers.arxiv_2512_01006.exists_tanh_stability_bifurcation`,
    `Papers.arxiv_2512_01006.tendsto_tanhReservoirSol_pos_equilibrium_of_one_lt`: forward Lyapunov
    stability of the origin for $g < 1$, instability for $g > 1$, stability bifurcation across
    $g > 0$, and convergence of all positive trajectories to the supercritical equilibrium.

## Source correspondence

- Exception at $k = 1$ (ReLU) and contrast with sigmoidal $f(z) = \tanh(z)$ networks transitioning
  at $g = 1$ (`openwork.tex`, Abstract line 45, Results lines 76, 102, and 129, Discussion line
  174): `Papers.arxiv_2512_01006.isLyapunovStableReservoirEq_relu_zero_of_lt_one`,
  `Papers.arxiv_2512_01006.reservoirBasinOfAttraction_relu_zero_of_lt_one`,
  `Papers.arxiv_2512_01006.not_isLyapunovStableReservoirEq_relu_zero_of_one_lt`,
  `Papers.arxiv_2512_01006.reservoirBasinOfAttraction_relu_zero_ne_univ_of_one_lt`,
  `Papers.arxiv_2512_01006.exists_relu_stability_bifurcation`,
  `Papers.arxiv_2512_01006.tanhReservoirVecField`,
  `Papers.arxiv_2512_01006.tanhReservoirVecField_eq_zero_iff_of_le_one`,
  `Papers.arxiv_2512_01006.exists_pos_tanhReservoirVecField_eq_zero_of_one_lt`,
  `Papers.arxiv_2512_01006.exists_tanh_equilibrium_bifurcation`,
  `Papers.arxiv_2512_01006.IsTanhReservoirSolOn`,
  `Papers.arxiv_2512_01006.IsTanhReservoirSol`,
  `Papers.arxiv_2512_01006.existsUnique_isTanhReservoirSol`,
  `Papers.arxiv_2512_01006.IsLyapunovStableTanhEq`,
  `Papers.arxiv_2512_01006.isLyapunovStableTanhEq_zero_of_lt_one`,
  `Papers.arxiv_2512_01006.not_isLyapunovStableTanhEq_zero_of_one_lt`,
  `Papers.arxiv_2512_01006.exists_tanh_stability_bifurcation`,
  `Papers.arxiv_2512_01006.tendsto_tanhReservoirSol_pos_equilibrium_of_one_lt`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Metric Real Set
open scoped Matrix NNReal Topology

namespace Papers.arxiv_2512_01006

/-! ## ReLU (`k = 1`) Stability and Basin Bifurcation -/

private lemma fin1_norm_eq (u : Fin 1 → ℝ) : ‖u‖ = |u 0| := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (abs_nonneg (u 0))).mpr fun i ↦ ?_
    rw [Subsingleton.elim i 0, Real.norm_eq_abs]
  · simpa only [Real.norm_eq_abs] using norm_le_pi_norm u 0

private lemma reservoirVecField_relu_fin1_apply (g : ℝ) (u : Fin 1 → ℝ) (i : Fin 1) :
    reservoirVecField 1 g (Matrix.of ![![(1 : ℝ)]]) u i =
      -u 0 + g * thresholdPowerLaw 1 (u 0) := by
  rw [Subsingleton.elim i 0, reservoirVecField_apply, Fin.sum_univ_one]
  simp

private lemma lipschitzWith_reservoirVecField_relu_fin1 (g : ℝ) :
    LipschitzWith (1 + ‖g‖₊) (reservoirVecField 1 g (Matrix.of ![![(1 : ℝ)]])) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_add, NNReal.coe_one, coe_nnNorm, Real.norm_eq_abs, dist_eq_norm, dist_eq_norm,
    fin1_norm_eq, fin1_norm_eq, Pi.sub_apply, Pi.sub_apply,
    reservoirVecField_relu_fin1_apply, reservoirVecField_relu_fin1_apply]
  have hlip : |thresholdPowerLaw 1 (x 0) - thresholdPowerLaw 1 (y 0)| ≤ |x 0 - y 0| := by
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using
      lipschitzWith_one_thresholdPowerLaw_one.dist_le_mul (x 0) (y 0)
  have hsub : (-x 0 + g * thresholdPowerLaw 1 (x 0)) - (-y 0 + g * thresholdPowerLaw 1 (y 0)) =
      -(x 0 - y 0) + g * (thresholdPowerLaw 1 (x 0) - thresholdPowerLaw 1 (y 0)) := by ring
  rw [hsub]
  calc |-(x 0 - y 0) + g * (thresholdPowerLaw 1 (x 0) - thresholdPowerLaw 1 (y 0))|
    _ ≤ |-(x 0 - y 0)| + |g * (thresholdPowerLaw 1 (x 0) - thresholdPowerLaw 1 (y 0))| :=
      abs_add_le _ _
    _ = |x 0 - y 0| + |g| * |thresholdPowerLaw 1 (x 0) - thresholdPowerLaw 1 (y 0)| := by
      rw [abs_neg, abs_mul]
    _ ≤ |x 0 - y 0| + |g| * |x 0 - y 0| := by gcongr
    _ = (1 + |g|) * |x 0 - y 0| := by ring

private noncomputable def reluFin1ExplicitSol (g : ℝ) (z₀ : Fin 1 → ℝ) (t : ℝ) : Fin 1 → ℝ :=
  fun _ ↦ if 0 < z₀ 0 then z₀ 0 * Real.exp ((g - 1) * t) else z₀ 0 * Real.exp (-t)

private lemma reluFin1ExplicitSol_zero (g : ℝ) (z₀ : Fin 1 → ℝ) :
    reluFin1ExplicitSol g z₀ 0 = z₀ := by
  ext i
  rw [Subsingleton.elim i 0]
  simp [reluFin1ExplicitSol]

private lemma isReservoirSol_reluFin1ExplicitSol (g : ℝ) (z₀ : Fin 1 → ℝ) :
    IsReservoirSol 1 g (Matrix.of ![![(1 : ℝ)]]) (reluFin1ExplicitSol g z₀) := by
  rw [isReservoirSol_iff]
  intro t
  rw [hasDerivAt_pi]
  intro i
  rw [reservoirVecField_relu_fin1_apply]
  by_cases hz₀ : 0 < z₀ 0
  · have hfn : (fun s ↦ reluFin1ExplicitSol g z₀ s i) =
        fun s ↦ z₀ 0 * Real.exp ((g - 1) * s) := by
      ext s
      simp [reluFin1ExplicitSol, hz₀]
    have hpos : 0 < reluFin1ExplicitSol g z₀ t 0 := by
      simp only [reluFin1ExplicitSol, hz₀, ↓reduceIte]
      exact mul_pos hz₀ (exp_pos _)
    rw [hfn, thresholdPowerLaw_of_pos hpos, rpow_one]
    simp only [reluFin1ExplicitSol, hz₀, ↓reduceIte]
    have hd : HasDerivAt (fun s : ℝ ↦ z₀ 0 * Real.exp ((g - 1) * s))
        (z₀ 0 * (Real.exp ((g - 1) * t) * ((g - 1) * 1))) t :=
      (((hasDerivAt_id' t).const_mul (g - 1)).exp).const_mul (z₀ 0)
    convert hd using 1
    ring
  · have hz₀' : z₀ 0 ≤ 0 := le_of_not_gt hz₀
    have hfn : (fun s ↦ reluFin1ExplicitSol g z₀ s i) =
        fun s ↦ z₀ 0 * Real.exp (-s) := by
      ext s
      simp [reluFin1ExplicitSol, hz₀]
    have hnonpos : reluFin1ExplicitSol g z₀ t 0 ≤ 0 := by
      simp only [reluFin1ExplicitSol, hz₀, ↓reduceIte]
      exact mul_nonpos_of_nonpos_of_nonneg hz₀' (exp_pos _).le
    rw [hfn, thresholdPowerLaw_of_nonpos hnonpos, mul_zero, add_zero]
    simp only [reluFin1ExplicitSol, hz₀, ↓reduceIte]
    have hd : HasDerivAt (fun s : ℝ ↦ z₀ 0 * Real.exp (-s))
        (z₀ 0 * (Real.exp (-t) * (-1))) t :=
      (((hasDerivAt_id' t).neg).exp).const_mul (z₀ 0)
    convert hd using 1
    ring

private lemma eq_reluFin1ExplicitSol_of_isReservoirSolOn_Ici {g : ℝ} {z : ℝ → Fin 1 → ℝ}
    (hz : IsReservoirSolOn 1 g (Matrix.of ![![(1 : ℝ)]]) z (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    z t = reluFin1ExplicitSol g (z 0) t := by
  let w := reluFin1ExplicitSol g (z 0)
  have hw : IsReservoirSolOn 1 g (Matrix.of ![![(1 : ℝ)]]) w (Set.Ici 0) :=
    (isReservoirSol_reluFin1ExplicitSol g (z 0)).isReservoirSolOn (Set.Ici 0)
  have huniq : Set.EqOn z w (Set.Icc 0 t) :=
    ODE_solution_unique_of_mem_Icc_right (s := fun _ ↦ Set.univ)
      (fun _ _ ↦ (lipschitzWith_reservoirVecField_relu_fin1 g).lipschitzOnWith)
      (hz.continuousOn.mono Icc_subset_Ici_self)
      (fun s hs ↦ (hz s hs.1).mono (Ici_subset_Ici.mpr hs.1))
      (fun _ _ ↦ mem_univ _)
      (hw.continuousOn.mono Icc_subset_Ici_self)
      (fun s hs ↦ (hw s hs.1).mono (Ici_subset_Ici.mpr hs.1))
      (fun _ _ ↦ mem_univ _)
      (reluFin1ExplicitSol_zero g (z 0)).symm
  exact huniq ⟨ht, le_rfl⟩

private lemma tendsto_reluFin1ExplicitSol_zero_of_lt_one {g : ℝ} (hg : g < 1) (z₀ : Fin 1 → ℝ) :
    Filter.Tendsto (reluFin1ExplicitSol g z₀) Filter.atTop (nhds 0) := by
  rw [tendsto_pi_nhds]
  intro i
  by_cases hz₀ : 0 < z₀ 0
  · have hfn : (fun t ↦ reluFin1ExplicitSol g z₀ t i) =
        fun t ↦ z₀ 0 * Real.exp ((g - 1) * t) := by
      ext t
      simp [reluFin1ExplicitSol, hz₀]
    rw [hfn, Pi.zero_apply]
    have hbot : Filter.Tendsto (fun t : ℝ ↦ (g - 1) * t) Filter.atTop Filter.atBot :=
      Filter.tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr hg)
    simpa only [Function.comp_def, mul_zero] using (tendsto_exp_atBot.comp hbot).const_mul (z₀ 0)
  · have hfn : (fun t ↦ reluFin1ExplicitSol g z₀ t i) =
        fun t ↦ z₀ 0 * Real.exp (-t) := by
      ext t
      simp [reluFin1ExplicitSol, hz₀]
    rw [hfn, Pi.zero_apply]
    simpa only [mul_zero] using (tendsto_exp_neg_atTop_nhds_zero).const_mul (z₀ 0)

/-- For $k = 1$ (ReLU) on the single-neuron unit-weight network `Matrix.of ![![(1 : ℝ)]]` and any
coupling $g < 1$, the origin is forward Lyapunov stable. -/
theorem isLyapunovStableReservoirEq_relu_zero_of_lt_one {g : ℝ} (hg : g < 1) :
    IsLyapunovStableReservoirEq 1 g (Matrix.of ![![(1 : ℝ)]]) 0 := by
  refine ⟨isReservoirEquilibrium_zero 1 g _, fun ε hε ↦ ⟨ε, hε, fun z hz hz0 t ht ↦ ?_⟩⟩
  rw [sub_zero] at hz0 ⊢
  rw [eq_reluFin1ExplicitSol_of_isReservoirSolOn_Ici hz ht, fin1_norm_eq]
  rw [fin1_norm_eq] at hz0
  by_cases hpos : 0 < z 0 0
  · simp only [reluFin1ExplicitSol, hpos, ↓reduceIte, abs_mul, abs_of_pos (exp_pos _)]
    have hexp : Real.exp ((g - 1) * t) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_neg.mpr hg).le ht)
    calc |z 0 0| * Real.exp ((g - 1) * t) ≤ |z 0 0| * 1 :=
          mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
      _ = |z 0 0| := mul_one _
      _ < ε := hz0
  · simp only [reluFin1ExplicitSol, hpos, ↓reduceIte, abs_mul, abs_of_pos (exp_pos _)]
    have hexp : Real.exp (-t) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr ht)
    calc |z 0 0| * Real.exp (-t) ≤ |z 0 0| * 1 :=
          mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
      _ = |z 0 0| := mul_one _
      _ < ε := hz0

/-- For $k = 1$ (ReLU) on `Matrix.of ![![(1 : ℝ)]]` and any coupling $g < 1$, the forward basin of
attraction of the origin is all of $\mathbb{R}^1$. -/
theorem reservoirBasinOfAttraction_relu_zero_of_lt_one {g : ℝ} (hg : g < 1) :
    reservoirBasinOfAttraction 1 g (Matrix.of ![![(1 : ℝ)]]) 0 = Set.univ := by
  ext z₀
  simp only [mem_reservoirBasinOfAttraction_iff, mem_univ, iff_true]
  refine ⟨⟨reluFin1ExplicitSol g z₀, reluFin1ExplicitSol_zero g z₀,
    (isReservoirSol_reluFin1ExplicitSol g z₀).isReservoirSolOn (Set.Ici 0)⟩, fun z hz0 hz ↦ ?_⟩
  have hev : z =ᶠ[Filter.atTop] reluFin1ExplicitSol g z₀ := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    rw [← hz0]
    exact eq_reluFin1ExplicitSol_of_isReservoirSolOn_Ici hz ht
  exact (tendsto_reluFin1ExplicitSol_zero_of_lt_one hg z₀).congr' hev.symm

/-- For $k = 1$ (ReLU) on `Matrix.of ![![(1 : ℝ)]]` and any coupling $g > 1$, the origin is not
forward Lyapunov stable: arbitrarily small positive initial states grow exponentially as
$e^{(g - 1) t}$. -/
theorem not_isLyapunovStableReservoirEq_relu_zero_of_one_lt {g : ℝ} (hg : 1 < g) :
    ¬ IsLyapunovStableReservoirEq 1 g (Matrix.of ![![(1 : ℝ)]]) 0 := by
  rintro ⟨-, hstab⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := hstab 1 zero_lt_one
  let z₀ : Fin 1 → ℝ := fun _ ↦ δ / 2
  have hz₀_pos : 0 < z₀ 0 := half_pos hδ_pos
  let z := reluFin1ExplicitSol g z₀
  have hz_sol : IsReservoirSolOn 1 g (Matrix.of ![![(1 : ℝ)]]) z (Set.Ici 0) :=
    (isReservoirSol_reluFin1ExplicitSol g z₀).isReservoirSolOn (Set.Ici 0)
  have hz0_norm : ‖z 0 - 0‖ < δ := by
    rw [sub_zero]
    dsimp only [z]
    rw [reluFin1ExplicitSol_zero, fin1_norm_eq, abs_of_pos hz₀_pos]
    exact half_lt_self hδ_pos
  have hg1 : 0 < g - 1 := sub_pos.mpr hg
  let T : ℝ := max 0 (Real.log (2 / δ) + 1) / (g - 1)
  have hT_nonneg : 0 ≤ T := div_nonneg (le_max_left _ _) hg1.le
  have hbound := hδ z hz_sol hz0_norm T hT_nonneg
  rw [sub_zero, fin1_norm_eq] at hbound
  simp only [z, reluFin1ExplicitSol, hz₀_pos, ↓reduceIte,
    abs_of_pos (mul_pos hz₀_pos (exp_pos _))] at hbound
  have hexp_gt : 2 / δ < Real.exp ((g - 1) * T) := by
    have hmul : (g - 1) * T = max 0 (Real.log (2 / δ) + 1) := mul_div_cancel₀ _ hg1.ne'
    have hgt : Real.log (2 / δ) < (g - 1) * T := by
      rw [hmul]
      exact (lt_add_one _).trans_le (le_max_right _ _)
    calc 2 / δ = Real.exp (Real.log (2 / δ)) := (exp_log (div_pos two_pos hδ_pos)).symm
      _ < Real.exp ((g - 1) * T) := exp_lt_exp.mpr hgt
  have hgt_one : 1 < z₀ 0 * Real.exp ((g - 1) * T) := by
    calc (1 : ℝ) = (δ / 2) * (2 / δ) := by field_simp [hδ_pos.ne']
      _ < z₀ 0 * Real.exp ((g - 1) * T) := mul_lt_mul_of_pos_left hexp_gt hz₀_pos
  linarith

/-- For $k = 1$ (ReLU) on `Matrix.of ![![(1 : ℝ)]]` and any coupling $g > 1$, the forward basin of
attraction of the origin is strictly smaller than $\mathbb{R}^1$. -/
theorem reservoirBasinOfAttraction_relu_zero_ne_univ_of_one_lt {g : ℝ} (hg : 1 < g) :
    reservoirBasinOfAttraction 1 g (Matrix.of ![![(1 : ℝ)]]) 0 ≠ Set.univ := by
  intro huniv
  let z₀ : Fin 1 → ℝ := fun _ ↦ 1
  have hz₀_mem : z₀ ∈ reservoirBasinOfAttraction 1 g (Matrix.of ![![(1 : ℝ)]]) 0 := by
    rw [huniv]
    exact mem_univ z₀
  obtain ⟨-, hconv⟩ := mem_reservoirBasinOfAttraction_iff.mp hz₀_mem
  have htend := hconv (reluFin1ExplicitSol g z₀) (reluFin1ExplicitSol_zero g z₀)
    ((isReservoirSol_reluFin1ExplicitSol g z₀).isReservoirSolOn (Set.Ici 0))
  have htend0 : Filter.Tendsto (fun t ↦ reluFin1ExplicitSol g z₀ t 0) Filter.atTop (nhds 0) :=
    (tendsto_pi_nhds.mp htend) 0
  have hev : ∀ᶠ t in Filter.atTop, (1 : ℝ) ≤ reluFin1ExplicitSol g z₀ t 0 := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    have hz₀_pos : (0 : ℝ) < z₀ 0 := zero_lt_one
    simp only [reluFin1ExplicitSol, hz₀_pos, ↓reduceIte, z₀, one_mul, one_le_exp_iff]
    exact mul_nonneg (sub_pos.mpr hg).le ht
  have hle : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds htend0 hev
  linarith

/-- Stability bifurcation at $k = 1$ (ReLU): in contrast to $k \ne 1$ where origin stability is
invariant across all positive couplings, for $k = 1$ on `Matrix.of ![![(1 : ℝ)]]` there exist
positive couplings $g_1, g_2 > 0$ such that the origin is Lyapunov stable at $g_1$ and unstable at
$g_2$. -/
theorem exists_relu_stability_bifurcation :
    ∃ g₁ > 0, ∃ g₂ > 0,
      IsLyapunovStableReservoirEq 1 g₁ (Matrix.of ![![(1 : ℝ)]]) 0 ∧
        ¬ IsLyapunovStableReservoirEq 1 g₂ (Matrix.of ![![(1 : ℝ)]]) 0 :=
  ⟨1 / 2, by norm_num, 2, by norm_num,
    isLyapunovStableReservoirEq_relu_zero_of_lt_one (by norm_num),
    not_isLyapunovStableReservoirEq_relu_zero_of_one_lt (by norm_num)⟩

/-! ## Sigmoidal (`tanh`) Equilibrium and Stability Bifurcation -/

/-- Autonomous vector field $-\bm{z} + g\,\bm{\omega}\tanh(\bm{z})$ of a classical sigmoidal
hyperbolic-tangent recurrent rate network. -/
noncomputable def tanhReservoirVecField (g : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (z : Fin N → ℝ) : Fin N → ℝ :=
  -z + g • (ω *ᵥ fun j ↦ Real.tanh (z j))

/-- Defining formula for `Papers.arxiv_2512_01006.tanhReservoirVecField`. -/
theorem tanhReservoirVecField_def (g : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (z : Fin N → ℝ) :
    tanhReservoirVecField g ω z = -z + g • (ω *ᵥ fun j ↦ Real.tanh (z j)) :=
  rfl

@[simp, grind =]
theorem tanhReservoirVecField_apply (g : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (z : Fin N → ℝ) (i : Fin N) :
    tanhReservoirVecField g ω z i = -z i + g * ∑ j : Fin N, ω i j * Real.tanh (z j) := by
  simp [tanhReservoirVecField, Matrix.mulVec, dotProduct]

@[simp]
theorem tanhReservoirVecField_zero (g : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) :
    tanhReservoirVecField g ω 0 = 0 := by
  ext i
  simp

/-- Continuity of `Papers.arxiv_2512_01006.tanhReservoirVecField g ω` on $\mathbb{R}^N$. -/
theorem continuous_tanhReservoirVecField (g : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) :
    Continuous (tanhReservoirVecField g ω) := by
  refine continuous_pi fun i ↦ ?_
  simp only [tanhReservoirVecField_apply]
  fun_prop

private lemma tanh_lt_self_of_pos {u : ℝ} (hu : 0 < u) : Real.tanh u < u := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x - Real.tanh x) (Set.Ici 0) :=
    (continuous_id.sub Real.continuous_tanh).continuousOn
  have hmono : StrictMonoOn (fun x : ℝ ↦ x - Real.tanh x) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont fun x hx ↦ ?_
    rw [interior_Ici] at hx
    have hd : HasDerivAt (fun y : ℝ ↦ y - Real.tanh y) (1 - 1 / Real.cosh x ^ 2) x :=
      (hasDerivAt_id x).sub (Real.hasDerivAt_tanh x)
    rw [hd.deriv, sub_pos]
    have hcosh : 1 < Real.cosh x := Real.one_lt_cosh.mpr hx.ne'
    have hsq : 1 < Real.cosh x ^ 2 := one_lt_pow₀ hcosh two_ne_zero
    exact (div_lt_one (by positivity)).mpr hsq
  have h0 : (0 : ℝ) < u - Real.tanh u := by
    simpa only [sub_zero, Real.tanh_zero] using hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu.le hu
  linarith

/-- For any coupling $g \le 1$, $\bm{z} = 0$ is the unique equilibrium of the sigmoidal $\tanh$
network on `Matrix.of ![![(1 : ℝ)]]`. -/
theorem tanhReservoirVecField_eq_zero_iff_of_le_one {g : ℝ} (hg : g ≤ 1) (z : Fin 1 → ℝ) :
    tanhReservoirVecField g (Matrix.of ![![(1 : ℝ)]]) z = 0 ↔ z = 0 := by
  constructor
  · intro hz
    ext i
    rw [Subsingleton.elim i 0, Pi.zero_apply]
    have hz0 : -z 0 + g * Real.tanh (z 0) = 0 := by
      simpa [Fin.sum_univ_one] using congrFun hz 0
    rcases lt_trichotomy (z 0) 0 with hneg | hzero | hpos
    · exfalso
      have hpos_neg : 0 < -z 0 := neg_pos.mpr hneg
      have htanh_lt : Real.tanh (-z 0) < -z 0 := tanh_lt_self_of_pos hpos_neg
      have htanh_neg : Real.tanh (z 0) < 0 := Real.tanh_neg_iff.mpr hneg
      have hmul : 1 * Real.tanh (z 0) ≤ g * Real.tanh (z 0) :=
        mul_le_mul_of_nonpos_right hg htanh_neg.le
      have hgt : z 0 < Real.tanh (z 0) := by
        have := neg_lt_neg htanh_lt
        simpa only [neg_neg, ← Real.tanh_neg] using this
      linarith
    · exact hzero
    · exfalso
      have htanh_lt : Real.tanh (z 0) < z 0 := tanh_lt_self_of_pos hpos
      have htanh_pos : 0 < Real.tanh (z 0) := by
        simpa only [Real.tanh_zero] using Real.tanh_strictMono hpos
      have hmul : g * Real.tanh (z 0) ≤ 1 * Real.tanh (z 0) :=
        mul_le_mul_of_nonneg_right hg htanh_pos.le
      linarith
  · rintro rfl
    exact tanhReservoirVecField_zero g _

/-- Supercritical equilibrium branch for $g > 1$ in the sigmoidal $\tanh$ network: on
`Matrix.of ![![(1 : ℝ)]]`, whenever $g > 1$ there exists an equilibrium `zStar` with strictly
positive activity `0 < zStar 0`. -/
theorem exists_pos_tanhReservoirVecField_eq_zero_of_one_lt {g : ℝ} (hg : 1 < g) :
    ∃ zStar : Fin 1 → ℝ,
      0 < zStar 0 ∧ tanhReservoirVecField g (Matrix.of ![![(1 : ℝ)]]) zStar = 0 := by
  let φ : ℝ → ℝ := fun u ↦ -u + g * Real.tanh u
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hd0 : HasDerivAt φ (g - 1) 0 := by
    have hd : HasDerivAt φ (-1 + g * (1 / Real.cosh 0 ^ 2)) 0 :=
      (hasDerivAt_id 0).neg.add ((Real.hasDerivAt_tanh 0).const_mul g)
    convert hd using 1
    rw [Real.cosh_zero]
    ring
  have hslope : Filter.Tendsto (fun u : ℝ ↦ u⁻¹ • (φ (0 + u) - φ 0))
      (𝓝[>] (0 : ℝ)) (𝓝 (g - 1)) :=
    hd0.tendsto_slope_zero_right
  have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u ∧ 0 < u⁻¹ • (φ (0 + u) - φ 0) :=
    Filter.Eventually.and self_mem_nhdsWithin (hslope.eventually (Ioi_mem_nhds (sub_pos.mpr hg)))
  obtain ⟨u₁, hu₁_pos, hu₁_slope⟩ := hev.exists
  simp only [zero_add, hφ0, sub_zero, smul_eq_mul] at hu₁_slope
  have hφ_u₁ : 0 < φ u₁ := by
    have := mul_pos hu₁_pos hu₁_slope
    rwa [← mul_assoc, mul_inv_cancel₀ hu₁_pos.ne', one_mul] at this
  let u₂ : ℝ := max u₁ (g + 1)
  have hu₁₂ : u₁ ≤ u₂ := le_max_left _ _
  have hg_pos : 0 < g := zero_lt_one.trans hg
  have hφ_u₂ : φ u₂ < 0 := by
    have htanh : g * Real.tanh u₂ < g * 1 := mul_lt_mul_of_pos_left (Real.tanh_lt_one u₂) hg_pos
    have hu₂_ge : g + 1 ≤ u₂ := le_max_right _ _
    dsimp [φ]
    linarith
  have hφ_cont : ContinuousOn φ (Set.Icc u₁ u₂) :=
    (continuous_id.neg.add (continuous_const.mul Real.continuous_tanh)).continuousOn
  obtain ⟨uStar, huStar_mem, huStar_zero⟩ :=
    intermediate_value_Icc' hu₁₂ hφ_cont ⟨hφ_u₂.le, hφ_u₁.le⟩
  refine ⟨fun _ ↦ uStar, hu₁_pos.trans_le huStar_mem.1, ?_⟩
  ext i
  rw [Subsingleton.elim i 0, tanhReservoirVecField_apply, Fin.sum_univ_one]
  simpa [φ] using huStar_zero

/-- Equilibrium bifurcation in sigmoidal $\tanh$ networks: unlike $k \ne 1$ threshold power-law
reservoirs whose equilibrium structure is preserved across all positive couplings, on
`Matrix.of ![![(1 : ℝ)]]` there exist positive couplings $g_1, g_2 > 0$ such that $0$ is the unique
equilibrium at $g_1$ while a strictly positive equilibrium emerges at $g_2$. -/
theorem exists_tanh_equilibrium_bifurcation :
    ∃ g₁ > 0, ∃ g₂ > 0,
      (∀ z : Fin 1 → ℝ,
        tanhReservoirVecField g₁ (Matrix.of ![![(1 : ℝ)]]) z = 0 ↔ z = 0) ∧
      ∃ zStar : Fin 1 → ℝ,
        0 < zStar 0 ∧ tanhReservoirVecField g₂ (Matrix.of ![![(1 : ℝ)]]) zStar = 0 :=
  ⟨1, zero_lt_one, 2, by norm_num,
    tanhReservoirVecField_eq_zero_iff_of_le_one le_rfl,
    exists_pos_tanhReservoirVecField_eq_zero_of_one_lt one_lt_two⟩

/-- Predicate asserting that `z : ℝ → Fin N → ℝ` solves the sigmoidal $\tanh$ reservoir ODE
$\dot{\bm{z}} = -\bm{z} + g\,\bm{\omega}\tanh(\bm{z})$ within a time subset `s : Set ℝ`. -/
def IsTanhReservoirSolOn (g : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (z : ℝ → Fin N → ℝ) (s : Set ℝ) : Prop :=
  IsIntegralCurveOn z (fun _ ↦ tanhReservoirVecField g ω) s

/-- Defining equality for `Papers.arxiv_2512_01006.IsTanhReservoirSolOn`. -/
theorem isTanhReservoirSolOn_def (g : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (z : ℝ → Fin N → ℝ) (s : Set ℝ) :
    IsTanhReservoirSolOn g ω z s =
      IsIntegralCurveOn z (fun _ ↦ tanhReservoirVecField g ω) s :=
  rfl

@[simp, grind =]
theorem isTanhReservoirSolOn_iff {g : ℝ} {N : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ}
    {z : ℝ → Fin N → ℝ} {s : Set ℝ} :
    IsTanhReservoirSolOn g ω z s ↔
      ∀ t ∈ s, HasDerivWithinAt z (tanhReservoirVecField g ω (z t)) s t :=
  Iff.rfl

/-- Predicate asserting that `z : ℝ → Fin N → ℝ` globally solves the sigmoidal $\tanh$ reservoir
ODE $\dot{\bm{z}} = -\bm{z} + g\,\bm{\omega}\tanh(\bm{z})$ on all of $\mathbb{R}$. -/
def IsTanhReservoirSol (g : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (z : ℝ → Fin N → ℝ) : Prop :=
  IsIntegralCurve z (fun _ ↦ tanhReservoirVecField g ω)

/-- Defining equality for `Papers.arxiv_2512_01006.IsTanhReservoirSol`. -/
theorem isTanhReservoirSol_def (g : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (z : ℝ → Fin N → ℝ) :
    IsTanhReservoirSol g ω z = IsIntegralCurve z (fun _ ↦ tanhReservoirVecField g ω) :=
  rfl

@[simp, grind =]
theorem isTanhReservoirSol_iff {g : ℝ} {N : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ}
    {z : ℝ → Fin N → ℝ} :
    IsTanhReservoirSol g ω z ↔ ∀ t, HasDerivAt z (tanhReservoirVecField g ω (z t)) t :=
  Iff.rfl

/-- Every global $\tanh$ reservoir solution restricts to a solution on any time subset `s`. -/
theorem IsTanhReservoirSol.isTanhReservoirSolOn {g : ℝ} {N : ℕ}
    {ω : Matrix (Fin N) (Fin N) ℝ} {z : ℝ → Fin N → ℝ}
    (h : IsTanhReservoirSol g ω z) (s : Set ℝ) :
    IsTanhReservoirSolOn g ω z s :=
  IsIntegralCurve.isIntegralCurveOn h s

/-- Forward Lyapunov stability of an equilibrium `zEq` of the sigmoidal $\tanh$ reservoir on
$[0, \infty)$: `zEq` is an equilibrium and for every $\varepsilon > 0$ there exists $\delta > 0$
such that every forward $\tanh$ reservoir solution on $[0, \infty)$ starting within norm distance
$\delta$ of `zEq` remains within norm distance $\varepsilon$ of `zEq` for all $t \ge 0$. -/
def IsLyapunovStableTanhEq (g : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (zEq : Fin N → ℝ) : Prop :=
  tanhReservoirVecField g ω zEq = 0 ∧
    ∀ ε > 0, ∃ δ > 0, ∀ z : ℝ → Fin N → ℝ,
      IsTanhReservoirSolOn g ω z (Set.Ici 0) → ‖z 0 - zEq‖ < δ → ∀ t ≥ 0, ‖z t - zEq‖ < ε

/-- Defining equality for `Papers.arxiv_2512_01006.IsLyapunovStableTanhEq`. -/
theorem isLyapunovStableTanhEq_def (g : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (zEq : Fin N → ℝ) :
    IsLyapunovStableTanhEq g ω zEq =
      (tanhReservoirVecField g ω zEq = 0 ∧
        ∀ ε > 0, ∃ δ > 0, ∀ z : ℝ → Fin N → ℝ,
          IsTanhReservoirSolOn g ω z (Set.Ici 0) → ‖z 0 - zEq‖ < δ → ∀ t ≥ 0, ‖z t - zEq‖ < ε) :=
  rfl

private lemma mul_neg_self_add_mul_tanh_nonpos {g : ℝ} (hg : g ≤ 1) (u : ℝ) :
    u * (-u + g * Real.tanh u) ≤ 0 := by
  rcases lt_trichotomy u 0 with hneg | rfl | hpos
  · have hpos_neg : 0 < -u := neg_pos.mpr hneg
    have htanh_lt : Real.tanh (-u) < -u := tanh_lt_self_of_pos hpos_neg
    have htanh_neg : Real.tanh u < 0 := Real.tanh_neg_iff.mpr hneg
    have hgt : u < Real.tanh u := by
      have := neg_lt_neg htanh_lt
      simpa only [neg_neg, ← Real.tanh_neg] using this
    have hmul : 1 * Real.tanh u ≤ g * Real.tanh u :=
      mul_le_mul_of_nonpos_right hg htanh_neg.le
    have hnonneg : 0 ≤ -u + g * Real.tanh u := by linarith
    exact mul_nonpos_of_nonpos_of_nonneg hneg.le hnonneg
  · simp
  · have htanh_lt : Real.tanh u < u := tanh_lt_self_of_pos hpos
    have htanh_pos : 0 < Real.tanh u := by
      simpa only [Real.tanh_zero] using Real.tanh_strictMono hpos
    have hmul : g * Real.tanh u ≤ 1 * Real.tanh u :=
      mul_le_mul_of_nonneg_right hg htanh_pos.le
    have hnonpos : -u + g * Real.tanh u ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos hpos.le hnonpos

/-- For the sigmoidal $\tanh$ network on `Matrix.of ![![(1 : ℝ)]]` and any coupling $g < 1$,
the origin is forward Lyapunov stable. -/
theorem isLyapunovStableTanhEq_zero_of_lt_one {g : ℝ} (hg : g < 1) :
    IsLyapunovStableTanhEq g (Matrix.of ![![(1 : ℝ)]]) 0 := by
  refine ⟨tanhReservoirVecField_zero g _, fun ε hε ↦ ⟨ε, hε, fun z hz hz0 t ht ↦ ?_⟩⟩
  rw [sub_zero] at hz0 ⊢
  rw [fin1_norm_eq] at hz0 ⊢
  have hz_coord : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun r ↦ z r 0) (-z s 0 + g * Real.tanh (z s 0)) (Set.Ici 0) s := by
    intro s hs
    have hds := (hasDerivWithinAt_pi.mp (hz s hs)) 0
    simpa [tanhReservoirVecField_apply, Fin.sum_univ_one] using hds
  have hdsq : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun r ↦ (z r 0) ^ 2)
        (2 * z s 0 * (-z s 0 + g * Real.tanh (z s 0))) (Set.Ici 0) s := by
    intro s hs
    have hmul := (hz_coord s hs).mul (hz_coord s hs)
    convert hmul using 1
    · ext r
      dsimp only [Pi.mul_apply]
      ring
    · ring
  have hcont : ContinuousOn (fun r ↦ (z r 0) ^ 2) (Set.Ici 0) :=
    ((continuous_apply (0 : Fin 1)).comp_continuousOn hz.continuousOn).pow 2
  have hant : AntitoneOn (fun r ↦ (z r 0) ^ 2) (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont
      (fun s hs ↦ (hdsq s (interior_subset hs)).differentiableWithinAt.mono interior_subset)
      fun s hs ↦ ?_
    have hs_mem : s ∈ Set.Ici (0 : ℝ) := interior_subset hs
    rw [((hdsq s hs_mem).hasDerivAt (mem_interior_iff_mem_nhds.mp hs)).deriv, mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos zero_le_two
      (mul_neg_self_add_mul_tanh_nonpos hg.le (z s 0))
  have hsq_le : (z t 0) ^ 2 ≤ (z 0 0) ^ 2 := hant (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  exact (sq_le_sq.mp hsq_le).trans_lt hz0

private lemma abs_tanh_sub_tanh_le {a b : ℝ} (hab : a < b) :
    |Real.tanh a - Real.tanh b| ≤ |a - b| := by
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.tanh (fun c ↦ 1 / Real.cosh c ^ 2)
    hab Real.continuous_tanh.continuousOn (fun c _ ↦ Real.hasDerivAt_tanh c)
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hsub : Real.tanh b - Real.tanh a = (1 / Real.cosh c ^ 2) * (b - a) :=
    (div_eq_iff hne).mp hc.symm
  have hcosh : 1 ≤ Real.cosh c := Real.one_le_cosh c
  have hsq : 1 ≤ Real.cosh c ^ 2 := one_le_pow₀ hcosh
  have hbound : 1 / Real.cosh c ^ 2 ≤ 1 := div_le_one_of_le₀ hsq (by positivity)
  rw [abs_sub_comm, abs_sub_comm a b, hsub, abs_mul, abs_of_pos (by positivity),
    abs_of_pos (sub_pos.mpr hab)]
  nlinarith [sub_pos.mpr hab]

private lemma lipschitzWith_tanh_field (g : ℝ) :
    LipschitzWith (1 + ‖g‖₊) (fun u : ℝ ↦ -u + g * Real.tanh u) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_add, NNReal.coe_one, coe_nnNorm, Real.norm_eq_abs, Real.dist_eq, Real.dist_eq]
  have ht : |Real.tanh x - Real.tanh y| ≤ |x - y| := by
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact abs_tanh_sub_tanh_le hxy
    · simp
    · rw [abs_sub_comm, abs_sub_comm x y]
      exact abs_tanh_sub_tanh_le hyx
  have hsub : (-x + g * Real.tanh x) - (-y + g * Real.tanh y) =
      -(x - y) + g * (Real.tanh x - Real.tanh y) := by ring
  rw [hsub]
  calc |-(x - y) + g * (Real.tanh x - Real.tanh y)|
    _ ≤ |-(x - y)| + |g * (Real.tanh x - Real.tanh y)| := abs_add_le _ _
    _ = |x - y| + |g| * |Real.tanh x - Real.tanh y| := by rw [abs_neg, abs_mul]
    _ ≤ |x - y| + |g| * |x - y| := by gcongr
    _ = (1 + |g|) * |x - y| := by ring

private lemma tanh_field_pos_of_mem_Ioo {g uStar : ℝ} (hg : 1 < g)
    (hzero : -uStar + g * Real.tanh uStar = 0) {u : ℝ} (hu : u ∈ Set.Ioo 0 uStar) :
    0 < -u + g * Real.tanh u := by
  by_contra! hle
  let φ : ℝ → ℝ := fun x ↦ -x + g * Real.tanh x
  have hφ_cont : Continuous φ :=
    continuous_id.neg.add (continuous_const.mul Real.continuous_tanh)
  have hd : ∀ x : ℝ, HasDerivAt φ (-1 + g * (1 / Real.cosh x ^ 2)) x := fun x ↦
    (hasDerivAt_id x).neg.add ((Real.hasDerivAt_tanh x).const_mul g)
  have hslope : Filter.Tendsto (fun x : ℝ ↦ x⁻¹ • (φ (0 + x) - φ 0))
      (𝓝[>] (0 : ℝ)) (𝓝 (g - 1)) := by
    have hd0 : HasDerivAt φ (g - 1) 0 := by
      convert hd 0 using 1
      rw [Real.cosh_zero]
      ring
    exact hd0.tendsto_slope_zero_right
  have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      (0 < x ∧ x < u) ∧ 0 < x⁻¹ • (φ (0 + x) - φ 0) :=
    Filter.Eventually.and
      (Filter.Eventually.and self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hu.1)))
      (hslope.eventually (Ioi_mem_nhds (sub_pos.mpr hg)))
  obtain ⟨u₁, ⟨hu₁_pos, hu₁_lt⟩, hu₁_slope⟩ := hev.exists
  have hφ0 : φ 0 = 0 := by simp [φ]
  simp only [zero_add, hφ0, sub_zero, smul_eq_mul] at hu₁_slope
  have hφ_u₁ : 0 < φ u₁ := by
    have := mul_pos hu₁_pos hu₁_slope
    rwa [← mul_assoc, mul_inv_cancel₀ hu₁_pos.ne', one_mul] at this
  obtain ⟨u₀, hu₀_mem, hu₀_zero⟩ :=
    intermediate_value_Icc' hu₁_lt.le hφ_cont.continuousOn ⟨hle, hφ_u₁.le⟩
  have hu₀_pos : 0 < u₀ := hu₁_pos.trans_le hu₀_mem.1
  have hu₀_lt : u₀ < uStar := hu₀_mem.2.trans_lt hu.2
  obtain ⟨c₁, hc₁_mem, hc₁_deriv⟩ := exists_hasDerivAt_eq_zero hu₀_pos hφ_cont.continuousOn
    (hφ0.trans hu₀_zero.symm) (fun x _ ↦ hd x)
  obtain ⟨c₂, hc₂_mem, hc₂_deriv⟩ := exists_hasDerivAt_eq_zero hu₀_lt hφ_cont.continuousOn
    (hu₀_zero.trans hzero.symm) (fun x _ ↦ hd x)
  have hcosh1 : Real.cosh c₁ ^ 2 = g := by
    have hne : Real.cosh c₁ ^ 2 ≠ 0 := by positivity
    field_simp [hne] at hc₁_deriv
    linarith
  have hcosh2 : Real.cosh c₂ ^ 2 = g := by
    have hne : Real.cosh c₂ ^ 2 ≠ 0 := by positivity
    field_simp [hne] at hc₂_deriv
    linarith
  have hc12 : c₁ < c₂ := hc₁_mem.2.trans hc₂_mem.1
  have hcosh_lt : Real.cosh c₁ < Real.cosh c₂ :=
    Real.cosh_strictMonoOn hc₁_mem.1.le (hc₁_mem.1.le.trans hc12.le) hc12
  have hsq_lt : Real.cosh c₁ ^ 2 < Real.cosh c₂ ^ 2 :=
    sq_lt_sq.mpr (by rwa [abs_of_pos (Real.cosh_pos c₁), abs_of_pos (Real.cosh_pos c₂)])
  linarith

private lemma tanh_fin1_backward_unique {g c t₀ t : ℝ} (hc : -c + g * Real.tanh c = 0)
    (ht : t ∈ Set.Icc t₀ (t₀ + 1 / 2)) {β : ℝ → ℝ} (hβ_cont : Continuous β)
    (hβ_deriv : ∀ s ∈ Set.Icc t₀ (t₀ + 1 / 2),
      HasDerivWithinAt β (-β s + g * Real.tanh (β s)) (Set.Icc t₀ (t₀ + 1 / 2)) s)
    (hbt : β t = c) : β t₀ = c := by
  let ψ : ℝ → ℝ := fun u ↦ -(-u + g * Real.tanh u)
  have huniq : Set.EqOn (fun s ↦ β (t - s)) (fun _ ↦ c) (Set.Icc 0 (t - t₀)) := by
    refine ODE_solution_unique_of_mem_Icc_right (s := fun _ ↦ Set.univ)
      (fun _ _ ↦ (lipschitzWith_tanh_field g).neg.lipschitzOnWith)
      (hβ_cont.comp (continuous_const.sub continuous_id)).continuousOn
      (fun s hs ↦ ?_) (fun _ _ ↦ mem_univ _) continuousOn_const
      (fun s _ ↦ by
        have h0 : ψ c = 0 := by
          dsimp [ψ]
          rw [hc, neg_zero]
        convert hasDerivWithinAt_const s (Set.Ici s) c using 1)
      (fun _ _ ↦ mem_univ _) (by simp [hbt])
    have hts : t - s ∈ Set.Icc t₀ (t₀ + 1 / 2) := ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
    have hd1 : HasDerivWithinAt β (-β (t - s) + g * Real.tanh (β (t - s)))
        (Set.Icc t₀ (t₀ + 1 / 2)) (t - s) := hβ_deriv (t - s) hts
    have hd2 : HasDerivWithinAt (fun r ↦ t - r) (-1) (Set.Ici s) s :=
      ((hasDerivAt_id s).const_sub t).hasDerivWithinAt
    let U : Set ℝ := Set.Ici s ∩ Set.Ioo (s - 1) (t - t₀)
    have hU : U ∈ nhdsWithin s (Set.Ici s) :=
      mem_nhdsWithin.mpr
        ⟨Set.Ioo (s - 1) (t - t₀), isOpen_Ioo, ⟨by linarith, hs.2⟩, fun r hr ↦ ⟨hr.2, hr.1⟩⟩
    have hmaps : Set.MapsTo (fun r ↦ t - r) U (Set.Icc t₀ (t₀ + 1 / 2)) := by
      intro r hr
      have hr1 : s ≤ r := hr.1
      have hr2 : r < t - t₀ := hr.2.2
      exact ⟨by linarith, by linarith [ht.2, hs.1]⟩
    have hcomp : HasDerivWithinAt (fun r ↦ β (t - r))
        ((-β (t - s) + g * Real.tanh (β (t - s))) * (-1)) U s :=
      hd1.comp s (hd2.mono inter_subset_left) hmaps
    have hcomp' : HasDerivWithinAt (fun r ↦ β (t - r)) (ψ (β (t - s))) U s := by
      convert hcomp using 1
      dsimp [ψ]
      ring
    exact hcomp'.mono_of_mem_nhdsWithin hU
  have hmem : t - t₀ ∈ Set.Icc 0 (t - t₀) := ⟨sub_nonneg.mpr ht.1, le_rfl⟩
  have heq := huniq hmem
  dsimp only at heq
  rwa [sub_sub_cancel] at heq

private lemma exists_tanh_fin1_step {g uStar : ℝ} (huStar : 0 < uStar)
    (hzero : -uStar + g * Real.tanh uStar = 0) (t₀ : ℝ) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo 0 uStar) :
    ∃ α : ℝ → ℝ, α t₀ = x₀ ∧
      (∀ t ∈ Set.Icc t₀ (t₀ + 1 / 2),
        HasDerivWithinAt α (-α t + g * Real.tanh (α t)) (Set.Icc t₀ (t₀ + 1 / 2)) t) ∧
      (∀ t ∈ Set.Icc t₀ (t₀ + 1 / 2), α t ∈ Set.Ioo 0 uStar) := by
  let φ : ℝ → ℝ := fun u ↦ -u + g * Real.tanh u
  have hg_pos : 0 < g := by
    by_contra! hle
    have htanh_pos : 0 < Real.tanh uStar := by
      simpa only [Real.tanh_zero] using Real.tanh_strictMono huStar
    have hmul : g * Real.tanh uStar ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle htanh_pos.le
    linarith
  let M : ℝ≥0 := ⟨uStar + g, by positivity⟩
  have ht₀_mem : t₀ ∈ Set.Icc t₀ (t₀ + 1 / 2) := ⟨le_rfl, by linarith⟩
  have hpl : IsPicardLindelof (fun _ ↦ φ) (tmin := t₀) (tmax := t₀ + 1 / 2)
      ⟨t₀, ht₀_mem⟩ x₀ M 0 (2 * M) (1 + ‖g‖₊) := by
    refine IsPicardLindelof.of_time_independent ?_ (lipschitzWith_tanh_field g).lipschitzOnWith ?_
    · intro x hx
      rw [mem_closedBall, Real.dist_eq] at hx
      have hx_abs : |x| ≤ uStar + (uStar + g) := by
        have h1 : |x| ≤ |x - x₀| + |x₀| := by
          simpa using abs_add_le (x - x₀) x₀
        have hx₀_abs : |x₀| ≤ uStar := by
          rw [abs_of_pos hx₀.1]
          exact hx₀.2.le
        have hM : (M : ℝ) = uStar + g := rfl
        linarith
      rw [Real.norm_eq_abs]
      calc |-x + g * Real.tanh x| ≤ |-x| + |g * Real.tanh x| := abs_add_le _ _
        _ = |x| + |g| * |Real.tanh x| := by rw [abs_neg, abs_mul]
        _ ≤ (uStar + (uStar + g)) + g * 1 := by
          rw [abs_of_pos hg_pos]
          gcongr
          exact abs_le.mpr ⟨by nlinarith [Real.tanh_sq_lt_one x], (Real.tanh_lt_one x).le⟩
        _ = ↑(2 * M) := by
          change uStar + (uStar + g) + g * 1 = 2 * (uStar + g)
          ring
    · have hmax : max (t₀ + 1 / 2 - t₀) (t₀ - t₀) = 1 / 2 := by
        rw [add_sub_cancel_left, sub_self, max_eq_left (by norm_num)]
      rw [hmax, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_zero, sub_zero]
      ring_nf
      exact le_rfl
  obtain ⟨α, hα_fix⟩ := ODE.FunSpace.exists_isFixedPt_next hpl (mem_closedBall_self le_rfl)
  let β : ℝ → ℝ := α.compProj
  have hβ_cont : Continuous β := α.continuous_compProj
  have hβ_eq : ∀ t ∈ Set.Icc t₀ (t₀ + 1 / 2),
      β t = ODE.picard (fun _ ↦ φ) t₀ x₀ β t := by
    intro t ht
    have h1 := (ODE.FunSpace.isFixedPt_next_iff hpl (mem_closedBall_self le_rfl)).mp hα_fix ⟨t, ht⟩
    simpa only [β, ODE.FunSpace.compProj_of_mem ht] using h1
  have hβ₀ : β t₀ = x₀ := by
    rw [hβ_eq t₀ ht₀_mem, ODE.picard_apply₀]
  have hφ_cont : ContinuousOn (uncurry fun (_ : ℝ) (x : ℝ) ↦ φ x)
      (Set.Icc t₀ (t₀ + 1 / 2) ×ˢ Set.univ) :=
    ((continuous_id.neg.add
      (continuous_const.mul Real.continuous_tanh)).comp continuous_snd).continuousOn
  have hβ_deriv : ∀ t ∈ Set.Icc t₀ (t₀ + 1 / 2),
      HasDerivWithinAt β (φ (β t)) (Set.Icc t₀ (t₀ + 1 / 2)) t := by
    intro t ht
    have hd := ODE.hasDerivWithinAt_picard_Icc ht₀_mem hφ_cont hβ_cont.continuousOn
      (fun _ _ ↦ mem_univ _) x₀ ht
    exact hd.congr (fun s hs ↦ hβ_eq s hs) (hβ_eq t ht)
  refine ⟨β, hβ₀, hβ_deriv, fun t ht ↦ ⟨?_, ?_⟩⟩
  · by_contra! hle
    obtain ⟨t₁, ht₁_mem, ht₁_zero⟩ := intermediate_value_Icc' ht.1 hβ_cont.continuousOn
      ⟨hle, hβ₀.symm ▸ hx₀.1.le⟩
    have ht₁_icc : t₁ ∈ Set.Icc t₀ (t₀ + 1 / 2) := ⟨ht₁_mem.1, ht₁_mem.2.trans ht.2⟩
    have h0 : -(0 : ℝ) + g * Real.tanh 0 = 0 := by simp
    have hback := tanh_fin1_backward_unique h0 ht₁_icc hβ_cont hβ_deriv ht₁_zero
    linarith [hx₀.1]
  · by_contra! hge
    obtain ⟨t₂, ht₂_mem, ht₂_eq⟩ := intermediate_value_Icc ht.1 hβ_cont.continuousOn
      ⟨hβ₀.symm ▸ hx₀.2.le, hge⟩
    have ht₂_icc : t₂ ∈ Set.Icc t₀ (t₀ + 1 / 2) := ⟨ht₂_mem.1, ht₂_mem.2.trans ht.2⟩
    have hback := tanh_fin1_backward_unique hzero ht₂_icc hβ_cont hβ_deriv ht₂_eq
    linarith [hx₀.2]

private lemma exists_tanh_fin1_global_sol {g uStar : ℝ} (huStar : 0 < uStar)
    (hzero : -uStar + g * Real.tanh uStar = 0) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo 0 uStar) :
    ∃ u : ℝ → ℝ, u 0 = x₀ ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt u (-u t + g * Real.tanh (u t)) (Set.Ici 0) t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), u t ∈ Set.Ioo 0 uStar) := by
  let Step (n : ℕ) : Type :=
    {α : ℝ → ℝ //
      (∀ t ∈ Set.Icc ((n : ℝ) * (1 / 2)) ((n : ℝ) * (1 / 2) + 1 / 2),
        HasDerivWithinAt α (-α t + g * Real.tanh (α t))
          (Set.Icc ((n : ℝ) * (1 / 2)) ((n : ℝ) * (1 / 2) + 1 / 2)) t) ∧
      (∀ t ∈ Set.Icc ((n : ℝ) * (1 / 2)) ((n : ℝ) * (1 / 2) + 1 / 2), α t ∈ Set.Ioo 0 uStar)}
  let step0 : Step 0 :=
    let h := exists_tanh_fin1_step huStar hzero 0 hx₀
    ⟨Classical.choose h, by
      simpa only [Nat.cast_zero, zero_mul, zero_add] using (Classical.choose_spec h).2⟩
  let stepRec : ∀ n : ℕ, Step n := Nat.rec step0 fun n prev ↦
    let t₁ : ℝ := ((n + 1 : ℕ) : ℝ) * (1 / 2)
    have ht₁_eq : t₁ = (n : ℝ) * (1 / 2) + 1 / 2 := by
      dsimp [t₁]
      push_cast
      ring
    have ht₁_mem : t₁ ∈ Set.Icc ((n : ℝ) * (1 / 2)) ((n : ℝ) * (1 / 2) + 1 / 2) := by
      rw [ht₁_eq]
      exact ⟨by linarith, le_rfl⟩
    let h := exists_tanh_fin1_step huStar hzero t₁ (prev.2.2 t₁ ht₁_mem)
    ⟨Classical.choose h, (Classical.choose_spec h).2⟩
  have hstep_start : ∀ n : ℕ,
      (stepRec (n + 1)).1 (((n + 1 : ℕ) : ℝ) * (1 / 2)) =
        (stepRec n).1 (((n + 1 : ℕ) : ℝ) * (1 / 2)) := by
    intro n
    let t₁ : ℝ := ((n + 1 : ℕ) : ℝ) * (1 / 2)
    have ht₁_eq : t₁ = (n : ℝ) * (1 / 2) + 1 / 2 := by
      dsimp [t₁]
      push_cast
      ring
    have ht₁_mem : t₁ ∈ Set.Icc ((n : ℝ) * (1 / 2)) ((n : ℝ) * (1 / 2) + 1 / 2) := by
      rw [ht₁_eq]
      exact ⟨by linarith, le_rfl⟩
    exact (Classical.choose_spec
      (exists_tanh_fin1_step huStar hzero t₁ ((stepRec n).2.2 t₁ ht₁_mem))).1
  let u : ℝ → ℝ := fun t ↦ (stepRec ⌊2 * t⌋₊).1 t
  have hu_eqOn : ∀ n : ℕ,
      Set.EqOn u (stepRec n).1 (Set.Icc ((n : ℝ) * (1 / 2)) ((n : ℝ) * (1 / 2) + 1 / 2)) := by
    intro n t ht
    rcases lt_or_eq_of_le ht.2 with hlt | heq
    · have hfl : ⌊2 * t⌋₊ = n := by
        rw [Nat.floor_eq_iff (by linarith [ht.1])]
        exact ⟨by linarith [ht.1], by linarith⟩
      dsimp [u]
      rw [hfl]
    · have hfl : ⌊2 * t⌋₊ = n + 1 := by
        rw [heq]
        have h2t : 2 * ((n : ℝ) * (1 / 2) + 1 / 2) = ((n + 1 : ℕ) : ℝ) := by
          push_cast
          ring
        rw [h2t, Nat.floor_natCast]
      have ht_eq : t = ((n + 1 : ℕ) : ℝ) * (1 / 2) := by
        rw [heq]
        push_cast
        ring
      dsimp [u]
      rw [hfl, ht_eq]
      exact hstep_start n
  have hu_deriv_Icc : ∀ n : ℕ, ∀ t ∈ Set.Icc ((n : ℝ) * (1 / 2)) ((n : ℝ) * (1 / 2) + 1 / 2),
      HasDerivWithinAt u (-u t + g * Real.tanh (u t))
        (Set.Icc ((n : ℝ) * (1 / 2)) ((n : ℝ) * (1 / 2) + 1 / 2)) t := by
    intro n t ht
    have hd := (stepRec n).2.1 t ht
    have heq := hu_eqOn n ht
    rw [heq]
    exact hd.congr (fun s hs ↦ hu_eqOn n hs) heq
  refine ⟨u, ?_, ?_, ?_⟩
  · have h0_mem : (0 : ℝ) ∈ Set.Icc (((0 : ℕ) : ℝ) * (1 / 2)) (((0 : ℕ) : ℝ) * (1 / 2) +
    1 / 2) := by
      simp only [Nat.cast_zero, zero_mul, zero_add]
      exact ⟨le_rfl, by norm_num⟩
    rw [hu_eqOn 0 h0_mem]
    exact (Classical.choose_spec (exists_tanh_fin1_step huStar hzero 0 hx₀)).1
  · intro t ht
    set n : ℕ := ⌊2 * t⌋₊
    have hn_le : (n : ℝ) ≤ 2 * t := Nat.floor_le (by linarith [show (0 : ℝ) ≤ t from ht])
    have hn_lt : 2 * t < (n : ℝ) + 1 := Nat.lt_floor_add_one (2 * t)
    have ht_mem : t ∈ Set.Icc ((n : ℝ) * (1 / 2)) ((n : ℝ) * (1 / 2) + 1 / 2) :=
      ⟨by linarith, by linarith⟩
    rcases lt_or_eq_of_le ht_mem.1 with hlt | heq
    · have hnhds : Set.Icc ((n : ℝ) * (1 / 2)) ((n : ℝ) * (1 / 2) + 1 / 2) ∈
          nhdsWithin t (Set.Ici 0) :=
        nhdsWithin_le_nhds (Icc_mem_nhds hlt (by linarith))
      exact (hu_deriv_Icc n t ht_mem).mono_of_mem_nhdsWithin hnhds
    · rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
      · rw [hn0] at heq ht_mem
        have hnhds : Set.Icc (((0 : ℕ) : ℝ) * (1 / 2)) (((0 : ℕ) : ℝ) * (1 / 2) + 1 / 2) ∈
            nhdsWithin t (Set.Ici 0) := by
          simp only [Nat.cast_zero, zero_mul, zero_add] at heq ⊢
          refine mem_nhdsWithin.mpr ⟨Set.Iio (1 / 2), isOpen_Iio, ?_, fun s hs ↦ ⟨hs.2, hs.1.le⟩⟩
          rw [← heq]
          norm_num
        exact (hu_deriv_Icc 0 t ht_mem).mono_of_mem_nhdsWithin hnhds
      · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
        rw [hm_eq, Nat.succ_eq_add_one] at heq ht_mem
        have ht_prev : t ∈ Set.Icc ((m : ℝ) * (1 / 2)) ((m : ℝ) * (1 / 2) + 1 / 2) := by
          rw [← heq]
          push_cast
          exact ⟨by linarith, by linarith⟩
        have hd_left : HasDerivWithinAt u (-u t + g * Real.tanh (u t)) (Set.Iic t) t := by
          refine (hu_deriv_Icc m t ht_prev).mono_of_mem_nhdsWithin ?_
          refine mem_nhdsWithin.mpr ⟨Set.Ioi ((m : ℝ) * (1 / 2)), isOpen_Ioi, ?_, ?_⟩
          · simp only [mem_Ioi]
            rw [← heq]
            push_cast
            linarith
          · intro s hs
            have hs_le : s ≤ t := hs.2
            rw [← heq] at hs_le
            push_cast at hs_le
            exact ⟨hs.1.le, by linarith⟩
        have hd_right : HasDerivWithinAt u (-u t + g * Real.tanh (u t)) (Set.Ici t) t := by
          refine (hu_deriv_Icc (m + 1) t ht_mem).mono_of_mem_nhdsWithin ?_
          refine mem_nhdsWithin.mpr
            ⟨Set.Iio (((m + 1 : ℕ) : ℝ) * (1 / 2) + 1 / 2), isOpen_Iio, ?_, ?_⟩
          · simp only [mem_Iio]
            rw [← heq]
            linarith
          · intro s hs
            have hs_ge : t ≤ s := hs.2
            rw [← heq] at hs_ge
            exact ⟨hs_ge, hs.1.le⟩
        exact (hd_left.union hd_right).mono (by simp)
  · intro t ht
    set n : ℕ := ⌊2 * t⌋₊
    have hn_le : (n : ℝ) ≤ 2 * t := Nat.floor_le (by linarith [show (0 : ℝ) ≤ t from ht])
    have hn_lt : 2 * t < (n : ℝ) + 1 := Nat.lt_floor_add_one (2 * t)
    have ht_mem : t ∈ Set.Icc ((n : ℝ) * (1 / 2)) ((n : ℝ) * (1 / 2) + 1 / 2) :=
      ⟨by linarith, by linarith⟩
    rw [hu_eqOn n ht_mem]
    exact (stepRec n).2.2 t ht_mem

/-- For the sigmoidal $\tanh$ network on `Matrix.of ![![(1 : ℝ)]]` and any supercritical coupling
$g > 1$, the origin is not forward Lyapunov stable: arbitrarily small positive perturbations grow
monotonically past half of the positive equilibrium activity. -/
theorem not_isLyapunovStableTanhEq_zero_of_one_lt {g : ℝ} (hg : 1 < g) :
    ¬ IsLyapunovStableTanhEq g (Matrix.of ![![(1 : ℝ)]]) 0 := by
  rintro ⟨-, hstab⟩
  obtain ⟨zStar, huStar, hvec0⟩ := exists_pos_tanhReservoirVecField_eq_zero_of_one_lt hg
  set uStar : ℝ := zStar 0
  have hzero : -uStar + g * Real.tanh uStar = 0 := by
    simpa [uStar, tanhReservoirVecField_apply, Fin.sum_univ_one] using congrFun hvec0 0
  obtain ⟨δ, hδ_pos, hδ⟩ := hstab (uStar / 2) (half_pos huStar)
  let x₀ : ℝ := min (δ / 2) (uStar / 4)
  have hx₀_pos : 0 < x₀ := lt_min (half_pos hδ_pos) (by linarith)
  have hx₀_lt_δ : x₀ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hx₀_le_quarter : x₀ ≤ uStar / 4 := min_le_right _ _
  have hx₀_lt_half : x₀ < uStar / 2 := hx₀_le_quarter.trans_lt (by linarith)
  have hx₀_mem : x₀ ∈ Set.Ioo 0 uStar := ⟨hx₀_pos, hx₀_lt_half.trans (by linarith)⟩
  let φ : ℝ → ℝ := fun u ↦ -u + g * Real.tanh u
  have hφ_cont : Continuous φ :=
    continuous_id.neg.add (continuous_const.mul Real.continuous_tanh)
  obtain ⟨uMin, huMin_mem, huMin_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hx₀_lt_half.le) hφ_cont.continuousOn
  set m : ℝ := φ uMin
  have hm_pos : 0 < m := tanh_field_pos_of_mem_Ioo hg hzero
    ⟨hx₀_pos.trans_le huMin_mem.1, huMin_mem.2.trans_lt (by linarith)⟩
  obtain ⟨u, hu0, hu_deriv, hu_mem⟩ := exists_tanh_fin1_global_sol huStar hzero hx₀_mem
  let z : ℝ → Fin 1 → ℝ := fun t _ ↦ u t
  have hz_sol : IsTanhReservoirSolOn g (Matrix.of ![![(1 : ℝ)]]) z (Set.Ici 0) := by
    rw [isTanhReservoirSolOn_iff]
    intro t ht
    rw [hasDerivWithinAt_pi]
    intro i
    rw [Subsingleton.elim i 0, tanhReservoirVecField_apply, Fin.sum_univ_one]
    simpa [z] using hu_deriv t ht
  have hz0_norm : ‖z 0 - 0‖ < δ := by
    rw [sub_zero, fin1_norm_eq]
    dsimp only [z]
    rw [hu0, abs_of_pos hx₀_pos]
    exact hx₀_lt_δ
  have hu_lt_half : ∀ t ≥ 0, u t < uStar / 2 := by
    intro t ht
    have hb := hδ z hz_sol hz0_norm t ht
    rw [sub_zero, fin1_norm_eq] at hb
    dsimp only [z] at hb
    rwa [abs_of_pos (hu_mem t ht).1] at hb
  have hu_mono : MonotoneOn u (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s hs ↦ (hu_deriv s hs).continuousWithinAt)
      (fun s hs ↦ (hu_deriv s (interior_subset hs)).differentiableWithinAt.mono interior_subset)
      fun s hs ↦ ?_
    have hs_mem : s ∈ Set.Ici (0 : ℝ) := interior_subset hs
    rw [((hu_deriv s hs_mem).hasDerivAt (mem_interior_iff_mem_nhds.mp hs)).deriv]
    exact (tanh_field_pos_of_mem_Ioo hg hzero (hu_mem s hs_mem)).le
  have hshift_mono : MonotoneOn (fun s : ℝ ↦ u s - m * s) (Set.Ici 0) := by
    have hsd : ∀ s ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt (fun r : ℝ ↦ u r - m * r) (φ (u s) - m) (Set.Ici 0) s := by
      intro s hs
      have hd_lin : HasDerivWithinAt (fun r : ℝ ↦ m * r) m (Set.Ici 0) s := by
        simpa using ((hasDerivAt_id s).const_mul m).hasDerivWithinAt
      exact (hu_deriv s hs).sub hd_lin
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s hs ↦ (hsd s hs).continuousWithinAt)
      (fun s hs ↦ (hsd s (interior_subset hs)).differentiableWithinAt.mono interior_subset)
      fun s hs ↦ ?_
    have hs_mem : s ∈ Set.Ici (0 : ℝ) := interior_subset hs
    rw [((hsd s hs_mem).hasDerivAt (mem_interior_iff_mem_nhds.mp hs)).deriv, sub_nonneg]
    have hus_mem : u s ∈ Set.Icc x₀ (uStar / 2) :=
      ⟨hu0 ▸ hu_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hs_mem hs_mem, (hu_lt_half s hs_mem).le⟩
    exact huMin_min hus_mem
  let T : ℝ := (uStar / 2) / m
  have hT_nonneg : 0 ≤ T := div_nonneg (by linarith) hm_pos.le
  have hshift_le := hshift_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hT_nonneg hT_nonneg
  dsimp only at hshift_le
  rw [mul_zero, sub_zero, hu0] at hshift_le
  have hmT : m * T = uStar / 2 := mul_div_cancel₀ _ hm_pos.ne'
  have huT_lt : u T < uStar / 2 := hu_lt_half T hT_nonneg
  linarith

/-- Stability bifurcation in sigmoidal $\tanh$ networks: unlike $k \ne 1$ threshold power-law
reservoirs where origin stability is invariant across all positive couplings, on
`Matrix.of ![![(1 : ℝ)]]` there exist positive couplings $g_1, g_2 > 0$ such that $0$ is forward
Lyapunov stable at $g_1$ and unstable at $g_2$. -/
theorem exists_tanh_stability_bifurcation :
    ∃ g₁ > 0, ∃ g₂ > 0,
      IsLyapunovStableTanhEq g₁ (Matrix.of ![![(1 : ℝ)]]) 0 ∧
        ¬ IsLyapunovStableTanhEq g₂ (Matrix.of ![![(1 : ℝ)]]) 0 :=
  ⟨1 / 2, by norm_num, 2, by norm_num,
    isLyapunovStableTanhEq_zero_of_lt_one (by norm_num),
    not_isLyapunovStableTanhEq_zero_of_one_lt (by norm_num)⟩

private lemma abs_tanh_sub_tanh_le_abs (a b : ℝ) :
    |Real.tanh a - Real.tanh b| ≤ |a - b| := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact abs_tanh_sub_tanh_le hab
  · simp
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact abs_tanh_sub_tanh_le hba

private lemma lipschitzWith_tanhReservoirVecField (g : ℝ) {N : ℕ}
    (ω : Matrix (Fin N) (Fin N) ℝ) :
    LipschitzWith (1 + ‖g‖₊ * ∑ i : Fin N, ∑ j : Fin N, ‖ω i j‖₊)
      (tanhReservoirVecField g ω) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hK_nonneg :
      (0 : ℝ) ≤ (1 + ‖g‖₊ * ∑ i : Fin N, ∑ j : Fin N, ‖ω i j‖₊ : ℝ≥0) * ‖x - y‖ :=
    mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _)
  refine (pi_norm_le_iff_of_nonneg hK_nonneg).mpr fun i ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, tanhReservoirVecField_apply, tanhReservoirVecField_apply]
  have hsum_sub : ∑ j : Fin N, ω i j * (Real.tanh (x j) - Real.tanh (y j)) =
      (∑ j : Fin N, ω i j * Real.tanh (x j)) - ∑ j : Fin N, ω i j * Real.tanh (y j) := by
    simp_rw [mul_sub]
    exact Finset.sum_sub_distrib _ _
  have hsub : (-x i + g * ∑ j : Fin N, ω i j * Real.tanh (x j)) -
        (-y i + g * ∑ j : Fin N, ω i j * Real.tanh (y j)) =
      -(x i - y i) + g * ∑ j : Fin N, ω i j * (Real.tanh (x j) - Real.tanh (y j)) := by
    rw [hsum_sub]
    ring
  rw [hsub]
  have hxi : |x i - y i| ≤ ‖x - y‖ := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (x - y) i
  have hsum : |∑ j : Fin N, ω i j * (Real.tanh (x j) - Real.tanh (y j))| ≤
      (∑ j : Fin N, |ω i j|) * ‖x - y‖ := by
    calc |∑ j : Fin N, ω i j * (Real.tanh (x j) - Real.tanh (y j))|
      _ ≤ ∑ j : Fin N, |ω i j * (Real.tanh (x j) - Real.tanh (y j))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin N, |ω i j| * |Real.tanh (x j) - Real.tanh (y j)| := by
          simp_rw [abs_mul]
      _ ≤ ∑ j : Fin N, |ω i j| * ‖x - y‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hxj : |Real.tanh (x j) - Real.tanh (y j)| ≤ ‖x - y‖ :=
            (abs_tanh_sub_tanh_le_abs (x j) (y j)).trans
              (by simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (x - y) j)
          exact mul_le_mul_of_nonneg_left hxj (abs_nonneg _)
      _ = (∑ j : Fin N, |ω i j|) * ‖x - y‖ := (Finset.sum_mul ..).symm
  have hrow : ∑ j : Fin N, |ω i j| ≤ ∑ i' : Fin N, ∑ j : Fin N, |ω i' j| :=
    Finset.single_le_sum (f := fun i' ↦ ∑ j : Fin N, |ω i' j|)
      (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
  calc |-(x i - y i) + g * ∑ j : Fin N, ω i j * (Real.tanh (x j) - Real.tanh (y j))|
    _ ≤ |-(x i - y i)| + |g * ∑ j : Fin N, ω i j * (Real.tanh (x j) - Real.tanh (y j))| :=
        abs_add_le _ _
    _ = |x i - y i| + |g| * |∑ j : Fin N, ω i j * (Real.tanh (x j) - Real.tanh (y j))| := by
        rw [abs_neg, abs_mul]
    _ ≤ ‖x - y‖ + |g| * ((∑ j : Fin N, |ω i j|) * ‖x - y‖) := by gcongr
    _ ≤ ‖x - y‖ + |g| * ((∑ i' : Fin N, ∑ j : Fin N, |ω i' j|) * ‖x - y‖) := by gcongr
    _ = (1 + |g| * ∑ i' : Fin N, ∑ j : Fin N, |ω i' j|) * ‖x - y‖ := by ring
    _ = ↑(1 + ‖g‖₊ * ∑ i' : Fin N, ∑ j : Fin N, ‖ω i' j‖₊) * ‖x - y‖ := by
        push_cast
        simp only [Real.norm_eq_abs]

/-- Global existence and uniqueness on $\mathbb{R}$ for the sigmoidal $\tanh$ reservoir ODE
$\dot{\bm{z}} = -\bm{z} + g\,\bm{\omega}\tanh(\bm{z})$ from any initial state $\bm{z}_0$. -/
theorem existsUnique_isTanhReservoirSol (g : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (z₀ : Fin N → ℝ) :
    ∃! z : ℝ → Fin N → ℝ, z 0 = z₀ ∧ IsTanhReservoirSol g ω z := by
  have hlip := lipschitzWith_tanhReservoirVecField g ω
  refine ⟨ODE.globalSolution (tanhReservoirVecField g ω) hlip z₀,
    ⟨ODE.globalSolution_zero _ hlip z₀, ODE.isIntegralCurve_globalSolution _ hlip z₀⟩, ?_⟩
  rintro z ⟨hz0, hz⟩
  rw [← hz0]
  exact ODE.eq_globalSolution _ hlip (isTanhReservoirSol_iff.mp hz)

private lemma tanh_field_neg_of_gt {g uStar : ℝ} (hg : 1 < g) (huStar : 0 < uStar)
    (hzero : -uStar + g * Real.tanh uStar = 0) {u : ℝ} (hu : uStar < u) :
    -u + g * Real.tanh u < 0 := by
  by_contra! hge
  let φ : ℝ → ℝ := fun x ↦ -x + g * Real.tanh x
  have hφ_cont : Continuous φ :=
    continuous_id.neg.add (continuous_const.mul Real.continuous_tanh)
  have hd : ∀ x : ℝ, HasDerivAt φ (-1 + g * (1 / Real.cosh x ^ 2)) x := fun x ↦
    (hasDerivAt_id x).neg.add ((Real.hasDerivAt_tanh x).const_mul g)
  let u₂ : ℝ := max (u + 1) (g + 1)
  have hu_le : u ≤ u₂ := by linarith [le_max_left (u + 1) (g + 1)]
  have hg_pos : 0 < g := zero_lt_one.trans hg
  have hφ_u₂ : φ u₂ < 0 := by
    have htanh : g * Real.tanh u₂ < g * 1 := mul_lt_mul_of_pos_left (Real.tanh_lt_one u₂) hg_pos
    have hu₂_ge : g + 1 ≤ u₂ := le_max_right _ _
    dsimp [φ]
    linarith
  obtain ⟨u₀, hu₀_mem, hu₀_zero⟩ :=
    intermediate_value_Icc' hu_le hφ_cont.continuousOn ⟨hφ_u₂.le, hge⟩
  have huStar_lt : uStar < u₀ := hu.trans_le hu₀_mem.1
  have hφ0 : φ 0 = 0 := by simp [φ]
  obtain ⟨c₁, hc₁_mem, hc₁_deriv⟩ := exists_hasDerivAt_eq_zero huStar hφ_cont.continuousOn
    (hφ0.trans hzero.symm) (fun x _ ↦ hd x)
  obtain ⟨c₂, hc₂_mem, hc₂_deriv⟩ := exists_hasDerivAt_eq_zero huStar_lt hφ_cont.continuousOn
    (hzero.trans hu₀_zero.symm) (fun x _ ↦ hd x)
  have hcosh1 : Real.cosh c₁ ^ 2 = g := by
    have hne : Real.cosh c₁ ^ 2 ≠ 0 := by positivity
    field_simp [hne] at hc₁_deriv
    linarith
  have hcosh2 : Real.cosh c₂ ^ 2 = g := by
    have hne : Real.cosh c₂ ^ 2 ≠ 0 := by positivity
    field_simp [hne] at hc₂_deriv
    linarith
  have hc12 : c₁ < c₂ := hc₁_mem.2.trans hc₂_mem.1
  have hcosh_lt : Real.cosh c₁ < Real.cosh c₂ :=
    Real.cosh_strictMonoOn hc₁_mem.1.le (hc₁_mem.1.le.trans hc12.le) hc12
  have hsq_lt : Real.cosh c₁ ^ 2 < Real.cosh c₂ ^ 2 :=
    sq_lt_sq.mpr (by rwa [abs_of_pos (Real.cosh_pos c₁), abs_of_pos (Real.cosh_pos c₂)])
  linarith

private lemma tanh_fin1_eq_const_of_hit_zero {g c : ℝ} (hc : -c + g * Real.tanh c = 0)
    {u : ℝ → ℝ} (hu : ∀ t, HasDerivAt u (-u t + g * Real.tanh (u t)) t)
    {t₁ : ℝ} (ht₁ : u t₁ = c) (t : ℝ) : u t = c := by
  let φ : ℝ → ℝ := fun x ↦ -x + g * Real.tanh x
  have hshift : ∀ s, HasDerivAt (fun r ↦ u (r + t₁)) (φ (u (s + t₁))) s := fun s ↦ by
    simpa [φ, Function.comp_def] using (hu (s + t₁)).comp s ((hasDerivAt_id s).add_const t₁)
  have hconst : ∀ s, HasDerivAt (fun _ : ℝ ↦ c) (φ c) s := fun s ↦ by
    simpa [φ, hc] using hasDerivAt_const s c
  have h1 := ODE.eq_globalSolution φ (lipschitzWith_tanh_field g) hshift
  have h2 := ODE.eq_globalSolution φ (lipschitzWith_tanh_field g) hconst
  have heq : (fun r ↦ u (r + t₁)) = fun _ ↦ c := by
    rw [h1, h2]
    simp [ht₁]
  simpa using congrFun heq (t - t₁)

private lemma eq_zero_of_hasDerivAt_tendsto {φ u : ℝ → ℝ} {L : ℝ}
    (hφ : Continuous φ) (hu : ∀ t, HasDerivAt u (φ (u t)) t)
    (hL : Filter.Tendsto u Filter.atTop (nhds L)) : φ L = 0 := by
  have hsub : Filter.Tendsto (fun t : ℝ ↦ u (t + 1) - u t) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun t : ℝ ↦ u (t + 1)) Filter.atTop (nhds L) :=
      hL.comp (tendsto_id.atTop_add tendsto_const_nhds)
    simpa only [sub_self] using h1.sub hL
  have hmvt : ∀ t : ℝ, ∃ c ∈ Set.Ioo t (t + 1), φ (u c) = u (t + 1) - u t := by
    intro t
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope u (fun s ↦ φ (u s))
      (lt_add_one t) (fun s _ ↦ (hu s).continuousAt.continuousWithinAt) (fun s _ ↦ hu s)
    refine ⟨c, hc, ?_⟩
    simpa only [add_sub_cancel_left, div_one] using hslope
  choose c hc_mem hc_eq using hmvt
  have hc_atTop : Filter.Tendsto c Filter.atTop Filter.atTop :=
    tendsto_atTop_mono (fun t ↦ (hc_mem t).1.le) tendsto_id
  have hφ_lim : Filter.Tendsto (fun t : ℝ ↦ φ (u (c t))) Filter.atTop (nhds (φ L)) :=
    (hφ.tendsto L).comp (hL.comp hc_atTop)
  have hφ_lim' : Filter.Tendsto (fun t : ℝ ↦ φ (u (c t))) Filter.atTop (nhds 0) := by
    simpa only [hc_eq] using hsub
  exact tendsto_nhds_unique hφ_lim hφ_lim'

/-- Global convergence to the supercritical positive equilibrium for the 1D sigmoidal $\tanh$
network on `Matrix.of ![![(1 : ℝ)]]` when $g > 1$: there exists a strictly positive equilibrium
`zStar` (`0 < zStar 0`) such that every global solution `z` starting from a strictly positive
initial state `z₀` (`0 < z₀ 0`) remains strictly positive for all $t \ge 0$ and converges to
`zStar` as $t \to +\infty$. -/
theorem tendsto_tanhReservoirSol_pos_equilibrium_of_one_lt {g : ℝ} (hg : 1 < g) :
    ∃ zStar : Fin 1 → ℝ,
      0 < zStar 0 ∧
      tanhReservoirVecField g (Matrix.of ![![(1 : ℝ)]]) zStar = 0 ∧
      ∀ z₀ : Fin 1 → ℝ, 0 < z₀ 0 → ∀ z : ℝ → Fin 1 → ℝ,
        z 0 = z₀ → IsTanhReservoirSol g (Matrix.of ![![(1 : ℝ)]]) z →
          (∀ t ≥ 0, 0 < z t 0) ∧ Filter.Tendsto z Filter.atTop (nhds zStar) := by
  obtain ⟨zStar, huStar, hvec0⟩ := exists_pos_tanhReservoirVecField_eq_zero_of_one_lt hg
  refine ⟨zStar, huStar, hvec0, fun z₀ hz₀ z hz0 hz_sol ↦ ?_⟩
  let u : ℝ → ℝ := fun t ↦ z t 0
  let uStar : ℝ := zStar 0
  let φ : ℝ → ℝ := fun x ↦ -x + g * Real.tanh x
  have hu_deriv : ∀ t, HasDerivAt u (φ (u t)) t := by
    intro t
    have hdt := (hasDerivAt_pi.mp ((isTanhReservoirSol_iff.mp hz_sol) t)) 0
    simpa [u, φ, tanhReservoirVecField_apply, Fin.sum_univ_one] using hdt
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun t ↦ (hu_deriv t).continuousAt
  have hφ_cont : Continuous φ :=
    continuous_id.neg.add (continuous_const.mul Real.continuous_tanh)
  have hzero : φ uStar = 0 := by
    simpa [uStar, φ, tanhReservoirVecField_apply, Fin.sum_univ_one] using congrFun hvec0 0
  have hzero0 : φ 0 = 0 := by simp [φ]
  have hu0 : u 0 = z₀ 0 := congrFun hz0 0
  have hu0_pos : 0 < u 0 := hu0.symm ▸ hz₀
  have to_pi_tendsto : Filter.Tendsto u Filter.atTop (nhds uStar) →
      Filter.Tendsto z Filter.atTop (nhds zStar) := by
    intro hu_lim
    rw [tendsto_pi_nhds]
    intro i
    rw [Subsingleton.elim i 0]
    exact hu_lim
  rcases lt_trichotomy (u 0) uStar with hlt | heq | hgt
  · have hu_mem : ∀ t ≥ 0, u t ∈ Set.Ioo 0 uStar := by
      intro t ht
      constructor
      · by_contra! hle
        obtain ⟨t₁, _, ht₁⟩ :=
          intermediate_value_Icc' ht hu_cont.continuousOn ⟨hle, hu0_pos.le⟩
        have h0 := tanh_fin1_eq_const_of_hit_zero hzero0 hu_deriv ht₁ 0
        linarith
      · by_contra! hge
        obtain ⟨t₁, _, ht₁⟩ :=
          intermediate_value_Icc ht hu_cont.continuousOn ⟨hlt.le, hge⟩
        have h0 := tanh_fin1_eq_const_of_hit_zero hzero hu_deriv ht₁ 0
        linarith
    have hu_mono : MonotoneOn u (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hu_cont.continuousOn
        (fun s _ ↦ (hu_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
      rw [(hu_deriv s).deriv]
      exact (tanh_field_pos_of_mem_Ioo hg hzero (hu_mem s (interior_subset hs))).le
    let v : ℝ → ℝ := fun t ↦ u (max t 0)
    have hv_mono : Monotone v := fun a b hab ↦
      hu_mono (le_max_right a 0) (le_max_right b 0) (max_le_max_right 0 hab)
    have hv_bdd : BddAbove (Set.range v) := by
      refine ⟨uStar, ?_⟩
      rintro _ ⟨t, rfl⟩
      exact (hu_mem (max t 0) (le_max_right t 0)).2.le
    let L : ℝ := ⨆ t, v t
    have hu_tendsto : Filter.Tendsto u Filter.atTop (nhds L) := by
      refine (tendsto_atTop_ciSup hv_mono hv_bdd).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      simp [v, max_eq_left ht]
    have hL_ge : u 0 ≤ L := by
      have h0 : v 0 ≤ L := le_ciSup hv_bdd 0
      simpa [v] using h0
    have hL_le : L ≤ uStar := ciSup_le fun t ↦ (hu_mem (max t 0) (le_max_right t 0)).2.le
    have hφL : φ L = 0 := eq_zero_of_hasDerivAt_tendsto hφ_cont hu_deriv hu_tendsto
    have hL_eq : L = uStar := by
      rcases hL_le.eq_or_lt with hEq | hL_lt
      · exact hEq
      · exfalso
        have hpos := tanh_field_pos_of_mem_Ioo hg hzero ⟨hu0_pos.trans_le hL_ge, hL_lt⟩
        linarith
    exact ⟨fun t ht ↦ (hu_mem t ht).1, to_pi_tendsto (hL_eq ▸ hu_tendsto)⟩
  · have hu_eq : ∀ t, u t = uStar := tanh_fin1_eq_const_of_hit_zero hzero hu_deriv heq
    refine ⟨fun t _ ↦ by simpa [u, hu_eq t] using huStar, to_pi_tendsto ?_⟩
    have hfun : u = fun _ ↦ uStar := funext hu_eq
    rw [hfun]
    exact tendsto_const_nhds
  · have hu_gt : ∀ t ≥ 0, uStar < u t := by
      intro t ht
      by_contra! hle
      obtain ⟨t₁, _, ht₁⟩ :=
        intermediate_value_Icc' ht hu_cont.continuousOn ⟨hle, hgt.le⟩
      have h0 := tanh_fin1_eq_const_of_hit_zero hzero hu_deriv ht₁ 0
      linarith
    have hu_anti : AntitoneOn u (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hu_cont.continuousOn
        (fun s _ ↦ (hu_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
      rw [(hu_deriv s).deriv]
      exact (tanh_field_neg_of_gt hg huStar hzero (hu_gt s (interior_subset hs))).le
    let v : ℝ → ℝ := fun t ↦ u (max t 0)
    have hv_anti : Antitone v := fun a b hab ↦
      hu_anti (le_max_right a 0) (le_max_right b 0) (max_le_max_right 0 hab)
    have hv_bdd : BddBelow (Set.range v) := by
      refine ⟨uStar, ?_⟩
      rintro _ ⟨t, rfl⟩
      exact (hu_gt (max t 0) (le_max_right t 0)).le
    let L : ℝ := ⨅ t, v t
    have hu_tendsto : Filter.Tendsto u Filter.atTop (nhds L) := by
      refine (tendsto_atTop_ciInf hv_anti hv_bdd).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      simp [v, max_eq_left ht]
    have hL_ge : uStar ≤ L := le_ciInf fun t ↦ (hu_gt (max t 0) (le_max_right t 0)).le
    have hφL : φ L = 0 := eq_zero_of_hasDerivAt_tendsto hφ_cont hu_deriv hu_tendsto
    have hL_eq : L = uStar := by
      rcases hL_ge.eq_or_lt with hEq | hL_gt
      · exact hEq.symm
      · exfalso
        have hneg := tanh_field_neg_of_gt hg huStar hzero hL_gt
        linarith
    exact ⟨fun t ht ↦ huStar.trans (hu_gt t ht), to_pi_tendsto (hL_eq ▸ hu_tendsto)⟩

end Papers.arxiv_2512_01006
