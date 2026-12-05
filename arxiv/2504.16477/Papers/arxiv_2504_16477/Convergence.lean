module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apostolos I. Rikos, Wei Jiang, Themistoklis
   Charalambous, Karl H. Johansson, "Distributed Optimization with Efficient Communication,
   Event-Triggered Solution Enhancement, and Operation Stopping", arXiv:2504.16477 (v1),
   https://arxiv.org/abs/2504.16477. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16477.Algorithms

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Convergence Analysis, Sensor Localization, and Dimensional Repairs

Formalizes Lemma 1 (`lemma_uk_phik`), Theorem 1 (`theorem_convergence_stronglyConvex`), and
Theorem 2 (`theorem_convergence_stronglyConvex_2`) for Algorithms 1 and 3 from
`arXiv:2504.16477v1`, together with the distributed target localization objective of §VII, a joint
non-vacuity witness for all standing assumptions, and formal counterexamples and sharp
`√p`-scaled repairs for the `k = 0` initial-disagreement and `p ≥ 5` high-dimensional gaps.

## Main declarations

- `Papers.arxiv_2504_16477.alg1Exec_x_sub_zHat_le`, `alg1Exec_xHat_sub_zHat_le`,
  `alg1Exec_x_sub_xHat_le`
- `Papers.arxiv_2504_16477.mu_le_L_of_local`, `alg1_linear_convergence_step`,
  `alg1_linear_convergence_unrolled`, `alg1_asymptotic_neighborhood`
- `Papers.arxiv_2504_16477.Alg3Exec.terminated_mono`, `alg3_linear_convergence_step`
- `Papers.arxiv_2504_16477.sensorLocalizationCost`, `sensorLocalizationGrad`,
  `sensorLocalization_localSmoothStronglyConvex`, `sensorLocalization_globalMinimizer`,
  `alg1_joint_nonvacuity_witness`
- `Papers.arxiv_2504_16477.theorem1_k_zero_counterexample`, `CoordAlg1Exec`,
  `lemma1_high_dim_counterexample`, `theorem1_high_dim_counterexample`,
  `lemma1_high_dim_repair`, `theorem1_high_dim_repair`

## Source correspondence

- `main.tex` (`arXiv:2504.16477v1`):
  - Lemma `\ref{lemma_uk_phik}` (`main.tex:1009-1028`) and `\eqref{x_hatz}` (`main.tex:1006`):
    `alg1Exec_x_sub_zHat_le`, `alg1Exec_xHat_sub_zHat_le`, `alg1Exec_x_sub_xHat_le`.
  - Theorem `\ref{theorem_convergence_stronglyConvex}` (`main.tex:1048-1063, 1640-1756`):
    `alg1_linear_convergence_step`, `alg1_linear_convergence_unrolled`,
    `alg1_asymptotic_neighborhood`.
  - Theorem `\ref{theorem_convergence_stronglyConvex_2}` (`main.tex:1145-1160`):
    `Alg3Exec.terminated_mono`, `alg3_linear_convergence_step`.
  - Target localization §VII (`main.tex:1348-1378`): `sensorLocalizationCost`,
    `sensorLocalizationGrad`, `sensorLocalization_localSmoothStronglyConvex`,
    `sensorLocalization_globalMinimizer`.
-/

public section

namespace Papers.arxiv_2504_16477

open Finset Filter

/-! ### Core Quantized-Averaging and Contraction Helpers -/

section Helpers

private lemma consensus_avg_sub_gradAvg_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} (hG : G.IsStronglyConnected) {D : ℕ} (hD : 0 < D) (hDiam : G.diam ≤ D)
    {α Δ : ℝ} (hΔ : 0 < Δ) {g : V → ℝ → ℝ} {xNode xOut : V → ℝ}
    (hout : QuantizedConsensusOutputs G D Δ
      (fun i ↦ symMidRiseQuant Δ (alg1GradStep α g xNode i) / Δ) xOut)
    (i : V) :
    |xOut i - (1 / (Fintype.card V : ℝ)) * ∑ u : V, alg1GradStep α g xNode u| ≤ 2 * Δ := by
  rw [QuantizedConsensusOutputs_def] at hout
  obtain ⟨r, rfl⟩ := hout
  have havg := r.avg_sub_out_bounds hG hD hDiam hΔ (fun u ↦ alg1GradStep α g xNode u) i
  have h1 : |r.out i - (1 / (Fintype.card V : ℝ)) *
      ∑ u : V, symMidRiseQuant Δ (alg1GradStep α g xNode u)| ≤ Δ := by
    rw [abs_sub_comm]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have h2 : |(1 / (Fintype.card V : ℝ)) *
      ∑ u : V, symMidRiseQuant Δ (alg1GradStep α g xNode u) -
      (1 / (Fintype.card V : ℝ)) * ∑ u : V, alg1GradStep α g xNode u| ≤ Δ / 2 := by
    have hdiff : (1 / (Fintype.card V : ℝ)) *
        ∑ u : V, symMidRiseQuant Δ (alg1GradStep α g xNode u) -
        (1 / (Fintype.card V : ℝ)) * ∑ u : V, alg1GradStep α g xNode u =
        (1 / (Fintype.card V : ℝ)) *
          ∑ u : V, (symMidRiseQuant Δ (alg1GradStep α g xNode u) -
            alg1GradStep α g xNode u) := by
      rw [← mul_sub, Finset.sum_sub_distrib]
    rw [hdiff, abs_mul, abs_of_pos (one_div_pos.mpr hn)]
    have hsum : |∑ u : V, (symMidRiseQuant Δ (alg1GradStep α g xNode u) -
        alg1GradStep α g xNode u)| ≤ (Fintype.card V : ℝ) * (Δ / 2) := by
      calc |∑ u : V, (symMidRiseQuant Δ (alg1GradStep α g xNode u) -
              alg1GradStep α g xNode u)|
          ≤ ∑ u : V, |symMidRiseQuant Δ (alg1GradStep α g xNode u) -
              alg1GradStep α g xNode u| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _u : V, (Δ / 2) := Finset.sum_le_sum fun u _ ↦ by
            rw [abs_sub_comm]; exact abs_sub_symMidRiseQuant_le hΔ _
        _ = (Fintype.card V : ℝ) * (Δ / 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc (1 / (Fintype.card V : ℝ)) * |∑ u : V, _|
        ≤ (1 / (Fintype.card V : ℝ)) * ((Fintype.card V : ℝ) * (Δ / 2)) :=
          mul_le_mul_of_nonneg_left hsum (one_div_pos.mpr hn).le
      _ = Δ / 2 := by field_simp [hn.ne']
  have htri := abs_add_le
    (r.out i - (1 / (Fintype.card V : ℝ)) * ∑ u : V, symMidRiseQuant Δ (alg1GradStep α g xNode u))
    ((1 / (Fintype.card V : ℝ)) * ∑ u : V, symMidRiseQuant Δ (alg1GradStep α g xNode u) -
      (1 / (Fintype.card V : ℝ)) * ∑ u : V, alg1GradStep α g xNode u)
  rw [sub_add_sub_cancel] at htri
  linarith

/-- For any `μ`-strongly convex and `L`-smooth function on a nontrivial real inner product space,
`μ ≤ L`. -/
theorem mu_le_L_of_local {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    {μ L : ℝ} {f : E → ℝ} {g : E → E} (hf : IsLocalSmoothStronglyConvex μ L f g) : μ ≤ L :=
  hf.strongConvexOn.le_of_hasLipschitzGrad hf.hasLipschitzGrad

private lemma global_mu_L_bounds {V : Type*} [Fintype V] [Nonempty V] {μ_i L_i : V → ℝ}
    {f g : V → ℝ → ℝ} (hf : ∀ i : V, IsLocalSmoothStronglyConvex (μ_i i) (L_i i) (f i) (g i)) :
    let μ := Finset.univ.inf' Finset.univ_nonempty μ_i
    let L := ∑ i : V, L_i i
    0 < μ ∧ 0 < L ∧ μ ≤ L ∧ IsLocalSmoothStronglyConvex μ L (globalCost f) (globalGrad g) := by
  intro μ L
  have hμ_pos : 0 < μ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ (hf i).pos_mu
  have hL_pos : 0 < L := Finset.sum_pos (fun i _ ↦ (hf i).pos_L) Finset.univ_nonempty
  have i₀ : V := Classical.arbitrary V
  have hμ_le_L : μ ≤ L :=
    (Finset.inf'_le μ_i (Finset.mem_univ i₀)).trans
      ((mu_le_L_of_local (hf i₀)).trans
        (Finset.single_le_sum (fun j _ ↦ (hf j).pos_L.le) (Finset.mem_univ i₀)))
  have hsc := globalCost_strongConvexOn_min (fun i ↦ (hf i).pos_mu) fun i ↦ (hf i).strongConvexOn
  have hlg := globalCost_hasLipschitzGrad fun i ↦ (hf i).hasLipschitzGrad
  exact ⟨hμ_pos, hL_pos, hμ_le_L, isLocalSmoothStronglyConvex_iff.mpr ⟨hμ_pos, hL_pos, hsc, hlg⟩⟩

private lemma theta_bounds {n α μ L : ℝ} (hn : 0 < n) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hα0 : 0 < α) (hα : α ≤ 2 * n / (μ + L)) :
    0 ≤ 1 - α * μ / n ∧ 1 - α * μ / n < 1 := by
  have hμL_pos : 0 < μ + L := by linarith
  have hstep : α * μ / n ≤ 1 := by
    have h1 : α * μ / n ≤ (2 * n / (μ + L)) * μ / n :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hα hμ.le) hn.le
    have h2 : (2 * n / (μ + L)) * μ / n = 2 * μ / (μ + L) := by field_simp [hn.ne']
    have h3 : 2 * μ / (μ + L) ≤ 1 := (div_le_one hμL_pos).mpr (by linarith)
    linarith
  exact ⟨by linarith, by linarith [div_pos (mul_pos hα0 hμ) hn]⟩

private lemma consensus_avg_step_contraction {V : Type*} [Fintype V] [Nonempty V]
    {α : ℝ} {μ_i L_i : V → ℝ} {f g : V → ℝ → ℝ}
    (hf : ∀ i : V, IsLocalSmoothStronglyConvex (μ_i i) (L_i i) (f i) (g i))
    {xStar : ℝ} (hmin : IsMinOn (globalCost f) Set.univ xStar) (hα0 : 0 ≤ α)
    (hα : α ≤ 2 * (Fintype.card V : ℝ) /
      (Finset.univ.inf' Finset.univ_nonempty μ_i + ∑ i : V, L_i i))
    {xBar xNext q : ℝ}
    (hxNext : |xNext - (1 / (Fintype.card V : ℝ)) *
        ∑ i : V, alg1GradStep α g (fun _ ↦ xBar) i| ≤ q) :
    |xNext - xStar| ≤
      (1 - α * Finset.univ.inf' Finset.univ_nonempty μ_i / (Fintype.card V : ℝ)) *
        |xBar - xStar| + q := by
  let μ := Finset.univ.inf' Finset.univ_nonempty μ_i
  let L := ∑ i : V, L_i i
  let n : ℝ := Fintype.card V
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨_, _, _, hF⟩ := global_mu_L_bounds hf
  have hgrad0 : globalGrad g xStar = 0 := globalGrad_eq_zero_of_isMin hf hmin
  have hαHat : α / n ≤ 2 / (μ + L) := by
    rw [div_le_div_iff₀ hn (by linarith [hF.pos_mu, hF.pos_L])]
    have := (le_div_iff₀ (by linarith [hF.pos_mu, hF.pos_L])).mp hα
    nlinarith
  have hcontr := gradStep_contraction hF (div_nonneg hα0 hn.le) hαHat xBar xStar
  simp only [hgrad0, sub_zero, smul_eq_mul, Real.norm_eq_abs] at hcontr
  have hzAvg : (1 / n) * ∑ i : V, alg1GradStep α g (fun _ ↦ xBar) i =
      xBar - (α / n) * globalGrad g xBar := by
    simp only [alg1GradStep_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.mul_sum, globalGrad_apply]
    dsimp only [n]
    field_simp [hn.ne']
  rw [hzAvg] at hxNext
  have hsplit : xNext - xStar =
      (xNext - (xBar - (α / n) * globalGrad g xBar)) +
        (xBar - xStar - (α / n) * globalGrad g xBar) := by ring
  have hmul_eq : μ * (α / n) = α * μ / n := by ring
  rw [hmul_eq] at hcontr
  calc |xNext - xStar|
      ≤ |xNext - (xBar - (α / n) * globalGrad g xBar)| +
          |xBar - xStar - (α / n) * globalGrad g xBar| := by rw [hsplit]; exact abs_add_le _ _
    _ ≤ q + (1 - α * μ / n) * |xBar - xStar| := add_le_add hxNext hcontr
    _ = (1 - α * μ / n) * |xBar - xStar| + q := add_comm _ _

private lemma unroll_linear_ineq {u : ℕ → ℝ} {ϑ C : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1)
    (hstep : ∀ k : ℕ, 1 ≤ k → u (k + 1) ≤ ϑ * u k + C) (m : ℕ) :
    u (m + 1) ≤ ϑ ^ m * u 1 + (1 - ϑ ^ m) / (1 - ϑ) * C := by
  have h1ϑ : 1 - ϑ ≠ 0 := by linarith
  induction m with
  | zero => simp
  | succ m ih =>
    have hm := hstep (m + 1) (by omega)
    have hmul := mul_le_mul_of_nonneg_left ih hϑ0
    have halg : ϑ * (ϑ ^ m * u 1 + (1 - ϑ ^ m) / (1 - ϑ) * C) + C =
        ϑ ^ (m + 1) * u 1 + (1 - ϑ ^ (m + 1)) / (1 - ϑ) * C := by
      field_simp [h1ϑ]; ring
    linarith

end Helpers

/-! ### Lemma 1 (`lemma_uk_phik`) -/

section Lemma1

/-- Equation `\eqref{x_hatz}` (`main.tex:1006`): for `k ≥ 1`, every node iterate `e.x k i` lies
within `2 * Δ` of the gradient-step network average `e.zHat k`. -/
theorem alg1Exec_x_sub_zHat_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} (hG : G.IsStronglyConnected) {D : ℕ} (hD : 0 < D) (hDiam : G.diam ≤ D)
    {α Δ : ℝ} (hΔ : 0 < Δ) {g : V → ℝ → ℝ} {x₀ : V → ℝ}
    (e : Alg1Exec G D α Δ g x₀) {k : ℕ} (hk : 1 ≤ k) (i : V) :
    |e.x k i - e.zHat k| ≤ 2 * Δ := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Alg1Exec.zHat_apply]
  simp_rw [e.z_succ]
  exact consensus_avg_sub_gradAvg_le hG hD hDiam hΔ (e.step_valid m) i

/-- **Lemma 1 (`lemma_uk_phik`, eq. `\eqref{uk_hatuk}`, `main.tex:1009-1012`)**: for `k ≥ 1`,
`|e.xHat k - e.zHat k| ≤ 2 * Δ`. -/
theorem alg1Exec_xHat_sub_zHat_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} (hG : G.IsStronglyConnected) {D : ℕ} (hD : 0 < D) (hDiam : G.diam ≤ D)
    {α Δ : ℝ} (hΔ : 0 < Δ) {g : V → ℝ → ℝ} {x₀ : V → ℝ}
    (e : Alg1Exec G D α Δ g x₀) {k : ℕ} (hk : 1 ≤ k) :
    |e.xHat k - e.zHat k| ≤ 2 * Δ := by
  let i₀ : V := Classical.arbitrary V
  rw [← e.x_eq_xHat_of_pos hG hD hDiam hk i₀]
  exact alg1Exec_x_sub_zHat_le hG hD hDiam hΔ e hk i₀

/-- **Lemma 1 (`lemma_uk_phik`, eq. `\eqref{phik}`, `main.tex:1009-1014`)**: for `k ≥ 1`,
`|e.x k i - e.xHat k| ≤ 4 * Δ`. -/
theorem alg1Exec_x_sub_xHat_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} (hG : G.IsStronglyConnected) {D : ℕ} (hD : 0 < D) (hDiam : G.diam ≤ D)
    {α Δ : ℝ} (hΔ : 0 < Δ) {g : V → ℝ → ℝ} {x₀ : V → ℝ}
    (e : Alg1Exec G D α Δ g x₀) {k : ℕ} (hk : 1 ≤ k) (i : V) :
    |e.x k i - e.xHat k| ≤ 4 * Δ := by
  rw [e.x_eq_xHat_of_pos hG hD hDiam hk i, sub_self, abs_zero]
  positivity

end Lemma1

/-! ### Theorem 1: Linear Convergence of Algorithm 1 (`theorem_convergence_stronglyConvex`) -/

section Theorem1

private lemma alg1_tight_step {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} (hG : G.IsStronglyConnected) {D : ℕ} (hD : 0 < D) (hDiam : G.diam ≤ D)
    {α Δ : ℝ} (hΔ : 0 < Δ) {μ_i L_i : V → ℝ} {f g : V → ℝ → ℝ}
    (hf : ∀ i : V, IsLocalSmoothStronglyConvex (μ_i i) (L_i i) (f i) (g i))
    {x₀ : V → ℝ} (e : Alg1Exec G D α Δ g x₀) {xStar : ℝ}
    (hmin : IsMinOn (globalCost f) Set.univ xStar) (hα0 : 0 ≤ α)
    (hα : α ≤ 2 * (Fintype.card V : ℝ) /
      (Finset.univ.inf' Finset.univ_nonempty μ_i + ∑ i : V, L_i i))
    {k : ℕ} (hk : 1 ≤ k) :
    |e.xHat (k + 1) - xStar| ≤
      (1 - α * Finset.univ.inf' Finset.univ_nonempty μ_i / (Fintype.card V : ℝ)) *
        |e.xHat k - xStar| + 2 * Δ := by
  have hx_eq : ∀ i : V, e.x k i = e.xHat k := fun i ↦ e.x_eq_xHat_of_pos hG hD hDiam hk i
  have hquant : |e.xHat (k + 1) - (1 / (Fintype.card V : ℝ)) *
      ∑ i : V, alg1GradStep α g (fun _ ↦ e.xHat k) i| ≤ 2 * Δ := by
    have h1 := alg1Exec_xHat_sub_zHat_le hG hD hDiam hΔ e (by omega : 1 ≤ k + 1)
    rw [Alg1Exec.zHat_apply] at h1
    simp_rw [e.z_succ, alg1GradStep_apply, hx_eq] at h1 ⊢
    exact h1
  exact consensus_avg_step_contraction hf hmin hα0 hα hquant

/-- **Theorem 1 (single-step contraction, `theorem_convergence_stronglyConvex`,
`main.tex:1048-1063`)**: for `k ≥ 1`,
`|e.xHat (k + 1) - xStar| ≤ (1 - α * μ / n) * |e.xHat k - xStar| + (4 * α * L / n + 2) * Δ`. -/
theorem alg1_linear_convergence_step {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} (hG : G.IsStronglyConnected) {D : ℕ} (hD : 0 < D) (hDiam : G.diam ≤ D)
    {α Δ : ℝ} (hΔ : 0 < Δ) {μ_i L_i : V → ℝ} {f g : V → ℝ → ℝ}
    (hf : ∀ i : V, IsLocalSmoothStronglyConvex (μ_i i) (L_i i) (f i) (g i))
    {x₀ : V → ℝ} (e : Alg1Exec G D α Δ g x₀) {xStar : ℝ}
    (hmin : IsMinOn (globalCost f) Set.univ xStar) (hα0 : 0 < α)
    (hα : α ≤ 2 * (Fintype.card V : ℝ) /
      (Finset.univ.inf' Finset.univ_nonempty μ_i + ∑ i : V, L_i i))
    {k : ℕ} (hk : 1 ≤ k) :
    |e.xHat (k + 1) - xStar| ≤
      (1 - α * Finset.univ.inf' Finset.univ_nonempty μ_i / (Fintype.card V : ℝ)) *
        |e.xHat k - xStar| +
        (4 * α * (∑ i : V, L_i i) / (Fintype.card V : ℝ) + 2) * Δ := by
  have htight := alg1_tight_step hG hD hDiam hΔ hf e hmin hα0.le hα hk
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hL : 0 < ∑ i : V, L_i i := (global_mu_L_bounds hf).2.1
  have hslack : 0 ≤ 4 * α * (∑ i : V, L_i i) / (Fintype.card V : ℝ) * Δ := by positivity
  linarith

/-- **Theorem 1 (unrolled geometric bound from `k = 1`, `main.tex:1742`)**: for `ϑ = 1 - α μ / n`
satisfying `0 ≤ ϑ < 1` and all `m : ℕ`,
`|e.xHat (m + 1) - xStar| ≤ ϑ ^ m * |e.xHat 1 - xStar| + (1 - ϑ ^ m) / (1 - ϑ) * O(Δ)`. -/
theorem alg1_linear_convergence_unrolled {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} (hG : G.IsStronglyConnected) {D : ℕ} (hD : 0 < D) (hDiam : G.diam ≤ D)
    {α Δ : ℝ} (hΔ : 0 < Δ) {μ_i L_i : V → ℝ} {f g : V → ℝ → ℝ}
    (hf : ∀ i : V, IsLocalSmoothStronglyConvex (μ_i i) (L_i i) (f i) (g i))
    {x₀ : V → ℝ} (e : Alg1Exec G D α Δ g x₀) {xStar : ℝ}
    (hmin : IsMinOn (globalCost f) Set.univ xStar) (hα0 : 0 < α)
    (hα : α ≤ 2 * (Fintype.card V : ℝ) /
      (Finset.univ.inf' Finset.univ_nonempty μ_i + ∑ i : V, L_i i))
    (m : ℕ) :
    let ϑ := 1 - α * Finset.univ.inf' Finset.univ_nonempty μ_i / (Fintype.card V : ℝ)
    0 ≤ ϑ ∧ ϑ < 1 ∧
      |e.xHat (m + 1) - xStar| ≤
        ϑ ^ m * |e.xHat 1 - xStar| +
          (1 - ϑ ^ m) / (1 - ϑ) *
            ((4 * α * (∑ i : V, L_i i) / (Fintype.card V : ℝ) + 2) * Δ) := by
  intro ϑ
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨hμ, _, hμL, _⟩ := global_mu_L_bounds hf
  obtain ⟨hϑ0, hϑ1⟩ := theta_bounds hn hμ hμL hα0 hα
  have hrec := unroll_linear_ineq (u := fun k ↦ |e.xHat k - xStar|) hϑ0 hϑ1
    (fun k hk ↦ alg1_linear_convergence_step hG hD hDiam hΔ hf e hmin hα0 hα hk) m
  exact ⟨hϑ0, hϑ1, hrec⟩

/-- **Theorem 1 (strict asymptotic neighborhood, `main.tex:1754`)**: eventually `e.xHat k` lies
strictly inside `(n / (α * μ)) * ((4 * α * L / n + 2) * Δ)` of `xStar`. -/
theorem alg1_asymptotic_neighborhood {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} (hG : G.IsStronglyConnected) {D : ℕ} (hD : 0 < D) (hDiam : G.diam ≤ D)
    {α Δ : ℝ} (hΔ : 0 < Δ) {μ_i L_i : V → ℝ} {f g : V → ℝ → ℝ}
    (hf : ∀ i : V, IsLocalSmoothStronglyConvex (μ_i i) (L_i i) (f i) (g i))
    {x₀ : V → ℝ} (e : Alg1Exec G D α Δ g x₀) {xStar : ℝ}
    (hmin : IsMinOn (globalCost f) Set.univ xStar) (hα0 : 0 < α)
    (hα : α ≤ 2 * (Fintype.card V : ℝ) /
      (Finset.univ.inf' Finset.univ_nonempty μ_i + ∑ i : V, L_i i)) :
    ∃ K : ℕ, ∀ k ≥ K,
      |e.xHat k - xStar| <
        ((Fintype.card V : ℝ) / (α * Finset.univ.inf' Finset.univ_nonempty μ_i)) *
          ((4 * α * (∑ i : V, L_i i) / (Fintype.card V : ℝ) + 2) * Δ) := by
  let μ := Finset.univ.inf' Finset.univ_nonempty μ_i
  let L := ∑ i : V, L_i i
  let n : ℝ := Fintype.card V
  let ϑ := 1 - α * μ / n
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨hμ, hL, hμL, _⟩ := global_mu_L_bounds hf
  obtain ⟨hϑ0, hϑ1⟩ := theta_bounds hn hμ hμL hα0 hα
  have h1ϑ : 0 < 1 - ϑ := by linarith
  have hslack_pos : 0 < 4 * L / μ * Δ := by positivity
  have htend : Tendsto (fun m : ℕ ↦ ϑ ^ m * |e.xHat 1 - xStar|) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hϑ0 hϑ1).mul_const |e.xHat 1 - xStar|
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hslack_pos))
  refine ⟨M + 1, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hunroll := unroll_linear_ineq (u := fun j ↦ |e.xHat j - xStar|) hϑ0 hϑ1
    (fun j hj ↦ alg1_tight_step hG hD hDiam hΔ hf e hmin hα0.le hα hj) m
  have hgeom : (1 - ϑ ^ m) / (1 - ϑ) * (2 * Δ) ≤ n / (α * μ) * (2 * Δ) := by
    have hpow0 : 0 ≤ ϑ ^ m := pow_nonneg hϑ0 m
    have hinv : (1 - ϑ ^ m) / (1 - ϑ) ≤ 1 / (1 - ϑ) :=
      div_le_div_of_nonneg_right (by linarith) h1ϑ.le
    have h1eq : 1 / (1 - ϑ) = n / (α * μ) := by
      have h1ϑ_eq : 1 - ϑ = α * μ / n := by dsimp only [ϑ]; ring
      rw [h1ϑ_eq, one_div_div]
    rw [h1eq] at hinv
    exact mul_le_mul_of_nonneg_right hinv (by positivity)
  have hm_lt := hM m (by omega)
  have hid : 4 * L / μ * Δ + n / (α * μ) * (2 * Δ) =
      n / (α * μ) * ((4 * α * L / n + 2) * Δ) := by
    field_simp [hn.ne', hα0.ne', hμ.ne']
  dsimp only [ϑ] at hunroll hgeom
  linarith

end Theorem1

/-! ### Theorem 2: Linear Convergence of Algorithm 3 (`theorem_convergence_stronglyConvex_2`) -/

section Theorem2

/-- Once Algorithm 3 terminates, all subsequent steps remain terminated. -/
theorem Alg3Exec.terminated_mono {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {D : ℕ} {α Δ₀ : ℝ} {f g : V → ℝ → ℝ} {εs1 εs2 : ℝ} {cr : ℕ}
    {x₀ : V → ℝ} (e : Alg3Exec G D α Δ₀ f g εs1 εs2 cr x₀)
    {k : ℕ} (hterm : (e.state k).terminated = true) :
    (e.state (k + 1)).terminated = true := by
  have hstep := e.step_valid k
  rw [Alg3Step_iff_of_terminated hterm] at hstep
  rw [hstep, hterm]

/-- **Theorem 2 (`theorem_convergence_stronglyConvex_2`, `main.tex:1145-1160`)**: at any active
step `k ≥ 1` of Algorithm 3 (`(e.state k).terminated = false`),
`|e.xHat (k + 1) - xStar| ≤ (1 - α * μ / n) * |e.xHat k - xStar| + (4 * α * L / n + 2) * e.Δ k`. -/
theorem alg3_linear_convergence_step {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} (hG : G.IsStronglyConnected) {D : ℕ} (hD : 0 < D) (hDiam : G.diam ≤ D)
    {α Δ₀ : ℝ} (hΔ₀ : 0 < Δ₀) {μ_i L_i : V → ℝ} {f g : V → ℝ → ℝ}
    (hf : ∀ i : V, IsLocalSmoothStronglyConvex (μ_i i) (L_i i) (f i) (g i))
    {εs1 εs2 : ℝ} {cr : ℕ} (hcr : 0 < cr) {x₀ : V → ℝ}
    (e : Alg3Exec G D α Δ₀ f g εs1 εs2 cr x₀) {xStar : ℝ}
    (hmin : IsMinOn (globalCost f) Set.univ xStar) (hα0 : 0 < α)
    (hα : α ≤ 2 * (Fintype.card V : ℝ) /
      (Finset.univ.inf' Finset.univ_nonempty μ_i + ∑ i : V, L_i i))
    {k : ℕ} (hk : 1 ≤ k) (hact : (e.state k).terminated = false) :
    |e.xHat (k + 1) - xStar| ≤
      (1 - α * Finset.univ.inf' Finset.univ_nonempty μ_i / (Fintype.card V : ℝ)) *
        |e.xHat k - xStar| +
        (4 * α * (∑ i : V, L_i i) / (Fintype.card V : ℝ) + 2) * e.Δ k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hact_m : (e.state m).terminated = false := by
    by_contra hnot
    have hsucc := e.terminated_mono (Bool.eq_true_of_not_eq_false hnot)
    rw [hsucc] at hact
    cases hact
  have hx_eq : ∀ i : V, e.x (m + 1) i = e.xHat (m + 1) :=
    fun i ↦ e.x_eq_xHat_of_pos hG hD hDiam hk hact_m i
  have hstep := e.step_valid (m + 1)
  rw [Alg3Step_iff_of_not_terminated hact] at hstep
  rcases hstep with ⟨xNext, hout, hbr⟩
  have hx_fn : (e.state (m + 1)).x = e.x (m + 1) := funext fun i ↦ (e.x_apply (m + 1) i).symm
  rw [← Alg3Exec.Δ_apply, hx_fn] at hout
  have hxNext_eq : (fun i : V ↦ e.x (m + 1 + 1) i) = xNext := by
    funext i
    rw [Alg3Exec.x_apply]
    split_ifs at hbr <;> rw [hbr]
  have hΔk : 0 < e.Δ (m + 1) := e.Δ_pos hΔ₀ hcr (m + 1)
  have hi0 : V := Classical.arbitrary V
  have hbound : |e.xHat (m + 1 + 1) - (1 / (Fintype.card V : ℝ)) *
      ∑ i : V, alg1GradStep α g (fun _ ↦ e.xHat (m + 1)) i| ≤ 2 * e.Δ (m + 1) := by
    have hq := consensus_avg_sub_gradAvg_le hG hD hDiam hΔk hout hi0
    have hconst : ∀ j : V, xNext j = xNext hi0 := by
      obtain ⟨r, hr⟩ := (QuantizedConsensusOutputs_def _ _ _ _ _).mp hout
      intro j; rw [hr]; exact r.out_eq hG hD hDiam j hi0
    rw [Alg3Exec.xHat_apply]
    simp_rw [hxNext_eq, hconst]
    have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    have hmul : (1 / (Fintype.card V : ℝ)) * ((Fintype.card V : ℝ) * xNext hi0) = xNext hi0 := by
      field_simp [hn]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hmul]
    simp_rw [alg1GradStep_apply, hx_eq] at hq ⊢
    exact hq
  have htight := consensus_avg_step_contraction hf hmin hα0.le hα hbound
  have hL : 0 < ∑ i : V, L_i i := (global_mu_L_bounds hf).2.1
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hslack : 0 ≤ 4 * α * (∑ i : V, L_i i) / (Fintype.card V : ℝ) * e.Δ (m + 1) := by positivity
  linarith

end Theorem2

/-! ### §VII Distributed Sensor Localization and Joint Non-Vacuity -/

section SensorLocalization

/-- Local quadratic target localization cost `f_i(x) = (1 / 2) * β_i * (x - meas_i)^2` from §VII
(`main.tex:1367`). -/
noncomputable def sensorLocalizationCost (β meas x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * β * (x - meas) ^ 2

/-- Definitional unfolding of `sensorLocalizationCost`. -/
theorem sensorLocalizationCost_def (β meas x : ℝ) :
    sensorLocalizationCost β meas x = (1 / 2 : ℝ) * β * (x - meas) ^ 2 := by
  unfold sensorLocalizationCost; rfl

/-- Evaluation formula for `sensorLocalizationCost`. -/
@[simp, grind =]
theorem sensorLocalizationCost_apply (β meas x : ℝ) :
    sensorLocalizationCost β meas x = (1 / 2 : ℝ) * β * (x - meas) ^ 2 :=
  sensorLocalizationCost_def β meas x

/-- Local gradient `g_i(x) = β_i * (x - meas_i)` of `sensorLocalizationCost`. -/
noncomputable def sensorLocalizationGrad (β meas x : ℝ) : ℝ :=
  β * (x - meas)

/-- Definitional unfolding of `sensorLocalizationGrad`. -/
theorem sensorLocalizationGrad_def (β meas x : ℝ) :
    sensorLocalizationGrad β meas x = β * (x - meas) := by
  unfold sensorLocalizationGrad; rfl

/-- Evaluation formula for `sensorLocalizationGrad`. -/
@[simp, grind =]
theorem sensorLocalizationGrad_apply (β meas x : ℝ) :
    sensorLocalizationGrad β meas x = β * (x - meas) :=
  sensorLocalizationGrad_def β meas x

/-- Each sensor localization cost with `0 < β` is `β`-strongly convex and `β`-smooth. -/
theorem sensorLocalization_localSmoothStronglyConvex {β : ℝ} (hβ : 0 < β) (meas : ℝ) :
    IsLocalSmoothStronglyConvex β β
      (sensorLocalizationCost β meas) (sensorLocalizationGrad β meas) := by
  rw [isLocalSmoothStronglyConvex_iff, TauCeti.hasLipschitzGrad_iff]
  refine ⟨hβ, hβ, ?_, hβ.le, fun x ↦ ?_, fun x y ↦ ?_⟩
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [sensorLocalizationCost_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    have hsub : a * x + b * y - meas = a * (x - meas) + b * (y - meas) := by
      calc a * x + b * y - meas = a * x + b * y - (a + b) * meas := by rw [hab, one_mul]
        _ = a * (x - meas) + b * (y - meas) := by ring
    have hquad : a * (x - meas) ^ 2 + b * (y - meas) ^ 2 - (a * x + b * y - meas) ^ 2 =
        a * b * (x - y) ^ 2 := by
      rw [hsub]
      calc a * (x - meas) ^ 2 + b * (y - meas) ^ 2 - (a * (x - meas) + b * (y - meas)) ^ 2
          = a * (a + b) * (x - meas) ^ 2 + b * (a + b) * (y - meas) ^ 2 -
              (a * (x - meas) + b * (y - meas)) ^ 2 := by rw [hab, mul_one, mul_one]
        _ = a * b * (x - y) ^ 2 := by ring
    nlinarith [hβ.le]
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hrem : (fun h : ℝ ↦
        sensorLocalizationCost β meas (x + h) - sensorLocalizationCost β meas x -
          (innerSL ℝ (sensorLocalizationGrad β meas x)) h) =
        fun h : ℝ ↦ (1 / 2 : ℝ) * β * h ^ 2 := by
      funext h
      simp only [sensorLocalizationCost_apply, sensorLocalizationGrad_apply, innerSL_apply_apply,
        RCLike.inner_apply, conj_trivial]
      ring
    rw [hrem, Asymptotics.isLittleO_iff]
    intro c hc
    have hpos : 0 < β / 2 + 1 := by linarith
    refine Metric.eventually_nhds_iff.mpr ⟨c / (β / 2 + 1), div_pos hc hpos, fun h hh ↦ ?_⟩
    rw [dist_zero_right, Real.norm_eq_abs] at hh
    simp only [Real.norm_eq_abs, abs_mul, abs_pow]
    have habs : |(1 / 2 : ℝ)| * |β| ≤ β / 2 + 1 := by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos hβ]; linarith
    calc |(1 / 2 : ℝ)| * |β| * |h| ^ 2 = (|(1 / 2 : ℝ)| * |β| * |h|) * |h| := by ring
      _ ≤ ((β / 2 + 1) * (c / (β / 2 + 1))) * |h| :=
          mul_le_mul_of_nonneg_right (mul_le_mul habs hh.le (abs_nonneg _) (by positivity))
            (abs_nonneg _)
      _ = c * |h| := by field_simp [hpos.ne']
  · simp only [sensorLocalizationGrad_apply, Real.norm_eq_abs]
    have : β * (x - meas) - β * (y - meas) = β * (x - y) := by ring
    rw [this, abs_mul, abs_of_pos hβ]

/-- Exact closed-form unique global minimizer `x^* = (∑ β_i meas_i) / (∑ β_i)` for the §VII
sensor localization problem. -/
theorem sensorLocalization_globalMinimizer {V : Type*} [Fintype V] [Nonempty V]
    {β meas : V → ℝ} (hβ : ∀ i : V, 0 < β i) :
    let xStar := (∑ i : V, β i * meas i) / (∑ i : V, β i)
    IsMinOn (globalCost fun i ↦ sensorLocalizationCost (β i) (meas i)) Set.univ xStar ∧
      ∀ x : ℝ, IsMinOn (globalCost fun i ↦ sensorLocalizationCost (β i) (meas i)) Set.univ x →
        x = xStar := by
  intro xStar
  have hB : 0 < ∑ i : V, β i := Finset.sum_pos (fun i _ ↦ hβ i) Finset.univ_nonempty
  have hdiff : ∀ x : ℝ,
      globalCost (fun i ↦ sensorLocalizationCost (β i) (meas i)) x -
        globalCost (fun i ↦ sensorLocalizationCost (β i) (meas i)) xStar =
        (1 / 2 : ℝ) * (∑ i : V, β i) * (x - xStar) ^ 2 := by
    intro x
    simp only [globalCost_apply, sensorLocalizationCost_apply, ← Finset.sum_sub_distrib]
    have hterm : ∀ i : V,
        (1 / 2 : ℝ) * β i * (x - meas i) ^ 2 - (1 / 2 : ℝ) * β i * (xStar - meas i) ^ 2 =
          (1 / 2 : ℝ) * (x - xStar) * ((x + xStar) * β i - 2 * (β i * meas i)) := fun i ↦ by
      ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hxS : ∑ i : V, β i * meas i = xStar * ∑ i : V, β i := by
      simp [xStar, div_mul_cancel₀ _ hB.ne']
    rw [hxS]; ring
  refine ⟨fun x _ ↦ ?_, fun x hx ↦ ?_⟩
  · change globalCost (fun i ↦ sensorLocalizationCost (β i) (meas i)) xStar ≤
      globalCost (fun i ↦ sensorLocalizationCost (β i) (meas i)) x
    have hdx := hdiff x
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * (∑ i : V, β i) * (x - xStar) ^ 2 := by positivity
    linarith
  · have hle : globalCost (fun i ↦ sensorLocalizationCost (β i) (meas i)) x ≤
        globalCost (fun i ↦ sensorLocalizationCost (β i) (meas i)) xStar :=
      hx (Set.mem_univ xStar)
    have hdx := hdiff x
    have hsq : (1 / 2 : ℝ) * (∑ i : V, β i) * (x - xStar) ^ 2 ≤ 0 := by linarith
    have hsq0 : (x - xStar) ^ 2 = 0 := by nlinarith [sq_nonneg (x - xStar)]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

private def cycleFinThree : Digraph (Fin 3) :=
  ⟨fun u v ↦ v = u + 1⟩

private lemma isStronglyConnected_cycleFinThree : cycleFinThree.IsStronglyConnected := by
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
  have hadj : ∀ a : Fin 3, cycleFinThree.Adj a (a + 1) := fun _ ↦ rfl
  intro u v
  fin_cases u <;> fin_cases v
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (hadj 0)
  · exact Relation.ReflTransGen.head (hadj 0) (Relation.ReflTransGen.single (hadj 1))
  · exact Relation.ReflTransGen.head (hadj 1) (Relation.ReflTransGen.single (hadj 2))
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (hadj 1)
  · exact Relation.ReflTransGen.single (hadj 2)
  · exact Relation.ReflTransGen.head (hadj 2) (Relation.ReflTransGen.single (hadj 0))
  · exact Relation.ReflTransGen.refl

private lemma not_isSymmetric_cycleFinThree : ¬ cycleFinThree.IsSymmetric := by
  intro h
  have h10 : (0 : Fin 3) = 1 + 1 := h (show cycleFinThree.Adj 0 1 from rfl)
  revert h10; decide

private lemma diam_le_two_cycleFinThree : cycleFinThree.diam ≤ 2 := by
  rw [isStronglyConnected_cycleFinThree.diam_le_iff]
  have h1 : ∀ a : Fin 3, cycleFinThree.dist a (a + 1) ≤ 1 := fun a ↦
    isStronglyConnected_cycleFinThree.dist_le_of_adj (show cycleFinThree.Adj a (a + 1) from rfl)
  have h2 : ∀ a : Fin 3, cycleFinThree.dist a (a + 1 + 1) ≤ 2 := fun a ↦
    (isStronglyConnected_cycleFinThree.dist_triangle a (a + 1) (a + 1 + 1)).trans
      (Nat.add_le_add (h1 a) (h1 (a + 1)))
  intro u v
  fin_cases u <;> fin_cases v
  · simp [Digraph.dist_self]
  · exact (h1 0).trans (by omega)
  · exact h2 0
  · exact h2 1
  · simp [Digraph.dist_self]
  · exact (h1 1).trans (by omega)
  · exact (h1 2).trans (by omega)
  · exact h2 2
  · simp [Digraph.dist_self]

/-- **Joint non-vacuity witness**: a non-symmetric strongly connected 3-node directed cycle
(`Fin 3`), heterogeneous quadratic localization costs `β = (1, 2, 3)`, `meas = (1, 2, 5)`,
`x₀ = (1, 1, 1)`, `α = 1 / 10`, `Δ = 1 / 10` jointly inhabiting Assumptions 1–3, the stepsize
bound, `Nonempty (Alg1Exec ...)`, and a unique global minimizer. -/
theorem alg1_joint_nonvacuity_witness :
    ∃ (G : Digraph (Fin 3)) (D : ℕ) (α Δ : ℝ) (μ_i L_i : Fin 3 → ℝ)
      (f g : Fin 3 → ℝ → ℝ) (x₀ : Fin 3 → ℝ) (xStar : ℝ),
      G.IsStronglyConnected ∧ ¬ G.IsSymmetric ∧ 0 < D ∧ G.diam ≤ D ∧ 0 < Δ ∧
        (∀ i : Fin 3, IsLocalSmoothStronglyConvex (μ_i i) (L_i i) (f i) (g i)) ∧
        (∃ i j : Fin 3, μ_i i ≠ μ_i j) ∧
        0 < α ∧
        α ≤ 2 * (Fintype.card (Fin 3) : ℝ) /
          (Finset.univ.inf' Finset.univ_nonempty μ_i + ∑ i : Fin 3, L_i i) ∧
        (∀ i : Fin 3, 0 ≤ x₀ i) ∧
        Nonempty (Alg1Exec G D α Δ g x₀) ∧
        (IsMinOn (globalCost f) Set.univ xStar ∧
          ∀ x : ℝ, IsMinOn (globalCost f) Set.univ x → x = xStar) := by
  let β : Fin 3 → ℝ := ![1, 2, 3]
  let meas : Fin 3 → ℝ := ![1, 2, 5]
  let f : Fin 3 → ℝ → ℝ := fun i ↦ sensorLocalizationCost (β i) (meas i)
  let g : Fin 3 → ℝ → ℝ := fun i ↦ sensorLocalizationGrad (β i) (meas i)
  let x₀ : Fin 3 → ℝ := fun _ ↦ 1
  have hβ : ∀ i : Fin 3, 0 < β i := fun i ↦ by fin_cases i <;> norm_num [β]
  have hf : ∀ i : Fin 3, IsLocalSmoothStronglyConvex (β i) (β i) (f i) (g i) :=
    fun i ↦ sensorLocalization_localSmoothStronglyConvex (hβ i) (meas i)
  have hμ_le : (1 : ℝ) ≤ Finset.univ.inf' Finset.univ_nonempty β := by
    rw [Finset.le_inf'_iff]; intro i _; fin_cases i <;> norm_num [β]
  have hμ_eq : Finset.univ.inf' Finset.univ_nonempty β = 1 :=
    le_antisymm (Finset.inf'_le β (Finset.mem_univ 0)) hμ_le
  have hL_eq : ∑ i : Fin 3, β i = 6 := by simp [Fin.sum_univ_three, β]; norm_num
  have hα_le : (1 / 10 : ℝ) ≤ 2 * (Fintype.card (Fin 3) : ℝ) /
      (Finset.univ.inf' Finset.univ_nonempty β + ∑ i : Fin 3, β i) := by
    rw [hμ_eq, hL_eq]; norm_num
  refine ⟨cycleFinThree, 2, 1 / 10, 1 / 10, β, β, f, g, x₀,
    (∑ i : Fin 3, β i * meas i) / (∑ i : Fin 3, β i),
    isStronglyConnected_cycleFinThree, not_isSymmetric_cycleFinThree, by omega,
    diam_le_two_cycleFinThree, by norm_num, hf, ⟨0, 1, by norm_num [β]⟩, by norm_num, hα_le,
    fun _ ↦ by norm_num [x₀],
    exists_alg1Exec isStronglyConnected_cycleFinThree (by omega) diam_le_two_cycleFinThree
      (1 / 10) (by norm_num) g x₀,
    sensorLocalization_globalMinimizer hβ⟩

end SensorLocalization

/-! ### Statement Counterexamples and High-Dimensional Repairs -/

section Errata

private def completeFinTwo : Digraph (Fin 2) :=
  ⟨fun u v ↦ u ≠ v⟩

private lemma isStronglyConnected_completeFinTwo : completeFinTwo.IsStronglyConnected := by
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
  intro u v
  fin_cases u <;> fin_cases v
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single
      (show completeFinTwo.Adj 0 1 from show (0 : Fin 2) ≠ 1 by decide)
  · exact Relation.ReflTransGen.single
      (show completeFinTwo.Adj 1 0 from show (1 : Fin 2) ≠ 0 by decide)
  · exact Relation.ReflTransGen.refl

private lemma diam_le_one_completeFinTwo : completeFinTwo.diam ≤ 1 := by
  rw [isStronglyConnected_completeFinTwo.diam_le_iff]
  intro u v
  fin_cases u <;> fin_cases v
  · simp [Digraph.dist_self]
  · exact isStronglyConnected_completeFinTwo.dist_le_of_adj
      (show completeFinTwo.Adj 0 1 from show (0 : Fin 2) ≠ 1 by decide)
  · exact isStronglyConnected_completeFinTwo.dist_le_of_adj
      (show completeFinTwo.Adj 1 0 from show (1 : Fin 2) ≠ 0 by decide)
  · simp [Digraph.dist_self]

/-- **Counterexample at `k = 0` (`theorem1_k_zero_counterexample`,
`README.md#formalization-notes`)**: Theorem
1 fails at
`k = 0` (`main.tex:1054, 1742`) when initial node estimates `x₀ i ∈ ℚ_{≥ 0}` are not yet in
consensus (`x₀ 0 ≠ x₀ 1`). -/
theorem theorem1_k_zero_counterexample :
    ∃ (G : Digraph (Fin 2)) (D : ℕ) (α Δ : ℝ) (μ_i L_i : Fin 2 → ℝ)
      (f g : Fin 2 → ℝ → ℝ) (x₀_q : Fin 2 → {q : ℚ // 0 ≤ q}) (xStar : ℝ),
      G.IsStronglyConnected ∧ 0 < D ∧ G.diam ≤ D ∧ 0 < Δ ∧
        (∀ i : Fin 2, IsLocalSmoothStronglyConvex (μ_i i) (L_i i) (f i) (g i)) ∧
        0 < α ∧
        α ≤ 2 * (Fintype.card (Fin 2) : ℝ) /
          (Finset.univ.inf' Finset.univ_nonempty μ_i + ∑ i : Fin 2, L_i i) ∧
        IsMinOn (globalCost f) Set.univ xStar ∧
        ((x₀_q 0 : ℚ) : ℝ) ≠ ((x₀_q 1 : ℚ) : ℝ) ∧
        Nonempty (Alg1Exec G D α Δ g fun i ↦ ((x₀_q i : ℚ) : ℝ)) ∧
        ∀ e : Alg1Exec G D α Δ g fun i ↦ ((x₀_q i : ℚ) : ℝ),
          (1 - α * Finset.univ.inf' Finset.univ_nonempty μ_i / (Fintype.card (Fin 2) : ℝ)) *
            |e.xHat 0 - xStar| +
            (4 * α * (∑ i : Fin 2, L_i i) / (Fintype.card (Fin 2) : ℝ) + 2) * Δ <
            |e.xHat (0 + 1) - xStar| := by
  let β : Fin 2 → ℝ := ![1, 3]
  let meas : Fin 2 → ℝ := fun _ ↦ 0
  let f : Fin 2 → ℝ → ℝ := fun i ↦ sensorLocalizationCost (β i) (meas i)
  let g : Fin 2 → ℝ → ℝ := fun i ↦ sensorLocalizationGrad (β i) (meas i)
  let x₀_q : Fin 2 → {q : ℚ // 0 ≤ q} := ![⟨0, by norm_num⟩, ⟨20, by norm_num⟩]
  let x₀ : Fin 2 → ℝ := fun i ↦ ((x₀_q i : ℚ) : ℝ)
  have hβ : ∀ i : Fin 2, 0 < β i := fun i ↦ by fin_cases i <;> norm_num [β]
  have hf : ∀ i : Fin 2, IsLocalSmoothStronglyConvex (β i) (β i) (f i) (g i) :=
    fun i ↦ sensorLocalization_localSmoothStronglyConvex (hβ i) (meas i)
  have hμ_eq : Finset.univ.inf' Finset.univ_nonempty β = 1 := by
    refine le_antisymm (Finset.inf'_le β (Finset.mem_univ 0)) ?_
    rw [Finset.le_inf'_iff]; intro i _; fin_cases i <;> norm_num [β]
  have hL_eq : ∑ i : Fin 2, β i = 4 := by simp [Fin.sum_univ_two, β]; norm_num
  have hα_le : (3 / 4 : ℝ) ≤ 2 * (Fintype.card (Fin 2) : ℝ) /
      (Finset.univ.inf' Finset.univ_nonempty β + ∑ i : Fin 2, β i) := by
    rw [hμ_eq, hL_eq]; norm_num
  obtain ⟨hmin, _⟩ := sensorLocalization_globalMinimizer (meas := meas) hβ
  have hxStar : (∑ i : Fin 2, β i * meas i) / (∑ i : Fin 2, β i) = 0 := by simp [meas]
  rw [hxStar] at hmin
  refine ⟨completeFinTwo, 1, 3 / 4, 1 / 100, β, β, f, g, x₀_q, 0,
    isStronglyConnected_completeFinTwo, by omega, diam_le_one_completeFinTwo, by norm_num, hf,
    by norm_num, hα_le, hmin, by norm_num [x₀_q],
    exists_alg1Exec isStronglyConnected_completeFinTwo (by omega) diam_le_one_completeFinTwo
      (3 / 4) (by norm_num) g x₀,
    fun e ↦ ?_⟩
  have hxHat0 : e.xHat 0 = 10 := by
    rw [Alg1Exec.xHat_apply, e.init_eq]
    simp [Fin.sum_univ_two, x₀_q]; norm_num
  have hzHat1 : e.zHat 1 = -(25 / 2 : ℝ) := by
    rw [Alg1Exec.zHat_apply]
    simp only [e.z_succ, alg1GradStep_apply, e.init_eq]
    simp [Fin.sum_univ_two, x₀_q, g, β, meas]; norm_num
  have hdiff := alg1Exec_xHat_sub_zHat_le isStronglyConnected_completeFinTwo (by omega)
    diam_le_one_completeFinTwo (by norm_num : (0 : ℝ) < 1 / 100) e (by omega : 1 ≤ 1)
  rw [hzHat1] at hdiff
  have hlow : (1248 / 100 : ℝ) ≤ |e.xHat 1 - 0| := by
    rw [abs_le] at hdiff
    rw [sub_zero, abs_of_neg (by linarith)]
    linarith
  rw [hxHat0, hμ_eq, hL_eq]
  norm_num at hlow ⊢; linarith

/-- Coordinatewise Algorithm 1 execution trace on `EuclideanSpace ℝ (Fin p)` where each coordinate
`j : Fin p` runs Algorithm 2 (`QuantizedConsensusOutputs`) on
`symMidRiseQuant Δ (z_i^{[k+1]} j)`. -/
structure CoordAlg1Exec {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    (G : Digraph V) (D : ℕ) (α Δ : ℝ)
    (g : V → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (x₀ : V → EuclideanSpace ℝ (Fin p)) where
  /-- Vector node iterates `x_i^{[k]}` for `k ≥ 0`. -/
  x : ℕ → V → EuclideanSpace ℝ (Fin p)
  /-- Initial condition at `k = 0`. -/
  init_eq : x 0 = x₀
  /-- Coordinatewise Algorithm 2 update after each vector gradient step. -/
  step_valid : ∀ (k : ℕ) (j : Fin p),
    QuantizedConsensusOutputs G D Δ
      (fun i ↦ symMidRiseQuant Δ (x k i j - α * (g i (x k i)) j) / Δ)
      (fun i ↦ x (k + 1) i j)

/-- Intermediate vector gradient-step iterate `z_i^{[k]}` along a `CoordAlg1Exec`. -/
noncomputable def CoordAlg1Exec.z {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    {G : Digraph V} {D : ℕ} {α Δ : ℝ}
    {g : V → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {x₀ : V → EuclideanSpace ℝ (Fin p)} (e : CoordAlg1Exec G D α Δ g x₀)
    (k : ℕ) (i : V) : EuclideanSpace ℝ (Fin p) :=
  match k with
  | 0 => e.x 0 i
  | k' + 1 => e.x k' i - α • g i (e.x k' i)

/-- Definitional unfolding of `CoordAlg1Exec.z`. -/
theorem CoordAlg1Exec.z_def {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    {G : Digraph V} {D : ℕ} {α Δ : ℝ}
    {g : V → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {x₀ : V → EuclideanSpace ℝ (Fin p)} (e : CoordAlg1Exec G D α Δ g x₀)
    (k : ℕ) (i : V) :
    e.z k i = match k with | 0 => e.x 0 i | k' + 1 => e.x k' i - α • g i (e.x k' i) := by
  unfold CoordAlg1Exec.z; rfl

/-- Evaluation of `CoordAlg1Exec.z` at `0`. -/
@[simp, grind =]
theorem CoordAlg1Exec.z_zero {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    {G : Digraph V} {D : ℕ} {α Δ : ℝ}
    {g : V → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {x₀ : V → EuclideanSpace ℝ (Fin p)} (e : CoordAlg1Exec G D α Δ g x₀) (i : V) :
    e.z 0 i = e.x 0 i := by rw [CoordAlg1Exec.z_def]

/-- Evaluation of `CoordAlg1Exec.z` at `k + 1`. -/
@[simp, grind =]
theorem CoordAlg1Exec.z_succ {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    {G : Digraph V} {D : ℕ} {α Δ : ℝ}
    {g : V → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {x₀ : V → EuclideanSpace ℝ (Fin p)} (e : CoordAlg1Exec G D α Δ g x₀) (k : ℕ) (i : V) :
    e.z (k + 1) i = e.x k i - α • g i (e.x k i) := by rw [CoordAlg1Exec.z_def]

/-- Network average `\hat{x}^{[k]}` in `EuclideanSpace ℝ (Fin p)` along a `CoordAlg1Exec`. -/
noncomputable def CoordAlg1Exec.xHat {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    {G : Digraph V} {D : ℕ} {α Δ : ℝ}
    {g : V → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {x₀ : V → EuclideanSpace ℝ (Fin p)} (e : CoordAlg1Exec G D α Δ g x₀)
    (k : ℕ) : EuclideanSpace ℝ (Fin p) :=
  (1 / (Fintype.card V : ℝ)) • ∑ i : V, e.x k i

/-- Definitional unfolding of `CoordAlg1Exec.xHat`. -/
theorem CoordAlg1Exec.xHat_def {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    {G : Digraph V} {D : ℕ} {α Δ : ℝ}
    {g : V → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {x₀ : V → EuclideanSpace ℝ (Fin p)} (e : CoordAlg1Exec G D α Δ g x₀) (k : ℕ) :
    e.xHat k = (1 / (Fintype.card V : ℝ)) • ∑ i : V, e.x k i := by
  unfold CoordAlg1Exec.xHat; rfl

/-- Evaluation formula for `CoordAlg1Exec.xHat`. -/
@[simp, grind =]
theorem CoordAlg1Exec.xHat_apply {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    {G : Digraph V} {D : ℕ} {α Δ : ℝ}
    {g : V → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {x₀ : V → EuclideanSpace ℝ (Fin p)} (e : CoordAlg1Exec G D α Δ g x₀) (k : ℕ) :
    e.xHat k = (1 / (Fintype.card V : ℝ)) • ∑ i : V, e.x k i := e.xHat_def k

/-- Intermediate gradient network average `\hat{z}^{[k]}` along a `CoordAlg1Exec`. -/
noncomputable def CoordAlg1Exec.zHat {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    {G : Digraph V} {D : ℕ} {α Δ : ℝ}
    {g : V → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {x₀ : V → EuclideanSpace ℝ (Fin p)} (e : CoordAlg1Exec G D α Δ g x₀)
    (k : ℕ) : EuclideanSpace ℝ (Fin p) :=
  (1 / (Fintype.card V : ℝ)) • ∑ i : V, e.z k i

/-- Definitional unfolding of `CoordAlg1Exec.zHat`. -/
theorem CoordAlg1Exec.zHat_def {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    {G : Digraph V} {D : ℕ} {α Δ : ℝ}
    {g : V → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {x₀ : V → EuclideanSpace ℝ (Fin p)} (e : CoordAlg1Exec G D α Δ g x₀) (k : ℕ) :
    e.zHat k = (1 / (Fintype.card V : ℝ)) • ∑ i : V, e.z k i := by
  unfold CoordAlg1Exec.zHat; rfl

/-- Evaluation formula for `CoordAlg1Exec.zHat`. -/
@[simp, grind =]
theorem CoordAlg1Exec.zHat_apply {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    {G : Digraph V} {D : ℕ} {α Δ : ℝ}
    {g : V → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {x₀ : V → EuclideanSpace ℝ (Fin p)} (e : CoordAlg1Exec G D α Δ g x₀) (k : ℕ) :
    e.zHat k = (1 / (Fintype.card V : ℝ)) • ∑ i : V, e.z k i := e.zHat_def k

/-- Existence of coordinatewise Algorithm 1 executions on `EuclideanSpace ℝ (Fin p)`. -/
theorem exists_coordAlg1Exec {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {p : ℕ}
    {G : Digraph V} (hG : G.IsStronglyConnected) {D : ℕ} (hD : 0 < D) (hDiam : G.diam ≤ D)
    (α : ℝ) {Δ : ℝ} (hΔ : Δ ≠ 0)
    (g : V → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (x₀ : V → EuclideanSpace ℝ (Fin p)) :
    Nonempty (CoordAlg1Exec G D α Δ g x₀) := by
  let nextFn : (V → EuclideanSpace ℝ (Fin p)) → (V → EuclideanSpace ℝ (Fin p)) := fun x i ↦
    WithLp.toLp 2 fun j : Fin p ↦
      (Classical.choice (exists_quantizedConsensusRun_of_symMidRiseQuant hG hD hDiam hΔ
        (fun u ↦ x u j - α * (g u (x u)) j))).out i
  let xSeq : ℕ → V → EuclideanSpace ℝ (Fin p) := Nat.rec x₀ fun _ prev ↦ nextFn prev
  refine ⟨⟨xSeq, rfl, fun k j ↦ ?_⟩⟩
  rw [QuantizedConsensusOutputs_def]
  exact ⟨Classical.choice (exists_quantizedConsensusRun_of_symMidRiseQuant hG hD hDiam hΔ
    (fun u ↦ xSeq k u j - α * (g u (xSeq k u)) j)), rfl⟩

private lemma coord_eq_xHat_of_pos {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {p : ℕ}
    {G : Digraph V} (hG : G.IsStronglyConnected) {D : ℕ} (hD : 0 < D) (hDiam : G.diam ≤ D)
    {α Δ : ℝ} {g : V → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {x₀ : V → EuclideanSpace ℝ (Fin p)} (e : CoordAlg1Exec G D α Δ g x₀)
    {k : ℕ} (hk : 1 ≤ k) (i : V) :
    e.x k i = e.xHat k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hconst : ∀ u : V, e.x (m + 1) u = e.x (m + 1) i := by
    intro u; ext j
    obtain ⟨r, hr⟩ := (QuantizedConsensusOutputs_def _ _ _ _ _).mp (e.step_valid m j)
    exact (congrFun hr u).trans ((r.out_eq hG hD hDiam u i).trans (congrFun hr i).symm)
  rw [CoordAlg1Exec.xHat_apply]
  simp_rw [hconst]
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div,
    inv_mul_cancel₀ hn, one_smul]

private lemma shifted_half_norm_sq_local {p : ℕ} (c : EuclideanSpace ℝ (Fin p)) :
    IsLocalSmoothStronglyConvex (1 : ℝ) (1 : ℝ)
      (fun x ↦ (1 / 2 : ℝ) * ‖x - c‖ ^ 2) (fun x ↦ x - c) := by
  rw [isLocalSmoothStronglyConvex_iff, TauCeti.hasLipschitzGrad_iff]
  refine ⟨by norm_num, by norm_num, ?_, by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hsub : a • x + b • y - c = a • (x - c) + b • (y - c) := by
      calc a • x + b • y - c = a • x + b • y - (a + b) • c := by rw [hab, one_smul]
        _ = a • (x - c) + b • (y - c) := by rw [add_smul, smul_sub, smul_sub]; abel
    let u : EuclideanSpace ℝ (Fin p) := x - c
    let v : EuclideanSpace ℝ (Fin p) := y - c
    have hu : x - y = u - v := by simp only [u, v]; abel
    have hid : a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - ‖a • u + b • v‖ ^ 2 = a * b * ‖u - v‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real u v, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb, real_inner_smul_left,
        real_inner_smul_right]
      calc a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 -
            ((a * ‖u‖) ^ 2 + 2 * (a * (b * inner ℝ u v)) + (b * ‖v‖) ^ 2)
          = a * (a + b) * ‖u‖ ^ 2 + b * (a + b) * ‖v‖ ^ 2 -
              ((a * ‖u‖) ^ 2 + 2 * (a * (b * inner ℝ u v)) + (b * ‖v‖) ^ 2) := by
            rw [hab, mul_one, mul_one]
        _ = a * b * (‖u‖ ^ 2 - 2 * inner ℝ u v + ‖v‖ ^ 2) := by ring
    rw [hsub, hu]; change (1 / 2 : ℝ) * ‖a • u + b • v‖ ^ 2 ≤ _; linarith
  · have hd := TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt (x - c)
    rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hd ⊢
    have heq : (fun h : EuclideanSpace ℝ (Fin p) ↦
        (1 / 2 : ℝ) * ‖x + h - c‖ ^ 2 - (1 / 2 : ℝ) * ‖x - c‖ ^ 2 - (innerSL ℝ (x - c)) h) =
        fun h : EuclideanSpace ℝ (Fin p) ↦
          ‖x - c + h‖ ^ 2 / 2 - ‖x - c‖ ^ 2 / 2 - (innerSL ℝ (id (x - c))) h := by
      funext h
      have hx : x + h - c = x - c + h := by abel
      rw [hx]; simp [innerSL_apply_apply]; ring
    rw [heq]; exact hd
  · have hxy : x - c - (y - c) = x - y := by abel
    rw [hxy, one_mul]

private lemma highDim_witness_step {p : ℕ}
    (e : CoordAlg1Exec cycleFinThree 2 (1 / 100) 1
      (fun i x ↦ x - WithLp.toLp 2 (fun _ : Fin p ↦ (![100, 100, -170] : Fin 3 → ℝ) i))
      (fun _ ↦ WithLp.toLp 2 (fun _ : Fin p ↦ (11 : ℝ)))) :
    (∀ (i : Fin 3) (j : Fin p), e.x 1 i j = 10) ∧
      (∀ (i : Fin 3) (j : Fin p), e.x 2 i j = 9) ∧
      (∀ j : Fin p, e.zHat 1 j = 1099 / 100) := by
  let c : Fin 3 → ℝ := ![100, 100, -170]
  have h1 : ∀ (i : Fin 3) (j : Fin p), e.x 1 i j = 10 := by
    intro i j
    obtain ⟨r, hr⟩ := (QuantizedConsensusOutputs_def _ _ _ _ _).mp (e.step_valid 0 j)
    let z0 : Fin 3 → ℝ := fun u ↦
      e.x 0 u j - (1 / 100 : ℝ) * (e.x 0 u - WithLp.toLp 2 fun _ : Fin p ↦ c u) j
    have havg := r.avg_sub_out_bounds isStronglyConnected_cycleFinThree (by omega)
      diam_le_two_cycleFinThree (by norm_num : (0 : ℝ) < 1) z0 i
    have hz0 : z0 0 = 1189 / 100 := by simp [z0, e.init_eq, c]; norm_num
    have hz1 : z0 1 = 1189 / 100 := by simp [z0, e.init_eq, c]; norm_num
    have hz2 : z0 2 = 919 / 100 := by simp [z0, e.init_eq, c]; norm_num
    have hq0 : symMidRiseQuant 1 (1189 / 100 : ℝ) = 23 / 2 := by
      rw [symMidRiseQuant_apply, Int.floor_eq_iff.mpr (by norm_num : (11 : ℝ) ≤ _ ∧ _)]; norm_num
    have hq2 : symMidRiseQuant 1 (919 / 100 : ℝ) = 19 / 2 := by
      rw [symMidRiseQuant_apply, Int.floor_eq_iff.mpr (by norm_num : (9 : ℝ) ≤ _ ∧ _)]; norm_num
    have hsum : (1 / (Fintype.card (Fin 3) : ℝ)) * (∑ u : Fin 3, symMidRiseQuant 1 (z0 u)) =
        65 / 6 := by
      simp only [Fin.sum_univ_three, Fintype.card_fin, Nat.cast_ofNat]
      rw [hz0, hz1, hz2, hq0, hq2]; norm_num
    have hout : r.out i = (((r.traj r.steps).m i : ℤ) : ℝ) := by
      rw [QuantizedConsensusRun.out_def, mul_one]
    rw [hsum, hout] at havg
    have hm9 : (9 : ℤ) < (r.traj r.steps).m i := by
      exact_mod_cast (by linarith : (9 : ℝ) < ((r.traj r.steps).m i : ℝ))
    have hm11 : (r.traj r.steps).m i < 11 := by
      exact_mod_cast (by linarith : ((r.traj r.steps).m i : ℝ) < 11)
    have hm10 : (r.traj r.steps).m i = 10 := by omega
    have hxi : e.x 1 i j = r.out i := congrFun hr i
    rw [hxi, hout, hm10]; norm_num
  have h2 : ∀ (i : Fin 3) (j : Fin p), e.x 2 i j = 9 := by
    intro i j
    obtain ⟨r, hr⟩ := (QuantizedConsensusOutputs_def _ _ _ _ _).mp (e.step_valid 1 j)
    let z1 : Fin 3 → ℝ := fun u ↦
      e.x 1 u j - (1 / 100 : ℝ) * (e.x 1 u - WithLp.toLp 2 fun _ : Fin p ↦ c u) j
    have havg := r.avg_sub_out_bounds isStronglyConnected_cycleFinThree (by omega)
      diam_le_two_cycleFinThree (by norm_num : (0 : ℝ) < 1) z1 i
    have hz0 : z1 0 = 109 / 10 := by simp [z1, h1 0 j, c]; norm_num
    have hz1 : z1 1 = 109 / 10 := by simp [z1, h1 1 j, c]; norm_num
    have hz2 : z1 2 = 82 / 10 := by simp [z1, h1 2 j, c]; norm_num
    have hq0 : symMidRiseQuant 1 (109 / 10 : ℝ) = 21 / 2 := by
      rw [symMidRiseQuant_apply, Int.floor_eq_iff.mpr (by norm_num : (10 : ℝ) ≤ _ ∧ _)]; norm_num
    have hq2 : symMidRiseQuant 1 (82 / 10 : ℝ) = 17 / 2 := by
      rw [symMidRiseQuant_apply, Int.floor_eq_iff.mpr (by norm_num : (8 : ℝ) ≤ _ ∧ _)]; norm_num
    have hsum : (1 / (Fintype.card (Fin 3) : ℝ)) * (∑ u : Fin 3, symMidRiseQuant 1 (z1 u)) =
        59 / 6 := by
      simp only [Fin.sum_univ_three, Fintype.card_fin, Nat.cast_ofNat]
      rw [hz0, hz1, hz2, hq0, hq2]; norm_num
    have hout : r.out i = (((r.traj r.steps).m i : ℤ) : ℝ) := by
      rw [QuantizedConsensusRun.out_def, mul_one]
    rw [hsum, hout] at havg
    have hm8 : (8 : ℤ) < (r.traj r.steps).m i := by
      exact_mod_cast (by linarith : (8 : ℝ) < ((r.traj r.steps).m i : ℝ))
    have hm10 : (r.traj r.steps).m i < 10 := by
      exact_mod_cast (by linarith : ((r.traj r.steps).m i : ℝ) < 10)
    have hm9 : (r.traj r.steps).m i = 9 := by omega
    have hxi : e.x 2 i j = r.out i := congrFun hr i
    rw [hxi, hout, hm9]; norm_num
  refine ⟨h1, h2, fun j ↦ ?_⟩
  rw [CoordAlg1Exec.zHat_apply, Fin.sum_univ_three]
  simp only [PiLp.smul_apply, PiLp.add_apply, CoordAlg1Exec.z_succ, PiLp.sub_apply,
    smul_eq_mul, Fintype.card_fin, Nat.cast_ofNat, e.init_eq]
  norm_num

/-- **High-dimensional counterexample (`lemma1_high_dim_counterexample`,
`README.md#formalization-notes`)**: for
every dimension `p ≥ 5`,
Lemma 1 fails at `k = 1` with unscaled bound `2 * Δ` under coordinatewise quantization on the
3-node cycle `Fin 3` with `c = (100, 100, -170)`, `x₀ = 11`, `α = 1 / 100`, `Δ = 1`. -/
theorem lemma1_high_dim_counterexample {p : ℕ} (hp : 5 ≤ p) :
    ∃ (G : Digraph (Fin 3)) (D : ℕ) (α Δ : ℝ) (μ_i L_i : Fin 3 → ℝ)
      (f : Fin 3 → EuclideanSpace ℝ (Fin p) → ℝ)
      (g : Fin 3 → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      (x₀ : Fin 3 → EuclideanSpace ℝ (Fin p)),
      G.IsStronglyConnected ∧ ¬ G.IsSymmetric ∧ 0 < D ∧ G.diam ≤ D ∧ 0 < Δ ∧
        (∀ i : Fin 3, IsLocalSmoothStronglyConvex (μ_i i) (L_i i) (f i) (g i)) ∧
        0 < α ∧
        α ≤ 2 * (Fintype.card (Fin 3) : ℝ) /
          (Finset.univ.inf' Finset.univ_nonempty μ_i + ∑ i : Fin 3, L_i i) ∧
        (∀ i j, 0 ≤ x₀ i j) ∧
        Nonempty (CoordAlg1Exec G D α Δ g x₀) ∧
        ∀ (e : CoordAlg1Exec G D α Δ g x₀) (i : Fin 3),
          2 * Δ < ‖e.x 1 i - e.zHat 1‖ ∧ 2 * Δ < ‖e.xHat 1 - e.zHat 1‖ := by
  let cVec : Fin 3 → EuclideanSpace ℝ (Fin p) :=
    fun i ↦ WithLp.toLp 2 (fun _ : Fin p ↦ (![100, 100, -170] : Fin 3 → ℝ) i)
  let f : Fin 3 → EuclideanSpace ℝ (Fin p) → ℝ := fun i x ↦ (1 / 2 : ℝ) * ‖x - cVec i‖ ^ 2
  let g : Fin 3 → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := fun i x ↦ x - cVec i
  let x₀ : Fin 3 → EuclideanSpace ℝ (Fin p) := fun _ ↦ WithLp.toLp 2 (fun _ : Fin p ↦ 11)
  have hf : ∀ i : Fin 3, IsLocalSmoothStronglyConvex 1 1 (f i) (g i) :=
    fun i ↦ shifted_half_norm_sq_local (cVec i)
  have hμ_eq : Finset.univ.inf' Finset.univ_nonempty (fun _ : Fin 3 ↦ (1 : ℝ)) = 1 :=
    Finset.inf'_const Finset.univ_nonempty 1
  have hL_eq : ∑ _i : Fin 3, (1 : ℝ) = 3 := by simp
  have hα_le : (1 / 100 : ℝ) ≤ 2 * (Fintype.card (Fin 3) : ℝ) /
      (Finset.univ.inf' Finset.univ_nonempty (fun _ : Fin 3 ↦ (1 : ℝ)) +
        ∑ _i : Fin 3, (1 : ℝ)) := by
    rw [hμ_eq, hL_eq]; norm_num
  refine ⟨cycleFinThree, 2, 1 / 100, 1, fun _ ↦ 1, fun _ ↦ 1, f, g, x₀,
    isStronglyConnected_cycleFinThree, not_isSymmetric_cycleFinThree, by omega,
    diam_le_two_cycleFinThree, by norm_num, hf, by norm_num, hα_le,
    fun _ _ ↦ by norm_num [x₀],
    exists_coordAlg1Exec isStronglyConnected_cycleFinThree (by omega) diam_le_two_cycleFinThree
      (1 / 100) (by norm_num) g x₀,
    fun e i ↦ ?_⟩
  obtain ⟨h1, _, hz1⟩ := highDim_witness_step e
  have hsq : 4 < ‖e.x 1 i - e.zHat 1‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hterm : ∀ j : Fin p, ‖(e.x 1 i - e.zHat 1) j‖ ^ 2 = (99 / 100 : ℝ) ^ 2 := fun j ↦ by
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, h1 i j, hz1 j]; norm_num
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp
    nlinarith
  have hnorm : 2 < ‖e.x 1 i - e.zHat 1‖ := by nlinarith [norm_nonneg (e.x 1 i - e.zHat 1)]
  have hxEq := coord_eq_xHat_of_pos isStronglyConnected_cycleFinThree (by omega)
    diam_le_two_cycleFinThree e (by omega : 1 ≤ 1) i
  rw [← hxEq]
  exact ⟨by linarith, by linarith⟩

/-- **High-dimensional counterexample (`theorem1_high_dim_counterexample`,
`README.md#formalization-notes`)**: for
every dimension
`p ≥ 5`, Theorem 1 fails at `k = 1` with unscaled `O(Δ)` on the same 3-node cycle witness. -/
theorem theorem1_high_dim_counterexample {p : ℕ} (hp : 5 ≤ p) :
    ∃ (G : Digraph (Fin 3)) (D : ℕ) (α Δ : ℝ) (μ_i L_i : Fin 3 → ℝ)
      (f : Fin 3 → EuclideanSpace ℝ (Fin p) → ℝ)
      (g : Fin 3 → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      (x₀ : Fin 3 → EuclideanSpace ℝ (Fin p)) (xStar : EuclideanSpace ℝ (Fin p)),
      G.IsStronglyConnected ∧ ¬ G.IsSymmetric ∧ 0 < D ∧ G.diam ≤ D ∧ 0 < Δ ∧
        (∀ i : Fin 3, IsLocalSmoothStronglyConvex (μ_i i) (L_i i) (f i) (g i)) ∧
        0 < α ∧
        α ≤ 2 * (Fintype.card (Fin 3) : ℝ) /
          (Finset.univ.inf' Finset.univ_nonempty μ_i + ∑ i : Fin 3, L_i i) ∧
        (∀ i j, 0 ≤ x₀ i j) ∧
        IsMinOn (globalCost f) Set.univ xStar ∧
        Nonempty (CoordAlg1Exec G D α Δ g x₀) ∧
        ∀ e : CoordAlg1Exec G D α Δ g x₀,
          (1 - α * Finset.univ.inf' Finset.univ_nonempty μ_i / (Fintype.card (Fin 3) : ℝ)) *
            ‖e.xHat 1 - xStar‖ +
            (4 * α * (∑ i : Fin 3, L_i i) / (Fintype.card (Fin 3) : ℝ) + 2) * Δ <
            ‖e.xHat (1 + 1) - xStar‖ := by
  let cVec : Fin 3 → EuclideanSpace ℝ (Fin p) :=
    fun i ↦ WithLp.toLp 2 (fun _ : Fin p ↦ (![100, 100, -170] : Fin 3 → ℝ) i)
  let f : Fin 3 → EuclideanSpace ℝ (Fin p) → ℝ := fun i x ↦ (1 / 2 : ℝ) * ‖x - cVec i‖ ^ 2
  let g : Fin 3 → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := fun i x ↦ x - cVec i
  let x₀ : Fin 3 → EuclideanSpace ℝ (Fin p) := fun _ ↦ WithLp.toLp 2 (fun _ : Fin p ↦ 11)
  let xStar : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (fun _ : Fin p ↦ 10)
  have hf : ∀ i : Fin 3, IsLocalSmoothStronglyConvex 1 1 (f i) (g i) :=
    fun i ↦ shifted_half_norm_sq_local (cVec i)
  have hμ_eq : Finset.univ.inf' Finset.univ_nonempty (fun _ : Fin 3 ↦ (1 : ℝ)) = 1 :=
    Finset.inf'_const Finset.univ_nonempty 1
  have hL_eq : ∑ _i : Fin 3, (1 : ℝ) = 3 := by simp
  have hα_le : (1 / 100 : ℝ) ≤ 2 * (Fintype.card (Fin 3) : ℝ) /
      (Finset.univ.inf' Finset.univ_nonempty (fun _ : Fin 3 ↦ (1 : ℝ)) +
        ∑ _i : Fin 3, (1 : ℝ)) := by
    rw [hμ_eq, hL_eq]; norm_num
  have hmin : IsMinOn (globalCost f) Set.univ xStar := by
    intro x _
    change globalCost f xStar ≤ globalCost f x
    rw [globalCost_apply, globalCost_apply, ← sub_nonneg, ← Finset.sum_sub_distrib]
    have hsum_c : ∑ i : Fin 3, cVec i = (3 : ℝ) • xStar := by
      ext j
      rw [Fin.sum_univ_three]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cVec, xStar]
      norm_num
    have hid : ∑ i : Fin 3, (f i x - f i xStar) = (3 / 2 : ℝ) * ‖x - xStar‖ ^ 2 := by
      have hterm : ∀ i : Fin 3, f i x - f i xStar =
          (1 / 2 : ℝ) * ‖x - xStar‖ ^ 2 + inner ℝ (xStar - cVec i) (x - xStar) := by
        intro i
        have hx : x - cVec i = (x - xStar) + (xStar - cVec i) := by abel
        dsimp [f]
        rw [hx, norm_add_sq_real, real_inner_comm]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← sum_inner, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul]
      have hzero : ∑ i : Fin 3, (xStar - cVec i) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
          hsum_c, Nat.cast_ofNat, sub_self]
      rw [hzero, inner_zero_left, add_zero]
      ring
    rw [hid]; positivity
  refine ⟨cycleFinThree, 2, 1 / 100, 1, fun _ ↦ 1, fun _ ↦ 1, f, g, x₀, xStar,
    isStronglyConnected_cycleFinThree, not_isSymmetric_cycleFinThree, by omega,
    diam_le_two_cycleFinThree, by norm_num, hf, by norm_num, hα_le,
    fun _ _ ↦ by norm_num [x₀], hmin,
    exists_coordAlg1Exec isStronglyConnected_cycleFinThree (by omega) diam_le_two_cycleFinThree
      (1 / 100) (by norm_num) g x₀,
    fun e ↦ ?_⟩
  obtain ⟨h1, h2, _⟩ := highDim_witness_step e
  have hxHat1 : e.xHat 1 = xStar := by
    ext j
    rw [CoordAlg1Exec.xHat_apply, Fin.sum_univ_three]
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Fintype.card_fin, Nat.cast_ofNat,
      h1 0 j, h1 1 j, h1 2 j, xStar]
    norm_num
  have hxHat2 : e.xHat 2 = WithLp.toLp 2 (fun _ : Fin p ↦ (9 : ℝ)) := by
    ext j
    rw [CoordAlg1Exec.xHat_apply, Fin.sum_univ_three]
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Fintype.card_fin, Nat.cast_ofNat,
      h2 0 j, h2 1 j, h2 2 j]
    norm_num
  have hsq : (204 / 100 : ℝ) ^ 2 < ‖e.xHat 2 - xStar‖ ^ 2 := by
    rw [hxHat2, PiLp.norm_sq_eq_of_L2]
    have hterm : ∀ j : Fin p,
        ‖(WithLp.toLp 2 (fun _ : Fin p ↦ (9 : ℝ)) - xStar) j‖ ^ 2 = 1 := fun j ↦ by
      simp [xStar]; norm_num
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hnorm : (204 / 100 : ℝ) < ‖e.xHat 2 - xStar‖ := by
    nlinarith [norm_nonneg (e.xHat 2 - xStar)]
  rw [hxHat1, sub_self, norm_zero, mul_zero, zero_add, hL_eq]
  norm_num at hnorm ⊢; linarith

private lemma piLp_finset_sum_apply {V : Type*} {p : ℕ}
    (S : Finset V) (F : V → EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    (∑ u ∈ S, F u) j = ∑ u ∈ S, (F u) j := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, ih]

/-- **High-dimensional Lemma 1 repair (`lemma1_high_dim_repair`, `README.md#formalization-notes`)**:
under
coordinatewise quantization on `EuclideanSpace ℝ (Fin p)`, Lemma 1 holds with `√p` scaling:
`‖e.x k i - e.zHat k‖ ≤ 2 * √p * Δ`, `‖e.xHat k - e.zHat k‖ ≤ 2 * √p * Δ`, and
`‖e.x k i - e.xHat k‖ ≤ 4 * √p * Δ`. -/
theorem lemma1_high_dim_repair {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {p : ℕ}
    {G : Digraph V} (hG : G.IsStronglyConnected) {D : ℕ} (hD : 0 < D) (hDiam : G.diam ≤ D)
    {α Δ : ℝ} (hΔ : 0 < Δ)
    {g : V → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {x₀ : V → EuclideanSpace ℝ (Fin p)}
    (e : CoordAlg1Exec G D α Δ g x₀) {k : ℕ} (hk : 1 ≤ k) (i : V) :
    ‖e.x k i - e.zHat k‖ ≤ 2 * Real.sqrt p * Δ ∧
      ‖e.xHat k - e.zHat k‖ ≤ 2 * Real.sqrt p * Δ ∧
      ‖e.x k i - e.xHat k‖ ≤ 4 * Real.sqrt p * Δ := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hcoord : ∀ j : Fin p, |e.x (m + 1) i j - e.zHat (m + 1) j| ≤ 2 * Δ := by
    intro j
    let g_j : V → ℝ → ℝ := fun u _ ↦ (g u (e.x m u)) j
    let xNode_j : V → ℝ := fun u ↦ e.x m u j
    have hout : QuantizedConsensusOutputs G D Δ
        (fun u ↦ symMidRiseQuant Δ (alg1GradStep α g_j xNode_j u) / Δ)
        (fun u ↦ e.x (m + 1) u j) := by
      simpa [alg1GradStep_apply, g_j, xNode_j] using e.step_valid m j
    have hq := consensus_avg_sub_gradAvg_le hG hD hDiam hΔ hout i
    have hz_eq : e.zHat (m + 1) j =
        (1 / (Fintype.card V : ℝ)) * ∑ u : V, alg1GradStep α g_j xNode_j u := by
      rw [CoordAlg1Exec.zHat_apply, PiLp.smul_apply, smul_eq_mul]
      change (1 / (Fintype.card V : ℝ)) * (∑ u : V, e.z (m + 1) u) j = _
      rw [piLp_finset_sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp [CoordAlg1Exec.z_succ, alg1GradStep_apply, g_j, xNode_j]
    rw [hz_eq]; exact hq
  have hsq : ‖e.x (m + 1) i - e.zHat (m + 1)‖ ^ 2 ≤ (2 * Real.sqrt p * Δ) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hterm : ∀ j : Fin p, ‖(e.x (m + 1) i - e.zHat (m + 1)) j‖ ^ 2 ≤ (2 * Δ) ^ 2 := by
      intro j
      rw [PiLp.sub_apply, Real.norm_eq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (e.x (m + 1) i j - e.zHat (m + 1) j), hcoord j])
        (hcoord j)
    calc ∑ j : Fin p, ‖(e.x (m + 1) i - e.zHat (m + 1)) j‖ ^ 2
        ≤ ∑ _j : Fin p, (2 * Δ) ^ 2 := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (p : ℝ) * (2 * Δ) ^ 2 := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ = (2 * Real.sqrt p * Δ) ^ 2 := by
          have : (2 * Real.sqrt p * Δ) ^ 2 = 4 * (Real.sqrt p) ^ 2 * Δ ^ 2 := by ring
          rw [this, Real.sq_sqrt (Nat.cast_nonneg p)]; ring
  have h1 : ‖e.x (m + 1) i - e.zHat (m + 1)‖ ≤ 2 * Real.sqrt p * Δ :=
    le_of_sq_le_sq hsq (by positivity)
  have hxEq := coord_eq_xHat_of_pos hG hD hDiam e hk i
  refine ⟨h1, by rw [← hxEq]; exact h1, ?_⟩
  rw [hxEq, sub_self, norm_zero]; positivity

/-- **High-dimensional Theorem 1 repair (`theorem1_high_dim_repair`,
`README.md#formalization-notes`)**: for `p ≥ 1`
under coordinatewise quantization on `EuclideanSpace ℝ (Fin p)`, Theorem 1 holds with `√p`-scaled
quantization term `(4 * α * L / n + 2) * √p * Δ`. -/
theorem theorem1_high_dim_repair {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {p : ℕ} (hp : 1 ≤ p) {G : Digraph V} (hG : G.IsStronglyConnected)
    {D : ℕ} (hD : 0 < D) (hDiam : G.diam ≤ D) {α Δ : ℝ} (hΔ : 0 < Δ)
    {μ_i L_i : V → ℝ} {f : V → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : V → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hf : ∀ i : V, IsLocalSmoothStronglyConvex (μ_i i) (L_i i) (f i) (g i))
    {x₀ : V → EuclideanSpace ℝ (Fin p)} (e : CoordAlg1Exec G D α Δ g x₀)
    {xStar : EuclideanSpace ℝ (Fin p)} (hmin : IsMinOn (globalCost f) Set.univ xStar)
    (hα0 : 0 < α)
    (hα : α ≤ 2 * (Fintype.card V : ℝ) /
      (Finset.univ.inf' Finset.univ_nonempty μ_i + ∑ i : V, L_i i))
    {k : ℕ} (hk : 1 ≤ k) :
    ‖e.xHat (k + 1) - xStar‖ ≤
      (1 - α * Finset.univ.inf' Finset.univ_nonempty μ_i / (Fintype.card V : ℝ)) *
        ‖e.xHat k - xStar‖ +
        (4 * α * (∑ i : V, L_i i) / (Fintype.card V : ℝ) + 2) * Real.sqrt p * Δ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin p)) :=
    ⟨⟨EuclideanSpace.single ⟨0, hp⟩ 1, 0, fun h ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v ⟨0, hp⟩) h
      simp at this⟩⟩
  let μ := Finset.univ.inf' Finset.univ_nonempty μ_i
  let L := ∑ i : V, L_i i
  let n : ℝ := Fintype.card V
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hμ : 0 < μ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ (hf i).pos_mu
  have hL : 0 < L := Finset.sum_pos (fun i _ ↦ (hf i).pos_L) Finset.univ_nonempty
  have hF : IsLocalSmoothStronglyConvex μ L (globalCost f) (globalGrad g) :=
    isLocalSmoothStronglyConvex_iff.mpr ⟨hμ, hL,
      globalCost_strongConvexOn_min (fun i ↦ (hf i).pos_mu) fun i ↦ (hf i).strongConvexOn,
      globalCost_hasLipschitzGrad fun i ↦ (hf i).hasLipschitzGrad⟩
  have hgrad0 : globalGrad g xStar = 0 := globalGrad_eq_zero_of_isMin hf hmin
  have hαHat0 : 0 ≤ α / n := div_nonneg hα0.le hn.le
  have hαHat : α / n ≤ 2 / (μ + L) := by
    rw [div_le_div_iff₀ hn (by linarith)]
    have := (le_div_iff₀ (by linarith : 0 < μ + L)).mp hα
    nlinarith
  have hcontr := gradStep_contraction hF hαHat0 hαHat (e.xHat k) xStar
  rw [hgrad0, sub_zero] at hcontr
  have hx_eq : ∀ i : V, e.x k i = e.xHat k :=
    fun i ↦ coord_eq_xHat_of_pos hG hD hDiam e hk i
  have hzHat_eq : e.zHat (k + 1) = e.xHat k - (α / n) • globalGrad g (e.xHat k) := by
    rw [CoordAlg1Exec.zHat_apply]
    simp_rw [e.z_succ, hx_eq]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Finset.smul_sum,
      smul_sub, smul_smul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, globalGrad_apply]
    have h1 : (1 / n) * n = 1 := one_div_mul_cancel hn.ne'
    have h2 : (1 / n) * α = α / n := by ring
    rw [h1, one_smul, h2]
  have hq := (lemma1_high_dim_repair hG hD hDiam hΔ e (by omega : 1 ≤ k + 1)
    (Classical.arbitrary V)).2.1
  have hsplit : e.xHat (k + 1) - xStar =
      (e.xHat (k + 1) - e.zHat (k + 1)) +
        (e.xHat k - xStar - (α / n) • globalGrad g (e.xHat k)) := by
    rw [hzHat_eq]; abel
  have hmul_eq : μ * (α / n) = α * μ / n := by ring
  rw [hmul_eq] at hcontr
  have htri : ‖e.xHat (k + 1) - xStar‖ ≤
      (1 - α * μ / n) * ‖e.xHat k - xStar‖ + 2 * Real.sqrt p * Δ := by
    calc ‖e.xHat (k + 1) - xStar‖
        ≤ ‖e.xHat (k + 1) - e.zHat (k + 1)‖ +
            ‖e.xHat k - xStar - (α / n) • globalGrad g (e.xHat k)‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ 2 * Real.sqrt p * Δ + (1 - α * μ / n) * ‖e.xHat k - xStar‖ := add_le_add hq hcontr
      _ = (1 - α * μ / n) * ‖e.xHat k - xStar‖ + 2 * Real.sqrt p * Δ := add_comm _ _
  have hslack : 0 ≤ 4 * α * L / n * Real.sqrt p * Δ := by positivity
  linarith

end Errata

end Papers.arxiv_2504_16477
