module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Dymond and Olga Maleva, "Extreme non-differentiability of typical Lipschitz mappings",
arXiv:2504.04117, https://arxiv.org/abs/2504.04117 (published in Forum of Mathematics, Sigma 14
(2026) e93, DOI: 10.1017/fms.2026.10236). Original paper copyright (c) 2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2504_04117.LocalJohanisApprox
public import Papers.arxiv_2504_04117.SmoothApprox

import PaperLib.Analysis.Variational.Ekeland
import Papers.arxiv_2504_04117.Appendix
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Local Johanis Approximation Theorem

This file formalizes Theorem 5.5 (the local Johanis approximation theorem) and Lemma 5.6
(local smoothing around a subset) from Section 5 of Michael Dymond and Olga Maleva,
"Extreme non-differentiability of typical Lipschitz mappings" (`arXiv:2504.04117v1`).

## Main declarations

- `exists_uniformlyGateauxDiffOn_lipschitzOnWith_interiorShrink`: Theorem 5.5 on general separable
  Banach spaces, producing a `K`-Lipschitz mapping uniformly within `ε` of `f` that is uniformly
  Gâteaux differentiable on `interiorShrink Q ε`.
- `exists_contDiffOn_lipschitzOnWith_interiorShrink`: finite-dimensional `C¹` corollary of
  Theorem 5.5 (`ContDiffOn ℝ 1` on `interiorShrink Q ε`).
- `exists_contDiffOn_around_set_of_lipschitzOnWith`: Lemma 5.6 in finite-dimensional real normed
  spaces, smoothing a Lipschitz mapping on `Metric.thickening ρ E` while leaving it unchanged on
  `Q \ Metric.thickening ρ E`.
- `not_exists_differentiable_approx_norm_ellOne`, `not_exists_contDiffOn_johanis_ellOne`: Ekeland
  variational counterexample on `ℓ¹ = lp (fun _ : ℕ ↦ ℝ) 1` showing that no globally Fréchet
  differentiable or `C¹` functional uniformly approximates `x ↦ ‖x‖`, refuting the unqualified
  infinite-dimensional `C¹` conclusions of Theorem 5.5 and Lemma 5.6.

## Source correspondence

- `\label{eq:qeps}`: `interiorShrink` (defined and equipped with its inclusion/openness API in
  `Papers/arxiv_2504_04117/LocalJohanisApprox.lean` and re-exported here).
- `\label{thm:johanis}`: `exists_uniformlyGateauxDiffOn_lipschitzOnWith_interiorShrink`,
  `exists_contDiffOn_lipschitzOnWith_interiorShrink`,
  `not_exists_differentiable_approx_norm_ellOne`, `not_exists_contDiffOn_johanis_ellOne`.
- `\label{lemma:smooth_PlayerI's_mapping_around_E}`:
  `exists_contDiffOn_around_set_of_lipschitzOnWith`,
  `not_exists_differentiable_approx_norm_ellOne`, `not_exists_contDiffOn_johanis_ellOne`.

## Formalization Notes

- As documented in `Papers/arxiv_2504_04117/SmoothApprox.lean`, `\label{thm:johanis}` in `td25.tex`
  deduces $g \in C^1(Q_\varepsilon, Y)$ from uniform Gâteaux differentiability via
  `\label{lemma:uni_gat_implies_smooth}`. On `X = lp (fun _ : ℕ ↦ ℝ) 1` and `Y = ℝ`,
  `not_exists_differentiable_approx_norm_ellOne` and `not_exists_contDiffOn_johanis_ellOne` prove
  via Ekeland's variational principle that no Fréchet differentiable (hence no `C¹`) function
  uniformly approximates the `1`-Lipschitz norm `x ↦ ‖x‖` on `Q = Set.univ` (`Q_ε = Set.univ`).
  Under `[FiniteDimensional ℝ X]`, `exists_contDiffOn_lipschitzOnWith_interiorShrink` proves the
  `C¹` conclusion; for general separable Banach spaces `X`,
  `exists_uniformlyGateauxDiffOn_lipschitzOnWith_interiorShrink` establishes the full uniform
  Gâteaux differentiability, `K`-Lipschitz bound, and uniform `ε`-approximation conclusions
  (omitting the unused nonemptiness assumption `Q_ε ≠ ∅`, since the empty case holds with `g = f`).
- Similarly, `\label{lemma:smooth_PlayerI's_mapping_around_E}` in `td25.tex` is stated for a
  separable Banach space `X` assuming a locally finite $C^1$ partition of unity on
  $H = B_X(E, \rho)$ and appeals to `\label{thm:johanis}` for $C^1$ local approximations. On
  `X = lp (fun _ : ℕ ↦ ℝ) 1` with `Q = E = Set.univ`, `r = 2`, and `ρ = 1` (`H = Set.univ`, which
  admits the trivial smooth locally finite partition of unity `φ 0 = 1`, `φ (k + 1) = 0`),
  `not_exists_contDiffOn_johanis_ellOne` refutes the unqualified $C^1$ conclusion on $H$. Under
  `[FiniteDimensional ℝ X]`, `exists_countable_smooth_lipschitz_partitionOfUnity` supplies the
  smooth Lipschitz partition of unity unconditionally and
  `exists_contDiffOn_lipschitzOnWith_interiorShrink` supplies the $C^1$ local pieces, yielding
  `exists_contDiffOn_around_set_of_lipschitzOnWith` (without needing `E.Nonempty`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal NNReal

namespace Papers.arxiv_2504_04117

/-! ### Directional derivative extension helpers for Theorem 5.5 -/

section LocalJohanisHelpers

private lemma exists_tendsto_of_norm_sub_le_div_pow_two {Y : Type*}
    [NormedAddCommGroup Y] [CompleteSpace Y]
    {u : ℕ → Y} (C : ℝ) (hC : 0 ≤ C) {n₀ : ℕ}
    (hbd : ∀ m n, n₀ ≤ n → n ≤ m → ‖u m - u n‖ ≤ C / 2 ^ n) :
    ∃ y : Y, Tendsto u atTop (𝓝 y) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun η hη ↦ ?_)
  have htend0 : Tendsto (fun n : ℕ ↦ C / 2 ^ n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, inv_pow] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num))
  obtain ⟨N₀, hN₀⟩ := (htend0.eventually (gt_mem_nhds hη)).exists
  suffices H : ∀ m n, max N₀ n₀ ≤ m → max N₀ n₀ ≤ n → n ≤ m → dist (u m) (u n) < η from
    ⟨max N₀ n₀, fun m hm n hn ↦ by
      rcases le_total n m with hnm | hmn <;> [exact H m n hm hn hnm;
        exact (dist_comm _ _).trans_lt (H n m hn hm hmn)]⟩
  intro m n _ hn hnm; rw [dist_eq_norm]
  exact (hbd m n ((le_max_right _ _).trans hn) hnm).trans_lt ((div_le_div_of_nonneg_left hC
    (by positivity) (pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2)
      ((le_max_left _ _).trans hn))).trans_lt hN₀)

private lemma lineDeriv_lipschitz_and_norm {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : X → Y} {Qε Qε_cl : Set X} {K : ℝ≥0}
    (hQε_open : IsOpen Qε) (hQε_sub : Qε ⊆ Qε_cl) (hg_lip : LipschitzOnWith K g Qε_cl)
    {h : ℕ → X} (hh_norm : ∀ i, ‖h i‖ = 1) {D_vec : ℕ → X → Y}
    (hLine : ∀ i, ∀ x ∈ Qε, HasLineDerivAt ℝ g (D_vec i x) x (h i)) :
    (∀ x ∈ Qε, ∀ i j : ℕ, ‖D_vec i x - D_vec j x‖ ≤ (K : ℝ) * ‖h i - h j‖) ∧
    (∀ x ∈ Qε, ∀ i : ℕ, ‖D_vec i x‖ ≤ (K : ℝ)) := by
  have hrem_pt : ∀ x ∈ Qε, ∀ i : ℕ, ∀ c > 0, ∃ δ > 0, ∀ τ : ℝ, |τ| < δ →
      ‖g (x + τ • h i) - g x - τ • D_vec i x‖ ≤ c * |τ| := fun x hx i c hc ↦ by
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
      ((hasLineDerivAt_iff_isLittleO_nhds_zero.mp (hLine i x hx)).bound hc)
    refine ⟨δ, hδ_pos, fun τ hτ ↦ ?_⟩
    have hmem := hδ (by simpa [Metric.mem_ball, Real.dist_eq] using hτ)
    change ‖g (x + τ • h i) - g x - τ • D_vec i x‖ ≤ c * ‖τ‖ at hmem; rwa [Real.norm_eq_abs] at hmem
  refine ⟨fun x hx i j ↦ le_of_forall_pos_le_add fun η hη ↦ ?_,
    fun x hx i ↦ le_of_forall_pos_le_add fun η hη ↦ ?_⟩
  · obtain ⟨rx, hrx_pos, hrx⟩ := Metric.isOpen_iff.mp hQε_open x hx
    obtain ⟨δi, hδi_pos, hδi⟩ := hrem_pt x hx i (η / 2) (half_pos hη)
    obtain ⟨δj, hδj_pos, hδj⟩ := hrem_pt x hx j (η / 2) (half_pos hη)
    set τ : ℝ := min (rx / 2) (min (δi / 2) (δj / 2))
    have hτ_pos : 0 < τ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    have hmem : ∀ k, x + τ • h k ∈ Qε := fun k ↦ hrx (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hτ_pos.le, hh_norm k, mul_one]
      exact (min_le_left _ _).trans_lt (half_lt_self hrx_pos))
    have hi_rem : ‖g (x + τ • h i) - g x - τ • D_vec i x‖ ≤ (η / 2) * τ := by
      simpa [abs_of_pos hτ_pos] using hδi τ (by rw [abs_of_pos hτ_pos]; exact
        ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδi_pos))
    have hj_rem : ‖g (x + τ • h j) - g x - τ • D_vec j x‖ ≤ (η / 2) * τ := by
      simpa [abs_of_pos hτ_pos] using hδj τ (by rw [abs_of_pos hτ_pos]; exact
        ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδj_pos))
    have hlip_ij : ‖g (x + τ • h i) - g (x + τ • h j)‖ ≤ (K : ℝ) * (τ * ‖h i - h j‖) := by
      have h1 := hg_lip.norm_sub_le (hQε_sub (hmem i)) (hQε_sub (hmem j))
      rwa [show (x + τ • h i) - (x + τ • h j) = τ • (h i - h j) by rw [smul_sub]; abel,
        norm_smul, Real.norm_of_nonneg hτ_pos.le] at h1
    have hdecomp : τ • (D_vec i x - D_vec j x) = -(g (x + τ • h i) - g x - τ • D_vec i x) +
        (g (x + τ • h i) - g (x + τ • h j)) + (g (x + τ • h j) - g x - τ • D_vec j x) := by
      rw [smul_sub]; abel
    have hscaled : τ * ‖D_vec i x - D_vec j x‖ ≤ τ * ((K : ℝ) * ‖h i - h j‖ + η) := calc
      τ * ‖D_vec i x - D_vec j x‖ = ‖τ • (D_vec i x - D_vec j x)‖ := by
        rw [norm_smul, Real.norm_of_nonneg hτ_pos.le]
      _ ≤ ‖-(g (x + τ • h i) - g x - τ • D_vec i x)‖ + ‖g (x + τ • h i) - g (x + τ • h j)‖ +
            ‖g (x + τ • h j) - g x - τ • D_vec j x‖ := by
          rw [hdecomp]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (η / 2) * τ + (K : ℝ) * (τ * ‖h i - h j‖) + (η / 2) * τ := by rw [norm_neg]; linarith
      _ = τ * ((K : ℝ) * ‖h i - h j‖ + η) := by ring
    exact le_of_mul_le_mul_left hscaled hτ_pos
  · obtain ⟨rx, hrx_pos, hrx⟩ := Metric.isOpen_iff.mp hQε_open x hx
    obtain ⟨δi, hδi_pos, hδi⟩ := hrem_pt x hx i η hη
    set τ : ℝ := min (rx / 2) (δi / 2)
    have hτ_pos : 0 < τ := lt_min (by positivity) (by positivity)
    have hxi_mem : x + τ • h i ∈ Qε := hrx (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hτ_pos.le, hh_norm i, mul_one]
      exact (min_le_left _ _).trans_lt (half_lt_self hrx_pos))
    have hrem : ‖g (x + τ • h i) - g x - τ • D_vec i x‖ ≤ η * τ := by
      simpa [abs_of_pos hτ_pos] using hδi τ (by
        rw [abs_of_pos hτ_pos]; exact (min_le_right _ _).trans_lt (half_lt_self hδi_pos))
    have hlip_i : ‖g (x + τ • h i) - g x‖ ≤ (K : ℝ) * τ := by
      have h1 := hg_lip.norm_sub_le (hQε_sub hxi_mem) (hQε_sub hx)
      rwa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ_pos.le, hh_norm i, mul_one] at h1
    have hscaled : τ * ‖D_vec i x‖ ≤ τ * ((K : ℝ) + η) := calc
      τ * ‖D_vec i x‖ = ‖τ • D_vec i x‖ := by rw [norm_smul, Real.norm_of_nonneg hτ_pos.le]
      _ = ‖(g (x + τ • h i) - g x) - (g (x + τ • h i) - g x - τ • D_vec i x)‖ := by congr 1; abel
      _ ≤ ‖g (x + τ • h i) - g x‖ + ‖g (x + τ • h i) - g x - τ • D_vec i x‖ := norm_sub_le _ _
      _ ≤ (K : ℝ) * τ + η * τ := add_le_add hlip_i hrem
      _ = τ * ((K : ℝ) + η) := by ring
    exact le_of_mul_le_mul_left hscaled hτ_pos

private lemma exists_sphere_lineDeriv_ext {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {g : X → Y} {Qε Qε_cl : Set X} {K : ℝ≥0}
    (hQε_open : IsOpen Qε) (hQε_sub : Qε ⊆ Qε_cl) (hg_lip : LipschitzOnWith K g Qε_cl)
    {h : ℕ → X} (hh_sph : ∀ i, h i ∈ Metric.sphere (0 : X) 1)
    (hh_dense : ∀ u ∈ Metric.sphere (0 : X) 1, ∀ δ > 0, ∃ i : ℕ, ‖h i - u‖ < δ)
    {D_vec : ℕ → X → Y} (hLine : ∀ i, ∀ x ∈ Qε, HasLineDerivAt ℝ g (D_vec i x) x (h i)) :
    ∃ Φ_sph : X → X → Y,
      (∀ x ∈ Qε, ∀ i, Φ_sph x (h i) = D_vec i x) ∧
      (∀ x ∈ Qε, ∀ u ∈ Metric.sphere (0 : X) 1, ∀ v ∈ Metric.sphere (0 : X) 1,
        ‖Φ_sph x u - Φ_sph x v‖ ≤ (K : ℝ) * ‖u - v‖) ∧
      (∀ x ∈ Qε, ∀ u ∈ Metric.sphere (0 : X) 1, ‖Φ_sph x u‖ ≤ (K : ℝ)) ∧
      (∀ x ∈ Qε, ∀ u ∈ Metric.sphere (0 : X) 1, HasLineDerivAt ℝ g (Φ_sph x u) x u) := by
  have hh_norm : ∀ i, ‖h i‖ = 1 := fun i ↦ mem_sphere_zero_iff_norm.mp (hh_sph i)
  obtain ⟨hD_lip, hD_norm⟩ := lineDeriv_lipschitz_and_norm hQε_open hQε_sub hg_lip hh_norm hLine
  let Φ_sph : X → X → Y := fun x u ↦ limUnder (Filter.comap h (𝓝 u)) (fun i ↦ D_vec i x)
  have hcomap_neBot : ∀ u ∈ Metric.sphere (0 : X) 1, (Filter.comap h (𝓝 u)).NeBot := fun u hu ↦
    Filter.comap_neBot fun t ht ↦ by
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ht
      obtain ⟨i, hi⟩ := hh_dense u hu δ hδ
      exact ⟨i, hball (by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hi)⟩
  have hΦ_tend : ∀ x ∈ Qε, ∀ u ∈ Metric.sphere (0 : X) 1,
      Tendsto (fun i ↦ D_vec i x) (Filter.comap h (𝓝 u)) (𝓝 (Φ_sph x u)) := fun x hx u hu ↦ by
    have hne := hcomap_neBot u hu
    refine tendsto_nhds_limUnder (CompleteSpace.complete (Metric.cauchy_iff.mpr ⟨hne.map _,
      fun η hη ↦ ?_⟩))
    let δ : ℝ := η / (2 * ((K : ℝ) + 1))
    refine ⟨(fun i ↦ D_vec i x) '' (h ⁻¹' Metric.ball u δ),
      Filter.image_mem_map (Filter.preimage_mem_comap (Metric.ball_mem_nhds u (by positivity))), ?_⟩
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩; rw [dist_eq_norm]
    rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hi hj
    have hij : ‖h i - h j‖ < 2 * δ := by
      rw [norm_sub_rev (h j) u] at hj
      exact (norm_sub_le_norm_sub_add_norm_sub _ u _).trans_lt (by linarith)
    calc ‖D_vec i x - D_vec j x‖ ≤ (K : ℝ) * ‖h i - h j‖ := hD_lip x hx i j
      _ ≤ (K : ℝ) * (2 * δ) := mul_le_mul_of_nonneg_left hij.le K.coe_nonneg
      _ < ((K : ℝ) + 1) * (2 * δ) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = η := by dsimp [δ]; field_simp
  refine ⟨Φ_sph, fun x hx i ↦ ?_, fun x hx u hu v hv ↦ ?_, fun x hx u hu ↦ ?_,
      fun x hx u hu ↦ ?_⟩
  · have hne := hcomap_neBot (h i) (hh_sph i)
    refine tendsto_nhds_unique (hΦ_tend x hx (h i) (hh_sph i))
      (Metric.tendsto_nhds.mpr fun η hη ↦ ?_)
    let δ : ℝ := η / ((K : ℝ) + 1); have hδ_pos : 0 < δ := by positivity
    filter_upwards [Filter.preimage_mem_comap (Metric.ball_mem_nhds (h i) hδ_pos)] with j hj
    rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hj; rw [dist_eq_norm]
    calc ‖D_vec j x - D_vec i x‖ ≤ (K : ℝ) * ‖h j - h i‖ := hD_lip x hx j i
      _ ≤ (K : ℝ) * δ := mul_le_mul_of_nonneg_left hj.le K.coe_nonneg
      _ < ((K : ℝ) + 1) * δ := mul_lt_mul_of_pos_right (by linarith) hδ_pos
      _ = η := by dsimp [δ]; field_simp
  · refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have hne_u := hcomap_neBot u hu; have hne_v := hcomap_neBot v hv
    let δ : ℝ := η / (4 * ((K : ℝ) + 1)); have hδ_pos : 0 < δ := by positivity
    obtain ⟨i, hi1, hi2⟩ := ((Metric.tendsto_nhds.mp (hΦ_tend x hx u hu) (η / 4)
      (by positivity)).and (Filter.preimage_mem_comap (Metric.ball_mem_nhds u hδ_pos))).exists
    obtain ⟨j, hj1, hj2⟩ := ((Metric.tendsto_nhds.mp (hΦ_tend x hx v hv) (η / 4)
      (by positivity)).and (Filter.preimage_mem_comap (Metric.ball_mem_nhds v hδ_pos))).exists
    rw [dist_eq_norm] at hi1 hj1; rw [Metric.mem_ball, dist_eq_norm] at hi2 hj2
    have hij : ‖h i - h j‖ ≤ ‖u - v‖ + 2 * δ := by
      have htri := (norm_add_le (h i - u + (u - v)) (v - h j)).trans
        (add_le_add (norm_add_le (h i - u) (u - v)) le_rfl)
      rw [show h i - u + (u - v) + (v - h j) = h i - h j by abel, norm_sub_rev v (h j)] at htri
      linarith
    have hKδ : (K : ℝ) * δ ≤ η / 4 := calc
      (K : ℝ) * δ ≤ ((K : ℝ) + 1) * (η / (4 * ((K : ℝ) + 1))) :=
        mul_le_mul (by linarith) le_rfl hδ_pos.le (by positivity)
      _ = η / 4 := by field_simp
    calc ‖Φ_sph x u - Φ_sph x v‖
        ≤ ‖Φ_sph x u - D_vec i x‖ + ‖D_vec i x - D_vec j x‖ + ‖D_vec j x - Φ_sph x v‖ := by
          rw [show Φ_sph x u - Φ_sph x v =
              (Φ_sph x u - D_vec i x) + (D_vec i x - D_vec j x) + (D_vec j x - Φ_sph x v) by abel]
          exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ η / 4 + (K : ℝ) * (‖u - v‖ + 2 * δ) + η / 4 := by
          rw [norm_sub_rev (Φ_sph x u) (D_vec i x)]
          linarith [(hD_lip x hx i j).trans (mul_le_mul_of_nonneg_left hij K.coe_nonneg)]
      _ ≤ (K : ℝ) * ‖u - v‖ + η := by linarith
  · have hne := hcomap_neBot u hu
    exact le_of_tendsto (hΦ_tend x hx u hu).norm (Eventually.of_forall fun i ↦ hD_norm x hx i)
  · rw [hasLineDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro η hη; have hne := hcomap_neBot u hu
    let δu : ℝ := η / (3 * ((K : ℝ) + 1)); have hδu_pos : 0 < δu := by positivity
    obtain ⟨i, hi_d, hi_h⟩ := ((Metric.tendsto_nhds.mp (hΦ_tend x hx u hu) (η / 3)
      (by positivity)).and (Filter.preimage_mem_comap (Metric.ball_mem_nhds u hδu_pos))).exists
    rw [dist_eq_norm] at hi_d; rw [Metric.mem_ball, dist_eq_norm] at hi_h
    obtain ⟨rx, hrx_pos, hrx⟩ := Metric.isOpen_iff.mp hQε_open x hx
    obtain ⟨δi, hδi_pos, hδi⟩ := Metric.mem_nhds_iff.mp
      ((hasLineDerivAt_iff_isLittleO_nhds_zero.mp (hLine i x hx)).bound
        (by positivity : 0 < η / 3))
    refine Metric.mem_nhds_iff.mpr ⟨min rx δi, lt_min hrx_pos hδi_pos, fun τ hτ ↦ ?_⟩
    have hτ_rx : |τ| < rx := (show |τ| < min rx δi by
      simpa [Metric.mem_ball, Real.dist_eq] using hτ).trans_le (min_le_left _ _)
    have hxu : x + τ • u ∈ Qε := hrx (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        mem_sphere_zero_iff_norm.mp hu, mul_one]; exact hτ_rx)
    have hxi : x + τ • h i ∈ Qε := hrx (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        hh_norm i, mul_one]; exact hτ_rx)
    have h1 : ‖g (x + τ • u) - g (x + τ • h i)‖ ≤ (η / 3) * |τ| := by
      have hl := hg_lip.norm_sub_le (hQε_sub hxu) (hQε_sub hxi)
      rw [show (x + τ • u) - (x + τ • h i) = τ • (u - h i) by rw [smul_sub]; abel,
        norm_smul, Real.norm_eq_abs, norm_sub_rev u (h i)] at hl
      have hKδ : (K : ℝ) * ‖h i - u‖ ≤ η / 3 := calc
        (K : ℝ) * ‖h i - u‖ ≤ ((K : ℝ) + 1) * δu :=
          mul_le_mul (by linarith) hi_h.le (norm_nonneg _) (by positivity)
        _ = η / 3 := by dsimp [δu]; field_simp
      exact hl.trans (by
        rw [mul_comm |τ|, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hKδ (abs_nonneg _))
    have h2 : ‖g (x + τ • h i) - g x - τ • D_vec i x‖ ≤ (η / 3) * |τ| := by
      have hrem := hδi (Metric.ball_subset_ball (min_le_right _ _) hτ)
      change ‖g (x + τ • h i) - g x - τ • D_vec i x‖ ≤ (η / 3) * ‖τ‖ at hrem
      rwa [Real.norm_eq_abs] at hrem
    have h3 : ‖τ • (D_vec i x - Φ_sph x u)‖ ≤ (η / 3) * |τ| := by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right hi_d.le (abs_nonneg _)
    have hdecomp : g (x + τ • u) - g x - τ • Φ_sph x u =
        (g (x + τ • u) - g (x + τ • h i)) + (g (x + τ • h i) - g x - τ • D_vec i x) +
          τ • (D_vec i x - Φ_sph x u) := by rw [smul_sub]; abel
    change ‖g (x + τ • u) - g x - τ • Φ_sph x u‖ ≤ η * ‖τ‖; rw [Real.norm_eq_abs]
    calc ‖g (x + τ • u) - g x - τ • Φ_sph x u‖
        ≤ ‖g (x + τ • u) - g (x + τ • h i)‖ + ‖g (x + τ • h i) - g x - τ • D_vec i x‖ +
            ‖τ • (D_vec i x - Φ_sph x u)‖ := by
          rw [hdecomp]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ η * |τ| := by linarith

private lemma homogeneous_ext_props {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [DecidableEq X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : X → Y} {Qε : Set X} {K : ℝ≥0} {Φ_sph : X → X → Y}
    (hΦ_lip_sph : ∀ x ∈ Qε, ∀ u ∈ Metric.sphere (0 : X) 1, ∀ v ∈ Metric.sphere (0 : X) 1,
      ‖Φ_sph x u - Φ_sph x v‖ ≤ (K : ℝ) * ‖u - v‖)
    (hΦ_norm_sph : ∀ x ∈ Qε, ∀ u ∈ Metric.sphere (0 : X) 1, ‖Φ_sph x u‖ ≤ (K : ℝ))
    (hLine_sph : ∀ x ∈ Qε, ∀ u ∈ Metric.sphere (0 : X) 1, HasLineDerivAt ℝ g (Φ_sph x u) x u) :
    let Φ : X → X → Y := fun x v ↦ if v = 0 then 0 else ‖v‖ • Φ_sph x (‖v‖⁻¹ • v)
    (∀ x ∈ Qε, ∀ v : X, HasLineDerivAt ℝ g (Φ x v) x v) ∧
    (∀ x ∈ Qε, ∀ (t : ℝ) (v : X), Φ x (t • v) = t • Φ x v) ∧
    (∀ x ∈ Qε, ∀ v : X, ‖Φ x v‖ ≤ (K : ℝ) * ‖v‖) ∧
    (∀ x ∈ Qε, ∀ v₁ v₂ : X, ‖Φ x v₁ - Φ x v₂‖ ≤ 3 * (K : ℝ) * ‖v₁ - v₂‖) := by
  intro Φ
  have hLine_all : ∀ x ∈ Qε, ∀ v : X, HasLineDerivAt ℝ g (Φ x v) x v := fun x hx v ↦ by
    by_cases hv : v = 0
    · subst hv; simpa [Φ, HasLineDerivAt] using hasDerivAt_const (0 : ℝ) (g x)
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : X := ‖v‖⁻¹ • v
      have hu : u ∈ Metric.sphere (0 : X) 1 := by simp [u, norm_smul, inv_mul_cancel₀ hv_pos.ne']
      have hlu : HasDerivAt (fun τ : ℝ ↦ g (x + τ • u)) (Φ_sph x u) 0 := hLine_sph x hx u hu
      have hcomp : HasDerivAt (fun τ : ℝ ↦ g (x + (τ * ‖v‖) • u)) (‖v‖ • Φ_sph x u) 0 := by
        simpa [Function.comp_def, smul_eq_mul] using
          HasDerivAt.scomp (0 : ℝ) (by simpa using hlu) ((hasDerivAt_id (0 : ℝ)).mul_const ‖v‖)
      have heq : (fun τ : ℝ ↦ g (x + τ • v)) = fun τ : ℝ ↦ g (x + (τ * ‖v‖) • u) := by
        ext τ; simp [u, smul_smul, mul_assoc, mul_inv_cancel₀ hv_pos.ne']
      rw [HasLineDerivAt, heq]; simpa [Φ, hv, u] using hcomp
  have hΦ_smul : ∀ x ∈ Qε, ∀ (t : ℝ) (v : X), Φ x (t • v) = t • Φ x v := fun x hx t v ↦ by
    have hlv : HasDerivAt (fun τ : ℝ ↦ g (x + τ • v)) (Φ x v) 0 := hLine_all x hx v
    have h2 : HasLineDerivAt ℝ g (t • Φ x v) x (t • v) := by
      have hc := HasDerivAt.scomp (0 : ℝ) (by simpa using hlv) ((hasDerivAt_id (0 : ℝ)).mul_const t)
      have heq : (fun τ : ℝ ↦ g (x + τ • (t • v))) = fun τ : ℝ ↦ g (x + (τ * t) • v) := by
        ext τ; simp [smul_smul, mul_comm]
      rw [HasLineDerivAt, heq]; simpa [Function.comp_def, smul_eq_mul] using hc
    exact (hLine_all x hx (t • v)).unique h2
  have hΦ_norm : ∀ x ∈ Qε, ∀ v : X, ‖Φ x v‖ ≤ (K : ℝ) * ‖v‖ := fun x hx v ↦ by
    by_cases hv : v = 0
    · simp [Φ, hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hu : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : X) 1 := by
        simp [norm_smul, inv_mul_cancel₀ hv_pos.ne']
      rw [show Φ x v = ‖v‖ • Φ_sph x (‖v‖⁻¹ • v) by simp [Φ, hv],
        norm_smul, Real.norm_of_nonneg hv_pos.le, mul_comm (K : ℝ) ‖v‖]
      exact mul_le_mul_of_nonneg_left (hΦ_norm_sph x hx _ hu) hv_pos.le
  refine ⟨hLine_all, hΦ_smul, hΦ_norm, fun x hx v₁ v₂ ↦ ?_⟩
  by_cases hv1 : v₁ = 0
  · subst hv1; simpa [Φ] using (hΦ_norm x hx v₂).trans
      (mul_le_mul_of_nonneg_right (by linarith [K.coe_nonneg]) (norm_nonneg _))
  · by_cases hv2 : v₂ = 0
    · subst hv2; simpa [Φ] using (hΦ_norm x hx v₁).trans
        (mul_le_mul_of_nonneg_right (by linarith [K.coe_nonneg]) (norm_nonneg _))
    · have h1_pos : 0 < ‖v₁‖ := norm_pos_iff.mpr hv1
      have h2_pos : 0 < ‖v₂‖ := norm_pos_iff.mpr hv2
      let u₁ : X := ‖v₁‖⁻¹ • v₁; let u₂ : X := ‖v₂‖⁻¹ • v₂
      have hu₁ : u₁ ∈ Metric.sphere (0 : X) 1 := by
        simp [u₁, norm_smul, inv_mul_cancel₀ h1_pos.ne']
      have hu₂ : u₂ ∈ Metric.sphere (0 : X) 1 := by
        simp [u₂, norm_smul, inv_mul_cancel₀ h2_pos.ne']
      have hdecomp : Φ x v₁ - Φ x v₂ =
          (‖v₁‖ - ‖v₂‖) • Φ_sph x u₁ + ‖v₂‖ • (Φ_sph x u₁ - Φ_sph x u₂) := by
        rw [show Φ x v₁ = ‖v₁‖ • Φ_sph x u₁ by simp [Φ, hv1, u₁],
          show Φ x v₂ = ‖v₂‖ • Φ_sph x u₂ by simp [Φ, hv2, u₂], sub_smul, smul_sub]; abel
      have ht1 : ‖(‖v₁‖ - ‖v₂‖) • Φ_sph x u₁‖ ≤ (K : ℝ) * ‖v₁ - v₂‖ := by
        rw [norm_smul, Real.norm_eq_abs, mul_comm (K : ℝ)]
        exact mul_le_mul (abs_norm_sub_norm_le v₁ v₂) (hΦ_norm_sph x hx u₁ hu₁)
          (norm_nonneg _) (norm_nonneg _)
      have hu_diff : ‖v₂‖ * ‖u₁ - u₂‖ ≤ 2 * ‖v₁ - v₂‖ := by
        have heq : ‖v₂‖ • (u₁ - u₂) = (‖v₂‖ - ‖v₁‖) • u₁ + (v₁ - v₂) := by
          rw [smul_sub, sub_smul,
            show ‖v₁‖ • u₁ = v₁ by simp [u₁, smul_smul, mul_inv_cancel₀ h1_pos.ne'],
            show ‖v₂‖ • u₂ = v₂ by simp [u₂, smul_smul, mul_inv_cancel₀ h2_pos.ne']]; abel
        calc ‖v₂‖ * ‖u₁ - u₂‖ = ‖‖v₂‖ • (u₁ - u₂)‖ := by
              rw [norm_smul, Real.norm_of_nonneg h2_pos.le]
          _ ≤ ‖(‖v₂‖ - ‖v₁‖) • u₁‖ + ‖v₁ - v₂‖ := by rw [heq]; exact norm_add_le _ _
          _ = |‖v₂‖ - ‖v₁‖| * 1 + ‖v₁ - v₂‖ := by
              rw [norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp hu₁]
          _ ≤ 2 * ‖v₁ - v₂‖ := by linarith [abs_norm_sub_norm_le v₂ v₁, norm_sub_rev v₂ v₁]
      have ht2 : ‖‖v₂‖ • (Φ_sph x u₁ - Φ_sph x u₂)‖ ≤ 2 * (K : ℝ) * ‖v₁ - v₂‖ := by
        rw [norm_smul, Real.norm_of_nonneg h2_pos.le]
        calc ‖v₂‖ * ‖Φ_sph x u₁ - Φ_sph x u₂‖ ≤ ‖v₂‖ * ((K : ℝ) * ‖u₁ - u₂‖) :=
              mul_le_mul_of_nonneg_left (hΦ_lip_sph x hx u₁ hu₁ u₂ hu₂) h2_pos.le
          _ = (K : ℝ) * (‖v₂‖ * ‖u₁ - u₂‖) := by ring
          _ ≤ (K : ℝ) * (2 * ‖v₁ - v₂‖) := mul_le_mul_of_nonneg_left hu_diff K.coe_nonneg
          _ = 2 * (K : ℝ) * ‖v₁ - v₂‖ := by ring
      calc ‖Φ x v₁ - Φ x v₂‖ ≤ ‖(‖v₁‖ - ‖v₂‖) • Φ_sph x u₁‖ +
            ‖‖v₂‖ • (Φ_sph x u₁ - Φ_sph x u₂)‖ := by rw [hdecomp]; exact norm_add_le _ _
        _ ≤ 3 * (K : ℝ) * ‖v₁ - v₂‖ := by linarith

private lemma additivity_of_dense_sphere {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Qε : Set X} {K : ℝ≥0} {h : ℕ → X}
    (hh_dense : ∀ u ∈ Metric.sphere (0 : X) 1, ∀ δ > 0, ∃ i : ℕ, ‖h i - u‖ < δ)
    {Φ : X → X → Y}
    (hΦ_smul : ∀ x ∈ Qε, ∀ (t : ℝ) (v : X), Φ x (t • v) = t • Φ x v)
    (hΦ_lip : ∀ x ∈ Qε, ∀ v₁ v₂ : X, ‖Φ x v₁ - Φ x v₂‖ ≤ 3 * (K : ℝ) * ‖v₁ - v₂‖)
    (hΦ_add_hi : ∀ x ∈ Qε, ∀ i j : ℕ, ∀ α β : ℝ,
      Φ x (α • h i + β • h j) = α • Φ x (h i) + β • Φ x (h j))
    (hΦ0 : ∀ x ∈ Qε, Φ x 0 = 0) :
    ∀ x ∈ Qε, ∀ u v : X, Φ x (u + v) = Φ x u + Φ x v := by
  intro x hx u v
  by_cases hu0 : u = 0
  · subst hu0; simp [hΦ0 x hx]
  · by_cases hv0 : v = 0
    · subst hv0; simp [hΦ0 x hx]
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let u₀ : X := ‖u‖⁻¹ • u; let v₀ : X := ‖v‖⁻¹ • v
      have hu₀ : u₀ ∈ Metric.sphere (0 : X) 1 := by
        simp [u₀, norm_smul, inv_mul_cancel₀ hu_pos.ne']
      have hv₀ : v₀ ∈ Metric.sphere (0 : X) 1 := by
        simp [v₀, norm_smul, inv_mul_cancel₀ hv_pos.ne']
      rw [← norm_sub_eq_zero_iff]
      refine le_antisymm (le_of_forall_pos_le_add fun η hη ↦ ?_) (norm_nonneg _)
      let C_add : ℝ := 6 * ((K : ℝ) + 1) * (‖u‖ + ‖v‖ + 1); have hC_pos : 0 < C_add := by positivity
      let δ : ℝ := η / C_add; have hδ_pos : 0 < δ := div_pos hη hC_pos
      obtain ⟨i, hi⟩ := hh_dense u₀ hu₀ δ hδ_pos
      obtain ⟨j, hj⟩ := hh_dense v₀ hv₀ δ hδ_pos
      have hu_eq : ‖u‖ • u₀ = u := by simp [u₀, smul_smul, mul_inv_cancel₀ hu_pos.ne']
      have hv_eq : ‖v‖ • v₀ = v := by simp [v₀, smul_smul, mul_inv_cancel₀ hv_pos.ne']
      have hsum_approx : ‖(u + v) - (‖u‖ • h i + ‖v‖ • h j)‖ ≤ (‖u‖ + ‖v‖) * δ := calc
        ‖(u + v) - (‖u‖ • h i + ‖v‖ • h j)‖
            = ‖‖u‖ • (u₀ - h i) + ‖v‖ • (v₀ - h j)‖ := by
              congr 1; rw [smul_sub, smul_sub, hu_eq, hv_eq]; abel
        _ ≤ ‖‖u‖ • (u₀ - h i)‖ + ‖‖v‖ • (v₀ - h j)‖ := norm_add_le _ _
        _ = ‖u‖ * ‖h i - u₀‖ + ‖v‖ * ‖h j - v₀‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hu_pos.le,
              Real.norm_of_nonneg hv_pos.le, norm_sub_rev u₀, norm_sub_rev v₀]
        _ ≤ (‖u‖ + ‖v‖) * δ := by
            linarith [mul_le_mul_of_nonneg_left hi.le hu_pos.le,
              mul_le_mul_of_nonneg_left hj.le hv_pos.le]
      have h1 := (hΦ_lip x hx _ _).trans (mul_le_mul_of_nonneg_left hsum_approx (by positivity))
      have h2 : ‖Φ x (‖u‖ • h i) - Φ x u‖ ≤ 3 * (K : ℝ) * (‖u‖ * δ) := by
        refine (hΦ_lip x hx _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [show ‖u‖ • h i - u = ‖u‖ • (h i - u₀) by rw [smul_sub, hu_eq],
          norm_smul, Real.norm_of_nonneg hu_pos.le]
        exact mul_le_mul_of_nonneg_left hi.le hu_pos.le
      have h3 : ‖Φ x (‖v‖ • h j) - Φ x v‖ ≤ 3 * (K : ℝ) * (‖v‖ * δ) := by
        refine (hΦ_lip x hx _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [show ‖v‖ • h j - v = ‖v‖ • (h j - v₀) by rw [smul_sub, hv_eq],
          norm_smul, Real.norm_of_nonneg hv_pos.le]
        exact mul_le_mul_of_nonneg_left hj.le hv_pos.le
      have hdecomp : Φ x (u + v) - (Φ x u + Φ x v) =
          (Φ x (u + v) - Φ x (‖u‖ • h i + ‖v‖ • h j)) +
            (Φ x (‖u‖ • h i) - Φ x u) + (Φ x (‖v‖ • h j) - Φ x v) := by
        have hadd := hΦ_add_hi x hx i j ‖u‖ ‖v‖
        rw [← hΦ_smul x hx ‖u‖ (h i), ← hΦ_smul x hx ‖v‖ (h j)] at hadd
        rw [hadd]; abel
      calc ‖Φ x (u + v) - (Φ x u + Φ x v)‖
          ≤ ‖Φ x (u + v) - Φ x (‖u‖ • h i + ‖v‖ • h j)‖ +
              ‖Φ x (‖u‖ • h i) - Φ x u‖ + ‖Φ x (‖v‖ • h j) - Φ x v‖ := by
            rw [hdecomp]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ 6 * (K : ℝ) * (‖u‖ + ‖v‖) * δ := by linarith
        _ ≤ C_add * δ := mul_le_mul_of_nonneg_right
            (by dsimp [C_add]; nlinarith [K.coe_nonneg, norm_nonneg u, norm_nonneg v]) hδ_pos.le
        _ = 0 + η := by dsimp [δ]; rw [zero_add]; field_simp

private lemma quad_lin_comb_lineDeriv {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : X → Y} {Qε : Set X} (hQε_open : IsOpen Qε) {K : ℝ≥0}
    {h : ℕ → X} (hh_norm : ∀ i, ‖h i‖ = 1)
    {D_vec : ℕ → X → Y} {C_deriv M_quad : ℕ → ℝ}
    (hC_nonneg : ∀ i, 0 ≤ C_deriv i) (hM_nonneg : ∀ i, 0 ≤ M_quad i)
    (hD_lip_x : ∀ i, ∀ x ∈ Qε, ∀ y ∈ Qε,
      ‖D_vec i x - D_vec i y‖ ≤ (K : ℝ) * C_deriv i * ‖x - y‖)
    (hrem : ∀ i, ∀ x ∈ Qε, ∀ τ : ℝ, |τ| ≤ 1 → ENNReal.ofReal |τ| ≤ Metric.infEDist x Qεᶜ →
      ‖g (x + τ • h i) - g x - τ • D_vec i x‖ ≤ M_quad i * τ ^ 2)
    {x : X} (hx : x ∈ Qε) (i j : ℕ) (α β : ℝ) :
    HasLineDerivAt ℝ g (α • D_vec i x + β • D_vec j x) x (α • h i + β • h j) := by
  rw [hasLineDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro θ hθ
  obtain ⟨rx, hrx_pos, hrx⟩ := Metric.isOpen_iff.mp hQε_open x hx
  have hinf_half : ∀ y ∈ Metric.ball x (rx / 2), ENNReal.ofReal (rx / 2) ≤ Metric.infEDist y Qεᶜ :=
    fun y hy ↦ by
      rw [Metric.le_infEDist]; intro z hz; by_contra hlt; push Not at hlt
      have hyz : dist y z < rx / 2 := by
        simpa [edist_dist, ENNReal.ofReal_lt_ofReal_iff (half_pos hrx_pos)] using hlt
      refine hz (hrx (Metric.mem_ball.mpr ?_))
      calc dist z x ≤ dist z y + dist y x := dist_triangle z y x
        _ = dist y z + dist y x := by rw [dist_comm z y]
        _ < rx / 2 + rx / 2 := add_lt_add hyz hy
        _ = rx := add_halves rx
  let M_tot : ℝ := M_quad i * α ^ 2 + M_quad j * β ^ 2 + |α| * |β| * ((K : ℝ) * C_deriv j)
  have hM_tot_nn : 0 ≤ M_tot := by
    have := hM_nonneg i; have := hM_nonneg j; have := hC_nonneg j; positivity
  let A : ℝ := |α| + |β| + 1; have hA_pos : 0 < A := by positivity
  let τ₀ : ℝ := min ((rx / 2) / A) (min (1 / A) (θ / (M_tot + 1)))
  refine Metric.mem_nhds_iff.mpr
    ⟨τ₀, lt_min (by positivity) (lt_min (by positivity) (by positivity)), fun τ hτ ↦ ?_⟩
  have hτ_abs : |τ| < τ₀ := by simpa [Metric.mem_ball, Real.dist_eq] using hτ
  have hbd_le1 : ∀ c : ℝ, |c| ≤ A → |τ * c| ≤ 1 := fun c hc ↦ calc
    |τ * c| = |τ| * |c| := abs_mul _ _
    _ ≤ (1 / A) * A := mul_le_mul (hτ_abs.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
        hc (abs_nonneg _) (by positivity)
    _ = 1 := div_mul_cancel₀ 1 hA_pos.ne'
  have hτα_rx2 : |τ * α| < rx / 2 := calc
    |τ * α| = |τ| * |α| := abs_mul _ _
    _ ≤ |τ| * A := mul_le_mul_of_nonneg_left (by dsimp [A]; linarith [abs_nonneg β]) (abs_nonneg _)
    _ < ((rx / 2) / A) * A := mul_lt_mul_of_pos_right (hτ_abs.trans_le (min_le_left _ _)) hA_pos
    _ = rx / 2 := div_mul_cancel₀ (rx / 2) hA_pos.ne'
  have hτβ_rx2 : |τ * β| ≤ rx / 2 := calc
    |τ * β| = |τ| * |β| := abs_mul _ _
    _ ≤ ((rx / 2) / A) * A := mul_le_mul (hτ_abs.le.trans (min_le_left _ _))
        (by dsimp [A]; linarith [abs_nonneg α]) (abs_nonneg _) (by positivity)
    _ = rx / 2 := div_mul_cancel₀ (rx / 2) hA_pos.ne'
  let x₁ : X := x + (τ * α) • h i
  have hx₁_ball : x₁ ∈ Metric.ball x (rx / 2) := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      hh_norm i, mul_one]; exact hτα_rx2
  have hx₁_mem : x₁ ∈ Qε := hrx (Metric.ball_subset_ball (by linarith) hx₁_ball)
  have hs1 := hrem i x hx (τ * α) (hbd_le1 α (by dsimp [A]; linarith [abs_nonneg β]))
    ((ENNReal.ofReal_le_ofReal hτα_rx2.le).trans
      (hinf_half x (Metric.mem_ball_self (half_pos hrx_pos))))
  have hs2 := hrem j x₁ hx₁_mem (τ * β) (hbd_le1 β (by dsimp [A]; linarith [abs_nonneg α]))
    ((ENNReal.ofReal_le_ofReal hτβ_rx2).trans (hinf_half x₁ hx₁_ball))
  have hs3 : ‖(τ * β) • (D_vec j x₁ - D_vec j x)‖ ≤
      |α| * |β| * ((K : ℝ) * C_deriv j) * τ ^ 2 := by
    have hDx₁ : ‖D_vec j x₁ - D_vec j x‖ ≤ (K : ℝ) * C_deriv j * |τ * α| := by
      have hl := hD_lip_x j x₁ hx₁_mem x hx
      rwa [show x₁ - x = (τ * α) • h i by dsimp [x₁]; abel, norm_smul, Real.norm_eq_abs,
        hh_norm i, mul_one] at hl
    rw [norm_smul, Real.norm_eq_abs]
    calc |τ * β| * ‖D_vec j x₁ - D_vec j x‖ ≤ |τ * β| * ((K : ℝ) * C_deriv j * |τ * α|) :=
          mul_le_mul_of_nonneg_left hDx₁ (abs_nonneg _)
      _ = |α| * |β| * ((K : ℝ) * C_deriv j) * τ ^ 2 := by rw [abs_mul, abs_mul, ← sq_abs]; ring
  have hdecomp : g (x + τ • (α • h i + β • h j)) - g x - τ • (α • D_vec i x + β • D_vec j x) =
      (g (x₁ + (τ * β) • h j) - g x₁ - (τ * β) • D_vec j x₁) +
        (τ * β) • (D_vec j x₁ - D_vec j x) + (g x₁ - g x - (τ * α) • D_vec i x) := by
    have hx_pt : x₁ + (τ * β) • h j = x + τ • (α • h i + β • h j) := by
      dsimp [x₁]; rw [smul_add, smul_smul, smul_smul]; abel
    rw [hx_pt]; simp only [smul_add, smul_sub, smul_smul]; abel
  have hMτ : M_tot * |τ| ≤ θ := calc
    M_tot * |τ| ≤ (M_tot + 1) * (θ / (M_tot + 1)) := mul_le_mul (by linarith)
      (hτ_abs.le.trans ((min_le_right _ _).trans (min_le_right _ _))) (abs_nonneg τ) (by linarith)
    _ = θ := by field_simp
  change ‖g (x + τ • (α • h i + β • h j)) - g x - τ • (α • D_vec i x + β • D_vec j x)‖ ≤ θ * ‖τ‖
  rw [Real.norm_eq_abs]
  have hsq : |τ| * |τ| = τ ^ 2 := by rw [← sq, sq_abs]
  calc ‖g (x + τ • (α • h i + β • h j)) - g x - τ • (α • D_vec i x + β • D_vec j x)‖
      ≤ ‖g (x₁ + (τ * β) • h j) - g x₁ - (τ * β) • D_vec j x₁‖ +
          ‖(τ * β) • (D_vec j x₁ - D_vec j x)‖ + ‖g x₁ - g x - (τ * α) • D_vec i x‖ := by
        rw [hdecomp]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ M_quad j * (τ * β) ^ 2 + |α| * |β| * ((K : ℝ) * C_deriv j) * τ ^ 2 +
          M_quad i * (τ * α) ^ 2 := by linarith
    _ = (M_tot * |τ|) * |τ| := by rw [mul_assoc M_tot, hsq]; dsimp [M_tot]; ring
    _ ≤ θ * |τ| := mul_le_mul_of_nonneg_right hMτ (abs_nonneg _)

private lemma uniform_gateaux_of_dense_sphere {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : X → Y} {D : X → (X →L[ℝ] Y)} {Qε Qε_cl : Set X} {K : ℝ≥0}
    (hLine : ∀ x ∈ Qε, ∀ v : X, HasLineDerivAt ℝ g (D x v) x v)
    (hg_lip : LipschitzOnWith K g Qε_cl)
    (hQε_cl : ∀ x ∈ Qε, ∀ v : X, ENNReal.ofReal ‖v‖ ≤ Metric.infEDist x Qεᶜ → x + v ∈ Qε_cl)
    {h : ℕ → X} (hh_norm : ∀ i, ‖h i‖ = 1)
    (hh_dense : ∀ u ∈ Metric.sphere (0 : X) 1, ∀ δ > 0, ∃ i : ℕ, ‖h i - u‖ < δ)
    {M_quad : ℕ → ℝ} (hM_nn : ∀ i, 0 ≤ M_quad i)
    (hD_norm : ∀ {x}, x ∈ Qε → ‖D x‖ ≤ (K : ℝ))
    (hrem : ∀ i, ∀ x ∈ Qε, ∀ τ : ℝ, |τ| ≤ 1 → ENNReal.ofReal |τ| ≤ Metric.infEDist x Qεᶜ →
      ‖g (x + τ • h i) - g x - τ • D x (h i)‖ ≤ M_quad i * τ ^ 2) :
    IsUniformlyGateauxDiffOn g D Qε := by
  refine ⟨hLine, fun u hu θ hθ ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := hh_dense u hu (θ / (4 * ((K : ℝ) + 1))) (by positivity)
  let δ : ℝ := min 1 (θ / (2 * (M_quad i₀ + 1)))
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos hθ (by linarith [hM_nn i₀]))
  refine ⟨δ, hδ_pos, fun x hx t ht ↦ ?_⟩
  have ht_inf : ENNReal.ofReal |t| ≤ Metric.infEDist x Qεᶜ := ht.trans (min_le_left _ _)
  have ht_δ : |t| ≤ δ := (ENNReal.ofReal_le_ofReal_iff hδ_pos.le).mp (ht.trans (min_le_right _ _))
  have hxtu_cl : x + t • u ∈ Qε_cl := hQε_cl x hx (t • u) (by
    rwa [norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp hu, mul_one])
  have hxti_cl : x + t • h i₀ ∈ Qε_cl := hQε_cl x hx (t • h i₀) (by
    rwa [norm_smul, Real.norm_eq_abs, hh_norm i₀, mul_one])
  have hKδ : (K : ℝ) * ‖h i₀ - u‖ ≤ θ / 4 := calc
    (K : ℝ) * ‖h i₀ - u‖ ≤ ((K : ℝ) + 1) * (θ / (4 * ((K : ℝ) + 1))) :=
      mul_le_mul (by linarith) hi₀.le (norm_nonneg _) (by positivity)
    _ = θ / 4 := by field_simp
  have h1 : ‖g (x + t • u) - g (x + t • h i₀)‖ ≤ (θ / 4) * |t| := by
    have hl := hg_lip.norm_sub_le hxtu_cl hxti_cl
    rw [show (x + t • u) - (x + t • h i₀) = t • (u - h i₀) by rw [smul_sub]; abel,
      norm_smul, Real.norm_eq_abs, norm_sub_rev u (h i₀)] at hl
    exact hl.trans (by
      rw [mul_comm |t|, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hKδ (abs_nonneg t))
  have h2 : ‖g (x + t • h i₀) - g x - t • D x (h i₀)‖ ≤ (θ / 2) * |t| := calc
    ‖g (x + t • h i₀) - g x - t • D x (h i₀)‖ ≤ M_quad i₀ * t ^ 2 :=
      hrem i₀ x hx t (ht_δ.trans (min_le_left _ _)) ht_inf
    _ = (M_quad i₀ * |t|) * |t| := by rw [← sq_abs t]; ring
    _ ≤ (θ / 2) * |t| := mul_le_mul_of_nonneg_right (calc
        M_quad i₀ * |t| ≤ (M_quad i₀ + 1) * (θ / (2 * (M_quad i₀ + 1))) :=
          mul_le_mul (by linarith) (ht_δ.trans (min_le_right _ _)) (abs_nonneg t)
            (by linarith [hM_nn i₀])
        _ = θ / 2 := by
          have hne : M_quad i₀ + 1 ≠ 0 := by linarith [hM_nn i₀]
          rw [mul_div_assoc', mul_comm 2 (M_quad i₀ + 1), ← div_div, mul_div_cancel_left₀ _ hne])
      (abs_nonneg t)
  have h3 : ‖t • (D x (h i₀) - D x u)‖ ≤ (θ / 4) * |t| := by
    rw [norm_smul, Real.norm_eq_abs, ← map_sub, mul_comm]
    exact mul_le_mul_of_nonneg_right (((D x).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right (hD_norm hx) (norm_nonneg _)).trans hKδ)) (abs_nonneg t)
  have hdecomp : g (x + t • u) - g x - t • D x u =
      (g (x + t • u) - g (x + t • h i₀)) + (g (x + t • h i₀) - g x - t • D x (h i₀)) +
        t • (D x (h i₀) - D x u) := by rw [smul_sub]; abel
  calc ‖g (x + t • u) - g x - t • D x u‖
      ≤ ‖g (x + t • u) - g (x + t • h i₀)‖ + ‖g (x + t • h i₀) - g x - t • D x (h i₀)‖ +
          ‖t • (D x (h i₀) - D x u)‖ := by
        rw [hdecomp]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ θ * |t| := by linarith

end LocalJohanisHelpers

/-! ### Theorem 5.5: Local Johanis theorem -/

section LocalJohanisTheorem

/-- Local Johanis approximation on separable Banach spaces: for a separable real Banach space `X`,
a real Banach space `Y`, a `K`-Lipschitz mapping `f : X → Y` on `Q`, and `ε > 0`, there exist
`g : X → Y` and `D : X → (X →L[ℝ] Y)` such that `g` is `K`-Lipschitz, continuous, uniformly within
`ε` of `f`, and uniformly Gâteaux differentiable with Gâteaux derivative `D` on
`interiorShrink Q ε`. -/
theorem exists_uniformlyGateauxDiffOn_lipschitzOnWith_interiorShrink {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {Q : Set X} {K : ℝ≥0} {f : X → Y} (hf : LipschitzOnWith K f Q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : X → Y) (D : X → (X →L[ℝ] Y)),
      LipschitzOnWith K g (interiorShrink Q ε) ∧
      IsUniformlyGateauxDiffOn g D (interiorShrink Q ε) ∧
      ContinuousOn g (interiorShrink Q ε) ∧
      ∀ x ∈ interiorShrink Q ε, ‖g x - f x‖ ≤ ε := by
  let Qε : Set X := interiorShrink Q ε
  rcases subsingleton_or_nontrivial X with hX | hX
  · refine ⟨f, 0, hf.mono (interiorShrink_subset Q ε), ⟨fun x _ v ↦ ?_, fun h hh ↦ ?_⟩,
      hf.continuousOn.mono (interiorShrink_subset Q ε), fun x _ ↦ by simpa using hε.le⟩
    · rw [Subsingleton.elim v 0]
      simpa [HasLineDerivAt] using hasDerivAt_const (0 : ℝ) (f x)
    · rw [mem_sphere_zero_iff_norm, Subsingleton.elim h 0, norm_zero] at hh; norm_num at hh
  · obtain ⟨s₀, hs₀⟩ := (NormedSpace.sphere_nonempty (E := X)).mpr (zero_le_one : (0 : ℝ) ≤ 1)
    have : Nonempty (Metric.sphere (0 : X) 1) := ⟨⟨s₀, hs₀⟩⟩
    obtain ⟨hs, hdense⟩ := TopologicalSpace.exists_dense_seq (Metric.sphere (0 : X) 1)
    let h : ℕ → X := fun i ↦ (hs i).1
    have hh_sph : ∀ i, h i ∈ Metric.sphere (0 : X) 1 := fun i ↦ (hs i).2
    have hh_norm : ∀ i, ‖h i‖ = 1 := fun i ↦ mem_sphere_zero_iff_norm.mp (hh_sph i)
    have hh_norm_le : ∀ i, ‖h i‖ ≤ 1 := fun i ↦ (hh_norm i).le
    have hh_dense : ∀ u ∈ Metric.sphere (0 : X) 1, ∀ δ > 0, ∃ i : ℕ, ‖h i - u‖ < δ :=
      fun u hu δ hδ ↦ let ⟨i, hi⟩ := Metric.denseRange_iff.mp hdense ⟨u, hu⟩ δ hδ
      ⟨i, by rwa [norm_sub_rev, ← dist_eq_norm]⟩
    let r : ℕ → ℝ := fun i ↦ ε / (2 * ((K : ℝ) + 1) * 2 ^ (i + 1))
    have hr : ∀ i, r i = ε / (2 * ((K : ℝ) + 1) * 2 ^ (i + 1)) := fun _ ↦ rfl
    have hr_pos : ∀ i, 0 < r i := fun i ↦ by dsimp [r]; positivity
    let φ : ℕ → ℝ → ℝ := fun i ↦ bumpMollifier (r i) (hr_pos i)
    have hφ_eq : ∀ i, φ i = bumpMollifier (r i) (hr_pos i) := fun _ ↦ rfl
    let Qε_cl : Set X := {z : X | ENNReal.ofReal ε ≤ Metric.infEDist z Qᶜ}
    have hQε_sub : Qε ⊆ Qε_cl := fun _ hx ↦ hx.2.le
    let g_seq : ℕ → X → Y := fun n x ↦ johanisApprox f h φ n x
    have hg_conv : ∀ z ∈ Qε_cl, ∃ y : Y, Tendsto (fun n ↦ g_seq n z) atTop (𝓝 y) := fun z hz ↦
      exists_tendsto_of_norm_sub_le_div_pow_two (ε / 2) (by positivity) (n₀ := 0)
        fun m n _ hnm ↦ by
          simpa [div_div] using johanisApprox_cauchy_of_le hf hε hh_norm_le hr hr_pos φ hφ_eq hz hnm
    let g : X → Y := fun z ↦ if z ∈ Qε_cl then limUnder atTop (fun n ↦ g_seq n z) else f z
    have hg_tend : ∀ z ∈ Qε_cl, Tendsto (fun n ↦ g_seq n z) atTop (𝓝 (g z)) := fun z hz ↦ by
      simpa [g, hz] using tendsto_nhds_limUnder (hg_conv z hz)
    have hg_lip_cl : LipschitzOnWith K g Qε_cl := by
      rw [lipschitzOnWith_iff_norm_sub_le]; intro x hx y hy
      exact le_of_tendsto ((hg_tend x hx).sub (hg_tend y hy)).norm (Eventually.of_forall fun n ↦
        johanisApprox_lipschitz_of_le hf hε hh_norm_le hr hr_pos φ hφ_eq hx hy n)
    have hg_approx : ∀ x ∈ Qε, ‖g x - f x‖ ≤ ε := fun x hx ↦ by
      have h1 := johanisApprox_one_sub_le_of_le hf hε hh_norm_le hr hr_pos φ hφ_eq (hQε_sub hx)
      have h2 : ‖g x - g_seq 1 x‖ ≤ ε / 4 := by
        refine le_of_tendsto (((hg_tend x (hQε_sub hx)).sub tendsto_const_nhds).norm)
          (Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
        have hb := johanisApprox_cauchy_of_le hf hε hh_norm_le hr hr_pos φ hφ_eq (hQε_sub hx) hm
        linarith
      exact (norm_sub_le_norm_sub_add_norm_sub (g x) (g_seq 1 x) (f x)).trans (by linarith)
    choose C_lip hC_lip using fun i : ℕ ↦
      ((bumpMollifier_contDiff (hr_pos i)).deriv' (n := 1)).lipschitzWith_of_hasCompactSupport
        (bumpMollifier_deriv_hasCompactSupport (hr_pos i)) one_ne_zero
    let C_deriv : ℕ → ℝ := fun i ↦ ∫ s : ℝ, |deriv (φ i) s|
    have hC_deriv_nonneg : ∀ i, 0 ≤ C_deriv i := fun i ↦ integral_nonneg fun _ ↦ abs_nonneg _
    let hLine_data := fun i₀ ↦
      johanisDerivApprox_cauchy_and_lip hf hε hh_norm_le hr hr_pos φ hφ_eq i₀
    let D_vec : ℕ → X → Y := fun i₀ x ↦ limUnder atTop (fun n ↦ johanisDerivApprox f h φ i₀ n x)
    have hD_conv : ∀ i₀, ∀ x ∈ Qε,
        ∃ y : Y, Tendsto (fun n ↦ johanisDerivApprox f h φ i₀ n x) atTop (𝓝 y) := fun i₀ x hx ↦
      exists_tendsto_of_norm_sub_le_div_pow_two (C_deriv i₀ * ε / 2)
        (mul_nonneg (mul_nonneg (hC_deriv_nonneg i₀) hε.le) (by norm_num)) (n₀ := i₀ + 1)
        fun m n hn hnm ↦ by
          simpa [div_div] using
            (hLine_data i₀).1 x hx m n (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hn) hnm
    have hD_tend : ∀ i₀, ∀ x ∈ Qε,
        Tendsto (fun n ↦ johanisDerivApprox f h φ i₀ n x) atTop (𝓝 (D_vec i₀ x)) :=
      fun i₀ x hx ↦ tendsto_nhds_limUnder (hD_conv i₀ x hx)
    have hD_lip_x : ∀ i₀, ∀ x ∈ Qε, ∀ y ∈ Qε,
        ‖D_vec i₀ x - D_vec i₀ y‖ ≤ (K : ℝ) * C_deriv i₀ * ‖x - y‖ := fun i₀ x hx y hy ↦
      le_of_tendsto ((hD_tend i₀ x hx).sub (hD_tend i₀ y hy)).norm
        (Filter.eventually_atTop.mpr ⟨i₀ + 1, fun n hn ↦
          (hLine_data i₀).2 x y hx hy n (Nat.lt_of_lt_of_le (Nat.lt_succ_self i₀) hn)⟩)
    let M_quad : ℕ → ℝ := fun i ↦ (2 * (r i + 1)) * (C_lip i : ℝ) * ((K : ℝ) * (1 + ε / 2))
    have hM_quad_nonneg : ∀ i, 0 ≤ M_quad i := fun i ↦ by
      have := (hr_pos i).le; dsimp [M_quad]; positivity
    have hrem_g : ∀ i₀, ∀ x ∈ Qε, ∀ τ : ℝ, |τ| ≤ 1 →
        ENNReal.ofReal |τ| ≤ Metric.infEDist x Qεᶜ →
          ‖g (x + τ • h i₀) - g x - τ • D_vec i₀ x‖ ≤ M_quad i₀ * τ ^ 2 := by
      intro i₀ x hx τ hτ1 hτ
      have hxτ_cl : x + τ • h i₀ ∈ Qε_cl := closed_infEDist_compl_ge_of_le_infEDist_shrink hx
        (by rw [norm_smul, Real.norm_eq_abs, hh_norm i₀, mul_one]; exact hτ)
      refine le_of_tendsto ((((hg_tend _ hxτ_cl).sub (hg_tend _ (hQε_sub hx))).sub
        (tendsto_const_nhds.smul (hD_tend i₀ x hx))).norm)
        (Filter.eventually_atTop.mpr ⟨i₀ + 1, fun n hn ↦ ?_⟩)
      have hrem_n := johanisApprox_rem_bound hf hε hh_norm_le hr hr_pos φ hφ_eq i₀ hx
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self i₀) hn) hτ
      refine hrem_n.trans ((mul_le_mul_of_nonneg_right
        (integral_abs_bumpMollifier_sub_sub_deriv_le (hr_pos i₀) (hC_lip i₀) τ)
        (by positivity)).trans ?_)
      rw [show (2 * (r i₀ + |τ|)) * ((C_lip i₀ : ℝ) * τ ^ 2) * ((K : ℝ) * (|τ| + ε / 2)) =
          ((2 * (r i₀ + |τ|)) * (C_lip i₀ : ℝ) * ((K : ℝ) * (|τ| + ε / 2))) * τ ^ 2 by ring]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      dsimp [M_quad]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (C_lip i₀).coe_nonneg)
        (mul_le_mul_of_nonneg_left (by linarith) K.coe_nonneg)
        (by positivity) (by have := (hr_pos i₀).le; positivity)
    have hLine_hi : ∀ i₀, ∀ x ∈ Qε, HasLineDerivAt ℝ g (D_vec i₀ x) x (h i₀) := by
      intro i₀ x hx
      rw [hasLineDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro θ hθ
      obtain ⟨rx, hrx_pos, hrx⟩ := Metric.isOpen_iff.mp (isOpen_interiorShrink Q ε) x hx
      have hinf_rx : ENNReal.ofReal rx ≤ Metric.infEDist x Qεᶜ := by
        rw [Metric.le_infEDist]; intro z hz; by_contra hlt; push Not at hlt
        exact hz (hrx (by simpa [Metric.mem_ball, edist_dist,
          ENNReal.ofReal_lt_ofReal_iff hrx_pos, dist_comm] using hlt))
      let δ : ℝ := min rx (min 1 (θ / (M_quad i₀ + 1)))
      refine Metric.mem_nhds_iff.mpr
        ⟨δ, lt_min hrx_pos (lt_min one_pos (div_pos hθ (by linarith [hM_quad_nonneg i₀]))),
          fun τ hτ ↦ ?_⟩
      have hτ_abs : |τ| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hτ
      have hMτ : M_quad i₀ * |τ| ≤ θ := calc
        M_quad i₀ * |τ| ≤ (M_quad i₀ + 1) * (θ / (M_quad i₀ + 1)) :=
          mul_le_mul (by linarith) (hτ_abs.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
            (abs_nonneg τ) (by linarith [hM_quad_nonneg i₀])
        _ = θ := by
          have hne : M_quad i₀ + 1 ≠ 0 := by linarith [hM_quad_nonneg i₀]
          rw [mul_div_cancel₀ _ hne]
      change ‖g (x + τ • h i₀) - g x - τ • D_vec i₀ x‖ ≤ θ * ‖τ‖; rw [Real.norm_eq_abs]
      calc ‖g (x + τ • h i₀) - g x - τ • D_vec i₀ x‖
          ≤ M_quad i₀ * τ ^ 2 := hrem_g i₀ x hx τ
            (hτ_abs.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
            ((ENNReal.ofReal_le_ofReal (hτ_abs.le.trans (min_le_left _ _))).trans hinf_rx)
        _ = (M_quad i₀ * |τ|) * |τ| := by rw [← sq_abs τ]; ring
        _ ≤ θ * |τ| := mul_le_mul_of_nonneg_right hMτ (abs_nonneg _)
    obtain ⟨Φ_sph, hΦ_sph_hi, hΦ_sph_lip, hΦ_sph_norm, hLine_sph⟩ :=
      exists_sphere_lineDeriv_ext (isOpen_interiorShrink Q ε) hQε_sub hg_lip_cl hh_sph hh_dense
        hLine_hi
    classical
    let Φ : X → X → Y := fun x v ↦ if v = 0 then 0 else ‖v‖ • Φ_sph x (‖v‖⁻¹ • v)
    obtain ⟨hLine_all, hΦ_smul, hΦ_norm, hΦ_lip⟩ :=
      homogeneous_ext_props hΦ_sph_lip hΦ_sph_norm hLine_sph
    have hΦ_hi : ∀ x ∈ Qε, ∀ i, Φ x (h i) = D_vec i x := fun x hx i ↦ by
      have hne : h i ≠ 0 := fun h0 ↦ by have := hh_norm i; simp [h0] at this
      simp [Φ, hne, hh_norm i, hΦ_sph_hi x hx i]
    have hΦ_add := additivity_of_dense_sphere hh_dense hΦ_smul hΦ_lip (fun x hx i j α β ↦ by
      have hLw := quad_lin_comb_lineDeriv (isOpen_interiorShrink Q ε) hh_norm hC_deriv_nonneg
        hM_quad_nonneg hD_lip_x hrem_g hx i j α β
      have huniq : Φ x (α • h i + β • h j) = α • D_vec i x + β • D_vec j x :=
        (hLine_all x hx _).unique hLw
      change Φ x (α • h i + β • h j) = α • Φ x (h i) + β • Φ x (h j)
      rw [huniq, hΦ_hi x hx i, hΦ_hi x hx j]) (fun _ _ ↦ by simp only [↓reduceIte])
    let D : X → (X →L[ℝ] Y) := fun x ↦
      if hx : x ∈ Qε then
        LinearMap.mkContinuous { toFun := Φ x, map_add' := hΦ_add x hx, map_smul' := hΦ_smul x hx }
          (K : ℝ) (hΦ_norm x hx)
      else 0
    have hD_apply : ∀ {x : X}, x ∈ Qε → ∀ v : X, D x v = Φ x v := fun {x} hx v ↦ by simp [D, hx]
    have hg_ug := uniform_gateaux_of_dense_sphere (D := D)
      (fun x hx v ↦ by simpa [hD_apply hx v] using hLine_all x hx v) hg_lip_cl
      (fun x hx v hv ↦ closed_infEDist_compl_ge_of_le_infEDist_shrink hx hv) hh_norm hh_dense
      hM_quad_nonneg (fun {x} hx ↦ by
        dsimp only [D]; rw [dite_eq_left_of_eq_true (eq_true hx)]
        exact LinearMap.mkContinuous_norm_le _ K.coe_nonneg _)
      (fun i x hx τ hτ1 hτ ↦ by
        rw [hD_apply hx (h i), hΦ_hi x hx i]; exact hrem_g i x hx τ hτ1 hτ)
    exact ⟨g, D, hg_lip_cl.mono hQε_sub, hg_ug, (hg_lip_cl.mono hQε_sub).continuousOn, hg_approx⟩

end LocalJohanisTheorem

/-! ### Finite-dimensional `C¹` Local Johanis and Lemma 5.6 -/

section LocalJohanisSmooth

/-- Finite-dimensional `C¹` local Johanis approximation: when `X` is a finite-dimensional real
normed space and `Y` is a real Banach space, any `K`-Lipschitz mapping `f : X → Y` on `Q` admits
for every `ε > 0` a `K`-Lipschitz, `C¹`, and uniformly Gâteaux differentiable approximation `g`
within `ε` of `f` on `interiorShrink Q ε`. -/
theorem exists_contDiffOn_lipschitzOnWith_interiorShrink {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {Q : Set X} {K : ℝ≥0} {f : X → Y} (hf : LipschitzOnWith K f Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X → Y, LipschitzOnWith K g (interiorShrink Q ε) ∧
      ContDiffOn ℝ 1 g (interiorShrink Q ε) ∧
      IsUniformlyGateauxDiffOn g (fderiv ℝ g) (interiorShrink Q ε) ∧
      ∀ x ∈ interiorShrink Q ε, ‖g x - f x‖ ≤ ε := by
  obtain ⟨g, D, hg_lip, hg_ug, _, hg_err⟩ :=
    exists_uniformlyGateauxDiffOn_lipschitzOnWith_interiorShrink hf hε
  obtain ⟨hg_cd, hg_has⟩ := contDiffOn_and_hasFDerivAt_of_isUniformlyGateauxDiffOn
    (isOpen_interiorShrink Q ε) hg_ug
  have hD_eq : ∀ x ∈ interiorShrink Q ε, fderiv ℝ g x = D x :=
    fun x hx ↦ (hg_has x hx).fderiv
  have hg_ug' : IsUniformlyGateauxDiffOn g (fderiv ℝ g) (interiorShrink Q ε) :=
    ⟨fun x hx ↦ hD_eq x hx ▸ hg_ug.1 x hx, fun h hh ε' hε' ↦ by
      obtain ⟨δ, hδ_pos, hδ⟩ := hg_ug.2 h hh ε' hε'
      exact ⟨δ, hδ_pos, fun x hx t ht ↦ hD_eq x hx ▸ hδ x hx t ht⟩⟩
  exact ⟨g, hg_lip, hg_cd, hg_ug', hg_err⟩

private lemma exists_lipschitzOnWith_closure_extend {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] [CompleteSpace Y] {Q : Set X} {K : ℝ≥0} {f : X → Y}
    (hf : LipschitzOnWith K f Q) :
    ∃ fbar : X → Y, LipschitzOnWith K fbar (closure Q) ∧ Set.EqOn fbar f Q := by
  let s : Set (closure Q) := Subtype.val ⁻¹' Q
  have hs_dense : Dense s := fun x ↦ by
    rw [mem_closure_iff]; intro U hU hxU
    obtain ⟨V, hV_open, hUV⟩ := isOpen_induced_iff.mp hU
    obtain ⟨q, hqV, hqQ⟩ := mem_closure_iff.mp x.2 V hV_open (by rwa [← hUV] at hxU)
    exact ⟨⟨q, subset_closure hqQ⟩, by rwa [← hUV], hqQ⟩
  let f₀ : s → Y := fun x ↦ f x.1.1
  have hf₀_uc : UniformContinuous f₀ := (lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
    simpa [f₀, Subtype.dist_eq] using hf.dist_le_mul x.1.1 x.2 y.1.1 y.2).uniformContinuous
  let fbar_cl : closure Q → Y := hs_dense.extend f₀
  classical
  let fbar : X → Y := fun x ↦ if hx : x ∈ closure Q then fbar_cl ⟨x, hx⟩ else 0
  have heq_Q : Set.EqOn fbar f Q := fun q hq ↦ by
    simpa [fbar, subset_closure hq, f₀] using
      hs_dense.extend_of_ind hf₀_uc ⟨⟨q, subset_closure hq⟩, hq⟩
  have hfbar_contOn : ContinuousOn fbar (closure Q) :=
    continuousOn_iff_continuous_domRestrict.mpr
      ((hs_dense.uniformContinuous_extend hf₀_uc).continuous.congr fun x ↦ by
        dsimp [fbar, fbar_cl]; simp [x.2])
  have hfbar_lip_Q : LipschitzOnWith K fbar Q := lipschitzOnWith_iff_norm_sub_le.mpr
    fun x hx y hy ↦ by rw [heq_Q hx, heq_Q hy]; exact hf.norm_sub_le hx hy
  exact ⟨fbar, hfbar_lip_Q.closure hfbar_contOn, heq_Q⟩

/-- Local `C¹` smoothing around a subset in finite-dimensional real normed spaces: given
`0 < ρ < r` with `Metric.thickening r E ⊆ Q`, a `K`-Lipschitz mapping `f : X → Y` on `Q` into a
real Banach space `Y`, and `ε > 0`, there exists `g : X → Y` that is `(K + ε)`-Lipschitz on `Q`,
`C¹` on `Metric.thickening ρ E`, equal to `f` on `Q \ Metric.thickening ρ E`, and uniformly within
`ε` of `f` on `Q`. -/
theorem exists_contDiffOn_around_set_of_lipschitzOnWith {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {Q E : Set X} {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r) (hrQ : Metric.thickening r E ⊆ Q)
    {f : X → Y} {K : ℝ≥0} (hf : LipschitzOnWith K f Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X → Y, LipschitzOnWith (K + ⟨ε, hε.le⟩) g Q ∧
      ContDiffOn ℝ 1 g (Metric.thickening ρ E) ∧
      Set.EqOn g f (Q \ Metric.thickening ρ E) ∧ ∀ y ∈ Q, ‖g y - f y‖ ≤ ε := by
  let H : Set X := Metric.thickening ρ E
  have hH_open : IsOpen H := Metric.isOpen_thickening
  have hH_clQ : H ⊆ closure Q := ((Metric.thickening_mono hρr.le E).trans hrQ).trans subset_closure
  obtain ⟨fbar, hfbar_lip, hfbar_eq⟩ := exists_lipschitzOnWith_closure_extend hf
  obtain ⟨φ, Lφ, hφ_smooth, hφ_lip, hφ_nonneg, hφ_supp, hφ_lf, hφ_sum⟩ :=
    exists_countable_smooth_lipschitz_partitionOfUnity hH_open
      (W := fun _ : Unit ↦ H) (fun _ ↦ hH_open) (subset_iUnion (fun _ : Unit ↦ H) ())
  let ε' : ℝ := min ε ((r - ρ) / 3)
  have hε'_pos : 0 < ε' := lt_min hε (by linarith)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  let θk : ℕ → ℝ := fun k ↦ ε' / ((1 + (Lφ k : ℝ)) * 2 ^ (k + 1))
  have hθk_pos : ∀ k, 0 < θk k := fun k ↦ by dsimp [θk]; have := (Lφ k).coe_nonneg; positivity
  have hH_sub_shrink : ∀ k, H ⊆ interiorShrink (closure Q) (θk k) := fun k ↦ by
    have hθk_le : θk k ≤ ε' / 2 := by
      dsimp [θk]
      have h1 : (1 : ℝ) ≤ 1 + (Lφ k : ℝ) := by linarith [(Lφ k).coe_nonneg]
      have h2 : (2 : ℝ) ≤ 2 ^ (k + 1) := by
        simpa using pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (Nat.le_add_left 1 k)
      exact (div_le_div_iff_of_pos_left hε'_pos (by positivity) two_pos).mpr (by nlinarith)
    have hsum_lt : ρ + θk k < r := by linarith [min_le_right ε ((r - ρ) / 3)]
    exact (thickening_subset_interiorShrink hρ.le (hθk_pos k) hsum_lt hrQ).trans
      (interiorShrink_mono subset_closure le_rfl)
  choose hk hhk_lip hhk_cd _ hhk_err using fun k : ℕ ↦
    exists_contDiffOn_lipschitzOnWith_interiorShrink hfbar_lip (hθk_pos k)
  have hprod_eq : ∀ k : ℕ, (1 + (Lφ k : ℝ)) * θk k = ε' * (2 : ℝ)⁻¹ ^ (k + 1) := fun k ↦ by
    dsimp [θk]; have hpos : (0 : ℝ) < 1 + (Lφ k : ℝ) := by linarith [(Lφ k).coe_nonneg]
    rw [mul_div_assoc', div_eq_mul_inv, mul_inv, inv_pow]; field_simp [hpos.ne']
  have hsumm : Summable (fun k ↦ (1 + (Lφ k : ℝ)) * θk k) := by
    simp_rw [hprod_eq]
    exact ((hasSum_geometric_of_lt_one (r := (2 : ℝ)⁻¹)
      (by norm_num) (by norm_num)).summable.comp_injective (add_left_injective 1)).mul_left ε'
  have hsum_le : ∑' k, (1 + (Lφ k : ℝ)) * θk k ≤ ε' := by
    simp_rw [hprod_eq]
    have h0 : ∑' k : ℕ, (2 : ℝ)⁻¹ ^ k = 2 := by
      rw [(hasSum_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).tsum_eq]
      norm_num
    have hgeom : ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) = 1 := calc
      ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) = ∑' k : ℕ, (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ k :=
        tsum_congr fun k ↦ by rw [pow_succ']
      _ = (2 : ℝ)⁻¹ * ∑' k : ℕ, (2 : ℝ)⁻¹ ^ k := tsum_mul_left
      _ = 1 := by rw [h0]; norm_num
    rw [tsum_mul_left, hgeom, mul_one]
  have hhk_sla : ∀ k, hk k ∈ smoothLipschitzApprox fbar H (θk k) := fun k ↦
    ⟨⟨K, (hhk_lip k).mono (hH_sub_shrink k)⟩, (hhk_cd k).mono (hH_sub_shrink k),
      fun x hx ↦ hhk_err k x (hH_sub_shrink k hx)⟩
  obtain ⟨-, hg_cd, hg_err_cl, hg_lip_cl⟩ :=
    contDiffOn_and_lipschitzOnWith_partitionOfUnityApprox isClosed_closure hH_clQ hH_open
      hfbar_lip (fun k ↦ (hφ_smooth k).contDiffOn.of_le (by simp))
      (fun k ↦ (hφ_lip k).lipschitzOnWith) (fun k x _ ↦ hφ_nonneg k x)
      (fun k ↦ (hφ_supp k).2.1) hφ_lf hφ_sum hε'_pos hθk_pos hsumm hsum_le
      (fun _ ↦ hH_open) (fun k ↦ (hφ_supp k).2.1) hhk_sla
  let ε'_nn : ℝ≥0 := ⟨ε', hε'_pos.le⟩
  have hK_le : max K (ε'_nn + K) ≤ K + ⟨ε, hε.le⟩ :=
    max_le le_self_add (by rw [add_comm]; exact add_le_add_right (Subtype.mk_le_mk.mpr hε'_le) K)
  refine ⟨partitionOfUnityApprox fbar H φ hk,
    ((hg_lip_cl K fun k ↦ (hhk_lip k).mono (hH_sub_shrink k)).weaken hK_le).mono subset_closure,
    hg_cd, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [partitionOfUnityApprox_of_notMem hy.2]; exact hfbar_eq hy.1
  · rw [← hfbar_eq hy]; exact (hg_err_cl y (subset_closure hy)).trans hε'_le

end LocalJohanisSmooth

/-! ### Counterexample to `C¹` smoothing in Theorem 5.5 and Lemma 5.6 on `ℓ¹` -/

section LocalJohanisEllOneCounterexample

/-- No globally Fréchet differentiable functional `g : lp (fun _ : ℕ ↦ ℝ) 1 → ℝ` uniformly
approximates the `1`-Lipschitz norm `x ↦ ‖x‖` on `ℓ¹` within any real bound `ε`. -/
theorem not_exists_differentiable_approx_norm_ellOne (ε : ℝ) :
    ¬ ∃ g : lp (fun _ : ℕ ↦ ℝ) 1 → ℝ,
      Differentiable ℝ g ∧ ∀ x : lp (fun _ : ℕ ↦ ℝ) 1, ‖g x - ‖x‖‖ ≤ ε := by
  rintro ⟨g, hg_diff, hg_err⟩
  let φ : lp (fun _ : ℕ ↦ ℝ) 1 → ℝ := fun x ↦ g x - (1 / 2 : ℝ) * ‖x‖
  have hφ_lsc : LowerSemicontinuous φ :=
    (hg_diff.continuous.sub (continuous_const.mul continuous_norm)).lowerSemicontinuous
  have hφ_bdd : BddBelow (Set.range φ) := ⟨-ε, by
    rintro _ ⟨x, rfl⟩
    have h := abs_le.mp (by simpa [Real.norm_eq_abs] using hg_err x)
    dsimp [φ]; linarith [norm_nonneg x]⟩
  obtain ⟨xStar, -, hxStar⟩ := (TauCeti.completeSpace_iff_ekeland.mp inferInstance)
    φ hφ_lsc hφ_bdd (1 / 4) (by norm_num) 0
  have hφ_le : ∀ u : lp (fun _ : ℕ ↦ ℝ) 1,
      (1 / 2 : ℝ) * (‖xStar + u‖ - ‖xStar‖) - (1 / 4 : ℝ) * ‖u‖ ≤ g (xStar + u) - g xStar := by
    intro u; by_cases hu : u = 0
    · subst hu; simp
    · have hlt := hxStar (xStar + u) (by simpa using hu)
      rw [dist_eq_norm, add_sub_cancel_left] at hlt; dsimp [φ] at hlt; linarith
  let L := fderiv ℝ g xStar
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp
    ((hasFDerivAt_iff_isLittleO_nhds_zero.mp (hg_diff xStar).hasFDerivAt).bound
      (by norm_num : (0 : ℝ) < 1 / 8))
  set δ : ℝ := r / 2; have hδ_pos : 0 < δ := half_pos hr_pos
  obtain ⟨n, hn⟩ := ((lp.hasSum_norm_one xStar).summable.tendsto_atTop_zero.eventually
    (gt_mem_nhds (by positivity : 0 < δ / 16))).exists
  rw [Real.norm_eq_abs] at hn
  let e : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by
    rw [lp.norm_single (E := fun _ : ℕ ↦ ℝ) zero_lt_one n (1 : ℝ), norm_one]
  have hstep : ∀ s : ℝ, |s| = δ → δ / 16 ≤ s * L e := fun s hs ↦ by
    have hse_norm : ‖s • e‖ = δ := by rw [norm_smul, Real.norm_eq_abs, hs, he_norm, mul_one]
    have hnorm_diff : ‖xStar + s • e‖ - ‖xStar‖ = |xStar n + s| - |xStar n| := by
      have hne : ∀ k ≠ n, (xStar + s • e) k = xStar k := fun k hkn ↦ by
        rw [show (xStar + s • e) k = xStar k + s * e k from rfl,
          lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 1 n 1 hkn, mul_zero, add_zero]
      have hself : (xStar + s • e) n = xStar n + s := by
        rw [show (xStar + s • e) n = xStar n + s * e n from rfl,
          lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) 1 n 1, mul_one]
      have h1 := (lp.hasSum_norm_one (xStar + s • e)).sub (lp.hasSum_norm_one xStar)
      have h2 := hasSum_single (f := fun k ↦ ‖(xStar + s • e) k‖ - ‖xStar k‖) n
        fun k hkn ↦ by rw [hne k hkn, sub_self]
      rw [h1.unique h2, hself, Real.norm_eq_abs, Real.norm_eq_abs]
    have htri := abs_add_le (xStar n + s) (-xStar n)
    rw [add_neg_cancel_comm, abs_neg, hs] at htri
    have hfd := hr (by rw [Metric.mem_ball, dist_zero_right, hse_norm]; exact half_lt_self hr_pos)
    change ‖g (xStar + s • e) - g xStar - L (s • e)‖ ≤ (1 / 8) * ‖s • e‖ at hfd
    rw [hse_norm, map_smul, smul_eq_mul, Real.norm_eq_abs] at hfd
    have hfd_le := (abs_le.mp hfd).2
    have hek_le := hφ_le (s • e); rw [hnorm_diff, hse_norm] at hek_le
    linarith
  linarith [hstep δ (abs_of_pos hδ_pos), hstep (-δ) (by rw [abs_neg, abs_of_pos hδ_pos])]

/-- Infinite-dimensional `ℓ¹` counterexample to `C¹` local Lipschitz smoothing: `ℓ¹` is separable,
`x ↦ ‖x‖` is `1`-Lipschitz on `Set.univ`, `interiorShrink Set.univ (1 / 8)` is nonempty, and
`Metric.thickening 1 Set.univ = Set.univ` admits a smooth Lipschitz locally finite partition of
unity, yet no `g : lp (fun _ : ℕ ↦ ℝ) 1 → ℝ` is `C¹` on `interiorShrink Set.univ (1 / 8)` (or on
`Metric.thickening 1 Set.univ`) while staying within `1 / 8` of `x ↦ ‖x‖`. -/
theorem not_exists_contDiffOn_johanis_ellOne :
    TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 1) ∧
    LipschitzOnWith 1 (fun x : lp (fun _ : ℕ ↦ ℝ) 1 ↦ ‖x‖) Set.univ ∧
    (interiorShrink (Set.univ : Set (lp (fun _ : ℕ ↦ ℝ) 1)) (1 / 8)).Nonempty ∧
    Metric.thickening 1 (Set.univ : Set (lp (fun _ : ℕ ↦ ℝ) 1)) = Set.univ ∧
    (∃ φ : ℕ → lp (fun _ : ℕ ↦ ℝ) 1 → ℝ,
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (φ k)) ∧ (∀ k, LipschitzWith 0 (φ k)) ∧
      (∀ k x, 0 ≤ φ k x) ∧ (∀ k, tsupport (φ k) ⊆ Metric.thickening 1 Set.univ) ∧
      LocallyFinite (fun k ↦ tsupport (φ k)) ∧
      ∀ x ∈ Metric.thickening 1 Set.univ, ∑' k, φ k x = 1) ∧
    (¬ ∃ g : lp (fun _ : ℕ ↦ ℝ) 1 → ℝ, ContDiffOn ℝ 1 g (interiorShrink Set.univ (1 / 8)) ∧
      ∀ x ∈ interiorShrink Set.univ (1 / 8), ‖g x - ‖x‖‖ ≤ 1 / 8) ∧
    (¬ ∃ g : lp (fun _ : ℕ ↦ ℝ) 1 → ℝ, ContDiffOn ℝ 1 g (Metric.thickening 1 Set.univ) ∧
      ∀ x ∈ (Set.univ : Set (lp (fun _ : ℕ ↦ ℝ) 1)), ‖g x - ‖x‖‖ ≤ 1 / 8) := by
  have hthick : Metric.thickening 1 (Set.univ : Set (lp (fun _ : ℕ ↦ ℝ) 1)) = Set.univ :=
    subset_antisymm (subset_univ _) (Metric.self_subset_thickening zero_lt_one _)
  have hno_univ : ¬ ∃ g : lp (fun _ : ℕ ↦ ℝ) 1 → ℝ,
      ContDiffOn ℝ 1 g Set.univ ∧ ∀ x : lp (fun _ : ℕ ↦ ℝ) 1, ‖g x - ‖x‖‖ ≤ 1 / 8 :=
    fun ⟨g, hg_cd, hg_err⟩ ↦ not_exists_differentiable_approx_norm_ellOne (1 / 8)
      ⟨g, fun x ↦ (hg_cd.differentiableOn one_ne_zero x (mem_univ x)).differentiableAt
        Filter.univ_mem, hg_err⟩
  have hlip : LipschitzOnWith 1 (fun x : lp (fun _ : ℕ ↦ ℝ) 1 ↦ ‖x‖) Set.univ :=
    (LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le x y).lipschitzOnWith
  let φ₀ : ℕ → lp (fun _ : ℕ ↦ ℝ) 1 → ℝ := fun k _ ↦ if k = 0 then 1 else 0
  refine ⟨lp.separableSpace (by simp : (1 : ℝ≥0∞) ≠ ⊤), hlip, ⟨0, by simp⟩, hthick, ?_, ?_, ?_⟩
  · refine ⟨φ₀, fun _ ↦ contDiff_const, fun _ ↦ LipschitzWith.const' _,
      fun k _ ↦ by dsimp only [φ₀]; split_ifs <;> norm_num,
      fun _ ↦ by rw [hthick]; exact subset_univ _, fun _ ↦ ?_,
      fun _ _ ↦ by rw [tsum_eq_single 0 (fun k hk ↦ by simp [φ₀, hk])]; simp [φ₀]⟩
    refine ⟨Set.univ, Filter.univ_mem, (Set.finite_singleton 0).subset fun k hk ↦ ?_⟩
    rw [Set.mem_singleton_iff]; by_contra hk0
    have h0 : φ₀ k = 0 := by ext; simp [φ₀, hk0]
    change (tsupport (φ₀ k) ∩ Set.univ).Nonempty at hk
    rw [h0, tsupport_eq_empty_iff.mpr rfl, empty_inter] at hk
    exact hk.ne_empty rfl
  · simpa using hno_univ
  · simpa [hthick] using hno_univ

end LocalJohanisEllOneCounterexample

end Papers.arxiv_2504_04117
