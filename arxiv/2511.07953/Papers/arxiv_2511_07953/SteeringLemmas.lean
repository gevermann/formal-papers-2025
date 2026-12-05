module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Battistoni, Aris Daniilidis,
   Carlo Alberto De Bernardi, Enrico Miglierina, "Characterization of regularity via variational
   stability of alternating projections sequences", arXiv:2511.07953,
   https://arxiv.org/abs/2511.07953. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Papers.arxiv_2511_07953.Preliminaries

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Two-Dimensional Iteration Keeping and Perturbed Set Steering Lemmas

Technical geometric and variational perturbation lemmas for alternating projections in a real
Hilbert space, formalized under standard Lean axioms:

1. **Pointwise ball-translation identities**: `singleton_add_closedBall_zero` and
   `add_singleton_closedBall_zero`, identifying `{x} + Metric.closedBall 0 δ` and
   `Metric.closedBall 0 δ + {x}` with `Metric.closedBall x δ`, together with translation invariance
   of `Metric.hausdorffEDist`.
2. **Keeping alternating projection iterations in a two-dimensional plane**: given $\gamma \ge 0$,
   nonzero orthogonal vectors $z, w \in H$, unit vector $u = \|z\|^{-1} z$, slope ratio
   $\alpha = \|z\| / \|w\|$, and nonempty closed convex sets $\widehat{A}, \widehat{B}$ sandwiched
   between the segments $[z, w]$ and $[-\gamma u, w - \gamma u]$ and the supporting half-spaces
   $[\widehat{f} \ge \widehat{f}(w)]$ and $[f \le -\gamma]$:
   - `altProj_two_dim_gamma_eq_zero`: when $\gamma = 0$, the alternating projection sequences from
     $0$ remain in $[z, w]$ and $[0, w]$ and converge in norm to $w \in \widehat{A} \cap
     \widehat{B}$;
   - `altProj_two_dim_gamma_pos_lt`: refined tracking when $0 < \gamma$ and $\gamma \alpha < \|w\|$,
     producing $m \ge 1$ with $a_m \in [z, w]$, $b_1, \dots, b_{m+1} \in [-\gamma u, w - \gamma u]$,
     and $\|a_m - w\| \le \gamma \alpha \|w - z\| / \|w\|$;
   - `altProj_two_dim_gamma_ne_zero` and `altProj_two_dim_keeping`: the full statement for both
     $\gamma = 0$ and $\gamma \ne 0$.
3. **Steering iterations via small Hausdorff perturbations**:
   `exists_perturbed_sets_steering_iterations` and
   `exists_perturbed_sets_steering_iterations_of_sSup_sInf`, constructing nonempty closed convex
   sets $\widehat{A}, \widehat{B}$ within Hausdorff distance $3\delta$ of $A, B$ whose alternating
   projections starting from $p \in [f = \beta]$ keep $b_1, \dots, b_{m+1}$ in
   $[f = \beta - \gamma]$ and land $a_m$ inside $(w + \delta \mathbb{B}_H) \cap \widehat{A}$.

## Main declarations

- `Papers.arxiv_2511_07953.singleton_add_closedBall_zero`,
  `Papers.arxiv_2511_07953.add_singleton_closedBall_zero`
- `Papers.arxiv_2511_07953.altProj_two_dim_gamma_eq_zero`,
  `Papers.arxiv_2511_07953.altProj_two_dim_gamma_pos_lt`,
  `Papers.arxiv_2511_07953.altProj_two_dim_gamma_ne_zero`,
  `Papers.arxiv_2511_07953.altProj_two_dim_keeping`
- `Papers.arxiv_2511_07953.exists_perturbed_sets_steering_iterations`,
  `Papers.arxiv_2511_07953.exists_perturbed_sets_steering_iterations_of_sSup_sInf`

## Source correspondence

Anchored to `arXiv:2511.07953` (`alternatingBDDM-arxivmay2026.tex`, Section 3):
`Lemma \ref{lemma: geometrical fact}`, `Figure \ref{figure: projections}`,
`Lemma \ref{lemma:  black box}`, and `Figure \ref{blackbox}`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Metric Set Topology Bornology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2511_07953

/-! ### 1. Pointwise Ball-Translation Helpers -/

section PointwiseBalls
variable {H : Type*} [NormedAddCommGroup H]

/-- Left pointwise translation of `Metric.closedBall 0 δ` by `{x}` equals
`Metric.closedBall x δ`. -/
theorem singleton_add_closedBall_zero (x : H) (δ : ℝ) :
    ({x} : Set H) + Metric.closedBall 0 δ = Metric.closedBall x δ := by
  ext y
  constructor
  · rintro ⟨_, rfl, z, hz, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact hz
  · intro hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    refine ⟨x, rfl, y - x, ?_, add_sub_cancel x y⟩
    rwa [Metric.mem_closedBall, dist_zero_right]

/-- Right pointwise translation of `Metric.closedBall 0 δ` by `{x}` equals
`Metric.closedBall x δ`. -/
theorem add_singleton_closedBall_zero (x : H) (δ : ℝ) :
    Metric.closedBall (0 : H) δ + {x} = Metric.closedBall x δ := by
  rw [add_comm, singleton_add_closedBall_zero]

private theorem add_neg_singleton_add_singleton (S : Set H) (c : H) :
    S + {-c} + {c} = S := by
  rw [add_assoc, Set.singleton_add_singleton, neg_add_cancel, Set.singleton_zero, add_zero]

private theorem hausdorffEDist_add_singleton (S T : Set H) (c : H) :
    Metric.hausdorffEDist (S + {c}) (T + {c}) = Metric.hausdorffEDist S T := by
  have hex : ∀ P Q : Set H, setExcess (P + {c}) (Q + {c}) = setExcess P Q := fun P Q ↦ by
    simp only [setExcess_def]
    conv_lhs => rw [Set.add_singleton, iSup_image]
    exact iSup_congr fun x ↦ iSup_congr fun _ ↦ infEDist_add_singleton x c Q
  rw [← max_setExcess_eq_hausdorffEDist, ← max_setExcess_eq_hausdorffEDist, hex, hex]

end PointwiseBalls

/-! ### 2. Two-Dimensional Geometry Helpers -/

section TwoDimAlgebra
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem isClosed_halfSpace_le_inner (u : H) (c : ℝ) :
    IsClosed {x : H | ⟪u, x⟫ ≤ c} :=
  isClosed_le (continuous_const.inner continuous_id) continuous_const

private theorem convex_halfSpace_le_inner (u : H) (c : ℝ) :
    Convex ℝ {x : H | ⟪u, x⟫ ≤ c} :=
  fun x hx y hy a b ha hb hab ↦ by
    change ⟪u, x⟫ ≤ c at hx
    change ⟪u, y⟫ ≤ c at hy
    change ⟪u, a • x + b • y⟫ ≤ c
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc a * ⟪u, x⟫ + b * ⟪u, y⟫
        ≤ a * c + b * c := add_le_add (mul_le_mul_of_nonneg_left hx ha)
            (mul_le_mul_of_nonneg_left hy hb)
      _ = (a + b) * c := by ring
      _ = c := by rw [hab, one_mul]

private theorem isClosed_halfSpace_ge_inner (u : H) (c : ℝ) :
    IsClosed {x : H | c ≤ ⟪u, x⟫} :=
  isClosed_le continuous_const (continuous_const.inner continuous_id)

private theorem convex_halfSpace_ge_inner (u : H) (c : ℝ) :
    Convex ℝ {x : H | c ≤ ⟪u, x⟫} :=
  fun x hx y hy a b ha hb hab ↦ by
    change c ≤ ⟪u, x⟫ at hx
    change c ≤ ⟪u, y⟫ at hy
    change c ≤ ⟪u, a • x + b • y⟫
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc c = (a + b) * c := by rw [hab, one_mul]
      _ = a * c + b * c := by ring
      _ ≤ a * ⟪u, x⟫ + b * ⟪u, y⟫ := add_le_add (mul_le_mul_of_nonneg_left hx ha)
          (mul_le_mul_of_nonneg_left hy hb)

private theorem twoDim_unit_and_tilted_props {z w : H} (hz : z ≠ 0) (hw : w ≠ 0)
    (hzw : ⟪z, w⟫ = 0) :
    let u : H := ‖z‖⁻¹ • z
    let α : ℝ := ‖z‖ / ‖w‖
    let uHat : H := u + (α / ‖w‖) • w
    ‖u‖ = 1 ∧ u ≠ 0 ∧ ⟪u, w⟫ = 0 ∧ ⟪u, z⟫ = ‖z‖ ∧
      ‖uHat‖ ^ 2 = 1 + α ^ 2 ∧ uHat ≠ 0 ∧
      ⟪uHat, u⟫ = 1 ∧ ⟪uHat, w⟫ = ‖z‖ ∧ ⟪uHat, z⟫ = ‖z‖ ∧
      ‖w‖ ≤ ‖w - z‖ := by
  intro u α uHat
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hz_pos.le), inv_mul_cancel₀ hz_pos.ne']
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hu_norm
    exact zero_ne_one hu_norm
  have huw : ⟪u, w⟫ = 0 := by
    dsimp [u]
    rw [real_inner_smul_left, hzw, mul_zero]
  have huz : ⟪u, z⟫ = ‖z‖ := by
    dsimp [u]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hz_pos.ne']
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
  have huHat_norm_sq : ‖uHat‖ ^ 2 = 1 + α ^ 2 := by
    dsimp [uHat]
    rw [norm_add_sq_real, hu_norm, one_pow, real_inner_smul_right, huw, mul_zero, mul_zero,
      add_zero, norm_smul, Real.norm_of_nonneg (div_nonneg (div_nonneg hz_pos.le hw_pos.le)
        hw_pos.le)]
    dsimp [α]
    field_simp [hw_pos.ne']
  have huHat_ne : uHat ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_pow (by decide)] at huHat_norm_sq
    have hpos : 0 < 1 + α ^ 2 := by positivity
    linarith
  have huHat_u : ⟪uHat, u⟫ = 1 := by
    dsimp [uHat]
    rw [inner_add_left, huu, real_inner_smul_left, real_inner_comm u w, huw, mul_zero, add_zero]
  have huHat_w : ⟪uHat, w⟫ = ‖z‖ := by
    dsimp [uHat, α]
    rw [inner_add_left, huw, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hw_pos.ne']
  have huHat_z : ⟪uHat, z⟫ = ‖z‖ := by
    have hz_eq : z = ‖z‖ • u := by
      dsimp [u]
      rw [smul_smul, mul_inv_cancel₀ hz_pos.ne', one_smul]
    conv_lhs => rw [hz_eq]
    rw [real_inner_smul_right, huHat_u, mul_one]
  have hw_le_wz : ‖w‖ ≤ ‖w - z‖ := by
    have hsq : ‖w - z‖ ^ 2 = ‖w‖ ^ 2 + ‖z‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm z w, hzw, mul_zero, sub_zero]
    nlinarith [norm_nonneg w, norm_nonneg (w - z), sq_nonneg ‖z‖]
  exact ⟨hu_norm, hu_ne, huw, huz, huHat_norm_sq, huHat_ne, huHat_u, huHat_w, huHat_z, hw_le_wz⟩

private theorem lineCombo_mem_segment_zw (z w : H) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 - s) • w + s • z ∈ segment ℝ z w :=
  ⟨s, 1 - s, hs0, sub_nonneg.2 hs1, by ring, add_comm _ _⟩

private theorem lineCombo_mem_segment_B (u w : H) (γ : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) • w - γ • u ∈ segment ℝ (-γ • u) (w - γ • u) :=
  ⟨t, 1 - t, ht0, sub_nonneg.2 ht1, by ring,
    by rw [neg_smul, smul_neg, sub_smul, one_smul, smul_sub, sub_smul, one_smul]; abel⟩

end TwoDimAlgebra

/-! ### 3. Keeping Iterations in a Two-Dimensional Subspace -/

section TwoDimKeeping
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem metricProj_BHat_zero {γ : ℝ} (hγ : 0 ≤ γ) {z w : H} (hz : z ≠ 0) (hw : w ≠ 0)
    (hzw : ⟪z, w⟫ = 0) {BHat : Set H} (hBne : BHat.Nonempty) (hBcl : IsClosed BHat)
    (hBconv : Convex ℝ BHat)
    (hB_seg : segment ℝ (-γ • (‖z‖⁻¹ • z)) (w - γ • (‖z‖⁻¹ • z)) ⊆ BHat)
    (hB_sub : BHat ⊆ {x : H | ⟪‖z‖⁻¹ • z, x⟫ ≤ -γ}) :
    metricProj BHat 0 = -γ • (‖z‖⁻¹ • z) := by
  let u : H := ‖z‖⁻¹ • z
  obtain ⟨hu_norm, hu_ne, _, _, _, _, _, _, _, _⟩ := twoDim_unit_and_tilted_props hz hw hzw
  let HB : Set H := {x : H | ⟪u, x⟫ ≤ -γ}
  have hHB_eq : -γ • u = metricProj HB 0 := by
    rw [metricProj_halfSpace_le hu_ne (-γ) 0]
    split_ifs with h0
    · rw [inner_zero_right] at h0
      rw [le_antisymm (neg_nonneg.1 h0) hγ, neg_zero, zero_smul]
    · rw [inner_zero_right, hu_norm, one_pow, div_one]; simp [neg_smul, u]
  have hmem : -γ • u ∈ BHat := hB_seg (left_mem_segment ℝ (-γ • u) (w - γ • u))
  exact (eq_metricProj_of_subset hBne hBcl hBconv (hBne.mono hB_sub)
    (isClosed_halfSpace_le_inner u (-γ)) (convex_halfSpace_le_inner u (-γ)) hB_sub hHB_eq hmem).symm

private theorem metricProj_BHat_lineCombo {γ : ℝ} (hγ : 0 ≤ γ) {z w : H} (hz : z ≠ 0) (hw : w ≠ 0)
    (hzw : ⟪z, w⟫ = 0) {BHat : Set H} (hBne : BHat.Nonempty) (hBcl : IsClosed BHat)
    (hBconv : Convex ℝ BHat)
    (hB_seg : segment ℝ (-γ • (‖z‖⁻¹ • z)) (w - γ • (‖z‖⁻¹ • z)) ⊆ BHat)
    (hB_sub : BHat ⊆ {x : H | ⟪‖z‖⁻¹ • z, x⟫ ≤ -γ})
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    metricProj BHat ((1 - s) • w + s • z) = (1 - s) • w - γ • (‖z‖⁻¹ • z) := by
  let u : H := ‖z‖⁻¹ • z
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.2 hz
  obtain ⟨hu_norm, hu_ne, huw, huz, _, _, _, _, _, _⟩ := twoDim_unit_and_tilted_props hz hw hzw
  let HB : Set H := {x : H | ⟪u, x⟫ ≤ -γ}
  have h_inner : ⟪u, (1 - s) • w + s • z⟫ = s * ‖z‖ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, huw, huz, mul_zero, zero_add]
  have hHB_eq : (1 - s) • w - γ • u = metricProj HB ((1 - s) • w + s • z) := by
    rw [metricProj_halfSpace_le hu_ne (-γ) ((1 - s) • w + s • z)]
    split_ifs with hle
    · rw [h_inner] at hle
      have hs_nonneg : 0 ≤ s * ‖z‖ := mul_nonneg hs0 hz_pos.le
      have hγ0 : γ = 0 := by linarith
      have hs_eq0 : s = 0 := by nlinarith
      simp [hs_eq0, hγ0]
    · rw [h_inner, hu_norm, one_pow, div_one, sub_neg_eq_add, add_smul]
      have hsz : s • z = (s * ‖z‖) • u := by
        dsimp [u]; rw [smul_smul, mul_assoc, mul_inv_cancel₀ hz_pos.ne', mul_one]
      rw [hsz]; abel
  have hmem : (1 - s) • w - γ • u ∈ BHat := hB_seg (lineCombo_mem_segment_B u w γ hs0 hs1)
  exact (eq_metricProj_of_subset hBne hBcl hBconv (hBne.mono hB_sub)
    (isClosed_halfSpace_le_inner u (-γ)) (convex_halfSpace_le_inner u (-γ)) hB_sub hHB_eq hmem).symm

private theorem metricProj_AHat_lineCombo {γ : ℝ} (hγ : 0 ≤ γ) {z w : H} (hz : z ≠ 0) (hw : w ≠ 0)
    (hzw : ⟪z, w⟫ = 0) {AHat : Set H} (hAne : AHat.Nonempty) (hAcl : IsClosed AHat)
    (hAconv : Convex ℝ AHat) (hA_seg : segment ℝ z w ⊆ AHat)
    (hA_sub : AHat ⊆ {x : H |
      ⟪‖z‖⁻¹ • z + ((‖z‖ / ‖w‖) / ‖w‖) • w, w⟫ ≤
        ⟪‖z‖⁻¹ • z + ((‖z‖ / ‖w‖) / ‖w‖) • w, x⟫})
    {t : ℝ} (ht_low : γ * (‖z‖ / ‖w‖) / ‖w‖ ≤ t) (ht1 : t ≤ 1) :
    let α : ℝ := ‖z‖ / ‖w‖
    let tStar : ℝ := γ * α / ‖w‖
    let s' : ℝ := (t - tStar) / (1 + α ^ 2)
    metricProj AHat ((1 - t) • w - γ • (‖z‖⁻¹ • z)) = (1 - s') • w + s' • z := by
  intro α tStar s'
  let u : H := ‖z‖⁻¹ • z
  let uHat : H := u + (α / ‖w‖) • w
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hden_pos : 0 < 1 + α ^ 2 := by positivity
  obtain ⟨_, _, _, _, huHat_norm_sq, huHat_ne, huHat_u, huHat_w, _, _⟩ :=
    twoDim_unit_and_tilted_props hz hw hzw
  have htStar_nonneg : 0 ≤ tStar := by dsimp [tStar, α]; positivity
  have hs'0 : 0 ≤ s' := div_nonneg (sub_nonneg.2 ht_low) hden_pos.le
  have hs'1 : s' ≤ 1 := by dsimp [s']; rw [div_le_one hden_pos]; linarith [sq_nonneg α]
  let HA : Set H := {x : H | ⟪uHat, w⟫ ≤ ⟪uHat, x⟫}
  have h_inner_q : ⟪uHat, (1 - t) • w - γ • u⟫ = (1 - t) * ‖z‖ - γ := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, huHat_w, huHat_u, mul_one]
  have hHA_eq : (1 - s') • w + s' • z = metricProj HA ((1 - t) • w - γ • u) := by
    rw [metricProj_halfSpace_ge huHat_ne ⟪uHat, w⟫ ((1 - t) • w - γ • u)]
    split_ifs with hge
    · rw [huHat_w, h_inner_q] at hge
      have htz_nn : 0 ≤ t * ‖z‖ := mul_nonneg (htStar_nonneg.trans ht_low) hz_pos.le
      have hγ0 : γ = 0 := by linarith
      have ht_eq0 : t = 0 := by nlinarith
      have hs'_eq0 : s' = 0 := by
        dsimp [s', tStar]; rw [ht_eq0, hγ0, zero_mul, zero_div, sub_zero, zero_div]
      simp [ht_eq0, hγ0, hs'_eq0]
    · rw [huHat_w, h_inner_q, huHat_norm_sq]
      let d : ℝ := (‖z‖ - ((1 - t) * ‖z‖ - γ)) / (1 + α ^ 2)
      have h_u_coeff : s' * ‖z‖ = -γ + d := by
        dsimp [s', d, tStar, α]; field_simp [hz_pos.ne', hw_pos.ne', hden_pos.ne']; ring
      have h_w_coeff : 1 - s' = (1 - t) + d * (α / ‖w‖) := by
        dsimp [s', d, tStar, α]; field_simp [hz_pos.ne', hw_pos.ne', hden_pos.ne']; ring
      have hs'z : s' • z = (-γ + d) • u := by
        calc s' • z = s' • (‖z‖ • u) := by
                congr 1; dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hz_pos.ne', one_smul]
          _ = (s' * ‖z‖) • u := smul_smul s' ‖z‖ u
          _ = (-γ + d) • u := by rw [h_u_coeff]
      change (1 - s') • w + s' • z = (1 - t) • w - γ • u + d • (u + (α / ‖w‖) • w)
      calc (1 - s') • w + s' • z
          = ((1 - t) + d * (α / ‖w‖)) • w + (-γ + d) • u := by rw [h_w_coeff, hs'z]
        _ = (1 - t) • w + (d * (α / ‖w‖)) • w + (-(γ • u) + d • u) := by
              rw [add_smul, add_smul, neg_smul]
        _ = (1 - t) • w - γ • u + (d • u + d • ((α / ‖w‖) • w)) := by rw [← smul_smul]; abel
        _ = (1 - t) • w - γ • u + d • (u + (α / ‖w‖) • w) := by rw [smul_add]
  have hmem : (1 - s') • w + s' • z ∈ AHat := hA_seg (lineCombo_mem_segment_zw z w hs'0 hs'1)
  exact (eq_metricProj_of_subset hAne hAcl hAconv (hAne.mono hA_sub)
    (isClosed_halfSpace_ge_inner uHat ⟪uHat, w⟫) (convex_halfSpace_ge_inner uHat ⟪uHat, w⟫)
    hA_sub hHA_eq hmem).symm

/-- When $\gamma = 0$, the alternating projection sequences starting at $0$ stay in the segments
$[z, w]$ and $[0, w]$ and converge in norm to $w \in \widehat{A} \cap \widehat{B}$. -/
theorem altProj_two_dim_gamma_eq_zero {z w : H} (hz : z ≠ 0) (hw : w ≠ 0) (hzw : ⟪z, w⟫ = 0)
    {AHat BHat : Set H}
    (hAne : AHat.Nonempty) (hAcl : IsClosed AHat) (hAconv : Convex ℝ AHat)
    (hBne : BHat.Nonempty) (hBcl : IsClosed BHat) (hBconv : Convex ℝ BHat)
    (hA_seg : segment ℝ z w ⊆ AHat)
    (hA_sub : AHat ⊆ {x : H |
      ⟪‖z‖⁻¹ • z + ((‖z‖ / ‖w‖) / ‖w‖) • w, w⟫ ≤
        ⟪‖z‖⁻¹ • z + ((‖z‖ / ‖w‖) / ‖w‖) • w, x⟫})
    (hB_seg : segment ℝ 0 w ⊆ BHat)
    (hB_sub : BHat ⊆ {x : H | ⟪‖z‖⁻¹ • z, x⟫ ≤ 0}) :
    Tendsto (altProjSeqA AHat BHat 0) atTop (nhds w) ∧
      Tendsto (altProjSeqB AHat BHat 0) atTop (nhds w) ∧
      w ∈ AHat ∩ BHat ∧
      (∀ n, 1 ≤ n → altProjIter AHat BHat n 0 ∈ segment ℝ z w) ∧
      (∀ n, altProjSeqB AHat BHat 0 n ∈ segment ℝ 0 w) := by
  let u : H := ‖z‖⁻¹ • z
  let α : ℝ := ‖z‖ / ‖w‖
  have hα_pos : 0 < α := div_pos (norm_pos_iff.2 hz) (norm_pos_iff.2 hw)
  let ρ : ℝ := 1 / (1 + α ^ 2)
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hρ_lt1 : ρ < 1 := by dsimp [ρ]; rw [div_lt_one (by positivity)]; nlinarith
  have hB_seg' : segment ℝ (-(0 : ℝ) • u) (w - (0 : ℝ) • u) ⊆ BHat := by
    simpa only [neg_zero, zero_smul, sub_zero] using hB_seg
  have hB_sub' : BHat ⊆ {x : H | ⟪u, x⟫ ≤ -(0 : ℝ)} := by simpa only [neg_zero] using hB_sub
  have hb0 : metricProj BHat 0 = 0 := by
    simpa only [neg_zero, zero_smul] using
      metricProj_BHat_zero le_rfl hz hw hzw hBne hBcl hBconv hB_seg' hB_sub'
  have ha_succ : ∀ k : ℕ,
      altProjIter AHat BHat (k + 1) 0 = (1 - ρ ^ (k + 1)) • w + (ρ ^ (k + 1)) • z := by
    intro k; induction k with
    | zero =>
      rw [altProjIter_succ', altProjIter_zero, hb0, pow_one]
      have hq1 : (0 : H) = (1 - (1 : ℝ)) • w - (0 : ℝ) • u := by simp
      rw [hq1]
      have hm : metricProj AHat ((1 - (1 : ℝ)) • w - (0 : ℝ) • u) =
          (1 - ((1 - 0 * α / ‖w‖) / (1 + α ^ 2))) • w +
          ((1 - 0 * α / ‖w‖) / (1 + α ^ 2)) • z :=
        metricProj_AHat_lineCombo (γ := 0) le_rfl hz hw hzw hAne hAcl hAconv hA_seg hA_sub
          (t := 1) (by simp) le_rfl
      simpa only [zero_mul, zero_div, sub_zero] using hm
    | succ k ih =>
      have hρk0 : 0 ≤ ρ ^ (k + 1) := pow_nonneg hρ_pos.le _
      have hρk1 : ρ ^ (k + 1) ≤ 1 := pow_le_one₀ hρ_pos.le hρ_lt1.le
      rw [altProjIter_succ', ih]
      have hb_step := metricProj_BHat_lineCombo (γ := 0) le_rfl hz hw hzw hBne hBcl hBconv
        hB_seg' hB_sub' hρk0 hρk1
      rw [hb_step]
      have hm : metricProj AHat ((1 - ρ ^ (k + 1)) • w - (0 : ℝ) • u) =
          (1 - ((ρ ^ (k + 1) - 0 * α / ‖w‖) / (1 + α ^ 2))) • w +
          ((ρ ^ (k + 1) - 0 * α / ‖w‖) / (1 + α ^ 2)) • z :=
        metricProj_AHat_lineCombo (γ := 0) le_rfl hz hw hzw hAne hAcl hAconv hA_seg hA_sub
          (t := ρ ^ (k + 1)) (by simp [hρk0]) hρk1
      have hpow : (ρ ^ (k + 1) - 0 * α / ‖w‖) / (1 + α ^ 2) = ρ ^ (k + 1 + 1) := by
        rw [zero_mul, zero_div, sub_zero, pow_succ ρ (k + 1), div_eq_mul_one_div]
      rwa [hpow] at hm
  have ha_eq : ∀ n : ℕ, 1 ≤ n →
      altProjIter AHat BHat n 0 = (1 - ρ ^ n) • w + (ρ ^ n) • z := fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hn)
    exact ha_succ k
  have hb_eq : ∀ n : ℕ, altProjSeqB AHat BHat 0 n = (1 - ρ ^ n) • w := fun n ↦ by
    rw [altProjSeqB_def]
    rcases n with _ | k
    · rw [altProjIter_zero, hb0, pow_zero, sub_self, zero_smul]
    · rw [ha_succ k]
      simpa only [zero_smul, sub_zero] using
        metricProj_BHat_lineCombo (γ := 0) le_rfl hz hw hzw hBne hBcl hBconv hB_seg' hB_sub'
          (pow_nonneg hρ_pos.le _) (pow_le_one₀ hρ_pos.le hρ_lt1.le)
  have hρ_tendsto : Tendsto (fun n : ℕ ↦ ρ ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt1
  have h1_sub_tendsto : Tendsto (fun n : ℕ ↦ 1 - ρ ^ n) atTop (nhds 1) := by
    conv_rhs => rw [show (1 : ℝ) = 1 - 0 by ring]
    exact (tendsto_const_nhds (x := (1 : ℝ))).sub hρ_tendsto
  have hb_tendsto : Tendsto (altProjSeqB AHat BHat 0) atTop (nhds w) := by
    rw [show altProjSeqB AHat BHat 0 = fun n ↦ (1 - ρ ^ n) • w from funext hb_eq]
    conv_rhs => rw [← one_smul ℝ w]
    exact h1_sub_tendsto.smul_const w
  have ha_tendsto : Tendsto (altProjSeqA AHat BHat 0) atTop (nhds w) := by
    have hp_tendsto : Tendsto (fun n : ℕ ↦ (1 - ρ ^ n) • w + (ρ ^ n) • z) atTop (nhds w) := by
      conv_rhs => rw [show w = (1 : ℝ) • w + (0 : ℝ) • z by simp]
      exact (h1_sub_tendsto.smul_const w).add (hρ_tendsto.smul_const z)
    refine hp_tendsto.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [altProjSeqA_def, ha_eq n hn]
  refine ⟨ha_tendsto, hb_tendsto,
    ⟨hA_seg (right_mem_segment ℝ z w), hB_seg (right_mem_segment ℝ 0 w)⟩,
    fun n hn ↦ ?_, fun n ↦ ?_⟩
  · rw [ha_eq n hn]
    exact lineCombo_mem_segment_zw z w (pow_nonneg hρ_pos.le n) (pow_le_one₀ hρ_pos.le hρ_lt1.le)
  · rw [hb_eq n]
    exact ⟨ρ ^ n, 1 - ρ ^ n, pow_nonneg hρ_pos.le n,
      sub_nonneg.2 (pow_le_one₀ hρ_pos.le hρ_lt1.le), by ring, by simp⟩

/-- Refined two-dimensional tracking when $0 < \gamma$ and $\gamma (\|z\| / \|w\|) < \|w\|$:
there is an index $m \ge 1$ such that $a_m \in [z, w]$, $b_1, \dots, b_{m+1} \in [-\gamma u, w -
\gamma u]$, and $\|a_m - w\| \le \gamma (\|z\| / \|w\|) (\|w - z\| / \|w\|)$. -/
theorem altProj_two_dim_gamma_pos_lt {γ : ℝ} (hγ : 0 < γ) {z w : H} (hz : z ≠ 0) (hw : w ≠ 0)
    (hzw : ⟪z, w⟫ = 0) (hγα : γ * (‖z‖ / ‖w‖) < ‖w‖)
    {AHat BHat : Set H}
    (hAne : AHat.Nonempty) (hAcl : IsClosed AHat) (hAconv : Convex ℝ AHat)
    (hBne : BHat.Nonempty) (hBcl : IsClosed BHat) (hBconv : Convex ℝ BHat)
    (hA_seg : segment ℝ z w ⊆ AHat)
    (hA_sub : AHat ⊆ {x : H |
      ⟪‖z‖⁻¹ • z + ((‖z‖ / ‖w‖) / ‖w‖) • w, w⟫ ≤
        ⟪‖z‖⁻¹ • z + ((‖z‖ / ‖w‖) / ‖w‖) • w, x⟫})
    (hB_seg : segment ℝ (-γ • (‖z‖⁻¹ • z)) (w - γ • (‖z‖⁻¹ • z)) ⊆ BHat)
    (hB_sub : BHat ⊆ {x : H | ⟪‖z‖⁻¹ • z, x⟫ ≤ -γ}) :
    ∃ m : ℕ, 1 ≤ m ∧
      altProjIter AHat BHat m 0 ∈ segment ℝ z w ∧
      ‖altProjIter AHat BHat m 0 - w‖ ≤ γ * (‖z‖ / ‖w‖) * (‖w - z‖ / ‖w‖) ∧
      ∀ k ≤ m,
        altProjSeqB AHat BHat 0 k ∈ segment ℝ (-γ • (‖z‖⁻¹ • z)) (w - γ • (‖z‖⁻¹ • z)) := by
  let u : H := ‖z‖⁻¹ • z
  let α : ℝ := ‖z‖ / ‖w‖
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hα_pos : 0 < α := div_pos (norm_pos_iff.2 hz) hw_pos
  have hden_pos : 0 < 1 + α ^ 2 := by positivity
  let tStar : ℝ := γ * α / ‖w‖
  have htStar_pos : 0 < tStar := div_pos (mul_pos hγ hα_pos) hw_pos
  have htStar_lt1 : tStar < 1 := (div_lt_one hw_pos).2 hγα
  let sSeq : ℕ → ℝ := Nat.rec 1 fun _ s ↦ (s - tStar) / (1 + α ^ 2)
  have hsSeq_zero : sSeq 0 = 1 := rfl
  have hsSeq_succ : ∀ k : ℕ, sSeq (k + 1) = (sSeq k - tStar) / (1 + α ^ 2) := fun _ ↦ rfl
  have hex_le : ∃ k : ℕ, sSeq k ≤ tStar := by
    by_contra h_all
    push Not at h_all
    let δ₀ : ℝ := tStar / (1 + α ^ 2)
    have hδ₀_pos : 0 < δ₀ := div_pos htStar_pos hden_pos
    have hdec : ∀ k : ℕ, sSeq k ≤ 1 - k * δ₀ := fun k ↦ by
      induction k with
      | zero => simp [hsSeq_zero]
      | succ k ih =>
        have hstep : δ₀ ≤ sSeq k - sSeq (k + 1) := by
          rw [hsSeq_succ]; dsimp [δ₀]
          rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hden_pos]
          linarith [mul_nonneg (htStar_pos.trans (h_all k)).le (sq_nonneg α)]
        push_cast; linarith
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ₀)
    linarith [hdec K, (div_lt_iff₀ hδ₀_pos).1 hK, h_all K, htStar_pos]
  let dec : DecidablePred (fun k ↦ sSeq k ≤ tStar) := Classical.decPred _
  let m : ℕ := @Nat.find _ dec hex_le
  have hm_spec : sSeq m ≤ tStar := @Nat.find_spec _ dec hex_le
  have hm_min : ∀ j < m, tStar < sSeq j := fun j hj ↦ not_le.1 (@Nat.find_min _ dec hex_le j hj)
  have hm_ge1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · rw [hm0, hsSeq_zero] at hm_spec; linarith
    · exact hmpos
  have hs_le1 : ∀ j ≤ m, sSeq j ≤ 1 := fun j hj ↦ by
    induction j with
    | zero => rw [hsSeq_zero]
    | succ j ih =>
      rw [hsSeq_succ, div_le_one hden_pos]
      linarith [ih (Nat.le_of_succ_le hj), sq_nonneg α]
  have hs_nonneg : ∀ j ≤ m, 0 ≤ sSeq j := fun j hj ↦ by
    rcases lt_or_eq_of_le hj with hj_lt | rfl
    · exact (htStar_pos.trans (hm_min j hj_lt)).le
    · obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hm_ge1)
      rw [hm', hsSeq_succ]
      exact div_nonneg (sub_nonneg.2 (hm_min m' (by omega)).le) hden_pos.le
  have hb0 : metricProj BHat 0 = (1 - sSeq 0) • w - γ • u := by
    rw [hsSeq_zero, sub_self, zero_smul, zero_sub, ← neg_smul]
    exact metricProj_BHat_zero hγ.le hz hw hzw hBne hBcl hBconv hB_seg hB_sub
  have ha_track : ∀ j : ℕ, 1 ≤ j → j ≤ m →
      altProjIter AHat BHat j 0 = (1 - sSeq j) • w + (sSeq j) • z := by
    intro j hj1 hjm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hj1)
    induction k with
    | zero =>
      rw [altProjIter_succ', altProjIter_zero, hb0, hsSeq_succ 0]
      exact metricProj_AHat_lineCombo hγ.le hz hw hzw hAne hAcl hAconv hA_seg hA_sub
        (hm_min 0 hm_ge1).le (by rw [hsSeq_zero])
    | succ k ih =>
      have hk1_le_m : k + 1 ≤ m := Nat.le_of_succ_le hjm
      rw [altProjIter_succ', ih (Nat.succ_pos k) hk1_le_m]
      rw [metricProj_BHat_lineCombo hγ.le hz hw hzw hBne hBcl hBconv hB_seg hB_sub
        (hs_nonneg (k + 1) hk1_le_m) (hs_le1 (k + 1) hk1_le_m), hsSeq_succ (k + 1)]
      exact metricProj_AHat_lineCombo hγ.le hz hw hzw hAne hAcl hAconv hA_seg hA_sub
        (hm_min (k + 1) hjm).le (hs_le1 (k + 1) hk1_le_m)
  have ham_eq : altProjIter AHat BHat m 0 = (1 - sSeq m) • w + (sSeq m) • z :=
    ha_track m hm_ge1 le_rfl
  have ham_norm : ‖altProjIter AHat BHat m 0 - w‖ ≤ γ * α * (‖w - z‖ / ‖w‖) := by
    have hdiff : (1 - sSeq m) • w + (sSeq m) • z - w = (sSeq m) • (z - w) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [ham_eq, hdiff, norm_smul, Real.norm_of_nonneg (hs_nonneg m le_rfl), norm_sub_rev]
    calc sSeq m * ‖w - z‖ ≤ tStar * ‖w - z‖ := mul_le_mul_of_nonneg_right hm_spec (norm_nonneg _)
      _ = γ * α * (‖w - z‖ / ‖w‖) := by dsimp [tStar]; ring
  refine ⟨m, hm_ge1, ham_eq ▸ lineCombo_mem_segment_zw z w (hs_nonneg m le_rfl) (hs_le1 m le_rfl),
    ham_norm, fun k hk ↦ ?_⟩
  rw [altProjSeqB_def]
  rcases k with _ | k'
  · rw [altProjIter_zero, hb0]
    exact lineCombo_mem_segment_B u w γ (by rw [hsSeq_zero]; norm_num) (by rw [hsSeq_zero])
  · rw [ha_track (k' + 1) (Nat.succ_pos k') hk,
      metricProj_BHat_lineCombo hγ.le hz hw hzw hBne hBcl hBconv hB_seg hB_sub
        (hs_nonneg (k' + 1) hk) (hs_le1 (k' + 1) hk)]
    exact lineCombo_mem_segment_B u w γ (hs_nonneg (k' + 1) hk) (hs_le1 (k' + 1) hk)

/-- When $\gamma \ne 0$ (and $\gamma \ge 0$), there exists $m \in \mathbb{N}$ such that
$\|\Pi_m^{\widehat{A},\widehat{B}}(0) - w\| \le \gamma (\|z\| / \|w\|) (\|w - z\| / \|w\|)$. -/
theorem altProj_two_dim_gamma_ne_zero {γ : ℝ} (hγ : 0 ≤ γ) (hγ_ne : γ ≠ 0)
    {z w : H} (hz : z ≠ 0) (hw : w ≠ 0) (hzw : ⟪z, w⟫ = 0)
    {AHat BHat : Set H}
    (hAne : AHat.Nonempty) (hAcl : IsClosed AHat) (hAconv : Convex ℝ AHat)
    (hBne : BHat.Nonempty) (hBcl : IsClosed BHat) (hBconv : Convex ℝ BHat)
    (hA_seg : segment ℝ z w ⊆ AHat)
    (hA_sub : AHat ⊆ {x : H |
      ⟪‖z‖⁻¹ • z + ((‖z‖ / ‖w‖) / ‖w‖) • w, w⟫ ≤
        ⟪‖z‖⁻¹ • z + ((‖z‖ / ‖w‖) / ‖w‖) • w, x⟫})
    (hB_seg : segment ℝ (-γ • (‖z‖⁻¹ • z)) (w - γ • (‖z‖⁻¹ • z)) ⊆ BHat)
    (hB_sub : BHat ⊆ {x : H | ⟪‖z‖⁻¹ • z, x⟫ ≤ -γ}) :
    ∃ m : ℕ, ‖altProjIter AHat BHat m 0 - w‖ ≤ γ * (‖z‖ / ‖w‖) * (‖w - z‖ / ‖w‖) := by
  have hγ_pos : 0 < γ := lt_of_le_of_ne hγ hγ_ne.symm
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
  rcases lt_or_ge (γ * (‖z‖ / ‖w‖)) ‖w‖ with hlt | hge
  · obtain ⟨m, _, _, hm_bound, _⟩ := altProj_two_dim_gamma_pos_lt hγ_pos hz hw hzw hlt
      hAne hAcl hAconv hBne hBcl hBconv hA_seg hA_sub hB_seg hB_sub
    exact ⟨m, hm_bound⟩
  · refine ⟨0, ?_⟩
    rw [altProjIter_zero, zero_sub, norm_neg]
    obtain ⟨_, _, _, _, _, _, _, _, _, hw_le_wz⟩ := twoDim_unit_and_tilted_props hz hw hzw
    have h1 : 1 ≤ ‖w - z‖ / ‖w‖ := (one_le_div hw_pos).2 hw_le_wz
    calc ‖w‖
        ≤ γ * (‖z‖ / ‖w‖) := hge
      _ = γ * (‖z‖ / ‖w‖) * 1 := (mul_one _).symm
      _ ≤ γ * (‖z‖ / ‖w‖) * (‖w - z‖ / ‖w‖) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)

/-- Complete two-dimensional alternating projection lemma: for $\gamma \ge 0$, nonzero orthogonal
vectors $z, w \in H$, and nonempty closed convex sets $\widehat{A}, \widehat{B}$ sandwiched between
$[z, w]$ and $[\widehat{f} \ge \widehat{f}(w)]$ and between $[-\gamma u, w - \gamma u]$ and
$[f \le -\gamma]$, the sequences from $0$ converge to $w \in \widehat{A} \cap \widehat{B}$ if
$\gamma = 0$, and admit an iterate $m$ with $\|\Pi_m^{\widehat{A},\widehat{B}}(0) - w\| \le
\gamma (\|z\| / \|w\|) (\|w - z\| / \|w\|)$ if $\gamma \ne 0$. -/
theorem altProj_two_dim_keeping {γ : ℝ} (hγ : 0 ≤ γ)
    {z w : H} (hz : z ≠ 0) (hw : w ≠ 0) (hzw : ⟪z, w⟫ = 0)
    {AHat BHat : Set H}
    (hAne : AHat.Nonempty) (hAcl : IsClosed AHat) (hAconv : Convex ℝ AHat)
    (hBne : BHat.Nonempty) (hBcl : IsClosed BHat) (hBconv : Convex ℝ BHat)
    (hA_seg : segment ℝ z w ⊆ AHat)
    (hA_sub : AHat ⊆ {x : H |
      ⟪‖z‖⁻¹ • z + ((‖z‖ / ‖w‖) / ‖w‖) • w, w⟫ ≤
        ⟪‖z‖⁻¹ • z + ((‖z‖ / ‖w‖) / ‖w‖) • w, x⟫})
    (hB_seg : segment ℝ (-γ • (‖z‖⁻¹ • z)) (w - γ • (‖z‖⁻¹ • z)) ⊆ BHat)
    (hB_sub : BHat ⊆ {x : H | ⟪‖z‖⁻¹ • z, x⟫ ≤ -γ}) :
    (γ = 0 →
      Tendsto (altProjSeqA AHat BHat 0) atTop (nhds w) ∧
        Tendsto (altProjSeqB AHat BHat 0) atTop (nhds w) ∧
        w ∈ AHat ∩ BHat) ∧
    (γ ≠ 0 →
      ∃ m : ℕ, ‖altProjIter AHat BHat m 0 - w‖ ≤ γ * (‖z‖ / ‖w‖) * (‖w - z‖ / ‖w‖)) := by
  refine ⟨fun hγ0 ↦ ?_, fun hγ_ne ↦
    altProj_two_dim_gamma_ne_zero hγ hγ_ne hz hw hzw hAne hAcl hAconv hBne hBcl hBconv
      hA_seg hA_sub hB_seg hB_sub⟩
  subst hγ0
  have hB_seg0 : segment ℝ 0 w ⊆ BHat := by
    simpa only [neg_zero, zero_smul, sub_zero] using hB_seg
  have hB_sub0 : BHat ⊆ {x : H | ⟪‖z‖⁻¹ • z, x⟫ ≤ 0} := by
    simpa only [neg_zero] using hB_sub
  obtain ⟨h1, h2, h3, _, _⟩ := altProj_two_dim_gamma_eq_zero hz hw hzw hAne hAcl hAconv
    hBne hBcl hBconv hA_seg hA_sub hB_seg0 hB_sub0
  exact ⟨h1, h2, h3⟩

end TwoDimKeeping

/-! ### 4. Perturbed Set Construction and Iteration Steering -/

section PerturbedSteering
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem exists_perturbed_sets_steering_zero
    {A B : Set H}
    (hAne : A.Nonempty) (hAcl : IsClosed A) (hAconv : Convex ℝ A)
    (hBne : B.Nonempty) (hBcl : IsClosed B) (hBconv : Convex ℝ B)
    {f : StrongDual ℝ H} (hf : ‖f‖ = 1)
    {γ r δ : ℝ} (hγ : 0 ≤ γ) (hr : 1 ≤ r) (hδ : 0 < δ)
    (hB_sep : ∀ b ∈ B, f b ≤ -γ) (hA_sep : ∀ a ∈ A, 0 ≤ f a)
    (hA_bdd : A ⊆ Metric.closedBall 0 r)
    {w : H} (hw : f w = 0) (hw_ne : w ≠ 0)
    (h0A : (Metric.closedBall 0 δ ∩ A).Nonempty)
    (hwA : (Metric.closedBall w δ ∩ A).Nonempty)
    (h0B : (Metric.closedBall (-γ • (InnerProductSpace.toDual ℝ H).symm f) δ ∩ B).Nonempty)
    (hwB : (Metric.closedBall (w - γ • (InnerProductSpace.toDual ℝ H).symm f) δ ∩ B).Nonempty) :
    ∃ (m : ℕ) (AHat BHat : Set H),
      AHat.Nonempty ∧ IsClosed AHat ∧ Convex ℝ AHat ∧
      BHat.Nonempty ∧ IsClosed BHat ∧ Convex ℝ BHat ∧
      Metric.hausdorffEDist A AHat ≤ ENNReal.ofReal (3 * δ) ∧
      Metric.hausdorffEDist B BHat ≤ ENNReal.ofReal (3 * δ) ∧
      (∀ k ≤ m, f (altProjSeqB AHat BHat 0 k) = -γ) ∧
      altProjIter AHat BHat m 0 ∈ Metric.closedBall w δ ∩ AHat := by
  let u : H := (InnerProductSpace.toDual ℝ H).symm f
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [LinearIsometryEquiv.norm_map, hf]
  have hf_eq : ∀ x : H, f x = ⟪u, x⟫ := fun x ↦
    (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := H) (x := x) (y := f)).symm
  have huw : ⟪u, w⟫ = 0 := by rw [← hf_eq, hw]
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw_ne
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  let K3 : Set H := Metric.closedBall (0 : H) (3 * δ)
  have hK3_cl : IsClosed K3 := Metric.isClosed_closedBall
  have hK3_conv : Convex ℝ K3 := convex_closedBall 0 (3 * δ)
  have hK3_bdd : Bornology.IsBounded K3 := Metric.isBounded_closedBall
  have h0_K3 : (0 : H) ∈ K3 := Metric.mem_closedBall_self (by positivity)
  -- Construct BHat and verify its properties
  let BHat : Set H := (B + K3) ∩ {x : H | ⟪u, x⟫ ≤ -γ}
  have hB_sub_BHat : B ⊆ BHat := fun b hb ↦
    ⟨⟨b, hb, 0, h0_K3, add_zero b⟩, by change ⟪u, b⟫ ≤ -γ; rw [← hf_eq]; exact hB_sep b hb⟩
  have hBHat_ne : BHat.Nonempty := hBne.mono hB_sub_BHat
  have hBHat_cl : IsClosed BHat :=
    (isClosed_add_of_isClosed_convex_isBounded hBcl hBconv hK3_cl hK3_conv hK3_bdd).inter
      (isClosed_halfSpace_le_inner u (-γ))
  have hBHat_conv : Convex ℝ BHat :=
    (hBconv.add hK3_conv).inter (convex_halfSpace_le_inner u (-γ))
  have hBHat_haus : Metric.hausdorffEDist B BHat ≤ ENNReal.ofReal (3 * δ) := by
    refine Metric.hausdorffEDist_le_of_infEDist (fun b hb ↦ ?_) (fun y hy ↦ ?_)
    · rw [Metric.infEDist_zero_of_mem (hB_sub_BHat hb)]; exact bot_le
    · rcases hy.1 with ⟨b, hb, e, he, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at he
      refine (Metric.infEDist_le_edist_of_mem hb).trans ?_
      rw [edist_dist, dist_eq_norm, add_sub_cancel_left]; exact ENNReal.ofReal_le_ofReal he
  have h_neg_γu_mem : -γ • u ∈ BHat := by
    obtain ⟨b₀, hb₀_ball, hb₀B⟩ := h0B
    rw [Metric.mem_closedBall, dist_eq_norm] at hb₀_ball
    refine ⟨⟨b₀, hb₀B, -γ • u - b₀, ?_, add_sub_cancel b₀ (-γ • u)⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_sub_rev]; linarith
    · change ⟪u, -γ • u⟫ ≤ -γ
      rw [neg_smul, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm,
        one_pow, mul_one]
  have h_w_sub_γu_mem : w - γ • u ∈ BHat := by
    obtain ⟨b₁, hb₁_ball, hb₁B⟩ := hwB
    rw [Metric.mem_closedBall, dist_eq_norm] at hb₁_ball
    refine ⟨⟨b₁, hb₁B, (w - γ • u) - b₁, ?_, add_sub_cancel b₁ (w - γ • u)⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_sub_rev]; linarith
    · change ⟪u, w - γ • u⟫ ≤ -γ
      rw [inner_sub_right, huw, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm,
        one_pow, mul_one, zero_sub]
  have hBHat_seg : segment ℝ (-γ • u) (w - γ • u) ⊆ BHat :=
    hBHat_conv.segment_subset h_neg_γu_mem h_w_sub_γu_mem
  -- Fix ε₀, α, z, uHat, and construct AHat
  let ε₀ : ℝ := min (min 1 ‖w‖) (r * ‖w‖ ^ 2 / (2 * (γ + 1) * (‖w‖ + δ)))
  have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; refine lt_min (lt_min zero_lt_one hw_pos) (by positivity)
  have hε₀_le1 : ε₀ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hε₀_lew : ε₀ ≤ ‖w‖ := (min_le_left _ _).trans (min_le_right _ _)
  have hε₀_small : 2 * (γ + 1) * (‖w‖ + δ) * ε₀ ≤ r * ‖w‖ ^ 2 := by
    have hle : ε₀ ≤ r * ‖w‖ ^ 2 / (2 * (γ + 1) * (‖w‖ + δ)) := min_le_right _ _
    exact (mul_comm _ _).trans_le ((le_div_iff₀ (by positivity)).1 hle)
  let c : ℝ := δ * ε₀ / r
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_le_δ : c ≤ δ := by dsimp [c]; rw [div_le_iff₀ hr_pos]; nlinarith
  let z : H := c • u
  have hz_norm : ‖z‖ = c := by
    dsimp [z]; rw [norm_smul, Real.norm_of_nonneg hc_pos.le, hu_norm, mul_one]
  have hz_ne : z ≠ 0 := norm_pos_iff.1 (hz_norm.symm ▸ hc_pos)
  have hu_from_z : ‖z‖⁻¹ • z = u := by
    dsimp [z]; rw [hz_norm, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
  have hzw : ⟪z, w⟫ = 0 := by dsimp [z]; rw [real_inner_smul_left, huw, mul_zero]
  let α : ℝ := ‖z‖ / ‖w‖
  have hα_pos : 0 < α := div_pos (hz_norm.symm ▸ hc_pos) hw_pos
  let uHat : H := u + (α / ‖w‖) • w
  have huHat_norm_sq : ‖uHat‖ ^ 2 = 1 + α ^ 2 := by
    obtain ⟨_, _, _, _, hsq, _, _, _, _, _⟩ := twoDim_unit_and_tilted_props hz_ne hw_ne hzw
    simpa only [hu_from_z] using hsq
  have huHat_norm_gt1 : 1 < ‖uHat‖ := by
    have hsq_gt1 : 1 < ‖uHat‖ ^ 2 := by rw [huHat_norm_sq]; linarith [sq_pos_of_pos hα_pos]
    nlinarith [norm_nonneg uHat]
  have huHat_w : ⟪uHat, w⟫ = c := by
    obtain ⟨_, _, _, _, _, _, _, hw_eq, _, _⟩ := twoDim_unit_and_tilted_props hz_ne hw_ne hzw
    rw [← hz_norm]; simpa only [hu_from_z] using hw_eq
  have huHat_z : ⟪uHat, z⟫ = c := by
    obtain ⟨_, _, _, _, _, _, _, _, hz_eq, _⟩ := twoDim_unit_and_tilted_props hz_ne hw_ne hzw
    rw [← hz_norm]; simpa only [hu_from_z] using hz_eq
  let AHat : Set H := (A + K3) ∩ {x : H | ⟪uHat, w⟫ ≤ ⟪uHat, x⟫}
  have hz_mem_AHat : z ∈ AHat := by
    obtain ⟨a₀, ha₀_ball, ha₀A⟩ := h0A
    rw [Metric.mem_closedBall, dist_zero_right] at ha₀_ball
    refine ⟨⟨a₀, ha₀A, z - a₀, ?_, add_sub_cancel a₀ z⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]; linarith [norm_sub_le z a₀, hz_norm]
    · change ⟪uHat, w⟫ ≤ ⟪uHat, z⟫; rw [huHat_w, huHat_z]
  have hw_mem_AHat : w ∈ AHat := by
    obtain ⟨a₁, ha₁_ball, ha₁A⟩ := hwA
    rw [Metric.mem_closedBall, dist_eq_norm] at ha₁_ball
    refine ⟨⟨a₁, ha₁A, w - a₁, ?_, add_sub_cancel a₁ w⟩, (le_rfl : ⟪uHat, w⟫ ≤ ⟪uHat, w⟫)⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_sub_rev]; linarith
  have hAHat_cl : IsClosed AHat :=
    (isClosed_add_of_isClosed_convex_isBounded hAcl hAconv hK3_cl hK3_conv hK3_bdd).inter
      (isClosed_halfSpace_ge_inner uHat ⟪uHat, w⟫)
  have hAHat_conv : Convex ℝ AHat :=
    (hAconv.add hK3_conv).inter (convex_halfSpace_ge_inner uHat ⟪uHat, w⟫)
  have hAHat_seg : segment ℝ z w ⊆ AHat := hAHat_conv.segment_subset hz_mem_AHat hw_mem_AHat
  have hA_proj : ∀ a ∈ A, ∃ aTilde ∈ AHat, ‖a - aTilde‖ ≤ 3 * δ := fun a ha ↦ by
    rcases le_or_gt ⟪uHat, w⟫ ⟪uHat, a⟫ with hge | hlt
    · exact ⟨a, ⟨⟨a, ha, 0, h0_K3, add_zero a⟩, hge⟩, by rw [sub_self, norm_zero]; positivity⟩
    · let aTilde : H := a + ((⟪uHat, w⟫ - ⟪uHat, a⟫) / ‖uHat‖ ^ 2) • uHat
      have ha_norm : ‖a‖ ≤ r := by
        have hm := hA_bdd ha; rwa [Metric.mem_closedBall, dist_zero_right] at hm
      have ha_inner_low : -δ ≤ ⟪uHat, a⟫ := by
        dsimp [uHat]; rw [inner_add_left, ← hf_eq, real_inner_smul_left]
        have hcs : -‖w‖ * ‖a‖ ≤ ⟪w, a⟫ := by linarith [(abs_le.1 (abs_real_inner_le_norm w a)).1]
        have hαw_pos : 0 < α / ‖w‖ := div_pos hα_pos hw_pos
        have hterm1 : -(α * ‖a‖) ≤ (α / ‖w‖) * ⟪w, a⟫ := by
          have hm := mul_le_mul_of_nonneg_left hcs hαw_pos.le
          have hsimp : (α / ‖w‖) * (-‖w‖ * ‖a‖) = -(α * ‖a‖) := by field_simp [hw_pos.ne']
          linarith
        have hαa_le : α * ‖a‖ ≤ δ := by
          dsimp [α]; rw [hz_norm]; dsimp [c]
          have h1 : δ * ε₀ / r / ‖w‖ * ‖a‖ = δ * ((ε₀ / ‖w‖) * (‖a‖ / r)) := by ring
          rw [h1]
          have hprod : (ε₀ / ‖w‖) * (‖a‖ / r) ≤ 1 * 1 :=
            mul_le_mul ((div_le_one hw_pos).2 hε₀_lew) ((div_le_one hr_pos).2 ha_norm)
              (by positivity) zero_le_one
          nlinarith
        linarith [hA_sep a ha]
      have hgap_pos : 0 < ⟪uHat, w⟫ - ⟪uHat, a⟫ := sub_pos.2 hlt
      have hgap_le : ⟪uHat, w⟫ - ⟪uHat, a⟫ ≤ 2 * δ := by
        rw [huHat_w]; linarith [hc_le_δ, ha_inner_low]
      have hdiff_norm : ‖aTilde - a‖ ≤ 3 * δ := by
        dsimp [aTilde]
        rw [add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (div_nonneg hgap_pos.le (sq_nonneg _)),
          sq, div_mul_eq_div_div, div_mul_cancel₀ _ (zero_lt_one.trans huHat_norm_gt1).ne']
        linarith [div_le_self hgap_pos.le huHat_norm_gt1.le]
      refine ⟨aTilde, ⟨⟨a, ha, aTilde - a, ?_, add_sub_cancel a aTilde⟩, ?_⟩, ?_⟩
      · rwa [Metric.mem_closedBall, dist_zero_right]
      · change ⟪uHat, w⟫ ≤ ⟪uHat, aTilde⟫
        dsimp [aTilde]
        rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          div_mul_cancel₀ _ (pow_pos (zero_lt_one.trans huHat_norm_gt1) 2).ne']
        linarith
      · rwa [norm_sub_rev]
  have hAHat_ne : AHat.Nonempty :=
    let ⟨a, ha⟩ := hAne; let ⟨aTilde, haT, _⟩ := hA_proj a ha; ⟨aTilde, haT⟩
  have hAHat_haus : Metric.hausdorffEDist A AHat ≤ ENNReal.ofReal (3 * δ) := by
    refine Metric.hausdorffEDist_le_of_infEDist (fun a ha ↦ ?_) (fun y hy ↦ ?_)
    · obtain ⟨aTilde, haT, hdist⟩ := hA_proj a ha
      refine (Metric.infEDist_le_edist_of_mem haT).trans ?_
      rw [edist_dist, dist_eq_norm]; exact ENNReal.ofReal_le_ofReal hdist
    · rcases hy.1 with ⟨a, ha, e, he, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at he
      refine (Metric.infEDist_le_edist_of_mem ha).trans ?_
      rw [edist_dist, dist_eq_norm, add_sub_cancel_left]; exact ENNReal.ofReal_le_ofReal he
  -- Apply two-dimensional keeping lemma to AHat and BHat
  have hA_sub' : AHat ⊆ {x : H |
      ⟪‖z‖⁻¹ • z + ((‖z‖ / ‖w‖) / ‖w‖) • w, w⟫ ≤
        ⟪‖z‖⁻¹ • z + ((‖z‖ / ‖w‖) / ‖w‖) • w, x⟫} := by
    simpa only [hu_from_z] using (inter_subset_right : AHat ⊆ {x : H | ⟪uHat, w⟫ ≤ ⟪uHat, x⟫})
  have hB_seg' : segment ℝ (-γ • (‖z‖⁻¹ • z)) (w - γ • (‖z‖⁻¹ • z)) ⊆ BHat := by
    simpa only [hu_from_z] using hBHat_seg
  have hB_sub' : BHat ⊆ {x : H | ⟪‖z‖⁻¹ • z, x⟫ ≤ -γ} := by
    simpa only [hu_from_z] using (inter_subset_right : BHat ⊆ {x : H | ⟪u, x⟫ ≤ -γ})
  have hf_on_seg : ∀ y ∈ segment ℝ (-γ • u) (w - γ • u), f y = -γ := by
    have hf_u : f u = 1 := by rw [hf_eq u, real_inner_self_eq_norm_sq, hu_norm, one_pow]
    rintro _ ⟨a, b, _, _, hab, rfl⟩
    simp only [map_add, map_sub, map_smul, smul_eq_mul, hw, hf_u]
    calc a * (-γ * 1) + b * (0 - γ * 1) = (a + b) * -γ := by ring
      _ = -γ := by rw [hab, one_mul]
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · have hB_seg0 : segment ℝ 0 w ⊆ BHat := by
      simpa only [neg_zero, zero_smul, sub_zero] using hBHat_seg
    have hB_sub0 : BHat ⊆ {x : H | ⟪‖z‖⁻¹ • z, x⟫ ≤ 0} := by
      simpa only [neg_zero] using hB_sub'
    obtain ⟨ha_tendsto, _, _, ha_seg, hb_seg_all⟩ :=
      altProj_two_dim_gamma_eq_zero hz_ne hw_ne hzw hAHat_ne hAHat_cl hAHat_conv
        hBHat_ne hBHat_cl hBHat_conv hAHat_seg hA_sub' hB_seg0 hB_sub0
    rw [Metric.tendsto_atTop] at ha_tendsto
    obtain ⟨N, hN⟩ := ha_tendsto δ hδ
    let m : ℕ := max N 1
    refine ⟨m, AHat, BHat, hAHat_ne, hAHat_cl, hAHat_conv, hBHat_ne, hBHat_cl, hBHat_conv,
      hAHat_haus, hBHat_haus, fun k _ ↦ ?_, ?_⟩
    · have hmem_seg : altProjSeqB AHat BHat 0 k ∈ segment ℝ (-(0 : ℝ) • u) (w - (0 : ℝ) • u) := by
        simpa only [neg_zero, zero_smul, sub_zero] using hb_seg_all k
      exact hf_on_seg _ hmem_seg
    · refine ⟨Metric.mem_closedBall.2 ?_, hAHat_seg (ha_seg m (le_max_right N 1))⟩
      rw [← altProjSeqA_def]; exact (hN m (le_max_left N 1)).le
  · have hγα_lt : γ * (‖z‖ / ‖w‖) < ‖w‖ := by
      rw [hz_norm]; dsimp [c]
      rw [mul_div_assoc', div_lt_iff₀ hw_pos, mul_div_assoc', div_lt_iff₀ hr_pos, ← sq]
      have hpos_term : 0 < (γ + 1) * (‖w‖ + δ) * ε₀ := by positivity
      have h1 : γ * (δ * ε₀) ≤ (γ + 1) * (‖w‖ + δ) * ε₀ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (by linarith) (by linarith) hδ.le (by positivity)) hε₀_pos.le
      linarith
    obtain ⟨m, _, ham_seg, ham_norm, hb_seg_track⟩ :=
      altProj_two_dim_gamma_pos_lt hγ_pos hz_ne hw_ne hzw hγα_lt
        hAHat_ne hAHat_cl hAHat_conv hBHat_ne hBHat_cl hBHat_conv
        hAHat_seg hA_sub' hB_seg' hB_sub'
    have ham_le_δ : ‖altProjIter AHat BHat m 0 - w‖ ≤ δ := by
      have hwz_le : ‖w - z‖ ≤ ‖w‖ + δ := by linarith [norm_sub_le w z, hz_norm, hc_le_δ]
      have hbound1 : γ * (‖z‖ / ‖w‖) * (‖w - z‖ / ‖w‖) ≤
          δ * (γ * (‖w‖ + δ) * ε₀ / (r * ‖w‖ ^ 2)) := by
        rw [hz_norm]; dsimp [c]
        have hprod : γ * (δ * ε₀ / r / ‖w‖) * (‖w - z‖ / ‖w‖) =
            δ * (γ * ‖w - z‖ * ε₀ / (r * ‖w‖ ^ 2)) := by ring
        rw [hprod]
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity)) hδ.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwz_le hγ_pos.le) hε₀_pos.le
      have hfrac_le1 : γ * (‖w‖ + δ) * ε₀ / (r * ‖w‖ ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hle2 : γ * (‖w‖ + δ) * ε₀ ≤ 2 * (γ + 1) * (‖w‖ + δ) * ε₀ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hε₀_pos.le
        linarith
      calc ‖altProjIter AHat BHat m 0 - w‖
          ≤ γ * (‖z‖ / ‖w‖) * (‖w - z‖ / ‖w‖) := ham_norm
        _ ≤ δ * (γ * (‖w‖ + δ) * ε₀ / (r * ‖w‖ ^ 2)) := hbound1
        _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hfrac_le1 hδ.le
        _ = δ := mul_one δ
    refine ⟨m, AHat, BHat, hAHat_ne, hAHat_cl, hAHat_conv, hBHat_ne, hBHat_cl, hBHat_conv,
      hAHat_haus, hBHat_haus, fun k hk ↦ ?_, ?_⟩
    · have hmem_seg : altProjSeqB AHat BHat 0 k ∈ segment ℝ (-γ • u) (w - γ • u) := by
        simpa only [hu_from_z] using hb_seg_track k hk
      exact hf_on_seg _ hmem_seg
    · refine ⟨Metric.mem_closedBall.2 ?_, hAHat_seg ham_seg⟩; rwa [dist_eq_norm]

/-- Perturbed-set iteration steering lemma (pointwise separation and `Metric.closedBall` form):
given nonempty closed convex sets $A, B \subseteq H$ separated by a unit functional
$f \in \mathbb{S}_{H^*}$ with $\sup f(B) \le \beta - \gamma \le \beta \le \inf f(A)$ and
$A \subseteq r \mathbb{B}_H$ ($r \ge 1$), and distinct points $p, w \in [f = \beta]$ whose
$\delta$-balls meet $A$ and whose shifted $\delta$-balls around $p - \gamma u, w - \gamma u$ meet
$B$, there exist $m \in \mathbb{N}$ and nonempty closed convex sets $\widehat{A}, \widehat{B}$
within Hausdorff distance $3\delta$ of $A, B$ such that $b_1, \dots, b_{m+1} \in
[f = \beta - \gamma]$ and $\Pi_m^{\widehat{A},\widehat{B}}(p) \in (w + \delta \mathbb{B}_H) \cap
\widehat{A}$. -/
theorem exists_perturbed_sets_steering_iterations
    {A B : Set H}
    (hAne : A.Nonempty) (hAcl : IsClosed A) (hAconv : Convex ℝ A)
    (hBne : B.Nonempty) (hBcl : IsClosed B) (hBconv : Convex ℝ B)
    {f : StrongDual ℝ H} (hf : ‖f‖ = 1)
    {β γ r δ : ℝ} (hγ : 0 ≤ γ) (hr : 1 ≤ r) (hδ : 0 < δ)
    (hB_sep : ∀ b ∈ B, f b ≤ β - γ) (hA_sep : ∀ a ∈ A, β ≤ f a)
    (hA_bdd : A ⊆ Metric.closedBall 0 r)
    {p w : H} (hp : f p = β) (hw : f w = β) (hpw : p ≠ w)
    (hpA : (Metric.closedBall p δ ∩ A).Nonempty)
    (hwA : (Metric.closedBall w δ ∩ A).Nonempty)
    (hpB : (Metric.closedBall (p - γ • (InnerProductSpace.toDual ℝ H).symm f) δ ∩ B).Nonempty)
    (hwB : (Metric.closedBall (w - γ • (InnerProductSpace.toDual ℝ H).symm f) δ ∩ B).Nonempty) :
    ∃ (m : ℕ) (AHat BHat : Set H),
      AHat.Nonempty ∧ IsClosed AHat ∧ Convex ℝ AHat ∧
      BHat.Nonempty ∧ IsClosed BHat ∧ Convex ℝ BHat ∧
      Metric.hausdorffEDist A AHat ≤ ENNReal.ofReal (3 * δ) ∧
      Metric.hausdorffEDist B BHat ≤ ENNReal.ofReal (3 * δ) ∧
      (∀ k ≤ m, f (altProjSeqB AHat BHat p k) = β - γ) ∧
      altProjIter AHat BHat m p ∈ Metric.closedBall w δ ∩ AHat := by
  let u : H := (InnerProductSpace.toDual ℝ H).symm f
  let A' : Set H := A + {-p}
  let B' : Set H := B + {-p}
  let w' : H := w - p
  let r' : ℝ := 2 * r + δ
  have hr' : 1 ≤ r' := by dsimp [r']; linarith
  have hA'ne : A'.Nonempty := hAne.add (Set.singleton_nonempty (-p))
  have hA'cl : IsClosed A' := hAcl.add_right_of_isCompact isCompact_singleton
  have hA'conv : Convex ℝ A' := hAconv.add (convex_singleton (-p))
  have hB'ne : B'.Nonempty := hBne.add (Set.singleton_nonempty (-p))
  have hB'cl : IsClosed B' := hBcl.add_right_of_isCompact isCompact_singleton
  have hB'conv : Convex ℝ B' := hBconv.add (convex_singleton (-p))
  have hB'_sep : ∀ b' ∈ B', f b' ≤ -γ := by
    rintro _ ⟨b, hb, _, rfl, rfl⟩
    dsimp only; rw [map_add, map_neg, hp]; linarith [hB_sep b hb]
  have hA'_sep : ∀ a' ∈ A', 0 ≤ f a' := by
    rintro _ ⟨a, ha, _, rfl, rfl⟩
    dsimp only; rw [map_add, map_neg, hp]; linarith [hA_sep a ha]
  obtain ⟨a₀, ha₀_ball, ha₀A⟩ := hpA
  have hp_norm : ‖p‖ ≤ r + δ := by
    have ha₀_r : ‖a₀‖ ≤ r := by
      have hm := hA_bdd ha₀A; rwa [Metric.mem_closedBall, dist_zero_right] at hm
    rw [Metric.mem_closedBall, dist_eq_norm] at ha₀_ball
    have htri : ‖p‖ ≤ ‖a₀‖ + ‖a₀ - p‖ := by
      simpa only [norm_sub_rev] using norm_le_insert' p a₀
    linarith
  have hA'_bdd : A' ⊆ Metric.closedBall 0 r' := by
    rintro _ ⟨a, ha, _, rfl, rfl⟩
    dsimp only
    have ha_r : ‖a‖ ≤ r := by
      have hm := hA_bdd ha; rwa [Metric.mem_closedBall, dist_zero_right] at hm
    rw [Metric.mem_closedBall, dist_zero_right, ← sub_eq_add_neg]
    dsimp [r']; linarith [norm_sub_le a p]
  have hw'_ker : f w' = 0 := by dsimp [w']; rw [map_sub, hw, hp, sub_self]
  have hw'_ne : w' ≠ 0 := sub_ne_zero.2 hpw.symm
  have h0A' : (Metric.closedBall 0 δ ∩ A').Nonempty := by
    refine ⟨a₀ + -p, ?_, Set.add_mem_add ha₀A (Set.mem_singleton (-p))⟩
    rw [Metric.mem_closedBall, dist_zero_right, ← sub_eq_add_neg]
    rwa [Metric.mem_closedBall, dist_eq_norm] at ha₀_ball
  have hwA' : (Metric.closedBall w' δ ∩ A').Nonempty := by
    obtain ⟨a₁, ha₁_ball, ha₁A⟩ := hwA
    refine ⟨a₁ + -p, ?_, Set.add_mem_add ha₁A (Set.mem_singleton (-p))⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at ha₁_ball ⊢
    have heq : a₁ + -p - w' = a₁ - w := by dsimp [w']; abel
    rwa [heq]
  have h0B' : (Metric.closedBall (-γ • u) δ ∩ B').Nonempty := by
    obtain ⟨b₀, hb₀_ball, hb₀B⟩ := hpB
    refine ⟨b₀ + -p, ?_, Set.add_mem_add hb₀B (Set.mem_singleton (-p))⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hb₀_ball ⊢
    have heq : b₀ + -p - -γ • u = b₀ - (p - γ • u) := by rw [neg_smul]; abel
    rwa [heq]
  have hwB' : (Metric.closedBall (w' - γ • u) δ ∩ B').Nonempty := by
    obtain ⟨b₁, hb₁_ball, hb₁B⟩ := hwB
    refine ⟨b₁ + -p, ?_, Set.add_mem_add hb₁B (Set.mem_singleton (-p))⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hb₁_ball ⊢
    have heq : b₁ + -p - (w' - γ • u) = b₁ - (w - γ • u) := by dsimp [w']; abel
    rwa [heq]
  obtain ⟨m, AHat', BHat', hAHat'_ne, hAHat'_cl, hAHat'_conv,
      hBHat'_ne, hBHat'_cl, hBHat'_conv, hAHat'_haus, hBHat'_haus, hb'_eq, ham'_mem⟩ :=
    exists_perturbed_sets_steering_zero hA'ne hA'cl hA'conv hB'ne hB'cl hB'conv
      hf hγ hr' hδ hB'_sep hA'_sep hA'_bdd hw'_ker hw'_ne h0A' hwA' h0B' hwB'
  have h_iter : ∀ n, altProjIter (AHat' + {p}) (BHat' + {p}) n p =
      altProjIter AHat' BHat' n 0 + p := fun n ↦ by
    simpa only [zero_add] using altProjIter_add_singleton AHat' BHat' p n 0
  refine ⟨m, AHat' + {p}, BHat' + {p},
    hAHat'_ne.add (Set.singleton_nonempty p),
    hAHat'_cl.add_right_of_isCompact isCompact_singleton,
    hAHat'_conv.add (convex_singleton p),
    hBHat'_ne.add (Set.singleton_nonempty p),
    hBHat'_cl.add_right_of_isCompact isCompact_singleton,
    hBHat'_conv.add (convex_singleton p), ?_, ?_, ?_, ?_⟩
  · rw [← add_neg_singleton_add_singleton A p, hausdorffEDist_add_singleton]; exact hAHat'_haus
  · rw [← add_neg_singleton_add_singleton B p, hausdorffEDist_add_singleton]; exact hBHat'_haus
  · intro k hk
    rw [altProjSeqB_def, h_iter k, metricProj_add_singleton,
      ← altProjSeqB_def, map_add, hb'_eq k hk, hp]
    ring
  · rw [h_iter m]
    refine ⟨?_, Set.add_mem_add ham'_mem.2 (Set.mem_singleton p)⟩
    have hm_ball := ham'_mem.1
    rw [Metric.mem_closedBall, dist_eq_norm] at hm_ball ⊢
    have heq : altProjIter AHat' BHat' m 0 + p - w = altProjIter AHat' BHat' m 0 - w' := by
      dsimp [w']; abel
    rwa [heq]

/-- Companion formulation of `exists_perturbed_sets_steering_iterations` phrased directly in terms
of `sSup (f '' B) ≤ β - γ`, `β ≤ sInf (f '' A)`, and `{x} + Metric.closedBall 0 δ`. -/
theorem exists_perturbed_sets_steering_iterations_of_sSup_sInf
    {A B : Set H}
    (hAne : A.Nonempty) (hAcl : IsClosed A) (hAconv : Convex ℝ A)
    (hBne : B.Nonempty) (hBcl : IsClosed B) (hBconv : Convex ℝ B)
    {f : StrongDual ℝ H} (hf : ‖f‖ = 1)
    {β γ r δ : ℝ} (hγ : 0 ≤ γ) (hr : 1 ≤ r) (hδ : 0 < δ)
    (hB_sup : BddAbove (f '' B) ∧ sSup (f '' B) ≤ β - γ)
    (hA_inf : BddBelow (f '' A) ∧ β ≤ sInf (f '' A))
    (hA_bdd : A ⊆ Metric.closedBall 0 r)
    {p w : H} (hp : f p = β) (hw : f w = β) (hpw : p ≠ w)
    (hpA : ((({p} : Set H) + Metric.closedBall 0 δ) ∩ A).Nonempty)
    (hwA : ((({w} : Set H) + Metric.closedBall 0 δ) ∩ A).Nonempty)
    (hpB : ((({p - γ • (InnerProductSpace.toDual ℝ H).symm f} : Set H) +
      Metric.closedBall 0 δ) ∩ B).Nonempty)
    (hwB : ((({w - γ • (InnerProductSpace.toDual ℝ H).symm f} : Set H) +
      Metric.closedBall 0 δ) ∩ B).Nonempty) :
    ∃ (m : ℕ) (AHat BHat : Set H),
      AHat.Nonempty ∧ IsClosed AHat ∧ Convex ℝ AHat ∧
      BHat.Nonempty ∧ IsClosed BHat ∧ Convex ℝ BHat ∧
      Metric.hausdorffEDist A AHat ≤ ENNReal.ofReal (3 * δ) ∧
      Metric.hausdorffEDist B BHat ≤ ENNReal.ofReal (3 * δ) ∧
      (∀ k ≤ m, f (altProjSeqB AHat BHat p k) = β - γ) ∧
      altProjIter AHat BHat m p ∈ (({w} : Set H) + Metric.closedBall 0 δ) ∩ AHat := by
  rw [singleton_add_closedBall_zero] at hpA hwA hpB hwB ⊢
  exact exists_perturbed_sets_steering_iterations hAne hAcl hAconv hBne hBcl hBconv
    hf hγ hr hδ
    (fun b hb ↦ (le_csSup hB_sup.1 (Set.mem_image_of_mem f hb)).trans hB_sup.2)
    (fun a ha ↦ hA_inf.2.trans (csInf_le hA_inf.1 (Set.mem_image_of_mem f ha)))
    hA_bdd hp hw hpw hpA hwA hpB hwB

end PerturbedSteering

end Papers.arxiv_2511_07953
