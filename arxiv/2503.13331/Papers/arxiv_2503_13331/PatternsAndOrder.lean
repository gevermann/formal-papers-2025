module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Yan, "Bifurcations and Intermittency in
   Coupled Dissipative Kicked Rotors", arXiv:2503.13331 (v2), https://arxiv.org/abs/2503.13331,
   DOI: https://doi.org/10.1063/5.0271877. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spatial Patterns, Order Parameters, and Spatiotemporal Spin

Formalization of Sections 3.2, 3.3, and 3.4 of Jin Yan,
*Bifurcations and Intermittency in Coupled Dissipative Kicked Rotors*, `arXiv:2503.13331v2`,
proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2503.13331».localPatchDiag`, `Papers.«arxiv-2503.13331».meanAbsAngle`:
  nearest-neighbor local spatial variation diagnostic $Z$ and mean absolute angle
  $\overline{|\theta|}$ on a periodic ring $\mathbb{Z}/N\mathbb{Z}$.
- `Papers.«arxiv-2503.13331».meanAbsAngle_nonneg`,
  `Papers.«arxiv-2503.13331».localPatchDiag_nonneg`,
  `Papers.«arxiv-2503.13331».localPatchDiag_le_two_mul_meanAbsAngle`,
  `Papers.«arxiv-2503.13331».localPatchDiag_homogeneous`,
  `Papers.«arxiv-2503.13331».localPatchDiag_pure_alternating`,
  `Papers.«arxiv-2503.13331».meanAbsAngle_lt_localPatchDiag_pure_alternating`,
  `Papers.«arxiv-2503.13331».localPatchDiag_two_block_hp`,
  `Papers.«arxiv-2503.13331».localPatchDiag_hp_of_patches`,
  `Papers.«arxiv-2503.13331».localPatchDiag_ap_of_patches`,
  `Papers.«arxiv-2503.13331».localPatchDiag_two_block_ap`:
  general bounds $0 \le Z \le 2\overline{|\theta|}$, separation of general multi-patch
  homogeneous-patched ($0 < Z < \overline{|\theta|}$) and alternating-patched
  ($\overline{|\theta|} < Z < 2\overline{|\theta|}$) configurations, and representative
  pure-alternating and two-block families.
- `Papers.«arxiv-2503.13331».kuramotoZ1`, `Papers.«arxiv-2503.13331».daidoZ2`,
  `Papers.«arxiv-2503.13331».combinedOrderParam`:
  first-harmonic Kuramoto order parameter $Z_1$, second-harmonic Daido order parameter $Z_2$,
  and symmetry deviation $Q = |Z_2| - (2|Z_1|^2 - 1)$.
- `Papers.«arxiv-2503.13331».combinedOrderParam_mem_Icc`,
  `Papers.«arxiv-2503.13331».combinedOrderParam_eq_two_iff`,
  `Papers.«arxiv-2503.13331».combinedOrderParam_const`,
  `Papers.«arxiv-2503.13331».kuramotoZ1_balanced_pm_theta`,
  `Papers.«arxiv-2503.13331».daidoZ2_balanced_pm_theta`,
  `Papers.«arxiv-2503.13331».combinedOrderParam_balanced_pm_theta_eq`,
  `Papers.«arxiv-2503.13331».combinedOrderParam_balanced_pm_theta`,
  `Papers.«arxiv-2503.13331».combinedOrderParam_balanced_pm_pi_div_two_counterexample`,
  `Papers.«arxiv-2503.13331».combinedOrderParam_two_block_pm_theta`,
  `Papers.«arxiv-2503.13331».combinedOrderParam_alternating_pm_theta`,
  `Papers.«arxiv-2503.13331».combinedOrderParam_eq_one_of_vanishing`,
  `Papers.«arxiv-2503.13331».combinedOrderParam_four_quadrature`:
  range inclusion $Q \in [-1, 2]$ (with $Q = 2 \iff |Z_2| = 1 \land Z_1 = 0$), exact formula
  $Q = |\cos(2\psi)| - \cos(2\psi)$ (so $Q = 0 \iff \cos(2\psi) \ge 0$) on $\pm\psi$-balanced
  configurations, explicit $\pm(\pi/2)$ counterexample ($Z_1 = 0$, $Z_2 = -1$,
  $|Z_2| \ne 2|Z_1|^2 - 1$, $Q = 2$), and $Q = 1$ when $Z_1 = Z_2 = 0$.
- `Papers.«arxiv-2503.13331».coarseSpin`, `Papers.«arxiv-2503.13331».coarseSpin_mem`,
  `Papers.«arxiv-2503.13331».coarseSpin_alternating_invariant`,
  `Papers.«arxiv-2503.13331».coarseSpin_succ_left`,
  `Papers.«arxiv-2503.13331».coarseSpin_succ_right`,
  `Papers.«arxiv-2503.13331».coarseSpin_constant_sign_alternates`:
  spatiotemporal coarse-grained spin variable $s_j(t) \in \{-1, 0, 1\}$, invariance under
  spatiotemporal sign alternation, and sign alternation for constant-sign momentum.

## Source correspondence

Sections 3.2–3.4 of `mainArxiv2.tex` (`arXiv:2503.13331v2`):
- Section 3.2 (Regular states inside the strip region, lines 262–283): `localPatchDiag`,
  `meanAbsAngle`, `meanAbsAngle_nonneg`, `localPatchDiag_nonneg`,
  `localPatchDiag_le_two_mul_meanAbsAngle`, `localPatchDiag_eq_sum_succ`,
  `localPatchDiag_homogeneous`, `localPatchDiag_pure_alternating`,
  `meanAbsAngle_lt_localPatchDiag_pure_alternating`, `localPatchDiag_two_block_hp`,
  `localPatchDiag_hp_of_patches`, `localPatchDiag_ap_of_patches`, `localPatchDiag_two_block_ap`.
- Section 3.3 (Order parameter and phase diagram, Eq. (5), lines 286–309):
  `kuramotoZ1`, `daidoZ2`, `combinedOrderParam`, `norm_kuramotoZ1_le_one`,
  `norm_daidoZ2_le_one`, `combinedOrderParam_mem_Icc`, `combinedOrderParam_eq_two_iff`,
  `combinedOrderParam_const`, `kuramotoZ1_balanced_pm_theta`, `daidoZ2_balanced_pm_theta`,
  `combinedOrderParam_balanced_pm_theta_eq`, `combinedOrderParam_balanced_pm_theta`,
  `combinedOrderParam_balanced_pm_pi_div_two_counterexample`,
  `combinedOrderParam_two_block_pm_theta`, `combinedOrderParam_alternating_pm_theta`,
  `combinedOrderParam_eq_one_of_vanishing`, `combinedOrderParam_four_quadrature`.
- Section 3.4 (Spatiotemporal intermittency near chaos, lines 312–334): `coarseSpin`,
  `coarseSpin_mem`, `coarseSpin_alternating_invariant`, `coarseSpin_succ_left`,
  `coarseSpin_succ_right`, `coarseSpin_constant_sign_alternates`.
-/

public section

namespace Papers.arxiv_2503_13331

/-! ### Section 3.2: Local patch diagnostic $Z$ versus $\overline{|\theta|}$ -/

/-- The local spatial variation diagnostic
$Z = \frac{1}{2N}\sum_{j=1}^N (|\theta_j - \theta_{j-1}| + |\theta_j - \theta_{j+1}|)$
distinguishing homogeneous-patched (HP) and alternating-patched (AP) states on a periodic ring
of $N$ coupled rotors. -/
noncomputable def localPatchDiag {N : ℕ} [NeZero N] (θ : ZMod N → ℝ) : ℝ :=
  (2 * (N : ℝ))⁻¹ * ∑ j : ZMod N, (|θ j - θ (j - 1)| + |θ j - θ (j + 1)|)

/-- The spatial mean absolute angle $\overline{|\theta|} = \frac{1}{N}\sum_{j=1}^N |\theta_j|$
on a periodic ring of $N$ coupled rotors. -/
noncomputable def meanAbsAngle {N : ℕ} [NeZero N] (θ : ZMod N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : ZMod N, |θ j|

/-- Definitional equality for `localPatchDiag`. -/
theorem localPatchDiag_def {N : ℕ} [NeZero N] (θ : ZMod N → ℝ) :
    localPatchDiag θ =
      (2 * (N : ℝ))⁻¹ * ∑ j : ZMod N, (|θ j - θ (j - 1)| + |θ j - θ (j + 1)|) := by
  rw [localPatchDiag]

/-- Definitional equality for `meanAbsAngle`. -/
theorem meanAbsAngle_def {N : ℕ} [NeZero N] (θ : ZMod N → ℝ) :
    meanAbsAngle θ = (N : ℝ)⁻¹ * ∑ j : ZMod N, |θ j| := by
  rw [meanAbsAngle]

/-- The mean absolute angle $\overline{|\theta|}$ is always nonnegative. -/
theorem meanAbsAngle_nonneg {N : ℕ} [NeZero N] (θ : ZMod N → ℝ) :
    0 ≤ meanAbsAngle θ :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- The local patch diagnostic $Z$ is always nonnegative. -/
theorem localPatchDiag_nonneg {N : ℕ} [NeZero N] (θ : ZMod N → ℝ) :
    0 ≤ localPatchDiag θ :=
  mul_nonneg (inv_nonneg.mpr (by positivity))
    (Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))

/-- For every angle configuration on a periodic ring of $N$ rotors,
$Z \le 2\overline{|\theta|}$. -/
theorem localPatchDiag_le_two_mul_meanAbsAngle {N : ℕ} [NeZero N] (θ : ZMod N → ℝ) :
    localPatchDiag θ ≤ 2 * meanAbsAngle θ := by
  have hterm :
      (∑ j : ZMod N, (|θ j - θ (j - 1)| + |θ j - θ (j + 1)|)) ≤
        ∑ j : ZMod N, (2 * |θ j| + |θ (j - 1)| + |θ (j + 1)|) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h1 : |θ j - θ (j - 1)| ≤ |θ j| + |θ (j - 1)| := abs_sub _ _
    have h2 : |θ j - θ (j + 1)| ≤ |θ j| + |θ (j + 1)| := abs_sub _ _
    linarith
  have hsub : (∑ j : ZMod N, |θ (j - 1)|) = ∑ j : ZMod N, |θ j| :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) (fun j ↦ |θ j|)
  have hadd : (∑ j : ZMod N, |θ (j + 1)|) = ∑ j : ZMod N, |θ j| :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun j ↦ |θ j|)
  have hsum :
      (∑ j : ZMod N, (|θ j - θ (j - 1)| + |θ j - θ (j + 1)|)) ≤
        4 * ∑ j : ZMod N, |θ j| := by
    have hsplit :
        (∑ j : ZMod N, (2 * |θ j| + |θ (j - 1)| + |θ (j + 1)|)) =
          2 * (∑ j : ZMod N, |θ j|) + (∑ j : ZMod N, |θ (j - 1)|) +
            ∑ j : ZMod N, |θ (j + 1)| := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    linarith
  rw [localPatchDiag, meanAbsAngle]
  calc
    (2 * (N : ℝ))⁻¹ * ∑ j : ZMod N, (|θ j - θ (j - 1)| + |θ j - θ (j + 1)|)
        ≤ (2 * (N : ℝ))⁻¹ * (4 * ∑ j : ZMod N, |θ j|) := by
          gcongr
    _ = 2 * ((N : ℝ)⁻¹ * ∑ j : ZMod N, |θ j|) := by
          rw [mul_inv]
          ring

/-- For a spatially homogeneous configuration $\theta_j = c$, the local patch diagnostic
vanishes: $Z = 0$. -/
theorem localPatchDiag_homogeneous {N : ℕ} [NeZero N] (c : ℝ) :
    localPatchDiag (fun _ : ZMod N ↦ c) = 0 := by
  simp [localPatchDiag]

private theorem neg_one_pow_mod_two (m : ℕ) :
    (-1 : ℝ) ^ m = (-1 : ℝ) ^ (m % 2) := by
  conv_lhs => rw [← Nat.div_add_mod m 2]
  rw [pow_add, pow_mul]
  norm_num

private theorem zmod_val_one_of_one_lt {N : ℕ} (hN : 1 < N) :
    (1 : ZMod N).val = 1 := by
  rw [← Nat.cast_one]
  exact ZMod.val_natCast_of_lt hN

private theorem neg_one_pow_zmod_add_one {N : ℕ} [NeZero N] (hN : Even N) (j : ZMod N) :
    (-1 : ℝ) ^ (j + 1).val = -((-1 : ℝ) ^ j.val) := by
  have hN_pos : 0 < N := NeZero.pos N
  have hN_gt : 1 < N := by
    rcases hN with ⟨k, rfl⟩
    omega
  have h1 : (1 : ZMod N).val = 1 := zmod_val_one_of_one_lt hN_gt
  rw [ZMod.val_add, h1, neg_one_pow_mod_two,
    Nat.mod_mod_of_dvd _ (even_iff_two_dvd.mp hN), ← neg_one_pow_mod_two, pow_succ]
  ring

private theorem neg_one_pow_zmod_sub_one {N : ℕ} [NeZero N] (hN : Even N) (j : ZMod N) :
    (-1 : ℝ) ^ (j - 1).val = -((-1 : ℝ) ^ j.val) := by
  have h := neg_one_pow_zmod_add_one hN (j - 1)
  rw [sub_add_cancel] at h
  linarith

/-- For a pure alternating state $\theta_j = (-1)^j \theta_0$ on an even-length ring, the local
patch diagnostic attains the upper bound $Z = 2\overline{|\theta|}$. -/
theorem localPatchDiag_pure_alternating {N : ℕ} [NeZero N] (hN : Even N) (θ₀ : ℝ)
    {θ : ZMod N → ℝ} (hθ : ∀ j : ZMod N, θ j = (-1 : ℝ) ^ j.val * θ₀) :
    localPatchDiag θ = 2 * meanAbsAngle θ := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hleft : ∀ j : ZMod N, |θ j - θ (j - 1)| = 2 * |θ₀| := by
    intro j
    rw [hθ j, hθ (j - 1), neg_one_pow_zmod_sub_one hN j]
    have hrew :
        (-1 : ℝ) ^ j.val * θ₀ - -((-1 : ℝ) ^ j.val) * θ₀ =
          2 * ((-1 : ℝ) ^ j.val * θ₀) := by ring
    rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_neg_one_pow, one_mul]
  have hright : ∀ j : ZMod N, |θ j - θ (j + 1)| = 2 * |θ₀| := by
    intro j
    rw [hθ j, hθ (j + 1), neg_one_pow_zmod_add_one hN j]
    have hrew :
        (-1 : ℝ) ^ j.val * θ₀ - -((-1 : ℝ) ^ j.val) * θ₀ =
          2 * ((-1 : ℝ) ^ j.val * θ₀) := by ring
    rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_neg_one_pow, one_mul]
  have habs : ∀ j : ZMod N, |θ j| = |θ₀| := by
    intro j
    rw [hθ j, abs_mul, abs_neg_one_pow, one_mul]
  rw [localPatchDiag, meanAbsAngle]
  simp only [hleft, hright, habs, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  rw [mul_inv]
  ring

/-- When $\theta_0 \ne 0$, a pure alternating state on an even-length ring satisfies
$\overline{|\theta|} < Z$, placing it in the alternating-patched regime
$Z \in (\overline{|\theta|}, 2\overline{|\theta|}]$. -/
theorem meanAbsAngle_lt_localPatchDiag_pure_alternating {N : ℕ} [NeZero N] (hN : Even N)
    {θ₀ : ℝ} (hθ₀ : θ₀ ≠ 0) {θ : ZMod N → ℝ}
    (hθ : ∀ j : ZMod N, θ j = (-1 : ℝ) ^ j.val * θ₀) :
    meanAbsAngle θ < localPatchDiag θ := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hmean : meanAbsAngle θ = |θ₀| := by
    rw [meanAbsAngle]
    have habs : ∀ j : ZMod N, |θ j| = |θ₀| := fun j ↦ by
      rw [hθ j, abs_mul, abs_neg_one_pow, one_mul]
    simp only [habs, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    field_simp
  rw [localPatchDiag_pure_alternating hN θ₀ hθ, hmean]
  have hpos : 0 < |θ₀| := abs_pos.mpr hθ₀
  linarith

private def twoBlockAngle (M : ℕ) (θ₀ : ℝ) (j : ZMod (2 * M)) : ℝ :=
  if j.val < M then θ₀ else -θ₀

private theorem twoBlockAngle_abs {M : ℕ} {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (j : ZMod (2 * M)) :
    |twoBlockAngle M θ₀ j| = θ₀ := by
  unfold twoBlockAngle
  split_ifs
  · exact abs_of_pos hθ₀
  · rw [abs_neg, abs_of_pos hθ₀]

private theorem twoBlockAngle_natCast {M : ℕ} (θ₀ : ℝ) {k : ℕ}
    (hk : k < 2 * M) :
    twoBlockAngle M θ₀ (k : ZMod (2 * M)) = if k < M then θ₀ else -θ₀ := by
  unfold twoBlockAngle
  rw [ZMod.val_natCast_of_lt hk]

private theorem sum_twoBlockAngle_step {M : ℕ} (hM : 3 ≤ M) [NeZero (2 * M)]
    {θ₀ : ℝ} (hθ₀ : 0 < θ₀) :
    (∑ j : ZMod (2 * M), |twoBlockAngle M θ₀ j - twoBlockAngle M θ₀ (j + 1)|) = 4 * θ₀ := by
  have h1_val : (1 : ZMod (2 * M)).val = 1 := zmod_val_one_of_one_lt (by omega)
  let f : ℕ → ℝ := fun k ↦
    |(if k < M then θ₀ else -θ₀) - (if (k + 1) % (2 * M) < M then θ₀ else -θ₀)|
  have hsum_range :
      (∑ j : ZMod (2 * M), |twoBlockAngle M θ₀ j - twoBlockAngle M θ₀ (j + 1)|) =
        ∑ k ∈ Finset.range (2 * M), f k := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_bij (fun j _ ↦ ⟨j.val, j.val_lt⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro j₁ _ j₂ _ h
      exact ZMod.val_injective (2 * M) (congrArg Fin.val h)
    · intro i _
      refine ⟨(i.1 : ZMod (2 * M)), Finset.mem_univ _, ?_⟩
      ext
      exact ZMod.val_natCast_of_lt i.2
    · intro j _
      have hj : j.val < 2 * M := j.val_lt
      have hj1 : ((j + 1).val) < 2 * M := (j + 1).val_lt
      have hcast_j : ((j.val : ℕ) : ZMod (2 * M)) = j := ZMod.natCast_zmod_val j
      have hcast_j1 : (((j + 1).val : ℕ) : ZMod (2 * M)) = j + 1 :=
        ZMod.natCast_zmod_val (j + 1)
      have hval1 : (j + 1).val = (j.val + 1) % (2 * M) := by
        rw [ZMod.val_add, h1_val]
      change |twoBlockAngle M θ₀ j - twoBlockAngle M θ₀ (j + 1)| = f j.val
      dsimp only [f]
      rw [← hval1, ← twoBlockAngle_natCast θ₀ hj, hcast_j,
        ← twoBlockAngle_natCast θ₀ hj1, hcast_j1]
  have htwoM : 2 * M = M + M := two_mul M
  have hM_eq : M = (M - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ M)).symm
  have hfirst : (∑ k ∈ Finset.range M, f k) = 2 * θ₀ := by
    conv_lhs => arg 1; rw [hM_eq]
    rw [Finset.sum_range_succ]
    have hzero : ∀ k ∈ Finset.range (M - 1), f k = 0 := by
      intro k hk
      rw [Finset.mem_range] at hk
      dsimp only [f]
      have hk1 : k < M := by omega
      have hk2 : (k + 1) % (2 * M) = k + 1 := Nat.mod_eq_of_lt (by omega)
      have hk3 : (k + 1) % (2 * M) < M := by omega
      simp [hk1, hk3]
    rw [Finset.sum_eq_zero hzero, zero_add]
    dsimp only [f]
    have hm1 : M - 1 < M := by omega
    have hm2 : (M - 1 + 1) % (2 * M) = M := by
      have : M - 1 + 1 = M := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    have hm3 : ¬ ((M - 1 + 1) % (2 * M) < M) := by omega
    simp only [hm1, hm3, ↓reduceIte]
    have hdiff : θ₀ - -θ₀ = 2 * θ₀ := by ring
    rw [hdiff, abs_of_pos (by positivity)]
  have hsecond : (∑ k ∈ Finset.range M, f (M + k)) = 2 * θ₀ := by
    conv_lhs => arg 1; rw [hM_eq]
    rw [Finset.sum_range_succ]
    have hzero : ∀ k ∈ Finset.range (M - 1), f (M + k) = 0 := by
      intro k hk
      rw [Finset.mem_range] at hk
      dsimp only [f]
      have hk1 : ¬ (M + k < M) := by omega
      have hk2 : (M + k + 1) % (2 * M) = M + k + 1 := Nat.mod_eq_of_lt (by omega)
      have hk3 : ¬ ((M + k + 1) % (2 * M) < M) := by omega
      simp [hk1, hk3]
    rw [Finset.sum_eq_zero hzero, zero_add]
    dsimp only [f]
    have hm1 : ¬ (M + (M - 1) < M) := by omega
    have hm2 : (M + (M - 1) + 1) % (2 * M) = 0 := by
      have : M + (M - 1) + 1 = 2 * M := by omega
      rw [this, Nat.mod_self]
    have hm3 : (M + (M - 1) + 1) % (2 * M) < M := by omega
    simp only [hm1, hm3, ↓reduceIte]
    have hdiff : -θ₀ - θ₀ = -(2 * θ₀) := by ring
    rw [hdiff, abs_neg, abs_of_pos (by positivity)]
  rw [hsum_range, htwoM, Finset.sum_range_add, hfirst, hsecond]
  ring

/-- For a two-block homogeneous-patched (HP) configuration on a ring of size $2M$ ($M \ge 3$)
taking value $\theta_0 > 0$ on the first $M$ sites and $-\theta_0$ on the remaining $M$ sites,
$Z = \frac{2}{M}\overline{|\theta|}$ lies strictly inside $(0, \overline{|\theta|})$. -/
theorem localPatchDiag_two_block_hp {M : ℕ} (hM : 3 ≤ M) [NeZero (2 * M)]
    {θ₀ : ℝ} (hθ₀ : 0 < θ₀) {θ : ZMod (2 * M) → ℝ}
    (hθ : ∀ j : ZMod (2 * M), θ j = if j.val < M then θ₀ else -θ₀) :
    localPatchDiag θ = (2 / (M : ℝ)) * meanAbsAngle θ ∧
      0 < localPatchDiag θ ∧ localPatchDiag θ < meanAbsAngle θ := by
  have hθ_eq : θ = twoBlockAngle M θ₀ := funext hθ
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hmean : meanAbsAngle θ = θ₀ := by
    rw [hθ_eq, meanAbsAngle]
    simp only [twoBlockAngle_abs hθ₀, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  have hstep_right :
      (∑ j : ZMod (2 * M), |θ j - θ (j + 1)|) = 4 * θ₀ := by
    rw [hθ_eq]
    exact sum_twoBlockAngle_step hM hθ₀
  have hstep_left :
      (∑ j : ZMod (2 * M), |θ j - θ (j - 1)|) = 4 * θ₀ := by
    have hbij :
        (∑ j : ZMod (2 * M), |θ j - θ (j - 1)|) =
          ∑ j : ZMod (2 * M), |θ (j + 1) - θ j| := by
      simpa [sub_add_cancel] using
        (Equiv.sum_comp (Equiv.subRight (1 : ZMod (2 * M))) (fun j ↦ |θ (j + 1) - θ j|))
    rw [hbij]
    simp only [abs_sub_comm]
    exact hstep_right
  have hdiag : localPatchDiag θ = (2 / (M : ℝ)) * θ₀ := by
    rw [localPatchDiag, Finset.sum_add_distrib, hstep_left, hstep_right]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hdiag, hmean]
  · rw [hdiag]
    positivity
  · rw [hdiag, hmean]
    have htwo_lt : (2 : ℝ) < M := by exact_mod_cast (by omega : 2 < M)
    have hratio : 2 / (M : ℝ) < 1 := (div_lt_one hM_pos).mpr htwo_lt
    nlinarith

/-- Rewriting the local patch diagnostic `Z` as the ring-averaged nearest-neighbor difference
`N⁻¹ ∑ j, |θ (j + 1) - θ j|`. -/
theorem localPatchDiag_eq_sum_succ {N : ℕ} [NeZero N] (θ : ZMod N → ℝ) :
    localPatchDiag θ = (N : ℝ)⁻¹ * ∑ j : ZMod N, |θ (j + 1) - θ j| := by
  have hleft : (∑ j : ZMod N, |θ j - θ (j - 1)|) = ∑ j : ZMod N, |θ (j + 1) - θ j| := by
    simpa [sub_add_cancel] using
      (Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) (fun j ↦ |θ (j + 1) - θ j|))
  have hright : (∑ j : ZMod N, |θ j - θ (j + 1)|) = ∑ j : ZMod N, |θ (j + 1) - θ j| := by
    simp only [abs_sub_comm]
  rw [localPatchDiag, Finset.sum_add_distrib, hleft, hright, mul_inv]
  ring

private theorem sum_edge_endpoints_le_sum_abs {N : ℕ} [NeZero N] (θ : ZMod N → ℝ)
    (S : Finset (ZMod N)) (hno_adj : ∀ j ∈ S, j + 1 ∉ S) :
    (∑ j ∈ S, (|θ j| + |θ (j + 1)|)) ≤ ∑ i : ZMod N, |θ i| := by
  have hdisj : Disjoint S (S.image (· + 1)) := by
    refine Finset.disjoint_left.mpr fun i hiS hiImg ↦ ?_
    obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp hiImg
    exact hno_adj j hjS hiS
  have hinj : Function.Injective (fun j : ZMod N ↦ j + 1) := add_left_injective 1
  have himg : (∑ j ∈ S, |θ (j + 1)|) = ∑ i ∈ S.image (· + 1), |θ i| :=
    (Finset.sum_image (f := fun i ↦ |θ i|) (fun a _ b _ h ↦ hinj h)).symm
  rw [Finset.sum_add_distrib, himg, ← Finset.sum_union hdisj]
  exact Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ abs_nonneg _)

private theorem sum_edge_endpoints_lt_sum_abs {N : ℕ} [NeZero N] (θ : ZMod N → ℝ)
    (S : Finset (ZMod N)) (hno_adj : ∀ j ∈ S, j + 1 ∉ S)
    (hint : ∃ i : ZMod N, i ∉ S ∧ i - 1 ∉ S ∧ θ i ≠ 0) :
    (∑ j ∈ S, (|θ j| + |θ (j + 1)|)) < ∑ i : ZMod N, |θ i| := by
  obtain ⟨i₀, hi₀_S, hi₀_pred, hi₀_ne⟩ := hint
  have hdisj : Disjoint S (S.image (· + 1)) := by
    refine Finset.disjoint_left.mpr fun i hiS hiImg ↦ ?_
    obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp hiImg
    exact hno_adj j hjS hiS
  have hinj : Function.Injective (fun j : ZMod N ↦ j + 1) := add_left_injective 1
  have himg : (∑ j ∈ S, |θ (j + 1)|) = ∑ i ∈ S.image (· + 1), |θ i| :=
    (Finset.sum_image (f := fun i ↦ |θ i|) (fun a _ b _ h ↦ hinj h)).symm
  have hi₀_not_union : i₀ ∉ S ∪ S.image (· + 1) := by
    intro hmem
    rcases Finset.mem_union.mp hmem with hS | hImg
    · exact hi₀_S hS
    · obtain ⟨j, hjS, hj_eq⟩ := Finset.mem_image.mp hImg
      have : j = i₀ - 1 := eq_sub_of_add_eq hj_eq
      rw [this] at hjS
      exact hi₀_pred hjS
  rw [Finset.sum_add_distrib, himg, ← Finset.sum_union hdisj]
  have hsdiff := Finset.sum_sdiff (Finset.subset_univ (S ∪ S.image (· + 1))) (f := fun i ↦ |θ i|)
  have hi₀_mem_sdiff : i₀ ∈ Finset.univ \ (S ∪ S.image (· + 1)) :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₀, hi₀_not_union⟩
  have hle_sdiff : |θ i₀| ≤ ∑ i ∈ Finset.univ \ (S ∪ S.image (· + 1)), |θ i| :=
    Finset.single_le_sum (f := fun i ↦ |θ i|) (fun _ _ ↦ abs_nonneg _) hi₀_mem_sdiff
  have hi₀_pos : 0 < |θ i₀| := abs_pos.mpr hi₀_ne
  linarith

/-- General multi-patch separation for homogeneous-patched (HP) states: let
`B = {j | θ (j + 1) ≠ θ j}` be the domain-wall edges between aligned patches (where
`θ (j + 1) = θ j` within each patch).
1. If `B.Nonempty` (not globally homogeneous), then `0 < localPatchDiag θ`.
2. If every aligned patch has length at least `2` (`∀ j ∈ B, j + 1 ∉ B`), then
   `localPatchDiag θ ≤ meanAbsAngle θ`.
3. If in addition at least one nonzero site lies in the interior of a patch of length at least `3`
   (`∃ i, i ∉ B ∧ i - 1 ∉ B ∧ θ i ≠ 0`), then `0 < localPatchDiag θ < meanAbsAngle θ`. -/
theorem localPatchDiag_hp_of_patches {N : ℕ} [NeZero N] (θ : ZMod N → ℝ)
    (B : Finset (ZMod N)) (hB : B = Finset.univ.filter (fun j : ZMod N ↦ θ (j + 1) ≠ θ j)) :
    (B.Nonempty → 0 < localPatchDiag θ) ∧
      ((∀ j ∈ B, j + 1 ∉ B) → localPatchDiag θ ≤ meanAbsAngle θ) ∧
      (B.Nonempty → (∀ j ∈ B, j + 1 ∉ B) → (∃ i : ZMod N, i ∉ B ∧ i - 1 ∉ B ∧ θ i ≠ 0) →
        0 < localPatchDiag θ ∧ localPatchDiag θ < meanAbsAngle θ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hinv_pos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr hN_pos
  have hsum_B :
      (∑ j : ZMod N, |θ (j + 1) - θ j|) = ∑ j ∈ B, |θ (j + 1) - θ j| := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : ZMod N ↦ θ (j + 1) ≠ θ j)]
    have hzero : (∑ j ∈ Finset.univ.filter (fun j : ZMod N ↦ ¬ θ (j + 1) ≠ θ j),
        |θ (j + 1) - θ j|) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
      rw [hj, sub_self, abs_zero]
    rw [hzero, add_zero, hB]
  have hpos_of_ne : B.Nonempty → 0 < localPatchDiag θ := by
    rintro ⟨j₀, hj₀⟩
    have hj₀_ne : θ (j₀ + 1) ≠ θ j₀ := by
      rw [hB, Finset.mem_filter] at hj₀
      exact hj₀.2
    have hterm_pos : 0 < |θ (j₀ + 1) - θ j₀| := abs_pos.mpr (sub_ne_zero.mpr hj₀_ne)
    have hterm_le : |θ (j₀ + 1) - θ j₀| ≤ ∑ j : ZMod N, |θ (j + 1) - θ j| :=
      Finset.single_le_sum (f := fun j : ZMod N ↦ |θ (j + 1) - θ j|)
        (fun j _ ↦ abs_nonneg _) (Finset.mem_univ j₀)
    rw [localPatchDiag_eq_sum_succ]
    exact mul_pos hinv_pos (lt_of_lt_of_le hterm_pos hterm_le)
  have hle_of_no_adj : (∀ j ∈ B, j + 1 ∉ B) → localPatchDiag θ ≤ meanAbsAngle θ := by
    intro hno_adj
    rw [localPatchDiag_eq_sum_succ, meanAbsAngle, hsum_B]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hinv_pos)
    calc
      (∑ j ∈ B, |θ (j + 1) - θ j|) ≤ ∑ j ∈ B, (|θ j| + |θ (j + 1)|) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        simpa [add_comm] using abs_sub (θ (j + 1)) (θ j)
      _ ≤ ∑ i : ZMod N, |θ i| := sum_edge_endpoints_le_sum_abs θ B hno_adj
  refine ⟨hpos_of_ne, hle_of_no_adj, fun hne hno_adj hint ↦ ⟨hpos_of_ne hne, ?_⟩⟩
  rw [localPatchDiag_eq_sum_succ, meanAbsAngle, hsum_B]
  refine mul_lt_mul_of_pos_left ?_ hinv_pos
  calc
    (∑ j ∈ B, |θ (j + 1) - θ j|) ≤ ∑ j ∈ B, (|θ j| + |θ (j + 1)|) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      simpa [add_comm] using abs_sub (θ (j + 1)) (θ j)
    _ < ∑ i : ZMod N, |θ i| := sum_edge_endpoints_lt_sum_abs θ B hno_adj hint

/-- General multi-patch separation for alternating-patched (AP) states: let
`D = {j | θ (j + 1) ≠ -θ j}` be the defect edges between alternating patches (so on every
non-defect edge `j ∉ D`, `θ (j + 1) = -θ j`).
1. If every alternating patch has length at least `2` (`∀ j ∈ D, j + 1 ∉ D`), then
   `meanAbsAngle θ ≤ localPatchDiag θ`.
2. If in addition at least one nonzero site lies in the interior of an alternating patch of length
   at least `3` (`∃ i, i ∉ D ∧ i - 1 ∉ D ∧ θ i ≠ 0`), then `meanAbsAngle θ < localPatchDiag θ`.
3. If there is a defect edge `j` where `|θ (j + 1) - θ j| < |θ (j + 1)| + |θ j|` (e.g. a
   same-sign domain wall `θ (j + 1) = θ j ≠ 0` between two alternating patches), then
   `localPatchDiag θ < 2 * meanAbsAngle θ`. -/
theorem localPatchDiag_ap_of_patches {N : ℕ} [NeZero N] (θ : ZMod N → ℝ)
    (D : Finset (ZMod N)) (hD : D = Finset.univ.filter (fun j : ZMod N ↦ θ (j + 1) ≠ -θ j)) :
    ((∀ j ∈ D, j + 1 ∉ D) → meanAbsAngle θ ≤ localPatchDiag θ) ∧
      ((∀ j ∈ D, j + 1 ∉ D) → (∃ i : ZMod N, i ∉ D ∧ i - 1 ∉ D ∧ θ i ≠ 0) →
        meanAbsAngle θ < localPatchDiag θ) ∧
      ((∃ j : ZMod N, |θ (j + 1) - θ j| < |θ (j + 1)| + |θ j|) →
        localPatchDiag θ < 2 * meanAbsAngle θ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hinv_pos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr hN_pos
  have hshift : (∑ j : ZMod N, |θ (j + 1)|) = ∑ i : ZMod N, |θ i| :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun i ↦ |θ i|)
  have hsum_all : (∑ j : ZMod N, (|θ j| + |θ (j + 1)|)) = 2 * ∑ i : ZMod N, |θ i| := by
    rw [Finset.sum_add_distrib, hshift, two_mul]
  have hcompl_eq :
      (∑ j ∈ Finset.univ \ D, (|θ j| + |θ (j + 1)|)) =
        2 * (∑ i : ZMod N, |θ i|) - ∑ j ∈ D, (|θ j| + |θ (j + 1)|) := by
    have h := Finset.sum_sdiff (Finset.subset_univ D) (f := fun j ↦ |θ j| + |θ (j + 1)|)
    rw [hsum_all] at h
    linarith
  have hcompl_diff :
      (∑ j ∈ Finset.univ \ D, |θ (j + 1) - θ j|) =
        ∑ j ∈ Finset.univ \ D, (|θ j| + |θ (j + 1)|) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hnot : j ∉ D := (Finset.mem_sdiff.mp hj).2
    rw [hD, Finset.mem_filter] at hnot
    have heq : θ (j + 1) = -θ j := by
      by_contra hne
      exact hnot ⟨Finset.mem_univ j, hne⟩
    rw [heq, abs_neg]
    have : |-θ j - θ j| = 2 * |θ j| := by
      rw [show -θ j - θ j = -(2 * θ j) by ring, abs_neg, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hdiff_ge :
      (∑ j ∈ Finset.univ \ D, |θ (j + 1) - θ j|) ≤ ∑ j : ZMod N, |θ (j + 1) - θ j| := by
    rw [← Finset.sum_sdiff (Finset.subset_univ D) (f := fun j ↦ |θ (j + 1) - θ j|)]
    have hD_nonneg : 0 ≤ ∑ j ∈ D, |θ (j + 1) - θ j| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro hno_adj
    rw [meanAbsAngle, localPatchDiag_eq_sum_succ]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hinv_pos)
    have hD_le := sum_edge_endpoints_le_sum_abs θ D hno_adj
    linarith
  · intro hno_adj hint
    rw [meanAbsAngle, localPatchDiag_eq_sum_succ]
    refine mul_lt_mul_of_pos_left ?_ hinv_pos
    have hD_lt := sum_edge_endpoints_lt_sum_abs θ D hno_adj hint
    linarith
  · rintro ⟨j₀, hj₀⟩
    rw [localPatchDiag_eq_sum_succ, meanAbsAngle]
    have hlt_sum :
        (∑ j : ZMod N, |θ (j + 1) - θ j|) < ∑ j : ZMod N, (|θ j| + |θ (j + 1)|) := by
      refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
      · simpa [add_comm] using abs_sub (θ (j + 1)) (θ j)
      · linarith
    rw [hsum_all] at hlt_sum
    have := mul_lt_mul_of_pos_left hlt_sum hinv_pos
    linarith

/-- For a two-block alternating-patched (AP) configuration on a ring of size `2M` (`M ≥ 3`)
joining two alternating patches of length `M` across two ferromagnetic domain walls,
`Z` lies strictly inside `(meanAbsAngle θ, 2 * meanAbsAngle θ)`. -/
theorem localPatchDiag_two_block_ap {M : ℕ} (hM : 3 ≤ M) [NeZero (2 * M)]
    {θ₀ : ℝ} (hθ₀ : 0 < θ₀) {θ : ZMod (2 * M) → ℝ}
    (hθ : ∀ j : ZMod (2 * M),
      θ j = if j.val < M then (-1 : ℝ) ^ j.val * θ₀ else (-1 : ℝ) ^ (j.val + 1) * θ₀) :
    meanAbsAngle θ < localPatchDiag θ ∧ localPatchDiag θ < 2 * meanAbsAngle θ := by
  let D := Finset.univ.filter (fun j : ZMod (2 * M) ↦ θ (j + 1) ≠ -θ j)
  have h1_val : (1 : ZMod (2 * M)).val = 1 := zmod_val_one_of_one_lt (by omega)
  have hval_succ : ∀ j : ZMod (2 * M), (j + 1).val = (j.val + 1) % (2 * M) := fun j ↦ by
    rw [ZMod.val_add, h1_val]
  have hD_sub : ∀ j ∈ D, j.val = M - 1 ∨ j.val = 2 * M - 1 := by
    intro j hj
    rw [Finset.mem_filter] at hj
    have hne := hj.2
    by_contra hnot
    push Not at hnot
    have hj_lt : j.val < 2 * M := j.val_lt
    apply hne
    rw [hθ (j + 1), hθ j, hval_succ j]
    rcases lt_or_ge j.val M with hlt | hge
    · have hj1 : j.val + 1 < M := by omega
      have hmod : (j.val + 1) % (2 * M) = j.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod, hj1, hlt, ↓reduceIte, pow_succ]
      ring
    · have hj1_lt : j.val + 1 < 2 * M := by omega
      have hmod : (j.val + 1) % (2 * M) = j.val + 1 := Nat.mod_eq_of_lt hj1_lt
      have hnot1 : ¬ (j.val + 1 < M) := by omega
      have hnot2 : ¬ (j.val < M) := by omega
      simp only [hmod, hnot1, hnot2, ↓reduceIte]
      rw [show j.val + 1 + 1 = (j.val + 1) + 1 by ring, pow_succ]
      ring
  have hno_adj : ∀ j ∈ D, j + 1 ∉ D := by
    intro j hj hj1
    rcases hD_sub j hj with hj_eq | hj_eq <;> rcases hD_sub (j + 1) hj1 with hj1_eq | hj1_eq
    · rw [hval_succ, hj_eq, Nat.mod_eq_of_lt (by omega)] at hj1_eq; omega
    · rw [hval_succ, hj_eq, Nat.mod_eq_of_lt (by omega)] at hj1_eq; omega
    · rw [hval_succ, hj_eq, show 2 * M - 1 + 1 = 2 * M by omega, Nat.mod_self] at hj1_eq; omega
    · rw [hval_succ, hj_eq, show 2 * M - 1 + 1 = 2 * M by omega, Nat.mod_self] at hj1_eq; omega
  have hint : ∃ i : ZMod (2 * M), i ∉ D ∧ i - 1 ∉ D ∧ θ i ≠ 0 := by
    refine ⟨(1 : ZMod (2 * M)), ?_, ?_, ?_⟩
    · intro hmem
      rcases hD_sub 1 hmem with h | h <;> rw [h1_val] at h <;> omega
    · intro hmem
      have h0 : ((1 : ZMod (2 * M)) - 1).val = 0 := by rw [sub_self, ZMod.val_zero]
      rcases hD_sub (1 - 1) hmem with h | h <;> rw [h0] at h <;> omega
    · rw [hθ 1, h1_val]
      simp [show 1 < M by omega, ne_of_gt hθ₀]
  have hwall : ∃ j : ZMod (2 * M), |θ (j + 1) - θ j| < |θ (j + 1)| + |θ j| := by
    let j₀ : ZMod (2 * M) := ((M - 1 : ℕ) : ZMod (2 * M))
    have hj₀_val : j₀.val = M - 1 := ZMod.val_natCast_of_lt (by omega)
    have hj₀1_val : (j₀ + 1).val = M := by
      rw [hval_succ, hj₀_val, show M - 1 + 1 = M by omega, Nat.mod_eq_of_lt (by omega)]
    refine ⟨j₀, ?_⟩
    have heq : θ (j₀ + 1) = θ j₀ := by
      rw [hθ (j₀ + 1), hθ j₀, hj₀1_val, hj₀_val]
      simp only [lt_irrefl M, show M - 1 < M by omega, ↓reduceIte]
      rw [show M + 1 = (M - 1) + 2 by omega, pow_add]
      norm_num
    rw [heq, sub_self, abs_zero]
    have hpos : 0 < |θ j₀| := by
      rw [hθ j₀, hj₀_val]
      simp only [show M - 1 < M by omega, ↓reduceIte, abs_mul, abs_neg_one_pow, one_mul,
        abs_of_pos hθ₀]
      exact hθ₀
    linarith
  have hap := localPatchDiag_ap_of_patches θ D rfl
  exact ⟨hap.2.1 hno_adj hint, hap.2.2 hwall⟩

/-! ### Section 3.3: Kuramoto, Daido, and combined order parameters -/

/-- The first-harmonic Kuramoto order parameter $Z_1 = \frac{1}{N}\sum_{j=1}^N e^{i\theta_j}$. -/
noncomputable def kuramotoZ1 {N : ℕ} (θ : Fin N → ℝ) : ℂ :=
  Dynamics.kuramotoMeanField N θ

/-- The second-harmonic Daido order parameter $Z_2 = \frac{1}{N}\sum_{j=1}^N e^{2i\theta_j}$. -/
noncomputable def daidoZ2 {N : ℕ} (θ : Fin N → ℝ) : ℂ :=
  Dynamics.kuramotoMeanField N (fun j ↦ 2 * θ j)

/-- The combined spatial-symmetry order parameter $Q = |Z_2| - (2|Z_1|^2 - 1)$. -/
noncomputable def combinedOrderParam {N : ℕ} (θ : Fin N → ℝ) : ℝ :=
  ‖daidoZ2 θ‖ - (2 * ‖kuramotoZ1 θ‖ ^ 2 - 1)

/-- Definitional equality for `kuramotoZ1`. -/
theorem kuramotoZ1_def {N : ℕ} (θ : Fin N → ℝ) :
    kuramotoZ1 θ = Dynamics.kuramotoMeanField N θ := by
  rw [kuramotoZ1]

/-- Definitional equality for `daidoZ2`. -/
theorem daidoZ2_def {N : ℕ} (θ : Fin N → ℝ) :
    daidoZ2 θ = Dynamics.kuramotoMeanField N (fun j ↦ 2 * θ j) := by
  rw [daidoZ2]

/-- Definitional equality for `combinedOrderParam`. -/
theorem combinedOrderParam_def {N : ℕ} (θ : Fin N → ℝ) :
    combinedOrderParam θ = ‖daidoZ2 θ‖ - (2 * ‖kuramotoZ1 θ‖ ^ 2 - 1) := by
  rw [combinedOrderParam]

/-- The modulus of the Kuramoto order parameter satisfies $\|Z_1\| \le 1$. -/
theorem norm_kuramotoZ1_le_one {N : ℕ} (θ : Fin N → ℝ) :
    ‖kuramotoZ1 θ‖ ≤ 1 :=
  Dynamics.kuramotoOrderParam_le_one N θ

/-- The modulus of the Daido order parameter satisfies $\|Z_2\| \le 1$. -/
theorem norm_daidoZ2_le_one {N : ℕ} (θ : Fin N → ℝ) :
    ‖daidoZ2 θ‖ ≤ 1 :=
  Dynamics.kuramotoOrderParam_le_one N (fun j ↦ 2 * θ j)

/-- For every ensemble size $N$ and phase configuration $\theta$, the combined order parameter
satisfies $Q \in [-1, 2]$. -/
theorem combinedOrderParam_mem_Icc {N : ℕ} (θ : Fin N → ℝ) :
    combinedOrderParam θ ∈ Set.Icc (-1 : ℝ) 2 := by
  have h1_nonneg : 0 ≤ ‖kuramotoZ1 θ‖ := norm_nonneg _
  have h1_le : ‖kuramotoZ1 θ‖ ≤ 1 := norm_kuramotoZ1_le_one θ
  have h2_nonneg : 0 ≤ ‖daidoZ2 θ‖ := norm_nonneg _
  have h2_le : ‖daidoZ2 θ‖ ≤ 1 := norm_daidoZ2_le_one θ
  rw [combinedOrderParam, Set.mem_Icc]
  constructor <;> nlinarith [sq_nonneg ‖kuramotoZ1 θ‖]

/-- The maximum value $Q = 2$ is attained if and only if $\|Z_2\| = 1$ and $Z_1 = 0$. -/
theorem combinedOrderParam_eq_two_iff {N : ℕ} (θ : Fin N → ℝ) :
    combinedOrderParam θ = 2 ↔ ‖daidoZ2 θ‖ = 1 ∧ kuramotoZ1 θ = 0 := by
  have h1_le : ‖kuramotoZ1 θ‖ ≤ 1 := norm_kuramotoZ1_le_one θ
  have h2_le : ‖daidoZ2 θ‖ ≤ 1 := norm_daidoZ2_le_one θ
  constructor
  · intro hQ
    rw [combinedOrderParam] at hQ
    have h1_sq : ‖kuramotoZ1 θ‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖kuramotoZ1 θ‖]
    have h1_norm : ‖kuramotoZ1 θ‖ = 0 := sq_eq_zero_iff.mp h1_sq
    refine ⟨by linarith, norm_eq_zero.mp h1_norm⟩
  · rintro ⟨h2, h1⟩
    rw [combinedOrderParam, h2, h1, norm_zero]
    ring

/-- For a synchronized configuration of $N > 0$ oscillators with identical phase $\psi$,
$Q = 0$. -/
theorem combinedOrderParam_const {N : ℕ} (hN : 0 < N) (ψ : ℝ) :
    combinedOrderParam (fun _ : Fin N ↦ ψ) = 0 := by
  have h1 : ‖kuramotoZ1 (fun _ : Fin N ↦ ψ)‖ = 1 :=
    Dynamics.kuramotoOrderParam_const hN ψ
  have h2 : ‖daidoZ2 (fun _ : Fin N ↦ ψ)‖ = 1 :=
    Dynamics.kuramotoOrderParam_const hN (2 * ψ)
  rw [combinedOrderParam, h1, h2]
  ring

private theorem exp_mul_I_add_exp_neg_mul_I (ψ : ℝ) :
    Complex.exp (Complex.I * (ψ : ℂ)) + Complex.exp (Complex.I * ((-ψ : ℝ) : ℂ)) =
      2 * (Real.cos ψ : ℂ) := by
  have h1 : Complex.exp (Complex.I * (ψ : ℂ)) =
      Complex.cos (ψ : ℂ) + Complex.sin (ψ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
  have h2 : Complex.exp (Complex.I * ((-ψ : ℝ) : ℂ)) =
      Complex.cos (ψ : ℂ) - Complex.sin (ψ : ℂ) * Complex.I := by
    rw [Complex.ofReal_neg, mul_neg, mul_comm Complex.I, ← neg_mul, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]
    ring
  rw [h1, h2, Complex.ofReal_cos]
  ring

/-- If an ensemble of $2M$ ($M > 0$) oscillators is partitioned into $M$ oscillators at phase
$\psi$ and $M$ oscillators at phase $-\psi$, then $Z_1 = \cos \psi$. -/
theorem kuramotoZ1_balanced_pm_theta {M : ℕ} (hM : 0 < M)
    (e : Fin M ⊕ Fin M ≃ Fin (2 * M)) (ψ : ℝ) {θ : Fin (2 * M) → ℝ}
    (hθ : ∀ i : Fin M, θ (e (Sum.inl i)) = ψ ∧ θ (e (Sum.inr i)) = -ψ) :
    kuramotoZ1 θ = (Real.cos ψ : ℂ) := by
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [kuramotoZ1, Dynamics.kuramotoMeanField_def]
  have hsum :
      (∑ j : Fin (2 * M), Complex.exp (Complex.I * (θ j : ℂ))) =
        ∑ x : Fin M ⊕ Fin M, Complex.exp (Complex.I * (θ (e x) : ℂ)) :=
    (Equiv.sum_comp e (fun j ↦ Complex.exp (Complex.I * (θ j : ℂ)))).symm
  rw [hsum, Fintype.sum_sum_type]
  have hl :
      (∑ i : Fin M, Complex.exp (Complex.I * (θ (e (Sum.inl i)) : ℂ))) =
        (M : ℂ) * Complex.exp (Complex.I * (ψ : ℂ)) := by
    simp only [fun i ↦ (hθ i).1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hr :
      (∑ i : Fin M, Complex.exp (Complex.I * (θ (e (Sum.inr i)) : ℂ))) =
        (M : ℂ) * Complex.exp (Complex.I * ((-ψ : ℝ) : ℂ)) := by
    simp only [fun i ↦ (hθ i).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hl, hr, ← mul_add, exp_mul_I_add_exp_neg_mul_I]
  simp only [Nat.cast_mul, Nat.cast_ofNat, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_natCast]
  field_simp

/-- If an ensemble of $2M$ ($M > 0$) oscillators is partitioned into $M$ oscillators at phase
$\psi$ and $M$ oscillators at phase $-\psi$, then $Z_2 = \cos(2\psi)$. -/
theorem daidoZ2_balanced_pm_theta {M : ℕ} (hM : 0 < M)
    (e : Fin M ⊕ Fin M ≃ Fin (2 * M)) (ψ : ℝ) {θ : Fin (2 * M) → ℝ}
    (hθ : ∀ i : Fin M, θ (e (Sum.inl i)) = ψ ∧ θ (e (Sum.inr i)) = -ψ) :
    daidoZ2 θ = (Real.cos (2 * ψ) : ℂ) := by
  have h2θ : ∀ i : Fin M, 2 * θ (e (Sum.inl i)) = 2 * ψ ∧
      2 * θ (e (Sum.inr i)) = -(2 * ψ) := by
    intro i
    refine ⟨?_, ?_⟩
    · rw [(hθ i).1]
    · rw [(hθ i).2]
      ring
  exact kuramotoZ1_balanced_pm_theta hM e (2 * ψ) h2θ

/-- Exact evaluation of the combined order parameter on any $\pm\psi$-balanced configuration
of $2M$ ($M > 0$) oscillators without sign assumptions on $\cos(2\psi)$:
$Q = |\cos(2\psi)| - \cos(2\psi)$, so $Q = 0$ if and only if $\cos(2\psi) \ge 0$. -/
theorem combinedOrderParam_balanced_pm_theta_eq {M : ℕ} (hM : 0 < M)
    (e : Fin M ⊕ Fin M ≃ Fin (2 * M)) (ψ : ℝ) {θ : Fin (2 * M) → ℝ}
    (hθ : ∀ i : Fin M, θ (e (Sum.inl i)) = ψ ∧ θ (e (Sum.inr i)) = -ψ) :
    combinedOrderParam θ = |Real.cos (2 * ψ)| - Real.cos (2 * ψ) ∧
      (combinedOrderParam θ = 0 ↔ 0 ≤ Real.cos (2 * ψ)) := by
  have hz1 : kuramotoZ1 θ = (Real.cos ψ : ℂ) := kuramotoZ1_balanced_pm_theta hM e ψ hθ
  have hz2 : daidoZ2 θ = (Real.cos (2 * ψ) : ℂ) := daidoZ2_balanced_pm_theta hM e ψ hθ
  have hn1 : ‖kuramotoZ1 θ‖ ^ 2 = Real.cos ψ ^ 2 := by
    rw [hz1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hn2 : ‖daidoZ2 θ‖ = |Real.cos (2 * ψ)| := by
    rw [hz2, Complex.norm_real, Real.norm_eq_abs]
  have hQ : combinedOrderParam θ = |Real.cos (2 * ψ)| - Real.cos (2 * ψ) := by
    rw [combinedOrderParam, hn2, hn1, Real.cos_two_mul]
  refine ⟨hQ, ?_⟩
  rw [hQ, sub_eq_zero, abs_eq_self]

/-- On a $\pm\psi$-balanced configuration of $2M$ ($M > 0$) oscillators with $\cos(2\psi) \ge 0$,
the identity $|Z_2| = 2|Z_1|^2 - 1$ holds and the combined order parameter vanishes: $Q = 0$. -/
theorem combinedOrderParam_balanced_pm_theta {M : ℕ} (hM : 0 < M)
    (e : Fin M ⊕ Fin M ≃ Fin (2 * M)) {ψ : ℝ} (hψ : 0 ≤ Real.cos (2 * ψ))
    {θ : Fin (2 * M) → ℝ}
    (hθ : ∀ i : Fin M, θ (e (Sum.inl i)) = ψ ∧ θ (e (Sum.inr i)) = -ψ) :
    ‖daidoZ2 θ‖ = 2 * ‖kuramotoZ1 θ‖ ^ 2 - 1 ∧ combinedOrderParam θ = 0 := by
  have hz1 : kuramotoZ1 θ = (Real.cos ψ : ℂ) := kuramotoZ1_balanced_pm_theta hM e ψ hθ
  have hz2 : daidoZ2 θ = (Real.cos (2 * ψ) : ℂ) := daidoZ2_balanced_pm_theta hM e ψ hθ
  have hn1 : ‖kuramotoZ1 θ‖ ^ 2 = Real.cos ψ ^ 2 := by
    rw [hz1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hn2 : ‖daidoZ2 θ‖ = Real.cos (2 * ψ) := by
    rw [hz2, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hψ]
  have hid : ‖daidoZ2 θ‖ = 2 * ‖kuramotoZ1 θ‖ ^ 2 - 1 := by
    rw [hn2, hn1, Real.cos_two_mul]
  refine ⟨hid, ?_⟩
  rw [combinedOrderParam, hid, sub_self]

/-- Explicit two-oscillator $\pm(\pi/2)$-balanced counterexample showing that the identity
$|Z_2| = 2|Z_1|^2 - 1$ (and $Q = 0$) fails when $\cos(2\psi) < 0$: for
$\theta = (\pi/2, -\pi/2)$, one has $Z_1 = 0$, $Z_2 = -1$, $|Z_2| = 1 \ne -1 = 2|Z_1|^2 - 1$,
and $Q = 2 \ne 0$. -/
theorem combinedOrderParam_balanced_pm_pi_div_two_counterexample :
    (∃ e : Fin 1 ⊕ Fin 1 ≃ Fin 2, ∀ i : Fin 1,
      (![Real.pi / 2, -(Real.pi / 2)] : Fin 2 → ℝ) (e (Sum.inl i)) = Real.pi / 2 ∧
        (![Real.pi / 2, -(Real.pi / 2)] : Fin 2 → ℝ) (e (Sum.inr i)) = -(Real.pi / 2)) ∧
      kuramotoZ1 ![Real.pi / 2, -(Real.pi / 2)] = 0 ∧
      daidoZ2 ![Real.pi / 2, -(Real.pi / 2)] = -1 ∧
      ‖daidoZ2 ![Real.pi / 2, -(Real.pi / 2)]‖ ≠
        2 * ‖kuramotoZ1 ![Real.pi / 2, -(Real.pi / 2)]‖ ^ 2 - 1 ∧
      combinedOrderParam ![Real.pi / 2, -(Real.pi / 2)] = 2 ∧
      combinedOrderParam ![Real.pi / 2, -(Real.pi / 2)] ≠ 0 := by
  let θ : Fin 2 → ℝ := ![Real.pi / 2, -(Real.pi / 2)]
  let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv
  have he : ∀ i : Fin 1, θ (e (Sum.inl i)) = Real.pi / 2 ∧
      θ (e (Sum.inr i)) = -(Real.pi / 2) := by
    intro i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    have hl : e (Sum.inl 0) = (0 : Fin 2) := by
      dsimp [e]
      rw [finSumFinEquiv_apply_left]
      rfl
    have hr : e (Sum.inr 0) = (1 : Fin 2) := by
      dsimp [e]
      rw [finSumFinEquiv_apply_right]
      rfl
    rw [hl, hr]
    simp [θ]
  have hz1 : kuramotoZ1 θ = 0 := by
    have h := kuramotoZ1_balanced_pm_theta (M := 1) Nat.one_pos e (Real.pi / 2) he
    simpa [Real.cos_pi_div_two] using h
  have hz2 : daidoZ2 θ = -1 := by
    have h := daidoZ2_balanced_pm_theta (M := 1) Nat.one_pos e (Real.pi / 2) he
    have h2 : 2 * (Real.pi / 2) = Real.pi := by ring
    rw [h2, Real.cos_pi] at h
    simpa using h
  have hQ : combinedOrderParam θ = 2 := by
    have h := (combinedOrderParam_balanced_pm_theta_eq
      (M := 1) Nat.one_pos e (Real.pi / 2) he).1
    have h2 : 2 * (Real.pi / 2) = Real.pi := by ring
    rw [h2, Real.cos_pi] at h
    norm_num at h
    exact h
  have hnorm : ‖daidoZ2 θ‖ ≠ 2 * ‖kuramotoZ1 θ‖ ^ 2 - 1 := by
    rw [hz1, hz2]
    norm_num
  have hQne : combinedOrderParam θ ≠ 0 := by
    rw [hQ]
    norm_num
  exact ⟨⟨e, he⟩, hz1, hz2, hnorm, hQ, hQne⟩

/-- Specialization of `combinedOrderParam_balanced_pm_theta` to a two-block configuration with
the first $M$ oscillators at phase $\psi$ and the last $M$ oscillators at phase $-\psi$. -/
theorem combinedOrderParam_two_block_pm_theta {M : ℕ} (hM : 0 < M)
    {ψ : ℝ} (hψ : 0 ≤ Real.cos (2 * ψ)) {θ : Fin (2 * M) → ℝ}
    (hθ : ∀ i : Fin M,
      θ (Fin.cast (two_mul M).symm (Fin.castAdd M i)) = ψ ∧
        θ (Fin.cast (two_mul M).symm (Fin.natAdd M i)) = -ψ) :
    combinedOrderParam θ = 0 := by
  let e : Fin M ⊕ Fin M ≃ Fin (2 * M) := finSumFinEquiv.trans (finCongr (two_mul M).symm)
  have he : ∀ i : Fin M, θ (e (Sum.inl i)) = ψ ∧ θ (e (Sum.inr i)) = -ψ := by
    intro i
    have hinl : e (Sum.inl i) = Fin.cast (two_mul M).symm (Fin.castAdd M i) := by
      ext
      simp [e]
    have hinr : e (Sum.inr i) = Fin.cast (two_mul M).symm (Fin.natAdd M i) := by
      ext
      simp [e]
    rw [hinl, hinr]
    exact hθ i
  exact (combinedOrderParam_balanced_pm_theta hM e hψ he).2

/-- Specialization of `combinedOrderParam_balanced_pm_theta` to a pure alternating configuration
$\theta_j = (-1)^j \psi$ on $2M$ ($M > 0$) oscillators with $\cos(2\psi) \ge 0$. -/
theorem combinedOrderParam_alternating_pm_theta {M : ℕ} (hM : 0 < M)
    {ψ : ℝ} (hψ : 0 ≤ Real.cos (2 * ψ)) {θ : Fin (2 * M) → ℝ}
    (hθ : ∀ j : Fin (2 * M), θ j = (-1 : ℝ) ^ (j : ℕ) * ψ) :
    combinedOrderParam θ = 0 := by
  let e : Fin M ⊕ Fin M ≃ Fin (2 * M) :=
    { toFun := Sum.elim
        (fun i ↦ ⟨2 * i.1, by omega⟩)
        (fun i ↦ ⟨2 * i.1 + 1, by omega⟩)
      invFun := fun j ↦
        if h : j.1 % 2 = 0 then
          Sum.inl ⟨j.1 / 2, by omega⟩
        else
          Sum.inr ⟨j.1 / 2, by omega⟩
      left_inv := by
        intro x
        rcases x with i | i
        · simp
        · dsimp only [Sum.elim_inr]
          split_ifs with h0
          · omega
          · rw [Sum.inr.injEq]
            ext
            dsimp
            omega
      right_inv := by
        intro j
        by_cases h : j.1 % 2 = 0
        · ext
          simp only [h, ↓reduceDIte, Sum.elim_inl]
          omega
        · ext
          simp only [h, ↓reduceDIte, Sum.elim_inr]
          omega }
  have he : ∀ i : Fin M, θ (e (Sum.inl i)) = ψ ∧ θ (e (Sum.inr i)) = -ψ := by
    intro i
    refine ⟨?_, ?_⟩
    · rw [hθ]
      change (-1 : ℝ) ^ (2 * i.1) * ψ = ψ
      rw [pow_mul]
      norm_num
    · rw [hθ]
      change (-1 : ℝ) ^ (2 * i.1 + 1) * ψ = -ψ
      rw [pow_succ, pow_mul]
      norm_num
  exact (combinedOrderParam_balanced_pm_theta hM e hψ he).2

/-- When both the Kuramoto order parameter $Z_1$ and the Daido order parameter $Z_2$ vanish
(uniform/chaotic regime), the combined order parameter equals $Q = 1$. -/
theorem combinedOrderParam_eq_one_of_vanishing {N : ℕ} {θ : Fin N → ℝ}
    (h1 : kuramotoZ1 θ = 0) (h2 : daidoZ2 θ = 0) :
    combinedOrderParam θ = 1 := by
  simp [combinedOrderParam, h1, h2]

/-- Four uniformly spaced quadrature phases $(0, \pi/2, \pi, 3\pi/2)$ yield $Z_1 = Z_2 = 0$ and
hence $Q = 1$. -/
theorem combinedOrderParam_four_quadrature :
    combinedOrderParam ![0, Real.pi / 2, Real.pi, 3 * Real.pi / 2] = 1 := by
  have e_half : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
    simp
  have e_pi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_mul_I]
    simp
  have e_three_half : Complex.exp (Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
    have harg : (3 * Real.pi / 2 : ℝ) = Real.pi + Real.pi / 2 := by ring
    rw [harg, Complex.ofReal_add, mul_add, Complex.exp_add, e_pi, e_half]
    ring
  have e_two_pi : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [mul_comm, Complex.exp_mul_I]
    simp
  have hz1 : kuramotoZ1 ![0, Real.pi / 2, Real.pi, 3 * Real.pi / 2] = 0 := by
    rw [kuramotoZ1, Dynamics.kuramotoMeanField_def, Fin.sum_univ_four]
    change (((4 : ℕ) : ℝ)⁻¹ : ℂ) *
      (Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) +
        Complex.exp (Complex.I * (Real.pi : ℂ)) +
        Complex.exp (Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ))) = 0
    rw [e_half, e_pi, e_three_half]
    simp
  have hz2 : daidoZ2 ![0, Real.pi / 2, Real.pi, 3 * Real.pi / 2] = 0 := by
    rw [daidoZ2, Dynamics.kuramotoMeanField_def, Fin.sum_univ_four]
    have a0 : (2 * (0 : ℝ)) = 0 := by ring
    have a1 : (2 * (Real.pi / 2) : ℝ) = Real.pi := by ring
    have a3 : (2 * (3 * Real.pi / 2) : ℝ) = Real.pi + 2 * Real.pi := by ring
    change (((4 : ℕ) : ℝ)⁻¹ : ℂ) *
      (Complex.exp (Complex.I * ((2 * (0 : ℝ) : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ((2 * (Real.pi / 2) : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ((2 * (3 * Real.pi / 2) : ℝ) : ℂ))) = 0
    rw [a0, a1, a3, Complex.ofReal_add, mul_add Complex.I, Complex.exp_add, e_pi, e_two_pi]
    simp
  exact combinedOrderParam_eq_one_of_vanishing hz1 hz2

/-! ### Section 3.4: Coarse-grained spatiotemporal spin variable -/

/-- The coarse-grained spatiotemporal spin variable
$s_j(t) = \mathrm{sign}(p_j(t) \cdot (-1)^{j+t}) \in \{-1, 0, 1\}$. -/
noncomputable def coarseSpin (p : ℝ) (j t : ℕ) : ℝ :=
  if 0 < p * (-1 : ℝ) ^ (j + t) then 1
  else if p * (-1 : ℝ) ^ (j + t) < 0 then -1
  else 0

/-- Definitional equality for `coarseSpin`. -/
theorem coarseSpin_def (p : ℝ) (j t : ℕ) :
    coarseSpin p j t =
      if 0 < p * (-1 : ℝ) ^ (j + t) then 1
      else if p * (-1 : ℝ) ^ (j + t) < 0 then -1
      else 0 := by
  rw [coarseSpin]

/-- The coarse-grained spin variable always takes values in $\{-1, 0, 1\}$. -/
theorem coarseSpin_mem (p : ℝ) (j t : ℕ) :
    coarseSpin p j t ∈ ({-1, 0, 1} : Set ℝ) := by
  simp only [coarseSpin, Set.mem_insert_iff, Set.mem_singleton_iff]
  split_ifs <;> norm_num

/-- When the momentum alternates in both space and time as $p_j(t) = (-1)^{j+t} p_0$, the
coarse-grained spin variable $s_j(t)$ is invariant across all sites $j$ and times $t$. -/
theorem coarseSpin_alternating_invariant (p₀ : ℝ) (j t : ℕ) :
    coarseSpin ((-1 : ℝ) ^ (j + t) * p₀) j t = coarseSpin p₀ 0 0 := by
  have hprod :
      ((-1 : ℝ) ^ (j + t) * p₀) * (-1 : ℝ) ^ (j + t) = p₀ * (-1 : ℝ) ^ (0 + 0) := by
    calc
      ((-1 : ℝ) ^ (j + t) * p₀) * (-1 : ℝ) ^ (j + t)
          = p₀ * ((-1 : ℝ) ^ (j + t) * (-1 : ℝ) ^ (j + t)) := by ring
      _ = p₀ * ((-1 : ℝ) * (-1 : ℝ)) ^ (j + t) := by rw [← mul_pow]
      _ = p₀ * (-1 : ℝ) ^ (0 + 0) := by norm_num
  simp only [coarseSpin, hprod]

/-- Advancing by one lattice site flips the sign of the coarse-grained spin at fixed momentum. -/
theorem coarseSpin_succ_left (p₀ : ℝ) (j t : ℕ) :
    coarseSpin p₀ (j + 1) t = -coarseSpin p₀ j t := by
  have hprod : p₀ * (-1 : ℝ) ^ (j + 1 + t) = -(p₀ * (-1 : ℝ) ^ (j + t)) := by
    have hexp : j + 1 + t = (j + t) + 1 := by omega
    rw [hexp, pow_succ]
    ring
  simp only [coarseSpin, hprod]
  split_ifs <;> linarith

/-- Advancing by one time step flips the sign of the coarse-grained spin at fixed momentum. -/
theorem coarseSpin_succ_right (p₀ : ℝ) (j t : ℕ) :
    coarseSpin p₀ j (t + 1) = -coarseSpin p₀ j t := by
  have hprod : p₀ * (-1 : ℝ) ^ (j + (t + 1)) = -(p₀ * (-1 : ℝ) ^ (j + t)) := by
    have hexp : j + (t + 1) = (j + t) + 1 := by omega
    rw [hexp, pow_succ]
    ring
  simp only [coarseSpin, hprod]
  split_ifs <;> linarith

/-- When the momentum remains near a nonzero constant $p_0 \ne 0$, the coarse-grained spin
$s_j(t)$ is nonzero and alternates in sign under every unit step in space or time. -/
theorem coarseSpin_constant_sign_alternates {p₀ : ℝ} (hp₀ : p₀ ≠ 0) (j t : ℕ) :
    coarseSpin p₀ j t ≠ 0 ∧
      coarseSpin p₀ (j + 1) t = -coarseSpin p₀ j t ∧
      coarseSpin p₀ j (t + 1) = -coarseSpin p₀ j t := by
  have hprod_ne : p₀ * (-1 : ℝ) ^ (j + t) ≠ 0 :=
    mul_ne_zero hp₀ (pow_ne_zero _ (by norm_num))
  have hne : coarseSpin p₀ j t ≠ 0 := by
    simp only [coarseSpin]
    split_ifs with h1 h2
    · norm_num
    · norm_num
    · exfalso
      rcases lt_trichotomy (p₀ * (-1 : ℝ) ^ (j + t)) 0 with hlt | heq | hgt
      · exact h2 hlt
      · exact hprod_ne heq
      · exact h1 hgt
  exact ⟨hne, coarseSpin_succ_left p₀ j t, coarseSpin_succ_right p₀ j t⟩

end Papers.arxiv_2503_13331
