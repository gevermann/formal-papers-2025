module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Baki Keskin, "Inverse nodal problems for Dirac differential operators with jump condition",
arXiv:2503.01403 (v1), https://arxiv.org/abs/2503.01403. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2503_01403.NodalDensity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# First- and Second-Order Nodal Limits (Theorem 2)

Formalizes the first- and second-order nodal limit theorem (Theorem 2, equations (16)–(18)) of
Baki Keskin, `arXiv:2503.01403v1`:

- `theorem2`: for every fixed $x \in (0, \pi) \setminus \{\pi / 2\}$, there exists a
  branch-localized even-indexed nodal sequence $x_{2k_r}^{j(r)} \to x$, and for every such
  convergent branch-localized sequence the scaled combinations converge to `phi L x` and
  `psiLimit L x`.

## Source correspondence

- Theorem 2 (equations (16)–(18)): `main.tex`, lines 676–759.

## Formalization notes

- Theorem 2 (`main.tex`, lines 688–759) uses the exact limits `phi1`, `phi2`, `psi1Limit`, and
  `psi2Limit` matching `nodeLeftAsymp` and `nodeRightAsymp` (see
  `README.md#formalization-notes`).
-/

open Complex MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2503_01403

public section

private lemma tendsto_two_mul_real {k_seq : ℕ → ℕ} (hk_top : Tendsto k_seq atTop atTop) :
    Tendsto (fun r ↦ (2 * k_seq r : ℝ)) atTop atTop :=
  Filter.tendsto_atTop_atTop.mpr fun B ↦ by
    obtain ⟨N, _⟩ := exists_nat_gt (B : ℝ)
    obtain ⟨R, hR⟩ := Filter.tendsto_atTop_atTop.mp hk_top N
    refine ⟨R, fun r hr ↦ ?_⟩
    have hk : (N : ℝ) ≤ (k_seq r : ℝ) := by exact_mod_cast hR r hr
    linarith [Nat.cast_nonneg (α := ℝ) (k_seq r)]

private lemma theorem2_j_ratio_tendsto {x C_bound : ℝ}
    {k_seq j_seq : ℕ → ℕ} {x_seq : ℕ → ℝ}
    (hk_top : Tendsto k_seq atTop atTop)
    (hx_lim : Tendsto x_seq atTop (𝓝 x))
    (hbound : ∀ᶠ r in atTop,
      |(2 * k_seq r : ℝ) * x_seq r - (j_seq r : ℝ) * Real.pi| ≤ C_bound) :
    Tendsto (fun r ↦ (j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ)) atTop (𝓝 x) := by
  have h2k_real : Tendsto (fun r ↦ (2 * k_seq r : ℝ)) atTop atTop := tendsto_two_mul_real hk_top
  have hdiff : Tendsto (fun r ↦ x_seq r - (j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R1, hR1⟩ := Filter.eventually_atTop.mp hbound
    obtain ⟨R2, hR2⟩ := Filter.tendsto_atTop_atTop.mp h2k_real (max 1 (2 * |C_bound| / ε + 1))
    refine ⟨max R1 R2, fun r hr ↦ ?_⟩
    have hr1 : R1 ≤ r := (le_max_left _ _).trans hr
    have hr2 : R2 ≤ r := (le_max_right _ _).trans hr
    have hn_ge : max 1 (2 * |C_bound| / ε + 1) ≤ (2 * k_seq r : ℝ) := hR2 r hr2
    have hn_pos : (0 : ℝ) < (2 * k_seq r : ℝ) :=
      lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hn_ge)
    have hmul := hR1 r hr1
    have hid : x_seq r - (j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ) =
        ((2 * k_seq r : ℝ) * x_seq r - (j_seq r : ℝ) * Real.pi) / (2 * k_seq r : ℝ) := by
      rw [sub_div, mul_div_cancel_left₀ _ hn_pos.ne']
    rw [Real.dist_eq, sub_zero]
    calc |x_seq r - (j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ)|
        = |(2 * k_seq r : ℝ) * x_seq r - (j_seq r : ℝ) * Real.pi| / (2 * k_seq r : ℝ) := by
          rw [hid, abs_div, abs_of_pos hn_pos]
      _ ≤ |C_bound| / (2 * k_seq r : ℝ) :=
          div_le_div_of_nonneg_right (hmul.trans (le_abs_self _)) hn_pos.le
      _ < ε := by
          have h1 : 2 * |C_bound| / ε < (2 * k_seq r : ℝ) :=
            lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hn_ge)
          have h2 : |C_bound| / (2 * k_seq r : ℝ) ≤ ε / 2 := by
            rw [div_le_iff₀ hn_pos]
            have h3 : 2 * |C_bound| ≤ (2 * k_seq r : ℝ) * ε := (div_le_iff₀ hε).mp h1.le
            linarith
          linarith
  have heq : (fun r ↦ (j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ)) =
      fun r ↦ x_seq r - (x_seq r - (j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ)) := by
    ext r; ring
  rw [heq]
  simpa only [sub_zero] using hx_lim.sub hdiff

private lemma theorem2_left_limit (L : DiscontinuousDiracProblem) (μ : ℕ → ℝ)
    {N₀ : ℕ} {C_eig : ℝ} (hC_eig : 0 ≤ C_eig)
    (hμ_asymp : ∀ n ≥ N₀, IsEigenvalue L (μ n : ℂ) ∧
      |μ n - unperturbedEigenvalue L n| ≤ C_eig / (n : ℝ))
    {k_seq j_seq : ℕ → ℕ} {x_seq : ℕ → ℝ} {x : ℝ}
    (hk_top : Tendsto k_seq atTop atTop)
    (hx_lim : Tendsto x_seq atTop (𝓝 x))
    (hx_mem : ∀ r, x_seq r ∈ Ioo (0 : ℝ) (Real.pi / 2))
    (hx_zero : ∀ r, psi₁ L (μ (2 * k_seq r) : ℂ) (x_seq r) = 0)
    (hx_branch : ∀ r, |(μ (2 * k_seq r) * x_seq r - rho L.V (x_seq r) - L.θ + Real.pi / 2) -
      (j_seq r : ℝ) * Real.pi| ≤ Real.pi / 2) :
    Tendsto (fun r ↦ (2 * k_seq r : ℝ) * (x_seq r - (j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ)))
      atTop (𝓝 (phi1 L x)) ∧
    Tendsto (fun r ↦ (2 * k_seq r : ℝ) ^ 2 *
      (x_seq r - (j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ) -
        gammaShiftEven L / ((2 * k_seq r : ℝ) * Real.pi) *
          ((j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ)) -
        rho L.V (x_seq r) / (2 * k_seq r : ℝ) -
        (L.θ - Real.pi / 2) / (2 * k_seq r : ℝ))) atTop (𝓝 (psi1Limit L x)) := by
  obtain ⟨_, Mρ, _, _, hρ_b, _⟩ := rho_abs_bound_and_lip L
  have hIccL : Icc (0 : ℝ) (Real.pi / 2) ⊆ Icc (0 : ℝ) Real.pi :=
    Icc_subset_Icc_right (by linarith [Real.pi_pos])
  have h2k_top : Tendsto (fun r ↦ 2 * k_seq r) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun B ↦ by
      obtain ⟨R, hR⟩ := Filter.tendsto_atTop_atTop.mp hk_top B
      exact ⟨R, fun r hr ↦ by have := hR r hr; omega⟩
  have h2k_real : Tendsto (fun r ↦ (2 * k_seq r : ℝ)) atTop atTop := tendsto_two_mul_real hk_top
  have h2k_inv : Tendsto (fun r ↦ ((2 * k_seq r : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp h2k_real
  have hrem_tend : ∀ ε : ℝ, 0 < ε → ∀ᶠ r in atTop,
      |x_seq r - nodeLeftAsymp L (2 * k_seq r) (j_seq r) (x_seq r)| ≤
        ε / (2 * k_seq r : ℝ) ^ 2 := by
    intro ε hε
    obtain ⟨N, hN⟩ := node_left_asymp L μ hC_eig hμ_asymp ε hε
    filter_upwards [h2k_top.eventually (Filter.eventually_ge_atTop (max N 1))] with r hr
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      hN (2 * k_seq r) (le_trans (le_max_left N 1) hr) (j_seq r) (x_seq r)
        ⟨(hx_mem r).1.le, (hx_mem r).2.le⟩ (hx_zero r) (hx_branch r)
  let C_μ := C_eig + |gammaShiftEven L| / Real.pi + 1
  let C_bound : ℝ := Real.pi * C_μ + Mρ + |L.θ| + Real.pi
  have hbound : ∀ᶠ r in atTop,
      |(2 * k_seq r : ℝ) * x_seq r - (j_seq r : ℝ) * Real.pi| ≤ C_bound := by
    filter_upwards [h2k_top.eventually (Filter.eventually_ge_atTop (max N₀ 1))] with r hr
    have hrN : N₀ ≤ 2 * k_seq r := le_trans (le_max_left _ _) hr
    have hr1 : 1 ≤ 2 * k_seq r := le_trans (le_max_right _ _) hr
    have h1_le : (1 : ℝ) ≤ (2 * k_seq r : ℝ) := by exact_mod_cast hr1
    have hμ₀ : unperturbedEigenvalue L (2 * k_seq r) - (2 * k_seq r : ℝ) =
        -gammaShiftEven L / Real.pi := by
      rw [unperturbedEigenvalue_def, ← gammaShift_two_mul L (k_seq r), gammaShift_def]
      norm_cast; ring
    have hμ_sub : |μ (2 * k_seq r) - (2 * k_seq r : ℝ)| ≤ C_μ := by
      calc |μ (2 * k_seq r) - (2 * k_seq r : ℝ)|
          ≤ |μ (2 * k_seq r) - unperturbedEigenvalue L (2 * k_seq r)| +
            |unperturbedEigenvalue L (2 * k_seq r) - (2 * k_seq r : ℝ)| := abs_sub_le _ _ _
        _ ≤ C_eig / (2 * k_seq r : ℝ) + |gammaShiftEven L| / Real.pi := by
            rw [hμ₀, abs_div, abs_neg, abs_of_pos Real.pi_pos]
            have h2 := (hμ_asymp (2 * k_seq r) hrN).2
            push_cast at h2
            exact add_le_add h2 le_rfl
        _ ≤ C_μ := by
            have h1 : C_eig / (2 * k_seq r : ℝ) ≤ C_eig := div_le_self hC_eig h1_le
            dsimp only [C_μ]; linarith
    have hμx : |(μ (2 * k_seq r) - (2 * k_seq r : ℝ)) * x_seq r| ≤ Real.pi * C_μ := by
      rw [abs_mul, abs_of_pos (hx_mem r).1]
      calc |μ (2 * k_seq r) - (2 * k_seq r : ℝ)| * x_seq r
          ≤ C_μ * Real.pi := mul_le_mul hμ_sub ((hx_mem r).2.le.trans (by linarith [Real.pi_pos]))
            (hx_mem r).1.le (by dsimp only [C_μ]; positivity)
        _ = Real.pi * C_μ := by ring
    have hρ_xr := hρ_b (x_seq r) (hIccL ⟨(hx_mem r).1.le, (hx_mem r).2.le⟩)
    have hbr := hx_branch r
    have hid : (2 * k_seq r : ℝ) * x_seq r - (j_seq r : ℝ) * Real.pi =
        ((μ (2 * k_seq r) * x_seq r - rho L.V (x_seq r) - L.θ + Real.pi / 2) -
          (j_seq r : ℝ) * Real.pi) -
        (μ (2 * k_seq r) - (2 * k_seq r : ℝ)) * x_seq r + rho L.V (x_seq r) + L.θ -
        Real.pi / 2 := by ring
    rw [hid]
    have s1 := abs_sub
      (((μ (2 * k_seq r) * x_seq r - rho L.V (x_seq r) - L.θ + Real.pi / 2) -
        (j_seq r : ℝ) * Real.pi) - (μ (2 * k_seq r) - (2 * k_seq r : ℝ)) * x_seq r +
        rho L.V (x_seq r) + L.θ) (Real.pi / 2)
    have s2 := abs_add_le
      (((μ (2 * k_seq r) * x_seq r - rho L.V (x_seq r) - L.θ + Real.pi / 2) -
        (j_seq r : ℝ) * Real.pi) - (μ (2 * k_seq r) - (2 * k_seq r : ℝ)) * x_seq r +
        rho L.V (x_seq r)) L.θ
    have s3 := abs_add_le
      (((μ (2 * k_seq r) * x_seq r - rho L.V (x_seq r) - L.θ + Real.pi / 2) -
        (j_seq r : ℝ) * Real.pi) - (μ (2 * k_seq r) - (2 * k_seq r : ℝ)) * x_seq r)
      (rho L.V (x_seq r))
    have s4 := abs_sub
      ((μ (2 * k_seq r) * x_seq r - rho L.V (x_seq r) - L.θ + Real.pi / 2) -
        (j_seq r : ℝ) * Real.pi)
      ((μ (2 * k_seq r) - (2 * k_seq r : ℝ)) * x_seq r)
    have hpi2 : |Real.pi / 2| = Real.pi / 2 := abs_of_pos (by positivity)
    dsimp only [C_bound]; linarith
  have hj_lim : Tendsto (fun r ↦ (j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ)) atTop (𝓝 x) :=
    theorem2_j_ratio_tendsto hk_top hx_lim hbound
  have hρ_lim : Tendsto (fun r ↦ rho L.V (x_seq r)) atTop (𝓝 (rho L.V x)) :=
    (L.continuous_rho.continuousAt.tendsto).comp hx_lim
  have hr2_zero : Tendsto (fun r ↦ (2 * k_seq r : ℝ) ^ 2 *
      (x_seq r - nodeLeftAsymp L (2 * k_seq r) (j_seq r) (x_seq r))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R1, hR1⟩ := Filter.eventually_atTop.mp (hrem_tend (ε / 2) (half_pos hε))
    obtain ⟨R2, hR2⟩ := Filter.tendsto_atTop_atTop.mp h2k_top 1
    refine ⟨max R1 R2, fun r hr ↦ ?_⟩
    have hn1 : 1 ≤ 2 * k_seq r := hR2 r ((le_max_right _ _).trans hr)
    have hn_pos : (0 : ℝ) < (2 * k_seq r : ℝ) := by exact_mod_cast hn1
    have hnd := hR1 r ((le_max_left _ _).trans hr)
    rw [Real.dist_eq, sub_zero, abs_mul, abs_sq]
    calc (2 * k_seq r : ℝ) ^ 2 * |x_seq r - nodeLeftAsymp L (2 * k_seq r) (j_seq r) (x_seq r)|
        ≤ (2 * k_seq r : ℝ) ^ 2 * ((ε / 2) / (2 * k_seq r : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hnd (sq_nonneg _)
      _ = ε / 2 := mul_div_cancel₀ _ (sq_pos_of_pos hn_pos).ne'
      _ < ε := half_lt_self hε
  have hr1_zero : Tendsto (fun r ↦ (2 * k_seq r : ℝ) *
      (x_seq r - nodeLeftAsymp L (2 * k_seq r) (j_seq r) (x_seq r))) atTop (𝓝 0) := by
    have hev : ∀ᶠ r in atTop, (2 * k_seq r : ℝ) *
        (x_seq r - nodeLeftAsymp L (2 * k_seq r) (j_seq r) (x_seq r)) =
        (2 * k_seq r : ℝ)⁻¹ * ((2 * k_seq r : ℝ) ^ 2 *
          (x_seq r - nodeLeftAsymp L (2 * k_seq r) (j_seq r) (x_seq r))) := by
      filter_upwards [h2k_top.eventually (Filter.eventually_ge_atTop 1)] with r hr
      have hn_pos : (0 : ℝ) < (2 * k_seq r : ℝ) := by exact_mod_cast hr
      field_simp [hn_pos.ne']
    exact (tendsto_congr' hev).mpr (by simpa only [zero_mul] using h2k_inv.mul hr2_zero)
  have hid2 : ∀ r, 1 ≤ 2 * k_seq r →
      (2 * k_seq r : ℝ) ^ 2 *
        (x_seq r - (j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ) -
          gammaShiftEven L / ((2 * k_seq r : ℝ) * Real.pi) *
            ((j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ)) -
          rho L.V (x_seq r) / (2 * k_seq r : ℝ) -
          (L.θ - Real.pi / 2) / (2 * k_seq r : ℝ)) =
      (2 * k_seq r : ℝ) ^ 2 *
        (x_seq r - nodeLeftAsymp L (2 * k_seq r) (j_seq r) (x_seq r)) +
        ((gammaShiftEven L ^ 2 / Real.pi ^ 2 - eigenvalueShiftLimit L 0 / Real.pi) *
          ((j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ)) +
          (gammaShiftEven L / Real.pi) * (rho L.V (x_seq r) + L.θ - Real.pi / 2) +
          L.m * Real.sin L.θ * Real.cos L.θ + L.m ^ 2 * x_seq r / 2) := by
    intro r hr
    have hk_ne : (k_seq r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [nodeLeftAsymp_def, (nodal_even_coeffs L (k_seq r)).2.2.1, gammaShift_two_mul]
    push_cast
    field_simp [hk_ne, Real.pi_ne_zero]
    ring
  have hid1 : ∀ r, 1 ≤ 2 * k_seq r →
      (2 * k_seq r : ℝ) * (x_seq r - (j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ)) =
        (2 * k_seq r : ℝ) * (x_seq r - nodeLeftAsymp L (2 * k_seq r) (j_seq r) (x_seq r)) +
        (rho L.V (x_seq r) + (gammaShiftEven L / Real.pi) *
          ((j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ)) + (L.θ - Real.pi / 2)) +
        (2 * k_seq r : ℝ)⁻¹ *
          ((gammaShiftEven L ^ 2 / Real.pi ^ 2 - eigenvalueShiftLimit L 0 / Real.pi) *
            ((j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ)) +
            (gammaShiftEven L / Real.pi) * (rho L.V (x_seq r) + L.θ - Real.pi / 2) +
            L.m * Real.sin L.θ * Real.cos L.θ + L.m ^ 2 * x_seq r / 2) := by
    intro r hr
    have hk_ne : (k_seq r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [nodeLeftAsymp_def, (nodal_even_coeffs L (k_seq r)).2.2.1, gammaShift_two_mul]
    push_cast
    field_simp [hk_ne, Real.pi_ne_zero]
    ring
  have hmain2_lim : Tendsto (fun r ↦
      (gammaShiftEven L ^ 2 / Real.pi ^ 2 - eigenvalueShiftLimit L 0 / Real.pi) *
        ((j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ)) +
        (gammaShiftEven L / Real.pi) * (rho L.V (x_seq r) + L.θ - Real.pi / 2) +
        L.m * Real.sin L.θ * Real.cos L.θ + L.m ^ 2 * x_seq r / 2)
      atTop (𝓝 (psi1Limit L x)) := by
    rw [psi1Limit_def]
    exact (((tendsto_const_nhds.mul hj_lim).add
      (tendsto_const_nhds.mul ((hρ_lim.add tendsto_const_nhds).sub tendsto_const_nhds))).add
        tendsto_const_nhds).add ((tendsto_const_nhds.mul hx_lim).div_const 2)
  have hmain1_lim : Tendsto (fun r ↦
      rho L.V (x_seq r) + (gammaShiftEven L / Real.pi) *
        ((j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ)) + (L.θ - Real.pi / 2))
      atTop (𝓝 (phi1 L x)) := by
    rw [phi1_def]
    exact (hρ_lim.add (tendsto_const_nhds.mul hj_lim)).add tendsto_const_nhds
  constructor
  · have hev : ∀ᶠ r in atTop,
        (2 * k_seq r : ℝ) * (x_seq r - (j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ)) =
        (2 * k_seq r : ℝ) * (x_seq r - nodeLeftAsymp L (2 * k_seq r) (j_seq r) (x_seq r)) +
        (rho L.V (x_seq r) + (gammaShiftEven L / Real.pi) *
          ((j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ)) + (L.θ - Real.pi / 2)) +
        (2 * k_seq r : ℝ)⁻¹ *
          ((gammaShiftEven L ^ 2 / Real.pi ^ 2 - eigenvalueShiftLimit L 0 / Real.pi) *
            ((j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ)) +
            (gammaShiftEven L / Real.pi) * (rho L.V (x_seq r) + L.θ - Real.pi / 2) +
            L.m * Real.sin L.θ * Real.cos L.θ + L.m ^ 2 * x_seq r / 2) := by
      filter_upwards [h2k_top.eventually (Filter.eventually_ge_atTop 1)] with r hr using hid1 r hr
    exact (tendsto_congr' hev).mpr (by
      simpa only [zero_add, add_zero, zero_mul] using
        (hr1_zero.add hmain1_lim).add (h2k_inv.mul hmain2_lim))
  · have hev : ∀ᶠ r in atTop,
        (2 * k_seq r : ℝ) ^ 2 *
          (x_seq r - (j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ) -
            gammaShiftEven L / ((2 * k_seq r : ℝ) * Real.pi) *
              ((j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ)) -
            rho L.V (x_seq r) / (2 * k_seq r : ℝ) -
            (L.θ - Real.pi / 2) / (2 * k_seq r : ℝ)) =
        (2 * k_seq r : ℝ) ^ 2 *
          (x_seq r - nodeLeftAsymp L (2 * k_seq r) (j_seq r) (x_seq r)) +
          ((gammaShiftEven L ^ 2 / Real.pi ^ 2 - eigenvalueShiftLimit L 0 / Real.pi) *
            ((j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ)) +
            (gammaShiftEven L / Real.pi) * (rho L.V (x_seq r) + L.θ - Real.pi / 2) +
            L.m * Real.sin L.θ * Real.cos L.θ + L.m ^ 2 * x_seq r / 2) := by
      filter_upwards [h2k_top.eventually (Filter.eventually_ge_atTop 1)] with r hr using hid2 r hr
    exact (tendsto_congr' hev).mpr (by simpa only [zero_add] using hr2_zero.add hmain2_lim)

private lemma continuous_nodalT2StarLimit (L : DiscontinuousDiracProblem) :
    Continuous (nodalT2StarLimit L) := by
  have heq : nodalT2StarLimit L = fun x ↦
      sigmaPlus L.σ * L.m * Real.sin L.θ -
        sigmaMinus L.σ * L.m * Real.sin L.θ * (-1 : ℝ) ^ (0 : ℕ) *
          Real.cos (gammaShift L 0 + 2 * rho L.V (Real.pi / 2)) +
        1 / 2 * sigmaPlus L.σ * L.m ^ 2 * x * Real.cos L.θ -
        1 / 2 * sigmaMinus L.σ * L.m ^ 2 * (Real.pi - x) * (-1 : ℝ) ^ (0 : ℕ) *
          Real.cos (L.β - (-1 : ℝ) ^ (0 : ℕ) * Real.arcsin (gammaParam L) +
            2 * rho L.V (Real.pi / 2)) +
        sigmaMinus L.σ * (-1 : ℝ) ^ (0 : ℕ) *
          Real.cos (L.β - (-1 : ℝ) ^ (0 : ℕ) * Real.arcsin (gammaParam L) +
            2 * rho L.V (Real.pi / 2)) * eigenvalueShiftLimit L 0 := by
    ext x; rw [nodalT2StarLimit_def, nodalT2Star_def]
  rw [heq]
  fun_prop

private lemma continuous_nodalMStarLimit (L : DiscontinuousDiracProblem) :
    Continuous (nodalMStarLimit L) := by
  have heq : nodalMStarLimit L = fun x ↦
      (-1 : ℝ) ^ (0 : ℕ) * sigmaMinus L.σ * L.m * Real.sin L.θ *
          Real.sin (gammaShift L 0 + 2 * rho L.V (Real.pi / 2)) +
        sigmaPlus L.σ * L.m ^ 2 / 2 * x * Real.sin L.θ +
        (-1 : ℝ) ^ (0 : ℕ) * sigmaMinus L.σ * L.m ^ 2 / 2 * (Real.pi - x) *
          Real.sin (L.β - (-1 : ℝ) ^ (0 : ℕ) * Real.arcsin (gammaParam L) +
            2 * rho L.V (Real.pi / 2)) -
        sigmaMinus L.σ * (-1 : ℝ) ^ (0 : ℕ) *
          Real.sin (L.β - (-1 : ℝ) ^ (0 : ℕ) * Real.arcsin (gammaParam L) +
            2 * rho L.V (Real.pi / 2)) * eigenvalueShiftLimit L 0 := by
    ext x; rw [nodalMStarLimit_def, nodalMStar_def]
  rw [heq]
  fun_prop

private lemma theorem2_right_limit (L : DiscontinuousDiracProblem) (μ : ℕ → ℝ)
    {N₀ : ℕ} {C_eig : ℝ} (hC_eig : 0 ≤ C_eig)
    (hμ_asymp : ∀ n ≥ N₀, IsEigenvalue L (μ n : ℂ) ∧
      |μ n - unperturbedEigenvalue L n| ≤ C_eig / (n : ℝ))
    (hT₁₀ : nodalT1Star L 0 ≠ 0)
    {k_seq j_seq : ℕ → ℕ} {x_seq : ℕ → ℝ} {x : ℝ}
    (hk_top : Tendsto k_seq atTop atTop)
    (hx_lim : Tendsto x_seq atTop (𝓝 x))
    (hx_mem : ∀ r, x_seq r ∈ Ioo (Real.pi / 2) Real.pi)
    (hx_zero : ∀ r, psi₁ L (μ (2 * k_seq r) : ℂ) (x_seq r) = 0)
    (hx_branch : ∀ r, |(μ (2 * k_seq r) * x_seq r - rho L.V (x_seq r)) -
      ((j_seq r : ℝ) * Real.pi +
        Real.arctan (nodalC1Star L (2 * k_seq r) / nodalT1Star L (2 * k_seq r)))| ≤
      Real.pi / 2) :
    Tendsto (fun r ↦ (2 * k_seq r : ℝ) * (x_seq r - (j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ)))
      atTop (𝓝 (phi2 L x)) ∧
    Tendsto (fun r ↦ (2 * k_seq r : ℝ) ^ 2 *
      (x_seq r - (j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ) -
        gammaShiftEven L / ((2 * k_seq r : ℝ) * Real.pi) *
          ((j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ)) -
        rho L.V (x_seq r) / (2 * k_seq r : ℝ) -
        Real.arctan (nodalC1Star L 0 / nodalT1Star L 0) / (2 * k_seq r : ℝ)))
      atTop (𝓝 (psi2Limit L x)) := by
  obtain ⟨_, Mρ, _, _, hρ_b, _⟩ := rho_abs_bound_and_lip L
  have hIccR : Icc (Real.pi / 2) Real.pi ⊆ Icc (0 : ℝ) Real.pi :=
    Icc_subset_Icc_left (by linarith [Real.pi_pos])
  have h2k_top : Tendsto (fun r ↦ 2 * k_seq r) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun B ↦ by
      obtain ⟨R, hR⟩ := Filter.tendsto_atTop_atTop.mp hk_top B
      exact ⟨R, fun r hr ↦ by have := hR r hr; omega⟩
  have h2k_real : Tendsto (fun r ↦ (2 * k_seq r : ℝ)) atTop atTop := tendsto_two_mul_real hk_top
  have h2k_inv : Tendsto (fun r ↦ ((2 * k_seq r : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp h2k_real
  have hrem_tend : ∀ ε : ℝ, 0 < ε → ∀ᶠ r in atTop,
      |x_seq r - nodeRightAsymp L (2 * k_seq r) (j_seq r) (x_seq r)| ≤
        ε / (2 * k_seq r : ℝ) ^ 2 := by
    intro ε hε
    obtain ⟨N, hN⟩ := node_right_asymp_even L μ hC_eig hμ_asymp hT₁₀ ε hε
    filter_upwards [h2k_top.eventually (Filter.eventually_ge_atTop (max N 1))] with r hr
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      hN (2 * k_seq r) (le_trans (le_max_left N 1) hr) ⟨k_seq r, two_mul (k_seq r)⟩
        (j_seq r) (x_seq r) ⟨(hx_mem r).1.le, (hx_mem r).2.le⟩ (hx_zero r) (hx_branch r)
  let C_μ := C_eig + |gammaShiftEven L| / Real.pi + 1
  let C_bound : ℝ := Real.pi * C_μ + Mρ + Real.pi
  have hbound : ∀ᶠ r in atTop,
      |(2 * k_seq r : ℝ) * x_seq r - (j_seq r : ℝ) * Real.pi| ≤ C_bound := by
    filter_upwards [h2k_top.eventually (Filter.eventually_ge_atTop (max N₀ 1))] with r hr
    have hrN : N₀ ≤ 2 * k_seq r := le_trans (le_max_left _ _) hr
    have hr1 : 1 ≤ 2 * k_seq r := le_trans (le_max_right _ _) hr
    have h1_le : (1 : ℝ) ≤ (2 * k_seq r : ℝ) := by exact_mod_cast hr1
    have hμ₀ : unperturbedEigenvalue L (2 * k_seq r) - (2 * k_seq r : ℝ) =
        -gammaShiftEven L / Real.pi := by
      rw [unperturbedEigenvalue_def, ← gammaShift_two_mul L (k_seq r), gammaShift_def]
      norm_cast; ring
    have hμ_sub : |μ (2 * k_seq r) - (2 * k_seq r : ℝ)| ≤ C_μ := by
      calc |μ (2 * k_seq r) - (2 * k_seq r : ℝ)|
          ≤ |μ (2 * k_seq r) - unperturbedEigenvalue L (2 * k_seq r)| +
            |unperturbedEigenvalue L (2 * k_seq r) - (2 * k_seq r : ℝ)| := abs_sub_le _ _ _
        _ ≤ C_eig / (2 * k_seq r : ℝ) + |gammaShiftEven L| / Real.pi := by
            rw [hμ₀, abs_div, abs_neg, abs_of_pos Real.pi_pos]
            have h2 := (hμ_asymp (2 * k_seq r) hrN).2
            push_cast at h2
            exact add_le_add h2 le_rfl
        _ ≤ C_μ := by
            have h1 : C_eig / (2 * k_seq r : ℝ) ≤ C_eig := div_le_self hC_eig h1_le
            dsimp only [C_μ]; linarith
    have hμx : |(μ (2 * k_seq r) - (2 * k_seq r : ℝ)) * x_seq r| ≤ Real.pi * C_μ := by
      have hxpos : 0 < x_seq r := lt_trans (half_pos Real.pi_pos) (hx_mem r).1
      rw [abs_mul, abs_of_pos hxpos]
      calc |μ (2 * k_seq r) - (2 * k_seq r : ℝ)| * x_seq r
          ≤ C_μ * Real.pi := mul_le_mul hμ_sub (hx_mem r).2.le
            hxpos.le (by dsimp only [C_μ]; positivity)
        _ = Real.pi * C_μ := by ring
    have hρ_xr := hρ_b (x_seq r) (hIccR ⟨(hx_mem r).1.le, (hx_mem r).2.le⟩)
    have hbr := hx_branch r
    have harc : |Real.arctan (nodalC1Star L (2 * k_seq r) / nodalT1Star L (2 * k_seq r))| ≤
        Real.pi / 2 :=
      abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
    have hid : (2 * k_seq r : ℝ) * x_seq r - (j_seq r : ℝ) * Real.pi =
        ((μ (2 * k_seq r) * x_seq r - rho L.V (x_seq r)) -
          ((j_seq r : ℝ) * Real.pi +
            Real.arctan (nodalC1Star L (2 * k_seq r) / nodalT1Star L (2 * k_seq r)))) -
        (μ (2 * k_seq r) - (2 * k_seq r : ℝ)) * x_seq r + rho L.V (x_seq r) +
        Real.arctan (nodalC1Star L (2 * k_seq r) / nodalT1Star L (2 * k_seq r)) := by ring
    rw [hid]
    have s1 := abs_add_le
      (((μ (2 * k_seq r) * x_seq r - rho L.V (x_seq r)) -
        ((j_seq r : ℝ) * Real.pi +
          Real.arctan (nodalC1Star L (2 * k_seq r) / nodalT1Star L (2 * k_seq r)))) -
        (μ (2 * k_seq r) - (2 * k_seq r : ℝ)) * x_seq r + rho L.V (x_seq r))
      (Real.arctan (nodalC1Star L (2 * k_seq r) / nodalT1Star L (2 * k_seq r)))
    have s2 := abs_add_le
      (((μ (2 * k_seq r) * x_seq r - rho L.V (x_seq r)) -
        ((j_seq r : ℝ) * Real.pi +
          Real.arctan (nodalC1Star L (2 * k_seq r) / nodalT1Star L (2 * k_seq r)))) -
        (μ (2 * k_seq r) - (2 * k_seq r : ℝ)) * x_seq r)
      (rho L.V (x_seq r))
    have s3 := abs_sub
      ((μ (2 * k_seq r) * x_seq r - rho L.V (x_seq r)) -
        ((j_seq r : ℝ) * Real.pi +
          Real.arctan (nodalC1Star L (2 * k_seq r) / nodalT1Star L (2 * k_seq r))))
      ((μ (2 * k_seq r) - (2 * k_seq r : ℝ)) * x_seq r)
    dsimp only [C_bound]; linarith
  have hj_lim : Tendsto (fun r ↦ (j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ)) atTop (𝓝 x) :=
    theorem2_j_ratio_tendsto hk_top hx_lim hbound
  have hρ_lim : Tendsto (fun r ↦ rho L.V (x_seq r)) atTop (𝓝 (rho L.V x)) :=
    (L.continuous_rho.continuousAt.tendsto).comp hx_lim
  have hT2_lim : Tendsto (fun r ↦ nodalT2StarLimit L (x_seq r))
      atTop (𝓝 (nodalT2StarLimit L x)) :=
    ((continuous_nodalT2StarLimit L).continuousAt.tendsto).comp hx_lim
  have hM_lim : Tendsto (fun r ↦ nodalMStarLimit L (x_seq r))
      atTop (𝓝 (nodalMStarLimit L x)) :=
    ((continuous_nodalMStarLimit L).continuousAt.tendsto).comp hx_lim
  have hr2_zero : Tendsto (fun r ↦ (2 * k_seq r : ℝ) ^ 2 *
      (x_seq r - nodeRightAsymp L (2 * k_seq r) (j_seq r) (x_seq r))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R1, hR1⟩ := Filter.eventually_atTop.mp (hrem_tend (ε / 2) (half_pos hε))
    obtain ⟨R2, hR2⟩ := Filter.tendsto_atTop_atTop.mp h2k_top 1
    refine ⟨max R1 R2, fun r hr ↦ ?_⟩
    have hn1 : 1 ≤ 2 * k_seq r := hR2 r ((le_max_right _ _).trans hr)
    have hn_pos : (0 : ℝ) < (2 * k_seq r : ℝ) := by exact_mod_cast hn1
    have hnd := hR1 r ((le_max_left _ _).trans hr)
    rw [Real.dist_eq, sub_zero, abs_mul, abs_sq]
    calc (2 * k_seq r : ℝ) ^ 2 * |x_seq r - nodeRightAsymp L (2 * k_seq r) (j_seq r) (x_seq r)|
        ≤ (2 * k_seq r : ℝ) ^ 2 * ((ε / 2) / (2 * k_seq r : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hnd (sq_nonneg _)
      _ = ε / 2 := mul_div_cancel₀ _ (sq_pos_of_pos hn_pos).ne'
      _ < ε := half_lt_self hε
  have hr1_zero : Tendsto (fun r ↦ (2 * k_seq r : ℝ) *
      (x_seq r - nodeRightAsymp L (2 * k_seq r) (j_seq r) (x_seq r))) atTop (𝓝 0) := by
    have hev : ∀ᶠ r in atTop, (2 * k_seq r : ℝ) *
        (x_seq r - nodeRightAsymp L (2 * k_seq r) (j_seq r) (x_seq r)) =
        (2 * k_seq r : ℝ)⁻¹ * ((2 * k_seq r : ℝ) ^ 2 *
          (x_seq r - nodeRightAsymp L (2 * k_seq r) (j_seq r) (x_seq r))) := by
      filter_upwards [h2k_top.eventually (Filter.eventually_ge_atTop 1)] with r hr
      have hn_pos : (0 : ℝ) < (2 * k_seq r : ℝ) := by exact_mod_cast hr
      field_simp [hn_pos.ne']
    exact (tendsto_congr' hev).mpr (by simpa only [zero_mul] using h2k_inv.mul hr2_zero)
  have hden_ne : nodalT1Star L 0 ^ 2 + nodalC1Star L 0 ^ 2 ≠ 0 := by positivity
  have hid2 : ∀ r, 1 ≤ 2 * k_seq r →
      (2 * k_seq r : ℝ) ^ 2 *
        (x_seq r - (j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ) -
          gammaShiftEven L / ((2 * k_seq r : ℝ) * Real.pi) *
            ((j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ)) -
          rho L.V (x_seq r) / (2 * k_seq r : ℝ) -
          Real.arctan (nodalC1Star L 0 / nodalT1Star L 0) / (2 * k_seq r : ℝ)) =
      (2 * k_seq r : ℝ) ^ 2 *
        (x_seq r - nodeRightAsymp L (2 * k_seq r) (j_seq r) (x_seq r)) +
        ((gammaShiftEven L ^ 2 / Real.pi ^ 2 - eigenvalueShiftLimit L 0 / Real.pi) *
          ((j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ)) +
          (gammaShiftEven L / Real.pi) *
            (rho L.V (x_seq r) + Real.arctan (nodalC1Star L 0 / nodalT1Star L 0)) +
          (nodalMStarLimit L (x_seq r) * nodalT1Star L 0 -
            nodalC1Star L 0 * nodalT2StarLimit L (x_seq r)) /
            (nodalT1Star L 0 ^ 2 + nodalC1Star L 0 ^ 2)) := by
    intro r hr
    have hk_ne : (k_seq r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    obtain ⟨hT1, hC1, hE, _⟩ := nodal_even_coeffs L (k_seq r)
    rw [nodeRightAsymp_def, hT1, hC1, hE, gammaShift_two_mul, nodalMStar_two_mul,
      nodalT2Star_two_mul]
    push_cast
    field_simp [hk_ne, Real.pi_ne_zero, hden_ne]
    ring
  have hid1 : ∀ r, 1 ≤ 2 * k_seq r →
      (2 * k_seq r : ℝ) * (x_seq r - (j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ)) =
        (2 * k_seq r : ℝ) * (x_seq r - nodeRightAsymp L (2 * k_seq r) (j_seq r) (x_seq r)) +
        (rho L.V (x_seq r) + (gammaShiftEven L / Real.pi) *
          ((j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ)) +
          Real.arctan (nodalC1Star L 0 / nodalT1Star L 0)) +
        (2 * k_seq r : ℝ)⁻¹ *
          ((gammaShiftEven L ^ 2 / Real.pi ^ 2 - eigenvalueShiftLimit L 0 / Real.pi) *
            ((j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ)) +
            (gammaShiftEven L / Real.pi) *
              (rho L.V (x_seq r) + Real.arctan (nodalC1Star L 0 / nodalT1Star L 0)) +
            (nodalMStarLimit L (x_seq r) * nodalT1Star L 0 -
              nodalC1Star L 0 * nodalT2StarLimit L (x_seq r)) /
              (nodalT1Star L 0 ^ 2 + nodalC1Star L 0 ^ 2)) := by
    intro r hr
    have hk_ne : (k_seq r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    obtain ⟨hT1, hC1, hE, _⟩ := nodal_even_coeffs L (k_seq r)
    rw [nodeRightAsymp_def, hT1, hC1, hE, gammaShift_two_mul, nodalMStar_two_mul,
      nodalT2Star_two_mul]
    push_cast
    field_simp [hk_ne, Real.pi_ne_zero, hden_ne]
    ring
  have hmain2_lim : Tendsto (fun r ↦
      (gammaShiftEven L ^ 2 / Real.pi ^ 2 - eigenvalueShiftLimit L 0 / Real.pi) *
        ((j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ)) +
        (gammaShiftEven L / Real.pi) *
          (rho L.V (x_seq r) + Real.arctan (nodalC1Star L 0 / nodalT1Star L 0)) +
        (nodalMStarLimit L (x_seq r) * nodalT1Star L 0 -
          nodalC1Star L 0 * nodalT2StarLimit L (x_seq r)) /
          (nodalT1Star L 0 ^ 2 + nodalC1Star L 0 ^ 2))
      atTop (𝓝 (psi2Limit L x)) := by
    rw [psi2Limit_def]
    exact ((tendsto_const_nhds.mul hj_lim).add
      (tendsto_const_nhds.mul (hρ_lim.add tendsto_const_nhds))).add
      (((hM_lim.mul tendsto_const_nhds).sub (tendsto_const_nhds.mul hT2_lim)).div_const _)
  have hmain1_lim : Tendsto (fun r ↦
      rho L.V (x_seq r) + (gammaShiftEven L / Real.pi) *
        ((j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ)) +
        Real.arctan (nodalC1Star L 0 / nodalT1Star L 0))
      atTop (𝓝 (phi2 L x)) := by
    rw [phi2_def]
    exact (hρ_lim.add (tendsto_const_nhds.mul hj_lim)).add tendsto_const_nhds
  constructor
  · have hev : ∀ᶠ r in atTop,
        (2 * k_seq r : ℝ) * (x_seq r - (j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ)) =
        (2 * k_seq r : ℝ) * (x_seq r - nodeRightAsymp L (2 * k_seq r) (j_seq r) (x_seq r)) +
        (rho L.V (x_seq r) + (gammaShiftEven L / Real.pi) *
          ((j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ)) +
          Real.arctan (nodalC1Star L 0 / nodalT1Star L 0)) +
        (2 * k_seq r : ℝ)⁻¹ *
          ((gammaShiftEven L ^ 2 / Real.pi ^ 2 - eigenvalueShiftLimit L 0 / Real.pi) *
            ((j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ)) +
            (gammaShiftEven L / Real.pi) *
              (rho L.V (x_seq r) + Real.arctan (nodalC1Star L 0 / nodalT1Star L 0)) +
            (nodalMStarLimit L (x_seq r) * nodalT1Star L 0 -
              nodalC1Star L 0 * nodalT2StarLimit L (x_seq r)) /
              (nodalT1Star L 0 ^ 2 + nodalC1Star L 0 ^ 2)) := by
      filter_upwards [h2k_top.eventually (Filter.eventually_ge_atTop 1)] with r hr using hid1 r hr
    exact (tendsto_congr' hev).mpr (by
      simpa only [zero_add, add_zero, zero_mul] using
        (hr1_zero.add hmain1_lim).add (h2k_inv.mul hmain2_lim))
  · have hev : ∀ᶠ r in atTop,
        (2 * k_seq r : ℝ) ^ 2 *
          (x_seq r - (j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ) -
            gammaShiftEven L / ((2 * k_seq r : ℝ) * Real.pi) *
              ((j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ)) -
            rho L.V (x_seq r) / (2 * k_seq r : ℝ) -
            Real.arctan (nodalC1Star L 0 / nodalT1Star L 0) / (2 * k_seq r : ℝ)) =
        (2 * k_seq r : ℝ) ^ 2 *
          (x_seq r - nodeRightAsymp L (2 * k_seq r) (j_seq r) (x_seq r)) +
          ((gammaShiftEven L ^ 2 / Real.pi ^ 2 - eigenvalueShiftLimit L 0 / Real.pi) *
            ((j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ)) +
            (gammaShiftEven L / Real.pi) *
              (rho L.V (x_seq r) + Real.arctan (nodalC1Star L 0 / nodalT1Star L 0)) +
            (nodalMStarLimit L (x_seq r) * nodalT1Star L 0 -
              nodalC1Star L 0 * nodalT2StarLimit L (x_seq r)) /
              (nodalT1Star L 0 ^ 2 + nodalC1Star L 0 ^ 2)) := by
      filter_upwards [h2k_top.eventually (Filter.eventually_ge_atTop 1)] with r hr using hid2 r hr
    exact (tendsto_congr' hev).mpr (by simpa only [zero_add] using hr2_zero.add hmain2_lim)

/-- Theorem 2 (density of $E_0$ and exact first- and second-order nodal reconstruction limits
$\Phi(x)$ and $\Psi(x)$):
1. For every fixed $x \in (0, \pi) \setminus \{\pi / 2\}$, there exists a branch-localized sequence
   $x_{2k_r}^{j(r)} \in E_0$ converging to $x$ as $r \to \infty$ (with $k_r \to \infty$);
2. For any such convergent branch-localized sequence, the scaled first- and second-order nodal
   combinations converge to the finite limits `phi L x` ($\Phi(x)$) and `psiLimit L x` ($\Psi(x)$)
   on $(0, \pi / 2)$ and $(\pi / 2, \pi)$, respectively. -/
theorem theorem2 (L : DiscontinuousDiracProblem) (μ : ℕ → ℝ)
    {N₀ : ℕ} {C_eig : ℝ} (hC_eig : 0 ≤ C_eig)
    (hμ_asymp : ∀ n ≥ N₀, IsEigenvalue L (μ n : ℂ) ∧
      |μ n - unperturbedEigenvalue L n| ≤ C_eig / (n : ℝ))
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) Real.pi) (hx_ne : x ≠ Real.pi / 2) :
    (∃ (k_seq j_seq : ℕ → ℕ) (x_seq : ℕ → ℝ),
      Tendsto k_seq atTop atTop ∧ Tendsto x_seq atTop (𝓝 x) ∧
      (∀ r, x_seq r ∈ evenNodalSet L μ) ∧
      (∀ r, 1 ≤ k_seq r ∧ x_seq r ∈ Ioo (0 : ℝ) Real.pi ∧
        psi₁ L (μ (2 * k_seq r) : ℂ) (x_seq r) = 0) ∧
      (x < Real.pi / 2 → ∀ r, x_seq r ∈ Ioo (0 : ℝ) (Real.pi / 2) ∧
        |(μ (2 * k_seq r) * x_seq r - rho L.V (x_seq r) - L.θ + Real.pi / 2) -
          (j_seq r : ℝ) * Real.pi| ≤ Real.pi / 2) ∧
      (Real.pi / 2 < x → nodalT1Star L 0 ≠ 0 → ∀ r, x_seq r ∈ Ioo (Real.pi / 2) Real.pi ∧
        |(μ (2 * k_seq r) * x_seq r - rho L.V (x_seq r)) -
          ((j_seq r : ℝ) * Real.pi +
            Real.arctan (nodalC1Star L (2 * k_seq r) / nodalT1Star L (2 * k_seq r)))| ≤
          Real.pi / 2)) ∧
    (∀ (k_seq j_seq : ℕ → ℕ) (x_seq : ℕ → ℝ),
      Tendsto k_seq atTop atTop → Tendsto x_seq atTop (𝓝 x) →
      (∀ r, x_seq r ∈ Ioo (0 : ℝ) Real.pi) →
      (∀ r, psi₁ L (μ (2 * k_seq r) : ℂ) (x_seq r) = 0) →
      (x < Real.pi / 2 → ∀ r, x_seq r < Real.pi / 2 ∧
        |(μ (2 * k_seq r) * x_seq r - rho L.V (x_seq r) - L.θ + Real.pi / 2) -
          (j_seq r : ℝ) * Real.pi| ≤ Real.pi / 2) →
      (Real.pi / 2 < x → nodalT1Star L 0 ≠ 0 ∧ ∀ r, Real.pi / 2 < x_seq r ∧
        |(μ (2 * k_seq r) * x_seq r - rho L.V (x_seq r)) -
          ((j_seq r : ℝ) * Real.pi +
            Real.arctan (nodalC1Star L (2 * k_seq r) / nodalT1Star L (2 * k_seq r)))| ≤
          Real.pi / 2) →
      Tendsto (fun r ↦ (2 * k_seq r : ℝ) * (x_seq r - (j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ)))
        atTop (𝓝 (phi L x)) ∧
      (x < Real.pi / 2 → Tendsto (fun r ↦ (2 * k_seq r : ℝ) ^ 2 *
        (x_seq r - (j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ) -
          gammaShiftEven L / ((2 * k_seq r : ℝ) * Real.pi) *
            ((j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ)) -
          rho L.V (x_seq r) / (2 * k_seq r : ℝ) -
          (L.θ - Real.pi / 2) / (2 * k_seq r : ℝ))) atTop (𝓝 (psiLimit L x))) ∧
      (Real.pi / 2 < x → Tendsto (fun r ↦ (2 * k_seq r : ℝ) ^ 2 *
        (x_seq r - (j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ) -
          gammaShiftEven L / ((2 * k_seq r : ℝ) * Real.pi) *
            ((j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ)) -
          rho L.V (x_seq r) / (2 * k_seq r : ℝ) -
          Real.arctan (nodalC1Star L 0 / nodalT1Star L 0) / (2 * k_seq r : ℝ)))
        atTop (𝓝 (psiLimit L x)))) := by
  constructor
  · rcases lt_or_gt_of_ne hx_ne with hlt | hgt
    · have hex_r : ∀ r : ℕ, ∃ k ≥ r + 1, ∃ x₀ ∈ Ioo (max 0 (x - 1 / ((r : ℝ) + 1)))
          (min (Real.pi / 2) (x + 1 / ((r : ℝ) + 1))),
          psi₁ L (μ (2 * k) : ℂ) x₀ = 0 ∧ ∃ j : ℕ,
          |(μ (2 * k) * x₀ - rho L.V x₀ - L.θ + Real.pi / 2) - (j : ℝ) * Real.pi| ≤
            Real.pi / 2 := by
        intro r
        let a := max 0 (x - 1 / ((r : ℝ) + 1))
        let b := min (Real.pi / 2) (x + 1 / ((r : ℝ) + 1))
        have ha0 : 0 ≤ a := le_max_left _ _
        have hab : a < b := by
          have hrpos : 0 < 1 / ((r : ℝ) + 1) := by positivity
          exact max_lt (lt_min (by positivity) (by linarith [hx.1]))
            (lt_min (by linarith) (by linarith))
        have hbpi : b ≤ Real.pi := le_trans (min_le_left _ _) (by linarith [Real.pi_pos])
        obtain ⟨K, hK⟩ := nodal_density_even L μ hC_eig hμ_asymp ha0 hab hbpi
          (Or.inl (min_le_left _ _))
        let k := max K (r + 1)
        obtain ⟨x₀, hx₀, hpsi, hbrL, _⟩ := hK k (le_max_left _ _)
        obtain ⟨j, hj⟩ := hbrL (min_le_left _ _)
        exact ⟨k, le_max_right _ _, x₀, hx₀, hpsi, j,
          hj.trans (by linarith [Real.pi_pos])⟩
      choose k_seq hk_ge x_seq hx_mem hpsi j_seq hj using hex_r
      have hk_top : Tendsto k_seq atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun r hr ↦ by have := hk_ge r; omega⟩
      have hx_lim : Tendsto x_seq atTop (𝓝 x) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨R, hR⟩ := exists_nat_one_div_lt hε
        refine ⟨R, fun r hr ↦ ?_⟩
        have hmem := hx_mem r
        have h1 : x - 1 / ((r : ℝ) + 1) < x_seq r := lt_of_le_of_lt (le_max_right _ _) hmem.1
        have h2 : x_seq r < x + 1 / ((r : ℝ) + 1) := lt_of_lt_of_le hmem.2 (min_le_right _ _)
        have h3 : 1 / ((r : ℝ) + 1) < ε :=
          lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.succ_le_succ hr)) hR
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith
      have hx_idx : ∀ r, 1 ≤ k_seq r ∧ x_seq r ∈ Ioo (0 : ℝ) Real.pi ∧
          psi₁ L (μ (2 * k_seq r) : ℂ) (x_seq r) = 0 := fun r ↦ by
        have hmem := hx_mem r
        have h1 : 0 < x_seq r := lt_of_le_of_lt (le_max_left _ _) hmem.1
        have h2 : x_seq r < Real.pi :=
          lt_of_lt_of_le hmem.2 (le_trans (min_le_left _ _) (by linarith [Real.pi_pos]))
        exact ⟨by have := hk_ge r; omega, ⟨h1, h2⟩, hpsi r⟩
      refine ⟨k_seq, j_seq, x_seq, hk_top, hx_lim,
        fun r ↦ ⟨(hx_idx r).2.1, k_seq r, (hx_idx r).1, (hx_idx r).2.2⟩,
        hx_idx, fun _ r ↦ ?_, fun hgt' _ ↦ absurd hgt' hlt.asymm⟩
      · have hmem := hx_mem r
        exact ⟨⟨lt_of_le_of_lt (le_max_left _ _) hmem.1,
          lt_of_lt_of_le hmem.2 (min_le_left _ _)⟩, hj r⟩
    · have hex_r : ∀ r : ℕ, ∃ k ≥ r + 1, ∃ x₀ ∈
          Ioo (max (Real.pi / 2) (x - 1 / ((r : ℝ) + 1))) (min Real.pi (x + 1 / ((r : ℝ) + 1))),
          psi₁ L (μ (2 * k) : ℂ) x₀ = 0 ∧
          (nodalT1Star L 0 ≠ 0 → ∃ j : ℕ,
            |(μ (2 * k) * x₀ - rho L.V x₀) -
              ((j : ℝ) * Real.pi +
                Real.arctan (nodalC1Star L (2 * k) / nodalT1Star L (2 * k)))| ≤
              Real.pi / 2) := by
        intro r
        let a := max (Real.pi / 2) (x - 1 / ((r : ℝ) + 1))
        let b := min Real.pi (x + 1 / ((r : ℝ) + 1))
        have ha0 : 0 ≤ a := le_trans (by positivity) (le_max_left _ _)
        have hab : a < b := by
          have hrpos : 0 < 1 / ((r : ℝ) + 1) := by positivity
          exact max_lt (lt_min (by linarith [Real.pi_pos]) (by linarith))
            (lt_min (by linarith [hx.2]) (by linarith))
        have hbpi : b ≤ Real.pi := min_le_left _ _
        obtain ⟨K, hK⟩ := nodal_density_even L μ hC_eig hμ_asymp ha0 hab hbpi
          (Or.inr (le_max_left _ _))
        let k := max K (r + 1)
        obtain ⟨x₀, hx₀, hpsi, _, hbrR⟩ := hK k (le_max_left _ _)
        refine ⟨k, le_max_right _ _, x₀, hx₀, hpsi, fun hT₁₀ ↦ ?_⟩
        obtain ⟨j, hj⟩ := hbrR (le_max_left _ _) hT₁₀
        exact ⟨j, hj.trans (by linarith [Real.pi_pos])⟩
      choose k_seq hk_ge x_seq hx_mem hpsi hbr_ex using hex_r
      let j_seq : ℕ → ℕ := fun r ↦
        if h : nodalT1Star L 0 ≠ 0 then Classical.choose (hbr_ex r h) else 0
      have hj : nodalT1Star L 0 ≠ 0 → ∀ r,
          |(μ (2 * k_seq r) * x_seq r - rho L.V (x_seq r)) -
            ((j_seq r : ℝ) * Real.pi +
              Real.arctan (nodalC1Star L (2 * k_seq r) / nodalT1Star L (2 * k_seq r)))| ≤
            Real.pi / 2 := fun hT₁₀ r ↦ by
        dsimp only [j_seq]
        rw [dite_eq_left hT₁₀]
        exact Classical.choose_spec (hbr_ex r hT₁₀)
      have hk_top : Tendsto k_seq atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun r hr ↦ by have := hk_ge r; omega⟩
      have hx_lim : Tendsto x_seq atTop (𝓝 x) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨R, hR⟩ := exists_nat_one_div_lt hε
        refine ⟨R, fun r hr ↦ ?_⟩
        have hmem := hx_mem r
        have h1 : x - 1 / ((r : ℝ) + 1) < x_seq r := lt_of_le_of_lt (le_max_right _ _) hmem.1
        have h2 : x_seq r < x + 1 / ((r : ℝ) + 1) := lt_of_lt_of_le hmem.2 (min_le_right _ _)
        have h3 : 1 / ((r : ℝ) + 1) < ε :=
          lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.succ_le_succ hr)) hR
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith
      have hx_idx : ∀ r, 1 ≤ k_seq r ∧ x_seq r ∈ Ioo (0 : ℝ) Real.pi ∧
          psi₁ L (μ (2 * k_seq r) : ℂ) (x_seq r) = 0 := fun r ↦ by
        have hmem := hx_mem r
        have h1 : 0 < x_seq r :=
          lt_trans (half_pos Real.pi_pos) (lt_of_le_of_lt (le_max_left _ _) hmem.1)
        have h2 : x_seq r < Real.pi := lt_of_lt_of_le hmem.2 (min_le_left _ _)
        exact ⟨by have := hk_ge r; omega, ⟨h1, h2⟩, hpsi r⟩
      refine ⟨k_seq, j_seq, x_seq, hk_top, hx_lim,
        fun r ↦ ⟨(hx_idx r).2.1, k_seq r, (hx_idx r).1, (hx_idx r).2.2⟩,
        hx_idx, fun hlt' ↦ absurd hlt' hgt.asymm, fun _ hT₁₀ r ↦ ?_⟩
      · have hmem := hx_mem r
        exact ⟨⟨lt_of_le_of_lt (le_max_left _ _) hmem.1,
          lt_of_lt_of_le hmem.2 (min_le_left _ _)⟩, hj hT₁₀ r⟩
  · intro k_seq j_seq x_seq hk_top hx_lim hx_0pi hx_zero hL hR
    rcases lt_or_gt_of_ne hx_ne with hlt | hgt
    · obtain ⟨t1, t2⟩ := theorem2_left_limit L μ hC_eig hμ_asymp hk_top hx_lim
        (fun r ↦ ⟨(hx_0pi r).1, (hL hlt r).1⟩) hx_zero (fun r ↦ (hL hlt r).2)
      rw [phi_of_lt_half_pi L hlt]
      have hpsi_eq : psiLimit L x = psi1Limit L x := ite_eq_left_iff.mpr fun h ↦ absurd hlt h
      rw [hpsi_eq]
      exact ⟨t1, fun _ ↦ t2, fun hgt' ↦ absurd hgt' hlt.asymm⟩
    · obtain ⟨hT₁₀, hR'⟩ := hR hgt
      obtain ⟨t1, t2⟩ := theorem2_right_limit L μ hC_eig hμ_asymp hT₁₀ hk_top hx_lim
        (fun r ↦ ⟨(hR' r).1, (hx_0pi r).2⟩) hx_zero (fun r ↦ (hR' r).2)
      rw [phi_of_half_pi_lt L hgt]
      have hpsi_eq : psiLimit L x = psi2Limit L x :=
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt.le)
      rw [hpsi_eq]
      exact ⟨t1, fun hlt' ↦ absurd hlt' hgt.asymm, fun _ ↦ t2⟩

end

end Papers.arxiv_2503_01403
