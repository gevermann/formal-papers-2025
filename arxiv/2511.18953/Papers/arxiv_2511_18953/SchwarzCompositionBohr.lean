module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Raju Biswas, Rajib
   Mandal, "Bohr inequalities for holomorphic mappings in higher-dimensional complex Banach
   spaces", arXiv:2511.18953, https://arxiv.org/abs/2511.18953. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18953.KeyLemmas

import PaperLib.Analysis.Complex.Bohr.SchwarzPick

/-!
# Refined Bohr Inequality for Compositions with Higher-Order Schwarz Mappings (`arXiv:2511.18953`)

Formalizes Theorem 3.3 (`\label{Th3}`, `L312–369`) and Example 3.3 (`L371–387`) of Vasudevarao
Allu, Raju Biswas, and Rajib Mandal, *Bohr inequalities for holomorphic mappings in
higher-dimensional complex Banach spaces* (`arXiv:2511.18953`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_18953.bohrCompositionRadius`,
  `Papers.arxiv_2511_18953.bohrCompositionRadius_mem_Ioo`,
  `Papers.arxiv_2511_18953.bohrCompositionRadius_lt_one_third`,
  `Papers.arxiv_2511_18953.bohrCompositionRadius_spec`,
  `Papers.arxiv_2511_18953.bohrCompositionRadius_unique`,
  `Papers.arxiv_2511_18953.bohrCompositionRadius_le_iff`
- `Papers.arxiv_2511_18953.theorem3_composition_bohr`
- `Papers.arxiv_2511_18953.theorem3_sharpness`
- `Papers.arxiv_2511_18953.example_3_3`
- `Papers.arxiv_2511_18953.theorem3_joint_nonvacuity`

## Source correspondence

- `P14_Allu_Biswas_Mandal.tex` (`arXiv:2511.18953`):
  - Theorem 3.3 (`\label{Th3}`, `L312–343`): `bohrCompositionRadius` and
    `theorem3_composition_bohr` (valid for all `m : ℕ` and `1 ≤ k`, bounding linear and quadratic
    Taylor tails separately via `tsum_norm_taylorHomogPoly_le` and
    `tsum_norm_taylorHomogPoly_sq_le` rather than the paper's `Eq. (\ref{c5})`).
  - Theorem 3.3 sharpness (`L344–369`): `theorem3_sharpness`.
  - Example 3.3 (`L371–387`): `example_3_3`.
  - Joint non-vacuity check on `Fin 2 → ℂ`: `theorem3_joint_nonvacuity`.

## Formalization Notes

None affecting Theorem 3.3 or the conclusion of Example 3.3 (Theorem 3.3 holds for all `m : ℕ`
and `1 ≤ k` directly without invoking the paper's `Eq. (\ref{c5})`; in `L380` of Example 3.3,
`((a₂ + r) / (1 + a₂ r))^2` appears where `(a₂ + r^k) / (1 + a₂ r^k)` was intended, while the
limit conclusion for `a₂ → 1⁻` holds unconditionally).
-/

public section

open Filter Metric Set Topology
open scoped Topology

namespace Papers.arxiv_2511_18953

section CompositionRadius

private noncomputable def compRadiusPoly (k : ℕ) (r : ℝ) : ℝ :=
  2 * r * (1 + r ^ k) - (1 - r) * (1 - r ^ k)

private lemma compRadiusPoly_strictMono {k : ℕ} (hk : 1 ≤ k) :
    StrictMonoOn (compRadiusPoly k) (Set.Icc (0 : ℝ) 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hr₁0 : 0 ≤ r₁ := hr₁.1
  have hk_lt : r₁ ^ k < r₂ ^ k := pow_lt_pow_left₀ hlt hr₁0 (by omega)
  have h1 : 2 * r₁ * (1 + r₁ ^ k) < 2 * r₂ * (1 + r₂ ^ k) := by
    have hk_le : 1 + r₁ ^ k ≤ 1 + r₂ ^ k := add_le_add_right hk_lt.le 1
    calc 2 * r₁ * (1 + r₁ ^ k)
        < 2 * r₂ * (1 + r₁ ^ k) := by nlinarith [pow_nonneg hr₁0 k]
      _ ≤ 2 * r₂ * (1 + r₂ ^ k) := by nlinarith [hr₁0.trans hlt.le]
  have h2 : (1 - r₂) * (1 - r₂ ^ k) < (1 - r₁) * (1 - r₁ ^ k) := by
    have h1r₁ : 0 < 1 - r₁ := sub_pos.mpr (hlt.trans_le hr₂.2)
    have h1r₂ : 0 ≤ 1 - r₂ := sub_nonneg.mpr hr₂.2
    have h1rk₂ : 0 ≤ 1 - r₂ ^ k := sub_nonneg.mpr (pow_le_one₀ hr₂.1 hr₂.2)
    nlinarith
  dsimp only [compRadiusPoly]
  linarith

/-- The sharp composition Bohr radius in `(0, 1)` for `1 ≤ k`, defined as the unique positive
root in `(0, 1)` of `(1 - r ^ k) / (1 + r ^ k) - 2 * r / (1 - r) = 0`. -/
noncomputable def bohrCompositionRadius (k : ℕ) : ℝ :=
  bohrRogosinskiRadius k 1 1

/-- When `1 ≤ k`, `bohrCompositionRadius k` lies in `Set.Ioo (0 : ℝ) 1`. -/
theorem bohrCompositionRadius_mem_Ioo {k : ℕ} (hk : 1 ≤ k) :
    bohrCompositionRadius k ∈ Set.Ioo (0 : ℝ) 1 :=
  bohrRogosinskiRadius_mem_Ioo hk le_rfl le_rfl

private lemma compRadiusPoly_bohrCompositionRadius {k : ℕ} (hk : 1 ≤ k) :
    compRadiusPoly k (bohrCompositionRadius k) = 0 := by
  have hspec := bohrRogosinskiRadius_spec hk le_rfl le_rfl
  simp only [Nat.cast_one, div_one, pow_one] at hspec
  exact hspec

/-- Root equation `(1 - r ^ k) / (1 + r ^ k) - 2 * r / (1 - r) = 0` satisfied by
`r = bohrCompositionRadius k` when `1 ≤ k`. -/
theorem bohrCompositionRadius_spec {k : ℕ} (hk : 1 ≤ k) :
    (1 - (bohrCompositionRadius k) ^ k) / (1 + (bohrCompositionRadius k) ^ k) -
      2 * bohrCompositionRadius k / (1 - bohrCompositionRadius k) = 0 := by
  have hmem := bohrCompositionRadius_mem_Ioo hk
  have hpoly := compRadiusPoly_bohrCompositionRadius hk
  have h1r : 1 - bohrCompositionRadius k ≠ 0 := sub_ne_zero.mpr hmem.2.ne'
  have h1rk : 1 + (bohrCompositionRadius k) ^ k ≠ 0 := by
    have : 0 ≤ (bohrCompositionRadius k) ^ k := pow_nonneg hmem.1.le k
    linarith
  dsimp only [compRadiusPoly] at hpoly
  field_simp [h1r, h1rk]
  linarith

/-- Upper bound `bohrCompositionRadius k < 1 / 3` for every `1 ≤ k`. -/
theorem bohrCompositionRadius_lt_one_third {k : ℕ} (hk : 1 ≤ k) :
    bohrCompositionRadius k < 1 / 3 := by
  have hmem := bohrCompositionRadius_mem_Ioo hk
  have hspec := bohrCompositionRadius_spec hk
  have hrk_pos : 0 < (bohrCompositionRadius k) ^ k := pow_pos hmem.1 k
  have h1rk_pos : 0 < 1 + (bohrCompositionRadius k) ^ k := by linarith
  have hlt1 :
      (1 - (bohrCompositionRadius k) ^ k) / (1 + (bohrCompositionRadius k) ^ k) < 1 := by
    rw [div_lt_one h1rk_pos]
    linarith
  have hdiv_lt : 2 * bohrCompositionRadius k / (1 - bohrCompositionRadius k) < 1 := by
    linarith
  have h1r_pos : 0 < 1 - bohrCompositionRadius k := sub_pos.mpr hmem.2
  rw [div_lt_one h1r_pos] at hdiv_lt
  linarith

/-- Uniqueness of `bohrCompositionRadius k` as the root of
`(1 - r ^ k) / (1 + r ^ k) - 2 * r / (1 - r) = 0` in `Set.Ioo (0 : ℝ) 1`. -/
theorem bohrCompositionRadius_unique {k : ℕ} (hk : 1 ≤ k) {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (heq : (1 - r ^ k) / (1 + r ^ k) - 2 * r / (1 - r) = 0) :
    r = bohrCompositionRadius k := by
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr.2.ne'
  have h1rk : 1 + r ^ k ≠ 0 := by
    have : 0 ≤ r ^ k := pow_nonneg hr.1.le k
    linarith
  have hpoly : (2 / ((1 : ℕ) : ℝ)) * r ^ 1 * (1 + r ^ k) - (1 - r) * (1 - r ^ k) = 0 := by
    simp only [Nat.cast_one, div_one, pow_one]
    field_simp [h1r, h1rk] at heq
    linarith
  exact bohrRogosinskiRadius_unique hk le_rfl le_rfl (Ioo_subset_Icc_self hr) hpoly

/-- Monotonicity equivalence on `[0, 1)`: `r ≤ bohrCompositionRadius k` if and only if
`2 * r / (1 - r) ≤ (1 - r ^ k) / (1 + r ^ k)`. -/
theorem bohrCompositionRadius_le_iff {k : ℕ} (hk : 1 ≤ k) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    r ≤ bohrCompositionRadius k ↔ 2 * r / (1 - r) ≤ (1 - r ^ k) / (1 + r ^ k) := by
  have hmem := bohrCompositionRadius_mem_Ioo hk
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have h1rk_pos : 0 < 1 + r ^ k := by positivity
  have hiff : 2 * r / (1 - r) ≤ (1 - r ^ k) / (1 + r ^ k) ↔ compRadiusPoly k r ≤ 0 := by
    rw [div_le_div_iff₀ h1r_pos h1rk_pos]
    dsimp only [compRadiusPoly]
    constructor <;> intro h <;> linarith
  rw [hiff]
  have hpoly0 := compRadiusPoly_bohrCompositionRadius hk
  have hmono := compRadiusPoly_strictMono hk
  constructor
  · intro hr_le
    have hle := hmono.monotoneOn ⟨hr0, hr1.le⟩ ⟨hmem.1.le, hmem.2.le⟩ hr_le
    linarith
  · intro hle
    by_contra hnot
    have hlt : bohrCompositionRadius k < r := lt_of_not_ge hnot
    have hstrict := hmono ⟨hmem.1.le, hmem.2.le⟩ ⟨hr0, hr1.le⟩ hlt
    linarith

end CompositionRadius

section CompositionBohr

/-- Refined Bohr inequality for compositions `F ∘ ν` of a holomorphic mapping
`F : Metric.ball (0 : X) 1 → Metric.closedBall (0 : Fin m → ℂ) 1` with `∀ i, ‖F 0 i‖ = ‖F 0‖`
and a higher-order Schwarz self-map `ν : Metric.ball (0 : X) 1 → Metric.ball (0 : X) 1`
vanishing to order `k ≥ 1` at `0`: the inequality holds for all `‖z‖ ≤ bohrCompositionRadius k`
and all `m : ℕ`. -/
theorem theorem3_composition_bohr {m k : ℕ}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (hk : 1 ≤ k) {F : X → Fin m → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : X) 1))
    (hF_maps : Set.MapsTo F (Metric.ball (0 : X) 1) (Metric.closedBall (0 : Fin m → ℂ) 1))
    (ha : ∀ i : Fin m, ‖F 0 i‖ = ‖F 0‖) {ν : X → X}
    (hν : DifferentiableOn ℂ ν (Metric.ball (0 : X) 1))
    (hν_maps : Set.MapsTo ν (Metric.ball (0 : X) 1) (Metric.ball (0 : X) 1))
    (hν_deriv : ∀ j < k, iteratedFDeriv ℂ j ν 0 = 0) {z : X}
    (hz : ‖z‖ ≤ bohrCompositionRadius k) :
    ‖F (ν z)‖ + (∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖) +
      (1 / (1 + ‖F 0‖) + ‖z‖ / (1 - ‖z‖)) *
        (∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ ^ 2) ≤ 1 := by
  have hlt_third := bohrCompositionRadius_lt_one_third hk
  set r : ℝ := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr_lt_third : r < 1 / 3 := hz.trans_lt hlt_third
  have hr1 : r < 1 := by linarith
  have hz_ball : z ∈ Metric.ball (0 : X) 1 := mem_ball_zero_iff.mpr hr1
  have hνz_ball : ν z ∈ Metric.ball (0 : X) 1 := hν_maps hz_ball
  have h0_le : ‖F 0‖ ≤ 1 := mem_closedBall_zero_iff.mp (hF_maps (mem_ball_self one_pos))
  rcases eq_or_lt_of_le h0_le with h01 | ha_lt
  · have hpoly0 : ∀ n : ℕ, Complex.taylorHomogPoly F (n + 1) z = 0 := fun n ↦
      taylorHomogPoly_eq_zero_of_norm_zero_eq_one hF hF_maps ha h01 z (Nat.succ_pos n)
    have hFν_le : ‖F (ν z)‖ ≤ 1 := mem_closedBall_zero_iff.mp (hF_maps hνz_ball)
    simp_rw [hpoly0]
    simpa using hFν_le
  · set x : ℝ := ‖F 0‖
    have hx0 : 0 ≤ x := norm_nonneg _
    have hνz_le : ‖ν z‖ ≤ r ^ k := by
      simpa [one_mul, r] using lemma_2_5_grahamKohr_higherOrder_schwarz zero_lt_one hk hν
        hν_deriv (fun w hw ↦ mem_ball_zero_iff.mp (hν_maps hw)) hz_ball
    have hFν_sp : ‖F (ν z)‖ ≤ (x + ‖ν z‖) / (1 + x * ‖ν z‖) :=
      lemma_2_4_banach_schwarzPick hF hF_maps hνz_ball
    have hFν_le : ‖F (ν z)‖ ≤ (x + r ^ k) / (1 + x * r ^ k) := by
      refine hFν_sp.trans ?_
      have hd1 : 0 < 1 + x * ‖ν z‖ := by positivity
      have hd2 : 0 < 1 + x * r ^ k := by positivity
      have h1x2 : 0 ≤ 1 - x ^ 2 := by nlinarith
      have hdiff : 0 ≤ r ^ k - ‖ν z‖ := sub_nonneg.mpr hνz_le
      rw [div_le_div_iff₀ hd1 hd2]
      nlinarith
    have htail1 : ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ ≤
        (1 - x ^ 2) * r / (1 - r) :=
      tsum_norm_taylorHomogPoly_le hF hF_maps ha hz_ball
    have htail2 : ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ ^ 2 ≤
        (1 - x ^ 2) ^ 2 * r ^ 2 / (1 - r ^ 2) :=
      tsum_norm_taylorHomogPoly_sq_le hF hF_maps ha hz_ball
    have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
    have h1r2_pos : 0 < 1 - r ^ 2 := sub_pos.mpr (pow_lt_one₀ hr0 hr1 two_ne_zero)
    have hc_nn : 0 ≤ 1 / (1 + x) + r / (1 - r) := by positivity
    have hcomb : ‖F (ν z)‖ + (∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖) +
        (1 / (1 + x) + r / (1 - r)) *
          (∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ ^ 2) ≤
        (x + r ^ k) / (1 + x * r ^ k) + (1 - x ^ 2) * r / (1 - r) +
          (1 / (1 + x) + r / (1 - r)) * ((1 - x ^ 2) ^ 2 * r ^ 2 / (1 - r ^ 2)) := by
      gcongr
    refine hcomb.trans ?_
    have hkr : 2 * r / (1 - r) ≤ (1 - r ^ k) / (1 + r ^ k) :=
      (bohrCompositionRadius_le_iff hk hr0 hr1).mp hz
    have h1xrk_pos : 0 < 1 + x * r ^ k := by positivity
    have hden_le : 1 + x * r ^ k ≤ 1 + r ^ k := by
      gcongr
      exact mul_le_of_le_one_left (pow_nonneg hr0 k) ha_lt.le
    have hrk_nn : 0 ≤ 1 - r ^ k := sub_nonneg.mpr (pow_le_one₀ hr0 hr1.le)
    have hcmp_rk : (1 - r ^ k) / (1 + r ^ k) ≤ (1 - r ^ k) / (1 + x * r ^ k) :=
      div_le_div_of_nonneg_left hrk_nn h1xrk_pos hden_le
    have h2r_le : 2 * r / (1 - r) ≤ (1 - r ^ k) / (1 + x * r ^ k) := hkr.trans hcmp_rk
    have h1x_pos : 0 < 1 - x := sub_pos.mpr ha_lt
    have hlead : (x + r ^ k) / (1 + x * r ^ k) ≤ 1 - (1 - x) * (2 * r / (1 - r)) := by
      have hid : (x + r ^ k) / (1 + x * r ^ k) =
          1 - (1 - x) * (1 - r ^ k) / (1 + x * r ^ k) := by
        field_simp [h1xrk_pos.ne']
        ring
      have hmul := mul_le_mul_of_nonneg_left h2r_le h1x_pos.le
      rw [hid, mul_div_assoc (1 - x) (1 - r ^ k) (1 + x * r ^ k)]
      linarith
    have h1x_add : 1 + x ≠ 0 := by positivity
    have h1r_add : 1 + r ≠ 0 := by positivity
    have hrem : 1 - (1 - x) * (2 * r / (1 - r)) + (1 - x ^ 2) * r / (1 - r) +
        (1 / (1 + x) + r / (1 - r)) * ((1 - x ^ 2) ^ 2 * r ^ 2 / (1 - r ^ 2)) =
        1 + (1 - x) ^ 2 * r * (r ^ 2 + r + x * r + x * r ^ 2 + x ^ 2 * r ^ 2 - 1) /
          ((1 - r) ^ 2 * (1 + r)) := by
      field_simp [h1r_pos.ne', h1r2_pos.ne', h1x_add, h1r_add]
      ring
    have hpoly_nonpos : r ^ 2 + r + x * r + x * r ^ 2 + x ^ 2 * r ^ 2 - 1 ≤ 0 := by
      have hx_le1 : x ≤ 1 := ha_lt.le
      have hxr : x * r ≤ r := mul_le_of_le_one_left hr0 hx_le1
      have hxr2 : x * r ^ 2 ≤ r ^ 2 := mul_le_of_le_one_left (sq_nonneg r) hx_le1
      have hx2r2 : x ^ 2 * r ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg r, sq_nonneg x]
      have hr_bound : 3 * r ^ 2 + 2 * r ≤ 1 := by nlinarith
      linarith
    have hfrac_nonpos :
        (1 - x) ^ 2 * r * (r ^ 2 + r + x * r + x * r ^ 2 + x ^ 2 * r ^ 2 - 1) /
          ((1 - r) ^ 2 * (1 + r)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg _) hr0) hpoly_nonpos)
        (by positivity)
    linarith

private noncomputable def moebiusAdd (a : ℝ) (t : ℂ) : ℂ :=
  Complex.blaschkeInvol a (-t)

private lemma moebiusAdd_apply (a : ℝ) (t : ℂ) :
    moebiusAdd a t = ((a : ℂ) + t) / (1 + (a : ℂ) * t) := by
  simp only [moebiusAdd, Complex.blaschkeInvol_apply]
  ring

private lemma differentiableOn_moebiusAdd {a : ℝ} (ha : |a| < 1) :
    DifferentiableOn ℂ (moebiusAdd a) (Metric.ball (0 : ℂ) 1) := by
  refine (Complex.differentiableOn_blaschkeInvol ha).comp differentiable_neg.differentiableOn ?_
  intro t ht
  simpa [mem_ball_zero_iff] using ht

private lemma mapsTo_closedBall_moebiusAdd {a : ℝ} (ha : |a| < 1) :
    Set.MapsTo (moebiusAdd a) (Metric.ball (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1) := by
  intro t ht
  have ht_neg : -t ∈ Metric.ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using ht
  exact Complex.mapsTo_closedBall_blaschkeInvol ha ht_neg

private lemma norm_taylorCoeffZero_moebiusAdd {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖Complex.taylorCoeffZero (moebiusAdd a) n‖ = (1 - a ^ 2) * a ^ (n - 1) := by
  have htc : Complex.taylorCoeffZero (moebiusAdd a) n =
      (-1 : ℂ) ^ n * Complex.taylorCoeffZero (Complex.blaschkeInvol a) n := by
    rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def]
    change iteratedDeriv n (fun t : ℂ ↦ Complex.blaschkeInvol a (-t)) 0 / (n.factorial : ℂ) = _
    rw [iteratedDeriv_comp_neg, neg_zero, smul_eq_mul]
    ring
  rw [htc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.taylorCoeffZero_blaschkeInvol a hn, norm_neg, norm_mul, norm_pow,
    Complex.norm_of_nonneg ha0]
  have h1a : ‖(1 : ℂ) - (a : ℂ) ^ 2‖ = 1 - a ^ 2 := by
    rw [show (1 : ℂ) - (a : ℂ) ^ 2 = ((1 - a ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_of_nonneg (by nlinarith)]
  rw [h1a, mul_comm]

/-- Sharpness of `bohrCompositionRadius k`: for `[NeZero m]`, nontrivial complex normed space
`X`, `1 ≤ k`, and any `r ∈ Set.Ioo (bohrCompositionRadius k) 1`, there exist `F`, `ν`, and
`z` with `‖z‖ = r` satisfying all mapping and vanishing hypotheses while strictly violating the
composition Bohr inequality. -/
theorem theorem3_sharpness {m k : ℕ} [NeZero m]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [Nontrivial X]
    (hk : 1 ≤ k) {r : ℝ} (hr : r ∈ Set.Ioo (bohrCompositionRadius k) 1) :
    ∃ (F : X → Fin m → ℂ) (ν : X → X) (z : X),
      DifferentiableOn ℂ F (Metric.ball (0 : X) 1) ∧
      Set.MapsTo F (Metric.ball (0 : X) 1) (Metric.closedBall (0 : Fin m → ℂ) 1) ∧
      (∀ i : Fin m, ‖F 0 i‖ = ‖F 0‖) ∧
      DifferentiableOn ℂ ν (Metric.ball (0 : X) 1) ∧
      Set.MapsTo ν (Metric.ball (0 : X) 1) (Metric.ball (0 : X) 1) ∧
      (∀ j < k, iteratedFDeriv ℂ j ν 0 = 0) ∧
      z ∈ Metric.ball (0 : X) 1 ∧ ‖z‖ = r ∧
      1 < ‖F (ν z)‖ + (∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖) +
        (1 / (1 + ‖F 0‖) + ‖z‖ / (1 - ‖z‖)) *
          (∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ ^ 2) := by
  have hr_mem := bohrCompositionRadius_mem_Ioo hk
  have hr0 : 0 < r := hr_mem.1.trans hr.1
  have hr1 : r < 1 := hr.2
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have h1rk_pos : 0 < 1 + r ^ k := by positivity
  have hpos_lim : 0 < -(1 - r ^ k) / (1 + r ^ k) + 2 * r / (1 - r) := by
    have hnot : ¬ (r ≤ bohrCompositionRadius k) := not_le_of_gt hr.1
    rw [bohrCompositionRadius_le_iff hk hr0.le hr1, not_le] at hnot
    rw [neg_div]
    linarith
  let q : ℝ → ℝ := fun a ↦ -(1 - r ^ k) / (1 + a * r ^ k) + (1 + a) * r / (1 - r)
  have hcont : ContinuousAt q 1 := by
    refine ContinuousAt.add ?_ ?_
    · exact ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using h1rk_pos.ne')
    · exact ContinuousAt.div (by fun_prop) (by fun_prop) h1r_pos.ne'
  have hlim : Tendsto q (𝓝[<] (1 : ℝ)) (𝓝 (-(1 - r ^ k) / (1 + r ^ k) + 2 * r / (1 - r))) := by
    have hq1 : q 1 = -(1 - r ^ k) / (1 + r ^ k) + 2 * r / (1 - r) := by
      simp only [q, one_mul, one_add_one_eq_two]
    simpa [hq1] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨lam, hlam_pos, hlam_mem⟩ :=
    ((hlim.eventually (lt_mem_nhds hpos_lim)).and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have hlam0 : 0 < lam := hlam_mem.1
  have hlam1 : lam < 1 := hlam_mem.2
  have hlam_abs : |lam| < 1 := by rw [abs_of_pos hlam0]; exact hlam1
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : X)
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀
  let z₀ : X := ((‖w₀‖⁻¹ : ℝ) : ℂ) • w₀
  have hz₀_norm : ‖z₀‖ = 1 := by
    simp [z₀, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw₀_pos.le),
      inv_mul_cancel₀ hw₀_pos.ne']
  have hz₀_ne : z₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hz₀_norm]; exact one_ne_zero)
  obtain ⟨l, hl⟩ := nonempty_supportingSet hz₀_ne
  obtain ⟨hl_norm, hl_z₀⟩ := mem_supportingSet_iff.mp hl
  rw [hz₀_norm, Complex.ofReal_one] at hl_z₀
  let g : Fin m → ℂ → ℂ := fun _ t ↦ moebiusAdd lam t
  let F : X → Fin m → ℂ := piCompDual g l
  let ν : X → X := Complex.rankOneSchwarzMap l k
  let z : X := (r : ℂ) • z₀
  have hz_norm : ‖z‖ = r := by
    simp [z, norm_smul, Real.norm_of_nonneg hr0.le, hz₀_norm]
  have hz_ball : z ∈ Metric.ball (0 : X) 1 := mem_ball_zero_iff.mpr (by rw [hz_norm]; exact hr1)
  have hg_diff : ∀ i : Fin m, DifferentiableOn ℂ (g i) (Metric.ball (0 : ℂ) 1) :=
    fun _ ↦ differentiableOn_moebiusAdd hlam_abs
  have hg_maps : ∀ i : Fin m,
      Set.MapsTo (g i) (Metric.ball (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1) :=
    fun _ ↦ mapsTo_closedBall_moebiusAdd hlam_abs
  have hF0 : F 0 = fun _ ↦ (lam : ℂ) := by
    ext i
    simp [F, g, moebiusAdd]
  have hF0_norm : ‖F 0‖ = lam := by
    rw [hF0, pi_norm_const, Complex.norm_of_nonneg hlam0.le]
  have ha_eq : ∀ i : Fin m, ‖F 0 i‖ = ‖F 0‖ := fun i ↦ by
    rw [hF0_norm, hF0, Complex.norm_of_nonneg hlam0.le]
  have hνz : ν z = ((r ^ k : ℝ) : ℂ) • z₀ :=
    Complex.rankOneSchwarzMap_real_smul hk hl_z₀ r
  have hl_νz : l (ν z) = ((r ^ k : ℝ) : ℂ) := by
    rw [hνz, map_smul, hl_z₀, smul_eq_mul, mul_one]
  have hFνz : F (ν z) = fun _ ↦ (((lam + r ^ k) / (1 + lam * r ^ k) : ℝ) : ℂ) := by
    ext i
    dsimp only [F]
    rw [piCompDual_apply]
    dsimp only [g]
    rw [hl_νz, moebiusAdd, Complex.blaschkeInvol_neg_ofReal]
  have hFνz_norm : ‖F (ν z)‖ = (lam + r ^ k) / (1 + lam * r ^ k) := by
    rw [hFνz, pi_norm_const, Complex.norm_of_nonneg (by positivity)]
  have hl_z : l z = (r : ℂ) := by
    simp [z, hl_z₀]
  have hterm (n : ℕ) : ‖Complex.taylorHomogPoly F (n + 1) z‖ =
      ((1 - lam ^ 2) * r) * (lam * r) ^ n := by
    have hpoly : Complex.taylorHomogPoly F (n + 1) z =
        fun _ ↦ Complex.taylorCoeffZero (moebiusAdd lam) (n + 1) * (r : ℂ) ^ (n + 1) := by
      ext i
      rw [taylorHomogPoly_piCompDual hg_diff hl_norm.le (n + 1) z i, hl_z]
    rw [hpoly, pi_norm_const, norm_mul, norm_pow,
      norm_taylorCoeffZero_moebiusAdd hlam0.le hlam1.le (Nat.succ_pos n),
      Complex.norm_of_nonneg hr0.le, Nat.succ_sub_one, pow_succ, mul_pow]
    ring
  have hlam_r : lam * r < 1 := by nlinarith
  have hsum1 : ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ =
      (1 - lam ^ 2) * r / (1 - lam * r) := by
    simp_rw [hterm, tsum_mul_left,
      tsum_geometric_of_lt_one (mul_nonneg hlam0.le hr0.le) hlam_r, div_eq_mul_inv]
  have hsum2 : ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ ^ 2 =
      (1 - lam ^ 2) ^ 2 * r ^ 2 / (1 - lam ^ 2 * r ^ 2) := by
    have hsq (n : ℕ) : ‖Complex.taylorHomogPoly F (n + 1) z‖ ^ 2 =
        ((1 - lam ^ 2) ^ 2 * r ^ 2) * (lam ^ 2 * r ^ 2) ^ n := by
      rw [hterm n]
      ring
    have hlam2 : lam ^ 2 < 1 := by nlinarith
    have hr2 : r ^ 2 < 1 := by nlinarith
    have hlam2_r2 : lam ^ 2 * r ^ 2 < 1 := by nlinarith
    simp_rw [hsq, tsum_mul_left,
      tsum_geometric_of_lt_one (mul_nonneg (sq_nonneg lam) (sq_nonneg r)) hlam2_r2,
      div_eq_mul_inv]
  have hlhs_eq : ‖F (ν z)‖ + (∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖) +
      (1 / (1 + ‖F 0‖) + ‖z‖ / (1 - ‖z‖)) *
        (∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ ^ 2) =
      1 + (1 - lam) * q lam := by
    rw [hFνz_norm, hsum1, hsum2, hF0_norm, hz_norm]
    have h1lam_add : 1 + lam ≠ 0 := by positivity
    have h1lamrk : 1 + lam * r ^ k ≠ 0 := by positivity
    have h1lamr : 1 - lam * r ≠ 0 := sub_ne_zero.mpr hlam_r.ne'
    have h1lam2r2 : 1 - lam ^ 2 * r ^ 2 ≠ 0 := by nlinarith [sq_nonneg lam, sq_nonneg r]
    dsimp only [q]
    field_simp [h1r_pos.ne', h1lam_add, h1lamrk, h1lamr, h1lam2r2]
    ring
  refine ⟨F, ν, z,
    differentiableOn_piCompDual hg_diff hl_norm.le,
    mapsTo_piCompDual_closedBall hg_maps hl_norm.le,
    ha_eq,
    (Complex.differentiable_rankOneSchwarzMap l k).differentiableOn,
    Complex.mapsTo_ball_rankOneSchwarzMap hl_norm.le k,
    Complex.iteratedFDeriv_rankOneSchwarzMap_zero_eq_zero l k,
    hz_ball, hz_norm, ?_⟩
  rw [hlhs_eq]
  have hmul_pos : 0 < (1 - lam) * q lam := mul_pos (sub_pos.mpr hlam1) hlam_pos
  linarith

/-- Non-uniform initial modulus counterexample showing the necessity of `∀ i, ‖F 0 i‖ = ‖F 0‖`:
for any `z₀` on the unit sphere, `l ∈ supportingSet z₀`, `1 ≤ k`, `a₁ ∈ (0, 1)`, and
`r ∈ (0, 1)`, there exists `δ ∈ (a₁, 1)` such that for all `a₂ ∈ (δ, 1)`, the map
`F z = ![(a₁ + l z)/(1 + a₁ l z), (a₂ + l z)/(1 + a₂ l z)]` and `ν = rankOneSchwarzMap l k`
satisfy all mapping and vanishing hypotheses while violating the composition Bohr inequality at
`z = (r : ℂ) • z₀`. -/
theorem example_3_3 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {z₀ : X} (hz₀ : ‖z₀‖ = 1) {l : StrongDual ℂ X} (hl : l ∈ supportingSet z₀)
    {k : ℕ} (hk : 1 ≤ k) {a₁ : ℝ} (ha₁ : a₁ ∈ Set.Ioo (0 : ℝ) 1)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ δ ∈ Set.Ioo a₁ 1, ∀ a₂ ∈ Set.Ioo δ 1,
      let F : X → Fin 2 → ℂ := fun z ↦
        ![((a₁ : ℂ) + l z) / (1 + (a₁ : ℂ) * l z),
          ((a₂ : ℂ) + l z) / (1 + (a₂ : ℂ) * l z)]
      let ν : X → X := Complex.rankOneSchwarzMap l k
      let z : X := (r : ℂ) • z₀
      DifferentiableOn ℂ F (Metric.ball (0 : X) 1) ∧
      Set.MapsTo F (Metric.ball (0 : X) 1) (Metric.closedBall (0 : Fin 2 → ℂ) 1) ∧
      ¬ (∀ i : Fin 2, ‖F 0 i‖ = ‖F 0‖) ∧
      DifferentiableOn ℂ ν (Metric.ball (0 : X) 1) ∧
      Set.MapsTo ν (Metric.ball (0 : X) 1) (Metric.ball (0 : X) 1) ∧
      (∀ j < k, iteratedFDeriv ℂ j ν 0 = 0) ∧
      z ∈ Metric.ball (0 : X) 1 ∧ ‖z‖ = r ∧
      1 < ‖F (ν z)‖ + (∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖) +
        (1 / (1 + ‖F 0‖) + ‖z‖ / (1 - ‖z‖)) *
          (∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ ^ 2) := by
  have ha₁_0 : 0 < a₁ := ha₁.1
  have ha₁_1 : a₁ < 1 := ha₁.2
  have hr0 : 0 < r := hr.1
  have hr1 : r < 1 := hr.2
  have hl_norm : ‖l‖ = 1 := (mem_supportingSet_iff.mp hl).1
  have hl_z₀ : l z₀ = 1 := by
    have h := (mem_supportingSet_iff.mp hl).2
    rwa [hz₀, Complex.ofReal_one] at h
  let δ : ℝ := max ((a₁ + 1) / 2) (1 - (1 - a₁ ^ 2) * r / 2)
  have hδ_gt : a₁ < δ := lt_max_of_lt_left (by linarith)
  have hδ_lt : δ < 1 := by
    refine max_lt (by linarith) ?_
    have h1a₁ : 0 < 1 - a₁ ^ 2 := by nlinarith
    have : 0 < (1 - a₁ ^ 2) * r / 2 := by nlinarith
    linarith
  refine ⟨δ, ⟨hδ_gt, hδ_lt⟩, fun a₂ ha₂ ↦ ?_⟩
  have ha₂_gt_δ : δ < a₂ := ha₂.1
  have ha₂_1 : a₂ < 1 := ha₂.2
  have ha₂_gt_a₁ : a₁ < a₂ := hδ_gt.trans ha₂_gt_δ
  have ha₂_0 : 0 < a₂ := ha₁_0.trans ha₂_gt_a₁
  have ha₁_abs : |a₁| < 1 := by rw [abs_of_pos ha₁_0]; exact ha₁_1
  have ha₂_abs : |a₂| < 1 := by rw [abs_of_pos ha₂_0]; exact ha₂_1
  let g : Fin 2 → ℂ → ℂ := ![moebiusAdd a₁, moebiusAdd a₂]
  let F : X → Fin 2 → ℂ := fun z ↦
    ![((a₁ : ℂ) + l z) / (1 + (a₁ : ℂ) * l z),
      ((a₂ : ℂ) + l z) / (1 + (a₂ : ℂ) * l z)]
  have hF_eq : F = piCompDual g l := by
    ext z i
    fin_cases i <;> simp [F, g, piCompDual_apply, moebiusAdd_apply]
  have hg_diff : ∀ i : Fin 2, DifferentiableOn ℂ (g i) (Metric.ball (0 : ℂ) 1) := by
    intro i
    fin_cases i
    · exact differentiableOn_moebiusAdd ha₁_abs
    · exact differentiableOn_moebiusAdd ha₂_abs
  have hg_maps : ∀ i : Fin 2,
      Set.MapsTo (g i) (Metric.ball (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1) := by
    intro i
    fin_cases i
    · exact mapsTo_closedBall_moebiusAdd ha₁_abs
    · exact mapsTo_closedBall_moebiusAdd ha₂_abs
  have hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : X) 1) := by
    rw [hF_eq]; exact differentiableOn_piCompDual hg_diff hl_norm.le
  have hF_maps : Set.MapsTo F (Metric.ball (0 : X) 1) (Metric.closedBall (0 : Fin 2 → ℂ) 1) := by
    rw [hF_eq]; exact mapsTo_piCompDual_closedBall hg_maps hl_norm.le
  have hnot_unif : ¬ (∀ i : Fin 2, ‖F 0 i‖ = ‖F 0‖) := by
    intro h
    have h0 := h 0
    have h1 := h 1
    have hF0_0 : ‖F 0 0‖ = a₁ := by
      simp [F, abs_of_pos ha₁_0]
    have hF0_1 : ‖F 0 1‖ = a₂ := by
      simp [F, abs_of_pos ha₂_0]
    linarith
  let ν : X → X := Complex.rankOneSchwarzMap l k
  let z : X := (r : ℂ) • z₀
  have hz_norm : ‖z‖ = r := by
    simp [z, norm_smul, Real.norm_of_nonneg hr0.le, hz₀]
  have hz_ball : z ∈ Metric.ball (0 : X) 1 := mem_ball_zero_iff.mpr (by rw [hz_norm]; exact hr1)
  have hνz : ν z = ((r ^ k : ℝ) : ℂ) • z₀ :=
    Complex.rankOneSchwarzMap_real_smul hk hl_z₀ r
  have hl_νz : l (ν z) = ((r ^ k : ℝ) : ℂ) := by
    rw [hνz, map_smul, hl_z₀, smul_eq_mul, mul_one]
  have hFνz_ge : (a₂ + r ^ k) / (1 + a₂ * r ^ k) ≤ ‖F (ν z)‖ := by
    have hcoord : F (ν z) 1 = (((a₂ + r ^ k) / (1 + a₂ * r ^ k) : ℝ) : ℂ) := by
      simp only [F, Matrix.cons_val_one, Matrix.cons_val_fin_one, hl_νz]
      push_cast
      rfl
    have hnorm1 : ‖F (ν z) 1‖ = (a₂ + r ^ k) / (1 + a₂ * r ^ k) := by
      rw [hcoord, Complex.norm_of_nonneg (by positivity)]
    rw [← hnorm1]
    exact norm_le_pi_norm (F (ν z)) 1
  have hl_z : l z = (r : ℂ) := by simp [z, hl_z₀]
  have hP1_ge : (1 - a₁ ^ 2) * r ≤ ‖Complex.taylorHomogPoly F (0 + 1) z‖ := by
    have hcoord : Complex.taylorHomogPoly F (0 + 1) z 0 =
        Complex.taylorCoeffZero (moebiusAdd a₁) 1 * (r : ℂ) := by
      rw [hF_eq, taylorHomogPoly_piCompDual hg_diff hl_norm.le 1 z 0, hl_z]
      simp [g]
    have hnorm0 : ‖Complex.taylorHomogPoly F (0 + 1) z 0‖ = (1 - a₁ ^ 2) * r := by
      rw [hcoord, norm_mul, norm_taylorCoeffZero_moebiusAdd ha₁_0.le ha₁_1.le le_rfl,
        Complex.norm_of_nonneg hr0.le, Nat.sub_self, pow_zero, mul_one]
    rw [← hnorm0]
    exact norm_le_pi_norm (Complex.taylorHomogPoly F (0 + 1) z) 0
  have hsum_ge : (1 - a₁ ^ 2) * r ≤ ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ := by
    have hs := summable_norm_taylorHomogPoly hF_diff hF_maps hz_ball
    exact hP1_ge.trans (hs.le_tsum 0 fun _ _ ↦ norm_nonneg _)
  have hquad_nn : 0 ≤ (1 / (1 + ‖F 0‖) + ‖z‖ / (1 - ‖z‖)) *
      (∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ ^ 2) := by
    have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr (by rw [hz_norm]; exact hr1)
    exact mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ sq_nonneg _)
  have hgap : 1 - a₂ < (1 - a₁ ^ 2) * r := by
    have hle : 1 - (1 - a₁ ^ 2) * r / 2 ≤ δ := le_max_right _ _
    have hpos : 0 < (1 - a₁ ^ 2) * r := by nlinarith [sq_nonneg a₁]
    linarith
  have hstrict : 1 < (a₂ + r ^ k) / (1 + a₂ * r ^ k) + (1 - a₁ ^ 2) * r := by
    have h1a₂rk_pos : 0 < 1 + a₂ * r ^ k := by positivity
    rw [← sub_pos]
    have hid : (a₂ + r ^ k) / (1 + a₂ * r ^ k) + (1 - a₁ ^ 2) * r - 1 =
        ((1 - a₁ ^ 2) * r * (1 + a₂ * r ^ k) - (1 - a₂) * (1 - r ^ k)) /
          (1 + a₂ * r ^ k) := by
      field_simp [h1a₂rk_pos.ne']
      ring
    rw [hid]
    refine div_pos ?_ h1a₂rk_pos
    have hrk_nn : 0 ≤ r ^ k := pow_nonneg hr0.le k
    have hrk_le : r ^ k ≤ 1 := pow_le_one₀ hr0.le hr1.le
    have h1 : (1 - a₂) * (1 - r ^ k) ≤ 1 - a₂ :=
      mul_le_of_le_one_right (sub_nonneg.mpr ha₂_1.le) (sub_le_self 1 hrk_nn)
    have h2 : (1 - a₁ ^ 2) * r ≤ (1 - a₁ ^ 2) * r * (1 + a₂ * r ^ k) :=
      le_mul_of_one_le_right (by nlinarith [sq_nonneg a₁]) (by nlinarith)
    linarith
  refine ⟨hF_diff, hF_maps, hnot_unif,
    (Complex.differentiable_rankOneSchwarzMap l k).differentiableOn,
    Complex.mapsTo_ball_rankOneSchwarzMap hl_norm.le k,
    Complex.iteratedFDeriv_rankOneSchwarzMap_zero_eq_zero l k,
    hz_ball, hz_norm, ?_⟩
  linarith

end CompositionBohr

section SanityChecks

/-- Joint non-vacuity check on `Fin 2 → ℂ` (`m = 2`, `k = 2`) with non-constant `F`,
nonzero `ν`, and nonzero `z` satisfying all hypotheses and the conclusion of
`theorem3_composition_bohr`. -/
theorem theorem3_joint_nonvacuity :
    ∃ (F : (Fin 2 → ℂ) → Fin 2 → ℂ) (ν : (Fin 2 → ℂ) → (Fin 2 → ℂ)) (z : Fin 2 → ℂ),
      DifferentiableOn ℂ F (Metric.ball (0 : Fin 2 → ℂ) 1) ∧
      Set.MapsTo F (Metric.ball (0 : Fin 2 → ℂ) 1) (Metric.closedBall (0 : Fin 2 → ℂ) 1) ∧
      (∀ i : Fin 2, ‖F 0 i‖ = ‖F 0‖) ∧
      F z ≠ F 0 ∧
      DifferentiableOn ℂ ν (Metric.ball (0 : Fin 2 → ℂ) 1) ∧
      Set.MapsTo ν (Metric.ball (0 : Fin 2 → ℂ) 1) (Metric.ball (0 : Fin 2 → ℂ) 1) ∧
      (∀ j < 2, iteratedFDeriv ℂ j ν 0 = 0) ∧
      ν z ≠ 0 ∧ z ≠ 0 ∧ ‖z‖ ≤ bohrCompositionRadius 2 ∧
      ‖F (ν z)‖ + (∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖) +
        (1 / (1 + ‖F 0‖) + ‖z‖ / (1 - ‖z‖)) *
          (∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ ^ 2) ≤ 1 := by
  let l : StrongDual ℂ (Fin 2 → ℂ) := ContinuousLinearMap.proj 0
  have hl_norm : ‖l‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    simpa [l, one_mul] using norm_le_pi_norm v 0
  let F : (Fin 2 → ℂ) → Fin 2 → ℂ :=
    fun v ↦ ![(1 / 2 : ℂ) + (1 / 2 : ℂ) * v 0, -(1 / 2 : ℂ) + (1 / 2 : ℂ) * v 1]
  have hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : Fin 2 → ℂ) 1) := by
    rw [differentiableOn_pi]
    intro i
    fin_cases i
    · exact ((differentiable_const _).add
        ((differentiable_const _).mul (differentiable_apply 0))).differentiableOn
    · exact ((differentiable_const _).add
        ((differentiable_const _).mul (differentiable_apply 1))).differentiableOn
  have hF_maps : Set.MapsTo F (Metric.ball (0 : Fin 2 → ℂ) 1)
      (Metric.closedBall (0 : Fin 2 → ℂ) 1) := by
    intro v hv
    rw [mem_ball_zero_iff] at hv
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hvi : ‖v i‖ < 1 := (norm_le_pi_norm v i).trans_lt hv
    fin_cases i
    · calc ‖F v 0‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖(1 / 2 : ℂ) * v 0‖ := norm_add_le _ _
        _ = 1 / 2 + 1 / 2 * ‖v 0‖ := by simp
        _ ≤ 1 := by nlinarith [norm_le_pi_norm v 0]
    · calc ‖F v 1‖ ≤ ‖-(1 / 2 : ℂ)‖ + ‖(1 / 2 : ℂ) * v 1‖ := norm_add_le _ _
        _ = 1 / 2 + 1 / 2 * ‖v 1‖ := by simp
        _ ≤ 1 := by nlinarith [norm_le_pi_norm v 1]
  have hF0_norm : ‖F 0‖ = 1 / 2 := by
    have hle : ‖F 0‖ ≤ 1 / 2 := by
      rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      fin_cases i <;> simp [F]
    have hge : 1 / 2 ≤ ‖F 0‖ := by
      have h0 := norm_le_pi_norm (F 0) 0
      simpa [F] using h0
    linarith
  have ha : ∀ i : Fin 2, ‖F 0 i‖ = ‖F 0‖ := by
    intro i
    rw [hF0_norm]
    fin_cases i <;> simp [F]
  let ν : (Fin 2 → ℂ) → (Fin 2 → ℂ) := Complex.rankOneSchwarzMap l 2
  let z : Fin 2 → ℂ := ![(1 / 4 : ℂ), 0]
  have hz_norm : ‖z‖ = 1 / 4 := by
    have hle : ‖z‖ ≤ 1 / 4 := by
      rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      fin_cases i <;> simp [z]
    have hge : 1 / 4 ≤ ‖z‖ := by
      have h0 := norm_le_pi_norm z 0
      simpa [z] using h0
    linarith
  have hz_le : ‖z‖ ≤ bohrCompositionRadius 2 := by
    rw [hz_norm, bohrCompositionRadius_le_iff (by omega) (by norm_num) (by norm_num)]
    norm_num
  have hFz_ne : F z ≠ F 0 := by
    intro h
    have h0 := congrFun h 0
    simp [F, z] at h0
  have hνz_ne : ν z ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [ν, Complex.rankOneSchwarzMap_apply, l, z] at h0
  have hz_ne : z ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [z] at h0
  have hν_diff : DifferentiableOn ℂ ν (Metric.ball (0 : Fin 2 → ℂ) 1) :=
    (Complex.differentiable_rankOneSchwarzMap l 2).differentiableOn
  have hν_maps : Set.MapsTo ν (Metric.ball (0 : Fin 2 → ℂ) 1) (Metric.ball (0 : Fin 2 → ℂ) 1) :=
    Complex.mapsTo_ball_rankOneSchwarzMap hl_norm 2
  have hν_deriv : ∀ j < 2, iteratedFDeriv ℂ j ν 0 = 0 :=
    Complex.iteratedFDeriv_rankOneSchwarzMap_zero_eq_zero l 2
  exact ⟨F, ν, z, hF_diff, hF_maps, ha, hFz_ne, hν_diff, hν_maps, hν_deriv,
    hνz_ne, hz_ne, hz_le,
    theorem3_composition_bohr (by omega) hF_diff hF_maps ha hν_diff hν_maps hν_deriv hz_le⟩

end SanityChecks

end Papers.arxiv_2511_18953
