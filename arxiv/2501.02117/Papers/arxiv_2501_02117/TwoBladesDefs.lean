module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saber Jafarizadeh, "Fastest mixing
   reversible Markov chain on friendship graph: Trade-off between transition probabilities among
   friends and convergence rate", arXiv:2501.02117 (v1), https://arxiv.org/abs/2501.02117, DOI:
   https://doi.org/10.1016/j.sysconle.2019.07.001. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02117.StarCompression

/-!
# Two-Blade Friendship Graph ($m = 2$): Definitions, Star Quadratic Forms, and Global Lower Bounds

This module establishes the foundational definitions, $3 \times 3$ star Rayleigh characterization,
global feasibility-only lower bounds over all (possibly unbalanced) weight matrices on
$\mathcal{F}_2$, and spoke-balance rigidity lemma for the $m = 2$ case (Sections 3.1 and 4.2,
`\subsection{Case of $m=2$}`) of Saber Jafarizadeh, *"Fastest mixing reversible Markov chain on
friendship graph: Trade-off between transition probabilities among friends and convergence rate"*
(arXiv:2501.02117v1) in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_02117.twoBladeS`, `twoBladeB`, `twoBladeA`, `twoBladeA0`,
  `twoBladeSlemI`, `twoBladeSlemII`: canonical $m = 2$ blade quantities and candidate optimal SLEMs.
* `Papers.arxiv_2501_02117.twoBlade_starSlem_le_iff`: exact $2 \times 2$ quadratic-form
  equivalence for `slem (starEquilibria π) (starWeightMatrix (starEquilibria π) μ) ≤ s`.
* `Papers.arxiv_2501_02117.twoBladeSlemI_le_slem_of_feasible` and
  `Papers.arxiv_2501_02117.twoBladeSlemII_le_slem_of_feasible`: global lower bounds
  $\mathrm{SLEM}(q) \ge \sqrt{A_1 A_2}$ and $\mathrm{SLEM}(q) \ge (4 S_1 S_2 - \pi_0^2)/A_0$
  holding for **all** feasible friendship weights $q$ (with no spoke-balance assumption).
* `Papers.arxiv_2501_02117.hasBalancedSpokeRatios_of_deflated_eigenvector`: spoke-balance and
  rate-uniqueness rigidity from any deflated eigenvector lifted from a star vector $w$.

## Source correspondence

* Sections 3.1 and 4.2 (`\subsection{Case of $m=2$}`), Eqs. `(eq:Eq201810132576)` and
  `(eq:Eq201810142678)`: `twoBladeSlemI`, `twoBladeSlemII`, `twoBladeSlemI_le_slem_of_feasible`,
  `twoBladeSlemII_le_slem_of_feasible`.
-/

public section

open Matrix Finset

namespace Papers.arxiv_2501_02117

/-! ### Canonical $m = 2$ Blade Quantities -/

/-- Blade equilibrium sum $S_i = \pi_{2i-1} + \pi_{2i}$ for $m = 2$ ($i \in \{0, 1\}$). -/
def twoBladeS (π : Fin 5 → ℝ) (i : Fin 2) : ℝ := π (bladeLeft i) + π (bladeRight i)

theorem twoBladeS_def (π : Fin 5 → ℝ) (i : Fin 2) :
    twoBladeS π i = π (bladeLeft i) + π (bladeRight i) := by rfl
@[simp, grind =] theorem twoBladeS_zero (π : Fin 5 → ℝ) : twoBladeS π 0 = π 1 + π 2 := by rfl
@[simp, grind =] theorem twoBladeS_one (π : Fin 5 → ℝ) : twoBladeS π 1 = π 3 + π 4 := by rfl
theorem twoBladeS_pos {π : Fin 5 → ℝ} (hπ : IsPositiveDist π) (i : Fin 2) :
    0 < twoBladeS π i := by rw [twoBladeS_def]; exact add_pos (hπ.pos _) (hπ.pos _)
theorem twoBladeS_ne_zero {π : Fin 5 → ℝ} (hπ : IsPositiveDist π) (i : Fin 2) :
    twoBladeS π i ≠ 0 := (twoBladeS_pos hπ i).ne'
theorem twoBladeS_nonneg {π : Fin 5 → ℝ} (hπ : IsPositiveDist π) (i : Fin 2) :
    0 ≤ twoBladeS π i := (twoBladeS_pos hπ i).le

/-- Blade friend-weight scale $B_i = \pi_{2i-1} \pi_{2i} / (\pi_{2i-1} + \pi_{2i})$ for $m = 2$.
-/
noncomputable def twoBladeB (π : Fin 5 → ℝ) (i : Fin 2) : ℝ :=
  π (bladeLeft i) * π (bladeRight i) / (π (bladeLeft i) + π (bladeRight i))

theorem twoBladeB_def (π : Fin 5 → ℝ) (i : Fin 2) :
    twoBladeB π i = π (bladeLeft i) * π (bladeRight i) /
      (π (bladeLeft i) + π (bladeRight i)) := by rfl
theorem twoBladeB_pos {π : Fin 5 → ℝ} (hπ : IsPositiveDist π) (i : Fin 2) :
    0 < twoBladeB π i := by
  rw [twoBladeB_def]; exact div_pos (mul_pos (hπ.pos _) (hπ.pos _)) (add_pos (hπ.pos _) (hπ.pos _))
theorem twoBladeB_ne_zero {π : Fin 5 → ℝ} (hπ : IsPositiveDist π) (i : Fin 2) :
    twoBladeB π i ≠ 0 := (twoBladeB_pos hπ i).ne'
theorem twoBladeB_le_min {π : Fin 5 → ℝ} (hπ : IsPositiveDist π) (i : Fin 2) :
    twoBladeB π i ≤ min (π (bladeLeft i)) (π (bladeRight i)) := by
  have hL := hπ.pos (bladeLeft i); have hR := hπ.pos (bladeRight i)
  rw [twoBladeB_def, le_min_iff, div_le_iff₀ (add_pos hL hR), div_le_iff₀ (add_pos hL hR)]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Normalized blade weight $A_i = S_i / (\pi_0 + S_i)$ for $m = 2$. -/
noncomputable def twoBladeA (π : Fin 5 → ℝ) (i : Fin 2) : ℝ :=
  twoBladeS π i / (π 0 + twoBladeS π i)

theorem twoBladeA_def (π : Fin 5 → ℝ) (i : Fin 2) :
    twoBladeA π i = twoBladeS π i / (π 0 + twoBladeS π i) := by rfl
theorem twoBladeA_pos {π : Fin 5 → ℝ} (hπ : IsPositiveDist π) (i : Fin 2) :
    0 < twoBladeA π i := by
  rw [twoBladeA_def]; exact div_pos (twoBladeS_pos hπ i) (add_pos (hπ.pos 0) (twoBladeS_pos hπ i))
theorem twoBladeA_nonneg {π : Fin 5 → ℝ} (hπ : IsPositiveDist π) (i : Fin 2) :
    0 ≤ twoBladeA π i := (twoBladeA_pos hπ i).le
theorem twoBladeA_lt_one {π : Fin 5 → ℝ} (hπ : IsPositiveDist π) (i : Fin 2) :
    twoBladeA π i < 1 := by
  rw [twoBladeA_def, div_lt_one (add_pos (hπ.pos 0) (twoBladeS_pos hπ i))]; linarith [hπ.pos 0]
theorem one_sub_twoBladeA {π : Fin 5 → ℝ} (hπ : IsPositiveDist π) (i : Fin 2) :
    1 - twoBladeA π i = π 0 / (π 0 + twoBladeS π i) := by
  rw [twoBladeA_def]; field_simp [(add_pos (hπ.pos 0) (twoBladeS_pos hπ i)).ne']; ring

/-- Regime II denominator $A_0 = \pi_0 (S_1 + S_2) + 4 S_1 S_2$ (`eq:Eq201810162962`). -/
def twoBladeA0 (π : Fin 5 → ℝ) : ℝ :=
  π 0 * (twoBladeS π 0 + twoBladeS π 1) + 4 * twoBladeS π 0 * twoBladeS π 1

theorem twoBladeA0_def (π : Fin 5 → ℝ) :
    twoBladeA0 π = π 0 * (twoBladeS π 0 + twoBladeS π 1) +
      4 * twoBladeS π 0 * twoBladeS π 1 := by rfl
theorem twoBladeA0_pos {π : Fin 5 → ℝ} (hπ : IsPositiveDist π) : 0 < twoBladeA0 π := by
  rw [twoBladeA0_def]; have h0 := hπ.pos 0; have h1 := twoBladeS_pos hπ 0
  have h2 := twoBladeS_pos hπ 1; positivity
theorem twoBladeA0_ne_zero {π : Fin 5 → ℝ} (hπ : IsPositiveDist π) : twoBladeA0 π ≠ 0 :=
  (twoBladeA0_pos hπ).ne'

/-- Regime I optimal SLEM $s_{\mathrm{I}} = \sqrt{A_1 A_2}$ (`eq:Eq201810132576`). -/
noncomputable def twoBladeSlemI (π : Fin 5 → ℝ) : ℝ :=
  Real.sqrt (twoBladeA π 0 * twoBladeA π 1)

theorem twoBladeSlemI_def (π : Fin 5 → ℝ) :
    twoBladeSlemI π = Real.sqrt (twoBladeA π 0 * twoBladeA π 1) := by rfl
theorem twoBladeSlemI_pos {π : Fin 5 → ℝ} (hπ : IsPositiveDist π) : 0 < twoBladeSlemI π := by
  rw [twoBladeSlemI_def]
  exact Real.sqrt_pos.mpr (mul_pos (twoBladeA_pos hπ 0) (twoBladeA_pos hπ 1))
theorem twoBladeSlemI_nonneg (π : Fin 5 → ℝ) : 0 ≤ twoBladeSlemI π := by
  rw [twoBladeSlemI_def]; exact Real.sqrt_nonneg _
theorem twoBladeSlemI_lt_one {π : Fin 5 → ℝ} (hπ : IsPositiveDist π) : twoBladeSlemI π < 1 := by
  rw [twoBladeSlemI_def, Real.sqrt_lt' zero_lt_one, one_pow]
  nlinarith [twoBladeA_pos hπ 0, twoBladeA_pos hπ 1, twoBladeA_lt_one hπ 0, twoBladeA_lt_one hπ 1]
theorem twoBladeSlemI_sq {π : Fin 5 → ℝ} (hπ : IsPositiveDist π) :
    twoBladeSlemI π ^ 2 = twoBladeA π 0 * twoBladeA π 1 := by
  rw [twoBladeSlemI_def]; exact Real.sq_sqrt (mul_nonneg (twoBladeA_nonneg hπ 0)
    (twoBladeA_nonneg hπ 1))

/-- Regime II candidate SLEM $s_{\mathrm{II}} = (4 S_1 S_2 - \pi_0^2) / A_0$
(`eq:Eq201810142678`). -/
noncomputable def twoBladeSlemII (π : Fin 5 → ℝ) : ℝ :=
  (4 * twoBladeS π 0 * twoBladeS π 1 - π 0 ^ 2) / twoBladeA0 π

theorem twoBladeSlemII_def (π : Fin 5 → ℝ) :
    twoBladeSlemII π = (4 * twoBladeS π 0 * twoBladeS π 1 - π 0 ^ 2) / twoBladeA0 π := by rfl
theorem one_sub_twoBladeSlemII {π : Fin 5 → ℝ} (hπ : IsPositiveDist π) :
    1 - twoBladeSlemII π = π 0 * (π 0 + twoBladeS π 0 + twoBladeS π 1) / twoBladeA0 π := by
  rw [twoBladeSlemII_def, one_sub_div (twoBladeA0_ne_zero hπ), twoBladeA0_def]; ring

/-! ### `Fin 5` Feasibility Bounds and Laplacian Quadratic Form -/

private theorem bladeLeft_m2_zero : bladeLeft (m := 2) 0 = 1 := rfl
private theorem bladeRight_m2_zero : bladeRight (m := 2) 0 = 2 := rfl
private theorem bladeLeft_m2_one : bladeLeft (m := 2) 1 = 3 := rfl
private theorem bladeRight_m2_one : bladeRight (m := 2) 1 = 4 := rfl

private theorem starEquilibria_m2_one (π : Fin 5 → ℝ) :
    starEquilibria (m := 2) π 1 = twoBladeS π 0 := by
  change starEquilibria (m := 2) π (Fin.succ 0) = _
  rw [starEquilibria_succ, bladeLeft_m2_zero, bladeRight_m2_zero]; rfl
private theorem starEquilibria_m2_two (π : Fin 5 → ℝ) :
    starEquilibria (m := 2) π 2 = twoBladeS π 1 := by
  change starEquilibria (m := 2) π (Fin.succ 1) = _
  rw [starEquilibria_succ, bladeLeft_m2_one, bladeRight_m2_one]; rfl

private theorem sum_filter_ne_fin5 (f : Fin 5 → ℝ) (i : Fin 5) :
    (∑ k with k ≠ i, f k) = (∑ k : Fin 5, f k) - f i := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)]
  have hfil : ∑ k with k ≠ i, f k = ∑ k ∈ Finset.univ.erase i, f k :=
    Finset.sum_congr (by ext k; simp [Finset.mem_filter, Finset.mem_erase, and_comm]) fun _ _ ↦ rfl
  rw [hfil]; ring

private theorem not_adj_13 : ¬ (friendshipGraph 2).Adj 1 3 := by
  rw [← bladeLeft_m2_zero, friendshipGraph_adj_bladeLeft_iff]; decide
private theorem not_adj_14 : ¬ (friendshipGraph 2).Adj 1 4 := by
  rw [← bladeLeft_m2_zero, friendshipGraph_adj_bladeLeft_iff]; decide
private theorem not_adj_23 : ¬ (friendshipGraph 2).Adj 2 3 := by
  rw [← bladeRight_m2_zero, friendshipGraph_adj_bladeRight_iff]; decide
private theorem not_adj_24 : ¬ (friendshipGraph 2).Adj 2 4 := by
  rw [← bladeRight_m2_zero, friendshipGraph_adj_bladeRight_iff]; decide

/-- Explicit component bounds extracted from `IsFeasibleFriendshipWeights π q` for $m = 2$. -/
theorem isFeasibleFriendshipWeights_twoBlade_bounds {π : Fin 5 → ℝ}
    {q : Matrix (Fin 5) (Fin 5) ℝ} (hq : IsFeasibleFriendshipWeights (m := 2) π q) :
    0 ≤ q 0 1 ∧ 0 ≤ q 0 2 ∧ 0 ≤ q 0 3 ∧ 0 ≤ q 0 4 ∧ 0 ≤ q 1 2 ∧ 0 ≤ q 3 4 ∧
      q 0 1 + q 0 2 + q 0 3 + q 0 4 ≤ π 0 ∧ q 0 1 + q 1 2 ≤ π 1 ∧
      q 0 2 + q 1 2 ≤ π 2 ∧ q 0 3 + q 3 4 ≤ π 3 ∧ q 0 4 + q 3 4 ≤ π 4 := by
  have hz := hq.zero_of_not_adj
  have hi : ∀ u : Fin 5, ¬ (friendshipGraph 2).Adj u u := (friendshipGraph 2).loopless.irrefl
  have h0 := hq.sum_le_pi 0; have h1 := hq.sum_le_pi 1; have h2 := hq.sum_le_pi 2
  have h3 := hq.sum_le_pi 3; have h4 := hq.sum_le_pi 4
  rw [sum_filter_ne_fin5, Fin.sum_univ_five] at h0 h1 h2 h3 h4
  rw [hz 0 0 (hi 0)] at h0
  rw [hz 1 1 (hi 1), hz 1 3 not_adj_13, hz 1 4 not_adj_14, hq.isSymm.apply 0 1] at h1
  rw [hz 2 2 (hi 2), hz 2 3 not_adj_23, hz 2 4 not_adj_24, hq.isSymm.apply 0 2,
    hq.isSymm.apply 1 2] at h2
  rw [hz 3 3 (hi 3), hq.isSymm.apply 1 3, hz 1 3 not_adj_13, hq.isSymm.apply 2 3,
    hz 2 3 not_adj_23, hq.isSymm.apply 0 3] at h3
  rw [hz 4 4 (hi 4), hq.isSymm.apply 1 4, hz 1 4 not_adj_14, hq.isSymm.apply 2 4,
    hz 2 4 not_adj_24, hq.isSymm.apply 0 4, hq.isSymm.apply 3 4] at h4
  refine ⟨hq.nonneg 0 1, hq.nonneg 0 2, hq.nonneg 0 3, hq.nonneg 0 4, hq.nonneg 1 2,
    hq.nonneg 3 4, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Explicit symmetric Laplacian quadratic form on $\mathcal{F}_2$. -/
theorem quad_symmLaplacian_twoBlade {q : Matrix (Fin 5) (Fin 5) ℝ} (hq_symm : q.IsSymm)
    (hq_supp : ∀ u v : Fin 5, ¬ (friendshipGraph 2).Adj u v → q u v = 0) (x : Fin 5 → ℝ) :
    dotProduct x (symmLaplacian q *ᵥ x) =
      q 0 1 * (x 0 - x 1) ^ 2 + q 0 2 * (x 0 - x 2) ^ 2 +
        q 0 3 * (x 0 - x 3) ^ 2 + q 0 4 * (x 0 - x 4) ^ 2 +
        q 1 2 * (x 1 - x 2) ^ 2 + q 3 4 * (x 3 - x 4) ^ 2 := by
  rw [dotProduct_symmLaplacian_mulVec hq_symm x, Fin.sum_univ_five]; simp only [Fin.sum_univ_five]
  have h13 := hq_supp 1 3 not_adj_13; have h14 := hq_supp 1 4 not_adj_14
  have h23 := hq_supp 2 3 not_adj_23; have h24 := hq_supp 2 4 not_adj_24
  rw [h13, h14, h23, h24, hq_symm.apply 0 1, hq_symm.apply 0 2, hq_symm.apply 0 3,
    hq_symm.apply 0 4, hq_symm.apply 1 2, hq_symm.apply 1 3, hq_symm.apply 1 4,
    hq_symm.apply 2 3, hq_symm.apply 2 4, hq_symm.apply 3 4, h13, h14, h23, h24]; ring

/-! ### Exact $2 \times 2$ Star Quadratic Form Characterization -/

/-- Nonnegativity of a binary quadratic form $a x^2 + b x y + c y^2$ with $a \ge 0$, $c \ge 0$,
and $b^2 \le 4 a c$. -/
theorem twoBlade_quadForm2_nonneg_of_disc (a b c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hdisc : b ^ 2 ≤ 4 * a * c) (x y : ℝ) : 0 ≤ a * x ^ 2 + b * x * y + c * y ^ 2 := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb : b = 0 := by nlinarith [sq_nonneg b]
    rw [hb, zero_mul, zero_mul, zero_mul, zero_add, zero_add]
    exact mul_nonneg hc (sq_nonneg y)
  · have hsq : 0 ≤ (2 * a * x + b * y) ^ 2 + (4 * a * c - b ^ 2) * y ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hdisc) (sq_nonneg y))
    have hid : 4 * a * (a * x ^ 2 + b * x * y + c * y ^ 2) =
        (2 * a * x + b * y) ^ 2 + (4 * a * c - b ^ 2) * y ^ 2 := by ring
    nlinarith

/-- Exact $2 \times 2$ quadratic-form equivalence for the reduced star SLEM `slem πS qS ≤ s`
when $m = 2$, parameterized by edge differences $d_1 = w_0 - w_1$ and $d_2 = w_0 - w_2$. -/
theorem twoBlade_starSlem_le_iff {π : Fin 5 → ℝ} (hπ : IsPositiveDist π) (μ : Fin 2 → ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    slem (starEquilibria (m := 2) π)
        (starWeightMatrix (starEquilibria (m := 2) π) μ) ≤ s ↔
      ∀ d₁ d₂ : ℝ,
        (1 - s) * (π 0 * twoBladeS π 0 * d₁ ^ 2 + π 0 * twoBladeS π 1 * d₂ ^ 2 +
          twoBladeS π 0 * twoBladeS π 1 * (d₁ - d₂) ^ 2) ≤
          (π 0 + twoBladeS π 0 + twoBladeS π 1) *
            (μ 0 * twoBladeS π 0 * d₁ ^ 2 + μ 1 * twoBladeS π 1 * d₂ ^ 2) ∧
        (π 0 + twoBladeS π 0 + twoBladeS π 1) *
            (μ 0 * twoBladeS π 0 * d₁ ^ 2 + μ 1 * twoBladeS π 1 * d₂ ^ 2) ≤
          (1 + s) * (π 0 * twoBladeS π 0 * d₁ ^ 2 + π 0 * twoBladeS π 1 * d₂ ^ 2 +
            twoBladeS π 0 * twoBladeS π 1 * (d₁ - d₂) ^ 2) := by
  let πS := starEquilibria (m := 2) π; let qS := starWeightMatrix πS μ
  let S₁ := twoBladeS π 0; let S₂ := twoBladeS π 1; let totPi := π 0 + S₁ + S₂
  have hπS : IsPositiveDist πS := isPositiveDist_starEquilibria hπ
  have hTot : 0 < totPi := by
    dsimp [totPi, S₁, S₂]; linarith [hπ.pos 0, twoBladeS_pos hπ 0, twoBladeS_pos hπ 1]
  have hS0 : πS 0 = π 0 := by dsimp [πS]; exact starEquilibria_zero (m := 2) π
  have hS1 : πS 1 = S₁ := starEquilibria_m2_one π
  have hS2 : πS 2 = S₂ := starEquilibria_m2_two π
  rw [slem_le_iff_rayleigh hπS (isSymm_starWeightMatrix πS μ) hs]
  constructor
  · intro hray d₁ d₂
    let w0 := (S₁ * d₁ + S₂ * d₂) / totPi; let w : Fin 3 → ℝ := ![w0, w0 - d₁, w0 - d₂]
    have horth : ∑ k : Fin 3, πS k * w k = 0 := by
      rw [Fin.sum_univ_three, hS0, hS1, hS2]; dsimp [w, w0]; field_simp [hTot.ne']
      dsimp [totPi]; ring
    have hnorm : ∑ k : Fin 3, πS k * w k ^ 2 =
        (π 0 * S₁ * d₁ ^ 2 + π 0 * S₂ * d₂ ^ 2 + S₁ * S₂ * (d₁ - d₂) ^ 2) / totPi := by
      rw [Fin.sum_univ_three, hS0, hS1, hS2]; dsimp [w, w0]; field_simp [hTot.ne']
      dsimp [totPi]; ring
    have hquad : dotProduct w (symmLaplacian qS *ᵥ w) = μ 0 * S₁ * d₁ ^ 2 + μ 1 * S₂ * d₂ ^ 2 := by
      dsimp [qS]; rw [dotProduct_symmLaplacian_starWeightMatrix_mulVec, Fin.sum_univ_two]
      change μ 0 * πS 1 * (w 0 - w 1) ^ 2 + μ 1 * πS 2 * (w 0 - w 2) ^ 2 = _
      rw [hS1, hS2]; dsimp [w]; ring
    obtain ⟨hlo, hhi⟩ := hray w horth; rw [hnorm, hquad] at hlo hhi
    rw [mul_div_assoc', div_le_iff₀ hTot, mul_comm _ totPi] at hlo
    rw [mul_div_assoc', le_div_iff₀ hTot, mul_comm _ totPi] at hhi
    exact ⟨hlo, hhi⟩
  · intro hquad w horth
    let d₁ := w 0 - w 1; let d₂ := w 0 - w 2
    rw [Fin.sum_univ_three, hS0, hS1, hS2] at horth
    have hw0 : totPi * w 0 = S₁ * d₁ + S₂ * d₂ := by dsimp [totPi, d₁, d₂]; linarith
    have hw1 : totPi * w 1 = S₁ * d₁ + S₂ * d₂ - totPi * d₁ := by dsimp [d₁]; linarith
    have hw2 : totPi * w 2 = S₁ * d₁ + S₂ * d₂ - totPi * d₂ := by dsimp [d₂]; linarith
    have hnorm : totPi * ∑ k : Fin 3, πS k * w k ^ 2 =
        π 0 * S₁ * d₁ ^ 2 + π 0 * S₂ * d₂ ^ 2 + S₁ * S₂ * (d₁ - d₂) ^ 2 := by
      rw [Fin.sum_univ_three, hS0, hS1, hS2]
      have hsq : totPi ^ 2 * (π 0 * w 0 ^ 2 + S₁ * w 1 ^ 2 + S₂ * w 2 ^ 2) =
          π 0 * (totPi * w 0) ^ 2 + S₁ * (totPi * w 1) ^ 2 + S₂ * (totPi * w 2) ^ 2 := by ring
      rw [hw0, hw1, hw2] at hsq
      have hdiff : totPi * (totPi * (π 0 * w 0 ^ 2 + S₁ * w 1 ^ 2 + S₂ * w 2 ^ 2)) =
          totPi * (π 0 * S₁ * d₁ ^ 2 + π 0 * S₂ * d₂ ^ 2 + S₁ * S₂ * (d₁ - d₂) ^ 2) := by
        rw [← mul_assoc, ← sq, hsq]; dsimp [totPi]; ring
      exact mul_left_cancel₀ hTot.ne' hdiff
    have hqlap : dotProduct w (symmLaplacian qS *ᵥ w) = μ 0 * S₁ * d₁ ^ 2 + μ 1 * S₂ * d₂ ^ 2 := by
      dsimp [qS]; rw [dotProduct_symmLaplacian_starWeightMatrix_mulVec, Fin.sum_univ_two]
      change μ 0 * πS 1 * (w 0 - w 1) ^ 2 + μ 1 * πS 2 * (w 0 - w 2) ^ 2 = _
      rw [hS1, hS2]
    obtain ⟨hlo, hhi⟩ := hquad d₁ d₂; rw [hqlap]
    exact ⟨by rw [← mul_le_mul_iff_right₀ hTot, mul_left_comm, hnorm]; exact hlo,
      by rw [← mul_le_mul_iff_right₀ hTot, mul_left_comm, hnorm]; exact hhi⟩

/-! ### Global Feasibility-Only Lower Bounds and Spoke-Balance Rigidity -/

/-- Upper-eigenvalue star test vector $w_+$ achieving `twoBladeSlemI π`. -/
noncomputable def twoBladeWPlus (π : Fin 5 → ℝ) : Fin 3 → ℝ :=
  let S₁ := twoBladeS π 0; let S₂ := twoBladeS π 1; let totPi := π 0 + S₁ + S₂
  let a₁ := Real.sqrt (twoBladeA π 0); let a₂ := Real.sqrt (twoBladeA π 1)
  ![S₂ * a₁ - S₁ * a₂, S₂ * a₁ - S₁ * a₂ + totPi * a₂, S₂ * a₁ - S₁ * a₂ - totPi * a₁]

/-- Lower-eigenvalue star test vector $w_-$ achieving `-twoBladeSlemI π`. -/
noncomputable def twoBladeWMinus (π : Fin 5 → ℝ) : Fin 3 → ℝ :=
  let S₁ := twoBladeS π 0; let S₂ := twoBladeS π 1; let totPi := π 0 + S₁ + S₂
  let a₁ := Real.sqrt (twoBladeA π 0); let a₂ := Real.sqrt (twoBladeA π 1)
  ![S₁ * a₂ + S₂ * a₁, S₁ * a₂ + S₂ * a₁ - totPi * a₂, S₁ * a₂ + S₂ * a₁ - totPi * a₁]

theorem twoBladeWPlus_orth (π : Fin 5 → ℝ) :
    ∑ k : Fin 3, starEquilibria (m := 2) π k * twoBladeWPlus π k = 0 := by
  rw [Fin.sum_univ_three, starEquilibria_zero, starEquilibria_m2_one, starEquilibria_m2_two]
  dsimp [twoBladeWPlus]; ring
theorem twoBladeWMinus_orth (π : Fin 5 → ℝ) :
    ∑ k : Fin 3, starEquilibria (m := 2) π k * twoBladeWMinus π k = 0 := by
  rw [Fin.sum_univ_three, starEquilibria_zero, starEquilibria_m2_one, starEquilibria_m2_two]
  dsimp [twoBladeWMinus]; ring
theorem twoBladeWPlus_diff0 (π : Fin 5 → ℝ) : twoBladeWPlus π 0 - twoBladeWPlus π 1 =
    -(π 0 + twoBladeS π 0 + twoBladeS π 1) * Real.sqrt (twoBladeA π 1) := by
  dsimp [twoBladeWPlus]; ring
theorem twoBladeWPlus_diff1 (π : Fin 5 → ℝ) : twoBladeWPlus π 0 - twoBladeWPlus π 2 =
    (π 0 + twoBladeS π 0 + twoBladeS π 1) * Real.sqrt (twoBladeA π 0) := by
  dsimp [twoBladeWPlus]; ring

private theorem twoBlade_sqrt_A_id {π : Fin 5 → ℝ} (hπ : IsPositiveDist π) :
    Real.sqrt (twoBladeA π 0) ^ 2 * twoBladeS π 1 * (π 0 + twoBladeS π 0) +
      Real.sqrt (twoBladeA π 1) ^ 2 * twoBladeS π 0 * (π 0 + twoBladeS π 1) =
      2 * twoBladeS π 0 * twoBladeS π 1 := by
  rw [Real.sq_sqrt (twoBladeA_nonneg hπ 0), Real.sq_sqrt (twoBladeA_nonneg hπ 1)]
  have hA0 : (π 0 + twoBladeS π 0) * twoBladeA π 0 = twoBladeS π 0 := by
    rw [twoBladeA_def, mul_div_cancel₀ _ (add_pos (hπ.pos 0) (twoBladeS_pos hπ 0)).ne']
  have hA1 : (π 0 + twoBladeS π 1) * twoBladeA π 1 = twoBladeS π 1 := by
    rw [twoBladeA_def, mul_div_cancel₀ _ (add_pos (hπ.pos 0) (twoBladeS_pos hπ 1)).ne']
  linear_combination twoBladeS π 1 * hA0 + twoBladeS π 0 * hA1

theorem twoBladeWPlus_norm {π : Fin 5 → ℝ} (hπ : IsPositiveDist π) :
    ∑ k : Fin 3, starEquilibria (m := 2) π k * twoBladeWPlus π k ^ 2 =
      2 * (π 0 + twoBladeS π 0 + twoBladeS π 1) * twoBladeS π 0 * twoBladeS π 1 *
        (1 + twoBladeSlemI π) := by
  rw [Fin.sum_univ_three, starEquilibria_zero, starEquilibria_m2_one, starEquilibria_m2_two,
    twoBladeSlemI_def, Real.sqrt_mul (twoBladeA_nonneg hπ 0)]
  dsimp [twoBladeWPlus]
  calc _ = (π 0 + twoBladeS π 0 + twoBladeS π 1) *
          (Real.sqrt (twoBladeA π 0) ^ 2 * twoBladeS π 1 * (π 0 + twoBladeS π 0) +
            Real.sqrt (twoBladeA π 1) ^ 2 * twoBladeS π 0 * (π 0 + twoBladeS π 1) +
            2 * twoBladeS π 0 * twoBladeS π 1 *
              (Real.sqrt (twoBladeA π 0) * Real.sqrt (twoBladeA π 1))) := by ring
    _ = _ := by rw [twoBlade_sqrt_A_id hπ]; ring

theorem twoBladeWMinus_norm {π : Fin 5 → ℝ} (hπ : IsPositiveDist π) :
    ∑ k : Fin 3, starEquilibria (m := 2) π k * twoBladeWMinus π k ^ 2 =
      2 * (π 0 + twoBladeS π 0 + twoBladeS π 1) * twoBladeS π 0 * twoBladeS π 1 *
        (1 - twoBladeSlemI π) := by
  rw [Fin.sum_univ_three, starEquilibria_zero, starEquilibria_m2_one, starEquilibria_m2_two,
    twoBladeSlemI_def, Real.sqrt_mul (twoBladeA_nonneg hπ 0)]
  dsimp [twoBladeWMinus]
  calc _ = (π 0 + twoBladeS π 0 + twoBladeS π 1) *
          (Real.sqrt (twoBladeA π 0) ^ 2 * twoBladeS π 1 * (π 0 + twoBladeS π 0) +
            Real.sqrt (twoBladeA π 1) ^ 2 * twoBladeS π 0 * (π 0 + twoBladeS π 1) -
            2 * twoBladeS π 0 * twoBladeS π 1 *
              (Real.sqrt (twoBladeA π 0) * Real.sqrt (twoBladeA π 1))) := by ring
    _ = _ := by rw [twoBlade_sqrt_A_id hπ]; ring

private theorem twoBladeW_lap_common (π : Fin 5 → ℝ) (q : Matrix (Fin 5) (Fin 5) ℝ)
    (w : Fin 3 → ℝ)
    (hd0 : (w 0 - w 1) ^ 2 = (π 0 + twoBladeS π 0 + twoBladeS π 1) ^ 2 * twoBladeA π 1)
    (hd1 : (w 0 - w 2) ^ 2 = (π 0 + twoBladeS π 0 + twoBladeS π 1) ^ 2 * twoBladeA π 0) :
    (∑ i : Fin 2, (q 0 (bladeLeft i) + q 0 (bladeRight i)) * (w 0 - w i.succ) ^ 2) =
      (π 0 + twoBladeS π 0 + twoBladeS π 1) ^ 2 *
        ((q 0 1 + q 0 2) * twoBladeA π 1 + (q 0 3 + q 0 4) * twoBladeA π 0) := by
  rw [Fin.sum_univ_two, bladeLeft_m2_zero, bladeRight_m2_zero, bladeLeft_m2_one, bladeRight_m2_one]
  change (q 0 1 + q 0 2) * (w 0 - w 1) ^ 2 + (q 0 3 + q 0 4) * (w 0 - w 2) ^ 2 = _
  rw [hd0, hd1]; ring

theorem twoBladeWPlus_lap_eq {π : Fin 5 → ℝ} (hπ : IsPositiveDist π)
    (q : Matrix (Fin 5) (Fin 5) ℝ) :
    (∑ i : Fin 2, (q 0 (bladeLeft i) + q 0 (bladeRight i)) *
        (twoBladeWPlus π 0 - twoBladeWPlus π i.succ) ^ 2) =
      (π 0 + twoBladeS π 0 + twoBladeS π 1) ^ 2 *
        ((q 0 1 + q 0 2) * twoBladeA π 1 + (q 0 3 + q 0 4) * twoBladeA π 0) :=
  twoBladeW_lap_common π q (twoBladeWPlus π)
    (by rw [twoBladeWPlus_diff0, neg_mul, neg_sq, mul_pow, Real.sq_sqrt (twoBladeA_nonneg hπ 1)])
    (by rw [twoBladeWPlus_diff1, mul_pow, Real.sq_sqrt (twoBladeA_nonneg hπ 0)])

theorem twoBladeWMinus_lap_eq {π : Fin 5 → ℝ} (hπ : IsPositiveDist π)
    (q : Matrix (Fin 5) (Fin 5) ℝ) :
    (∑ i : Fin 2, (q 0 (bladeLeft i) + q 0 (bladeRight i)) *
        (twoBladeWMinus π 0 - twoBladeWMinus π i.succ) ^ 2) =
      (π 0 + twoBladeS π 0 + twoBladeS π 1) ^ 2 *
        ((q 0 1 + q 0 2) * twoBladeA π 1 + (q 0 3 + q 0 4) * twoBladeA π 0) :=
  twoBladeW_lap_common π q (twoBladeWMinus π)
    (by dsimp [twoBladeWMinus]; calc (twoBladeS π 0 * Real.sqrt (twoBladeA π 1) +
            twoBladeS π 1 * Real.sqrt (twoBladeA π 0) -
          (twoBladeS π 0 * Real.sqrt (twoBladeA π 1) + twoBladeS π 1 * Real.sqrt (twoBladeA π 0) -
            (π 0 + twoBladeS π 0 + twoBladeS π 1) * Real.sqrt (twoBladeA π 1))) ^ 2
        = (π 0 + twoBladeS π 0 + twoBladeS π 1) ^ 2 * Real.sqrt (twoBladeA π 1) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt (twoBladeA_nonneg hπ 1)])
    (by dsimp [twoBladeWMinus]; calc (twoBladeS π 0 * Real.sqrt (twoBladeA π 1) +
            twoBladeS π 1 * Real.sqrt (twoBladeA π 0) -
          (twoBladeS π 0 * Real.sqrt (twoBladeA π 1) + twoBladeS π 1 * Real.sqrt (twoBladeA π 0) -
            (π 0 + twoBladeS π 0 + twoBladeS π 1) * Real.sqrt (twoBladeA π 0))) ^ 2
        = (π 0 + twoBladeS π 0 + twoBladeS π 1) ^ 2 * Real.sqrt (twoBladeA π 0) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt (twoBladeA_nonneg hπ 0)])

/-- **Global Regime I lower bound**: for any positive distribution $\pi$ and **any** feasible
friendship weights $q$ (with no spoke-balance assumption), $\mathrm{SLEM}(q) \ge \sqrt{A_1 A_2}$. -/
theorem twoBladeSlemI_le_slem_of_feasible {π : Fin 5 → ℝ} (hπ : IsPositiveDist π)
    {q : Matrix (Fin 5) (Fin 5) ℝ} (hq : IsFeasibleFriendshipWeights (m := 2) π q) :
    twoBladeSlemI π ≤ slem π q := by
  have hray := (slem_le_iff_rayleigh hπ hq.isSymm (slem_nonneg π q)).mp le_rfl
  obtain ⟨hlo, _⟩ := hray (liftMat 2 *ᵥ twoBladeWPlus π)
    (by rw [sum_pi_mul_liftMat_mulVec (m := 2)]; exact twoBladeWPlus_orth π)
  obtain ⟨_, hhi⟩ := hray (liftMat 2 *ᵥ twoBladeWMinus π)
    (by rw [sum_pi_mul_liftMat_mulVec (m := 2)]; exact twoBladeWMinus_orth π)
  rw [sum_pi_mul_sq_liftMat_mulVec (m := 2), twoBladeWPlus_norm hπ,
    dotProduct_liftMat_mulVec_symmLaplacian (m := 2) hq.isSymm hq.zero_of_not_adj,
    twoBladeWPlus_lap_eq hπ q] at hlo
  rw [sum_pi_mul_sq_liftMat_mulVec (m := 2), twoBladeWMinus_norm hπ,
    dotProduct_liftMat_mulVec_symmLaplacian (m := 2) hq.isSymm hq.zero_of_not_adj,
    twoBladeWMinus_lap_eq hπ q] at hhi
  have h0 := hπ.pos 0; have h1 := twoBladeS_pos hπ 0; have h2 := twoBladeS_pos hπ 1
  have hpos : 0 < 2 * (π 0 + twoBladeS π 0 + twoBladeS π 1) * twoBladeS π 0 * twoBladeS π 1 := by
    positivity
  have hcomb := le_trans hlo hhi
  have hle : (1 - slem π q) * (1 + twoBladeSlemI π) ≤ (1 + slem π q) * (1 - twoBladeSlemI π) := by
    nlinarith
  linarith

/-- Star test vector $w_{\mathrm{II}} = (S_1 - S_2, -(\pi_0 + 2 S_2), \pi_0 + 2 S_1)$ achieving
`twoBladeSlemII π`. -/
def twoBladeWII (π : Fin 5 → ℝ) : Fin 3 → ℝ :=
  ![twoBladeS π 0 - twoBladeS π 1, -(π 0 + 2 * twoBladeS π 1), π 0 + 2 * twoBladeS π 0]

theorem twoBladeWII_orth (π : Fin 5 → ℝ) :
    ∑ k : Fin 3, starEquilibria (m := 2) π k * twoBladeWII π k = 0 := by
  rw [Fin.sum_univ_three, starEquilibria_zero, starEquilibria_m2_one, starEquilibria_m2_two]
  dsimp [twoBladeWII]; ring
theorem twoBladeWII_diff0 (π : Fin 5 → ℝ) :
    twoBladeWII π 0 - twoBladeWII π 1 = π 0 + twoBladeS π 0 + twoBladeS π 1 := by
  dsimp [twoBladeWII]; ring
theorem twoBladeWII_diff1 (π : Fin 5 → ℝ) :
    twoBladeWII π 0 - twoBladeWII π 2 = -(π 0 + twoBladeS π 0 + twoBladeS π 1) := by
  dsimp [twoBladeWII]; ring
theorem twoBladeWII_norm (π : Fin 5 → ℝ) :
    ∑ k : Fin 3, starEquilibria (m := 2) π k * twoBladeWII π k ^ 2 =
      (π 0 + twoBladeS π 0 + twoBladeS π 1) * twoBladeA0 π := by
  rw [Fin.sum_univ_three, starEquilibria_zero, starEquilibria_m2_one, starEquilibria_m2_two]
  dsimp [twoBladeWII, twoBladeA0]; ring
theorem twoBladeWII_lap_eq (π : Fin 5 → ℝ) (q : Matrix (Fin 5) (Fin 5) ℝ) :
    (∑ i : Fin 2, (q 0 (bladeLeft i) + q 0 (bladeRight i)) *
        (twoBladeWII π 0 - twoBladeWII π i.succ) ^ 2) =
      (π 0 + twoBladeS π 0 + twoBladeS π 1) ^ 2 * (q 0 1 + q 0 2 + q 0 3 + q 0 4) := by
  rw [Fin.sum_univ_two, bladeLeft_m2_zero, bladeRight_m2_zero, bladeLeft_m2_one, bladeRight_m2_one]
  change (q 0 1 + q 0 2) * (twoBladeWII π 0 - twoBladeWII π 1) ^ 2 +
    (q 0 3 + q 0 4) * (twoBladeWII π 0 - twoBladeWII π 2) ^ 2 = _
  dsimp [twoBladeWII]; ring

/-- **Global Regime II lower bound**: for any positive distribution $\pi$ and **any** feasible
friendship weights $q$, $\mathrm{SLEM}(q) \ge (4 S_1 S_2 - \pi_0^2) / A_0$. -/
theorem twoBladeSlemII_le_slem_of_feasible {π : Fin 5 → ℝ} (hπ : IsPositiveDist π)
    {q : Matrix (Fin 5) (Fin 5) ℝ} (hq : IsFeasibleFriendshipWeights (m := 2) π q) :
    twoBladeSlemII π ≤ slem π q := by
  have hTot : 0 < π 0 + twoBladeS π 0 + twoBladeS π 1 := by
    linarith [hπ.pos 0, twoBladeS_pos hπ 0, twoBladeS_pos hπ 1]
  have hA0 := twoBladeA0_pos hπ
  have hnorm_pos : 0 < ∑ k : Fin 3, starEquilibria (m := 2) π k * twoBladeWII π k ^ 2 := by
    rw [twoBladeWII_norm]; exact mul_pos hTot hA0
  refine le_slem_of_star_test_vector_lower hπ hq.isSymm hq.zero_of_not_adj (twoBladeWII π)
    (twoBladeWII_orth π) hnorm_pos ?_
  rw [twoBladeWII_lap_eq, twoBladeWII_norm, one_sub_twoBladeSlemII hπ]
  have hsum := sum_spoke_le_center hq
  rw [Fin.sum_univ_two, bladeLeft_m2_zero, bladeRight_m2_zero, bladeLeft_m2_one,
    bladeRight_m2_one, ← add_assoc] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (sq_nonneg (π 0 + twoBladeS π 0 + twoBladeS π 1))
  have hid : (π 0 * (π 0 + twoBladeS π 0 + twoBladeS π 1) / twoBladeA0 π) *
      ((π 0 + twoBladeS π 0 + twoBladeS π 1) * twoBladeA0 π) =
      (π 0 + twoBladeS π 0 + twoBladeS π 1) ^ 2 * π 0 := by field_simp [hA0.ne']
  linarith

private theorem liftMat_mulVec_decomp {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) (w : Fin (m + 1) → ℝ) :
    diagSqrtPi π *ᵥ (liftMat m *ᵥ w) = w 0 • (fun v ↦ Real.sqrt (π v)) +
      ∑ i : Fin m, (Real.sqrt (π (bladeLeft i) + π (bladeRight i)) * (w i.succ - w 0)) •
        orthLiftCol π i.succ := by
  ext v; simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, diagSqrtPi_def,
    mulVec_diagonal]
  rcases eq_center_or_bladeLeft_or_bladeRight v with rfl | ⟨⟨j, rfl⟩ | ⟨j, rfl⟩⟩
  · rw [centerVertex_eq_zero, liftMat_mulVec_zero, Finset.sum_eq_zero fun i _ ↦ ?_, add_zero,
      mul_comm]
    rw [orthLiftCol_succ_apply_zero, mul_zero]
  · rw [liftMat_mulVec_bladeLeft, Finset.sum_eq_single j]
    · rw [orthLiftCol_succ_apply_bladeLeft]
      field_simp [(Real.sqrt_pos.mpr (add_pos (hπ.pos _) (hπ.pos _))).ne']; ring
    · exact fun i _ hij ↦ by simp [orthLiftCol_succ, bladeLeft_inj.not.mpr hij,
        bladeRight_ne_bladeLeft_of_all i j]
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  · rw [liftMat_mulVec_bladeRight, Finset.sum_eq_single j]
    · rw [orthLiftCol_succ_apply_bladeRight]
      field_simp [(Real.sqrt_pos.mpr (add_pos (hπ.pos _) (hπ.pos _))).ne']; ring
    · exact fun i _ hij ↦ by simp [orthLiftCol_succ, bladeLeft_ne_bladeRight_of_all i j,
        bladeRight_inj.not.mpr hij]
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj

private theorem orthFriendCol_dotProduct_projJ_mulVec {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    (j : Fin m) (x : Fin (2 * m + 1) → ℝ) :
    dotProduct (orthFriendCol π j) (projJ π *ᵥ x) = 0 := by
  have hmat : (orthFriendMat π)ᵀ * projJ π = 0 := by
    rw [← Matrix.transpose_transpose (projJ π), ← Matrix.transpose_mul, (isSymm_projJ π).eq,
      projJ_mul_orthFriendMat π, Matrix.transpose_zero]
  have hrow : dotProduct (orthFriendCol π j) (projJ π *ᵥ x) =
      (((orthFriendMat π)ᵀ * projJ π) *ᵥ x) j := by
    rw [← mulVec_mulVec, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun u _ ↦ by simp [orthFriendMat_apply]
  rw [hrow, hmat, zero_mulVec, Pi.zero_apply]

/-- **Spoke-balance and rate-uniqueness rigidity**: if a lifted star vector
$u = D^{1/2} \Lambda w$ orthogonal to $\sqrt{\pi}$ satisfies
$(\lambda I - (\widehat{\boldsymbol{P}}(q) - \widetilde{\boldsymbol{J}})) u = 0$ with
$w_0 \ne w_j$ on every blade $j$, then `HasBalancedSpokeRatios π q` holds and every spoke rate is
uniquely determined by $\mu_j = (1 - \lambda) w_j / (w_j - w_0)$. -/
theorem hasBalancedSpokeRatios_of_deflated_eigenvector {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ}
    (hq_symm : q.IsSymm) (hq_supp : ∀ u v, ¬ (friendshipGraph m).Adj u v → q u v = 0)
    {w : Fin (m + 1) → ℝ} (horth : ∑ k : Fin (m + 1), starEquilibria π k * w k = 0)
    (hwdiff : ∀ j : Fin m, w 0 ≠ w j.succ) {lam : ℝ}
    (heig : (lam • (1 : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) -
        deflatedSymmTransition π q) *ᵥ (diagSqrtPi π *ᵥ (liftMat m *ᵥ w)) = 0) :
    HasBalancedSpokeRatios π q ∧
      ∀ j : Fin m, spokeRate π q j = (1 - lam) * w j.succ / (w j.succ - w 0) := by
  let πS := starEquilibria π; have hπS := isPositiveDist_starEquilibria hπ
  let z := diagSqrtPi πS *ᵥ w; let u := diagSqrtPi π *ᵥ (liftMat m *ᵥ w)
  have hu_orth : u = orthLiftMat π *ᵥ z := by
    dsimp [u, z, πS]; rw [orthLiftMat_eq_diagSqrtPi_mul_liftMat hπ, mulVec_mulVec, mulVec_mulVec,
      Matrix.mul_assoc _ (diagInvSqrtPi (starEquilibria π)) (diagSqrtPi (starEquilibria π)),
      diagInvSqrtPi_mul_diagSqrtPi hπS, Matrix.mul_one]
  have hMu : deflatedSymmTransition π q *ᵥ u = lam • u := by
    have hsub : (lam • (1 : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) -
        deflatedSymmTransition π q) *ᵥ u = 0 := heig
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hsub; exact hsub.symm
  have hbal : HasBalancedSpokeRatios π q := by
    rw [hasBalancedSpokeRatios_def]; intro j
    have hdot0 : dotProduct (orthFriendCol π j) u = 0 := by
      rw [hu_orth]
      have hrow : dotProduct (orthFriendCol π j) (orthLiftMat π *ᵥ z) =
          (((orthFriendMat π)ᵀ * orthLiftMat π) *ᵥ z) j := by
        rw [← mulVec_mulVec, mulVec, dotProduct]
        exact Finset.sum_congr rfl fun v _ ↦ by simp [orthFriendMat_apply]
      rw [hrow, orthFriendMat_transpose_mul_orthLiftMat π, zero_mulVec, Pi.zero_apply]
    have hsqrt_zero : deflatedSymmTransition π q *ᵥ (fun v ↦ Real.sqrt (π v)) = 0 := by
      have hdiag : diagInvSqrtPi π *ᵥ (fun v ↦ Real.sqrt (π v)) = fun _ ↦ 1 := by
        ext v; rw [diagInvSqrtPi_def, mulVec_diagonal]; exact inv_mul_cancel₀ (hπ.sqrt_ne_zero v)
      have hproj : projJ π *ᵥ (fun v ↦ Real.sqrt (π v)) = fun v ↦ Real.sqrt (π v) := by
        ext v; simp only [mulVec, dotProduct, projJ_apply]
        calc (∑ x, Real.sqrt (π v) * Real.sqrt (π x) / (∑ k, π k) * Real.sqrt (π x))
            = (Real.sqrt (π v) / ∑ k, π k) * ∑ x, π x := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
              calc Real.sqrt (π v) * Real.sqrt (π x) / (∑ k, π k) * Real.sqrt (π x)
                  = Real.sqrt (π v) / (∑ k, π k) * (Real.sqrt (π x) * Real.sqrt (π x)) := by ring
                _ = _ := by rw [Real.mul_self_sqrt (hπ.nonneg x)]
          _ = Real.sqrt (π v) := div_mul_cancel₀ _ hπ.sum_pos.ne'
      rw [deflatedSymmTransition_def, sub_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec,
        ← mulVec_mulVec, hdiag, symmLaplacian_mulVec_one, mulVec_zero, sub_zero, hproj, sub_self]
    have hu_decomp := liftMat_mulVec_decomp hπ w
    have hdotM : dotProduct (orthFriendCol π j) (deflatedSymmTransition π q *ᵥ u) =
        (Real.sqrt (π (bladeLeft j) * π (bladeRight j)) /
          Real.sqrt (π (bladeLeft j) + π (bladeRight j))) * (w j.succ - w 0) *
          (q 0 (bladeRight j) / π (bladeRight j) - q 0 (bladeLeft j) / π (bladeLeft j)) := by
      change dotProduct (orthFriendCol π j)
          (deflatedSymmTransition π q *ᵥ (diagSqrtPi π *ᵥ (liftMat m *ᵥ w))) = _
      rw [hu_decomp, mulVec_add, mulVec_smul, hsqrt_zero, smul_zero, zero_add, mulVec_sum,
        dotProduct_sum, Finset.sum_congr rfl (fun i _ ↦ by
          rw [mulVec_smul, dotProduct_smul, smul_eq_mul]), Finset.sum_eq_single j]
      · rw [deflatedSymmTransition_eq_symmTransition_sub_projJ, sub_mulVec, dotProduct_sub,
          orthFriendCol_dotProduct_projJ_mulVec, sub_zero,
          orthFriendCol_dotProduct_symmTransition_orthLiftCol hπ hq_symm hq_supp j j,
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        have hS : 0 < π (bladeLeft j) + π (bladeRight j) := add_pos (hπ.pos _) (hπ.pos _)
        field_simp [(Real.sqrt_pos.mpr hS).ne', hS.ne']; rw [Real.sq_sqrt hS.le]
      · intro i _ hij
        rw [deflatedSymmTransition_eq_symmTransition_sub_projJ, sub_mulVec, dotProduct_sub,
          orthFriendCol_dotProduct_projJ_mulVec, sub_zero,
          orthFriendCol_dotProduct_symmTransition_orthLiftCol hπ hq_symm hq_supp j i,
          ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hij), mul_zero]
      · exact fun hj ↦ absurd (Finset.mem_univ j) hj
    have hzero : dotProduct (orthFriendCol π j) (deflatedSymmTransition π q *ᵥ u) = 0 := by
      rw [hMu, dotProduct_smul, smul_eq_mul, hdot0, mul_zero]
    rw [hdotM] at hzero
    have hcoeff_ne : Real.sqrt (π (bladeLeft j) * π (bladeRight j)) /
        Real.sqrt (π (bladeLeft j) + π (bladeRight j)) * (w j.succ - w 0) ≠ 0 :=
      mul_ne_zero (div_ne_zero (Real.sqrt_pos.mpr (mul_pos (hπ.pos _) (hπ.pos _))).ne'
        (Real.sqrt_pos.mpr (add_pos (hπ.pos _) (hπ.pos _))).ne') (sub_ne_zero.mpr (hwdiff j).symm)
    linarith [(mul_eq_zero.mp hzero).resolve_left hcoeff_ne]
  refine ⟨hbal, fun j ↦ ?_⟩
  let qS := starWeightMatrix πS (avgSpokeRate π q)
  have hcomp := orthLiftMat_transpose_mul_deflatedSymmTransition_mul_of_supported hπ hq_symm hq_supp
  have hz_eig : deflatedSymmTransition πS qS *ᵥ z = lam • z := by
    calc deflatedSymmTransition πS qS *ᵥ z
        = ((orthLiftMat π)ᵀ * deflatedSymmTransition π q * orthLiftMat π) *ᵥ z := by rw [← hcomp]
      _ = (orthLiftMat π)ᵀ *ᵥ (deflatedSymmTransition π q *ᵥ (orthLiftMat π *ᵥ z)) := by
            rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
      _ = lam • (((orthLiftMat π)ᵀ * orthLiftMat π) *ᵥ z) := by
            rw [← hu_orth, hMu, mulVec_smul, hu_orth, ← mulVec_mulVec]
      _ = lam • z := by rw [orthLiftMat_transpose_mul_self hπ, one_mulVec]
  have hz_proj : projJ πS *ᵥ z = 0 := by
    ext a; simp only [mulVec, dotProduct, projJ_apply, Pi.zero_apply]
    have hsum_z : ∑ b : Fin (m + 1), Real.sqrt (πS b) * z b = 0 := by
      have hterm (b) : Real.sqrt (πS b) * z b = starEquilibria π b * w b := by
        dsimp [z, πS]; rw [diagSqrtPi_def, mulVec_diagonal, ← mul_assoc,
          Real.mul_self_sqrt (hπS.nonneg b)]
      simp only [hterm]; exact horth
    calc ∑ b, Real.sqrt (πS a) * Real.sqrt (πS b) / (∑ k, πS k) * z b
        = (Real.sqrt (πS a) / ∑ k, πS k) * ∑ b, Real.sqrt (πS b) * z b := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
      _ = 0 := by rw [hsum_z, mul_zero]
  have hrow := congrFun hz_eig j.succ
  rw [deflatedSymmTransition_eq_symmTransition_sub_projJ, sub_mulVec, hz_proj, sub_zero,
    symmTransition_def, sub_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at hrow
  have hinv_z : diagInvSqrtPi πS *ᵥ z = w := by
    dsimp [z]; rw [mulVec_mulVec, diagInvSqrtPi_mul_diagSqrtPi hπS, one_mulVec]
  have hLw : (symmLaplacian qS *ᵥ w) j.succ =
      avgSpokeRate π q j * πS j.succ * (w j.succ - w 0) := by
    rw [symmLaplacian_mulVec_apply, Fin.sum_univ_succ]
    have hrest : ∑ k : Fin m, qS j.succ k.succ * (w j.succ - w k.succ) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by dsimp [qS]; rw [starWeightMatrix_succ_succ, zero_mul]
    rw [hrest, add_zero]; dsimp [qS]; rw [starWeightMatrix_succ_zero]
  have hdiv : πS j.succ * (Real.sqrt (πS j.succ))⁻¹ = Real.sqrt (πS j.succ) := by
    dsimp [πS]; conv_lhs => arg 1; rw [← Real.mul_self_sqrt (hπS.nonneg j.succ)]
    rw [mul_assoc, mul_inv_cancel₀ (hπS.sqrt_ne_zero j.succ), mul_one]
  have hLHS : z j.succ - (diagInvSqrtPi πS *ᵥ (symmLaplacian qS *ᵥ w)) j.succ =
      Real.sqrt (πS j.succ) * (w j.succ - avgSpokeRate π q j * (w j.succ - w 0)) := by
    rw [diagInvSqrtPi_def, mulVec_diagonal, hLw]; dsimp [z]; rw [diagSqrtPi_def, mulVec_diagonal]
    calc Real.sqrt (πS j.succ) * w j.succ -
          (Real.sqrt (πS j.succ))⁻¹ * (avgSpokeRate π q j * πS j.succ * (w j.succ - w 0))
        = Real.sqrt (πS j.succ) * w j.succ -
            avgSpokeRate π q j * (πS j.succ * (Real.sqrt (πS j.succ))⁻¹) * (w j.succ - w 0) := by
          ring
      _ = Real.sqrt (πS j.succ) * (w j.succ - avgSpokeRate π q j * (w j.succ - w 0)) := by
          rw [hdiv]; ring
  have hRHS : (lam • z) j.succ = Real.sqrt (πS j.succ) * (lam * w j.succ) := by
    dsimp [z]; rw [diagSqrtPi_def, mulVec_diagonal]; ring
  rw [hinv_z, Pi.sub_apply, hLHS, hRHS] at hrow
  have hcancel := mul_left_cancel₀ (hπS.sqrt_ne_zero j.succ) hrow
  have havg : avgSpokeRate π q j = spokeRate π q j := by
    have hR : q 0 (bladeRight j) = q 0 (bladeLeft j) / π (bladeLeft j) * π (bladeRight j) := by
      rw [← div_eq_iff (hπ.ne_zero _), ← (hasBalancedSpokeRatios_def π q).mp hbal j]
    have hS : π (bladeLeft j) + π (bladeRight j) ≠ 0 := (add_pos (hπ.pos _) (hπ.pos _)).ne'
    rw [avgSpokeRate_def, spokeRate_def, hR]; field_simp [hπ.ne_zero _, hS]
  rw [← havg, eq_div_iff (sub_ne_zero.mpr (hwdiff j).symm)]; linarith

end arxiv_2501_02117

end Papers
