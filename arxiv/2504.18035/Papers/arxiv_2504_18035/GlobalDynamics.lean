module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: D
Bhanu Prakash and D K K Vamsi, "Dynamics and Control of Additional Food Provided Prey-Predator
Systems exhibiting Holling Type-III Functional Response and Intra-specific Competition among
Predators", arXiv:2504.18035 (v1), https://arxiv.org/abs/2504.18035. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2504_18035.Stability

/-!
# Global Dynamics in the Additional-Food Parameter Plane and Pest-Management Consequences

Formalization of Sections 7 (`sec:3iscdglobaldynamics`) and 8 (`sec:3iscdconseq`) of D Bhanu
Prakash and D K K Vamsi, *Dynamics and Control of Additional Food Provided Prey-Predator Systems
exhibiting Holling Type-III Functional Response and Intra-specific Competition among Predators*
(`arXiv:2504.18035v1`):

- Partition of the zero-additional-food (`ξ = 0`) parameter space into regions `R₁` (no interior
  equilibrium, `regionR1_iff_noAddFood_le`), `R₂` (stable node interior equilibrium), and `R₃`
  (stable focus interior equilibrium), with concrete parameter witnesses inhabiting each region;
- Dividing curves in the `(α, ξ)` parameter plane:
  `\phi_1(\alpha, \xi) = \delta\xi - m(1 + \alpha\xi)` (`phiOne`),
  `\phi_2(\alpha, \xi) = \delta\xi - m(1 + \alpha\xi) + (\delta - m)\gamma^2` (`phiTwo`), and
  `\phi_3(\alpha, \xi) = 1 + \alpha\xi - \xi` (`phiThree`);
- Rigorous stability and existence characterization across the `(α, ξ)` subregions (`A_{11}`–
  `A_{14}`, `A_{21}`–`A_{25}`, `A_{31}`–`A_{35}`): exact threshold `\phi_2 > 0` for interior
  equilibrium existence and `E₁` saddle instability
  (`phiTwo_pos_imp_exists_interior_and_eqOne_saddle`), `E₁` stability and `E₂` non-existence
  when `\phi_2 < 0` (`phiTwo_neg_imp_eqOne_stable_and_no_eqTwo`), `E₀` unstable node and `E₂`
  saddle when `\phi_1 > 0` (`phiOne_pos_imp_eqZero_unstableNode_and_eqTwo_saddle`), and saddle
  structure in `A_{11}, A_{21}, A_{31}` at `ε = 0` (`regionA11_A21_A31_epsZero_saddle`);
- Section 8 biocontrol consequences: impossibility of stable pest eradication
  (`pest_eradication_impossible`), avoidance of stable pest dominance when `\phi_2 > 0`
  (`pest_dominance_avoided_of_phiTwo_pos`), and positivity and strict monotonicity in `ε` of the
  minimal interior pest density lower bound
  `minPestEquilibriumBound γ δ m ε = ε / (δ - m + ε / γ)`.

## Main declarations

- `Papers.arxiv_2504_18035.phiOne`, `Papers.arxiv_2504_18035.phiTwo`,
  `Papers.arxiv_2504_18035.phiThree`: dividing curves in the `(α, ξ)` plane.
- `Papers.arxiv_2504_18035.regionR1`, `Papers.arxiv_2504_18035.regionR2`,
  `Papers.arxiv_2504_18035.regionR3`, `Papers.arxiv_2504_18035.regionR1_iff_noAddFood_le`:
  absence-of-additional-food parameter regions and exact characterization of `R₁`.
- `Papers.arxiv_2504_18035.phiTwo_pos_imp_exists_interior_and_eqOne_saddle`,
  `Papers.arxiv_2504_18035.phiTwo_neg_imp_eqOne_stable_and_no_eqTwo`,
  `Papers.arxiv_2504_18035.phiOne_pos_imp_eqZero_unstableNode_and_eqTwo_saddle`,
  `Papers.arxiv_2504_18035.regionA11_A21_A31_epsZero_saddle`: `(α, ξ)` region dynamics.
- `Papers.arxiv_2504_18035.pest_eradication_impossible`,
  `Papers.arxiv_2504_18035.pest_dominance_avoided_of_phiTwo_pos`,
  `Papers.arxiv_2504_18035.minPestEquilibriumBound`,
  `Papers.arxiv_2504_18035.strictMonoOn_minPestEquilibriumBound`: Section 8 pest-management
  consequences.

## Source correspondence (`arXiv:2504.18035v1`)

- Section 7 (`sec:3iscdglobaldynamics`): regions `R₁, R₂, R₃` (`regionR1`, `regionR2`,
  `regionR3`), dividing curves `\phi_1, \phi_2, \phi_3` (`phiOne`, `phiTwo`, `phiThree`), and
  subregion stability results.
- Section 8 (`sec:3iscdconseq`): pest eradication, pest dominance, and coexistence / minimal
  pest density (`pest_eradication_impossible`, `pest_dominance_avoided_of_phiTwo_pos`,
  `minPestEquilibriumBound`, `strictMonoOn_minPestEquilibriumBound`).

## Formalization Notes

In Section 7 (lines 616, 632) and Section 8 (line 640), `arXiv:2504.18035v1` states that in
regions `A_{13}, A_{14}, A_{25}, A_{35}` (`\phi_2(\alpha, \xi) < 0`), both `E₁` and `E^*` are
stable; in fact, when `\phi_2(\alpha, \xi) < 0` and `ε = 0` (or whenever `interiorPoly` has no
roots in `(0, \gamma)`), no interior equilibrium `E^*` exists at all (see `Errata.lean`). Here we
prove the exact unconditional dynamics in every region.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2504_18035

/-! ### 1. Dividing Curves in the `(α, ξ)` Parameter Plane (Section 7) -/

section DividingCurves

/-- Bifurcation curve `φ₁(α, ξ) = δ * ξ - m * (1 + α * ξ)` for `E₀` and `E₂` positivity. -/
noncomputable def phiOne (δ m α ξ : ℝ) : ℝ :=
  δ * ξ - m * (1 + α * ξ)

theorem phiOne_def (δ m α ξ : ℝ) :
    phiOne δ m α ξ = δ * ξ - m * (1 + α * ξ) := rfl

/-- Bifurcation curve `φ₂(α, ξ) = δ * ξ - m * (1 + α * ξ) + (δ - m) * γ^2` for `E₁`. -/
noncomputable def phiTwo (γ δ m α ξ : ℝ) : ℝ :=
  δ * ξ - m * (1 + α * ξ) + (δ - m) * γ ^ 2

theorem phiTwo_def (γ δ m α ξ : ℝ) :
    phiTwo γ δ m α ξ = δ * ξ - m * (1 + α * ξ) + (δ - m) * γ ^ 2 := rfl

/-- Zero-competition determinant curve `φ₃(α, ξ) = 1 + α * ξ - ξ`. -/
noncomputable def phiThree (α ξ : ℝ) : ℝ :=
  1 + α * ξ - ξ

theorem phiThree_def (α ξ : ℝ) :
    phiThree α ξ = 1 + α * ξ - ξ := rfl

/-- Algebraic relation `φ₂(α, ξ) = φ₁(α, ξ) + (δ - m) * γ^2`. -/
theorem phiTwo_eq_phiOne_add (γ δ m α ξ : ℝ) :
    phiTwo γ δ m α ξ = phiOne δ m α ξ + (δ - m) * γ ^ 2 := by
  rw [phiTwo_def, phiOne_def]

@[simp]
theorem phiOne_noAddFood (δ m α : ℝ) : phiOne δ m α 0 = -m := by
  rw [phiOne_def]; ring

@[simp]
theorem phiTwo_noAddFood (γ δ m α : ℝ) : phiTwo γ δ m α 0 = (δ - m) * γ ^ 2 - m := by
  rw [phiTwo_def]; ring

@[simp]
theorem phiThree_noAddFood (α : ℝ) : phiThree α 0 = 1 := by
  rw [phiThree_def]; ring

/-- When `m < δ` and `γ ≠ 0`, `φ₁(α, ξ) < φ₂(α, ξ)` everywhere. -/
theorem phiOne_lt_phiTwo {γ δ m α ξ : ℝ} (hγ : γ ≠ 0) (hδm : m < δ) :
    phiOne δ m α ξ < phiTwo γ δ m α ξ := by
  rw [phiTwo_eq_phiOne_add]
  have hpos : 0 < (δ - m) * γ ^ 2 := mul_pos (sub_pos.mpr hδm) (sq_pos_of_ne_zero hγ)
  linarith

/-- Strict monotonicity of `ξ ↦ φ₁(α, ξ)` and `ξ ↦ φ₂(α, ξ)` when `m * α < δ`. -/
theorem phiOne_strictMono_xi {δ m α : ℝ} (h : m * α < δ) :
    StrictMono (fun ξ ↦ phiOne δ m α ξ) := by
  intro ξ₁ ξ₂ hlt
  dsimp only
  rw [phiOne_def, phiOne_def]
  have h1 : 0 < (δ - m * α) * (ξ₂ - ξ₁) := mul_pos (sub_pos.mpr h) (sub_pos.mpr hlt)
  linarith

/-- Strict monotonicity of `ξ ↦ φ₂(α, ξ)` when `m * α < δ`. -/
theorem phiTwo_strictMono_xi {γ δ m α : ℝ} (h : m * α < δ) :
    StrictMono (fun ξ ↦ phiTwo γ δ m α ξ) := by
  intro ξ₁ ξ₂ hlt
  dsimp only
  rw [phiTwo_eq_phiOne_add, phiTwo_eq_phiOne_add]
  linarith [phiOne_strictMono_xi h hlt]

end DividingCurves

/-! ### 2. Zero-Additional-Food Parameter Regions `R₁`, `R₂`, `R₃` (Section 7) -/

section InitialRegions

/-- Region `R₁`: parameters `(γ, δ, m, ε)` (`0 < γ, δ`, `0 ≤ ε`, `m < δ`) for which the system
without additional food (`ξ = 0`) has no interior equilibrium in `posQuad`. -/
def regionR1 (γ δ m ε : ℝ) : Prop :=
  0 < γ ∧ 0 < δ ∧ 0 ≤ ε ∧ m < δ ∧
    ∀ x y : ℝ, (x, y) ∈ posQuad → rescaledField γ δ m ε 0 0 (x, y) ≠ 0

theorem regionR1_def (γ δ m ε : ℝ) :
    regionR1 γ δ m ε =
      (0 < γ ∧ 0 < δ ∧ 0 ≤ ε ∧ m < δ ∧
        ∀ x y : ℝ, (x, y) ∈ posQuad → rescaledField γ δ m ε 0 0 (x, y) ≠ 0) := rfl

/-- Region `R₂`: parameters `(γ, δ, m, ε)` (`0 < γ, δ`, `0 ≤ ε`, `m < δ`) for which the system
without additional food (`ξ = 0`) has a stable node interior equilibrium `E^* ∈ posQuad`. -/
def regionR2 (γ δ m ε : ℝ) : Prop :=
  0 < γ ∧ 0 < δ ∧ 0 ≤ ε ∧ m < δ ∧
    ∃ x y : ℝ, (x, y) ∈ posQuad ∧ rescaledField γ δ m ε 0 0 (x, y) = 0 ∧
      (rescaledJacobian γ δ m ε 0 0 x y).trace < 0 ∧
      0 < (rescaledJacobian γ δ m ε 0 0 x y).det ∧
      4 * (rescaledJacobian γ δ m ε 0 0 x y).det <
        (rescaledJacobian γ δ m ε 0 0 x y).trace ^ 2

theorem regionR2_def (γ δ m ε : ℝ) :
    regionR2 γ δ m ε =
      (0 < γ ∧ 0 < δ ∧ 0 ≤ ε ∧ m < δ ∧
        ∃ x y : ℝ, (x, y) ∈ posQuad ∧ rescaledField γ δ m ε 0 0 (x, y) = 0 ∧
          (rescaledJacobian γ δ m ε 0 0 x y).trace < 0 ∧
          0 < (rescaledJacobian γ δ m ε 0 0 x y).det ∧
          4 * (rescaledJacobian γ δ m ε 0 0 x y).det <
            (rescaledJacobian γ δ m ε 0 0 x y).trace ^ 2) := rfl

/-- Region `R₃`: parameters `(γ, δ, m, ε)` (`0 < γ, δ`, `0 ≤ ε`, `m < δ`) for which the system
without additional food (`ξ = 0`) has a stable focus interior equilibrium `E^* ∈ posQuad`. -/
def regionR3 (γ δ m ε : ℝ) : Prop :=
  0 < γ ∧ 0 < δ ∧ 0 ≤ ε ∧ m < δ ∧
    ∃ x y : ℝ, (x, y) ∈ posQuad ∧ rescaledField γ δ m ε 0 0 (x, y) = 0 ∧
      (rescaledJacobian γ δ m ε 0 0 x y).trace < 0 ∧
      0 < (rescaledJacobian γ δ m ε 0 0 x y).det ∧
      (rescaledJacobian γ δ m ε 0 0 x y).trace ^ 2 <
        4 * (rescaledJacobian γ δ m ε 0 0 x y).det

theorem regionR3_def (γ δ m ε : ℝ) :
    regionR3 γ δ m ε =
      (0 < γ ∧ 0 < δ ∧ 0 ≤ ε ∧ m < δ ∧
        ∃ x y : ℝ, (x, y) ∈ posQuad ∧ rescaledField γ δ m ε 0 0 (x, y) = 0 ∧
          (rescaledJacobian γ δ m ε 0 0 x y).trace < 0 ∧
          0 < (rescaledJacobian γ δ m ε 0 0 x y).det ∧
          (rescaledJacobian γ δ m ε 0 0 x y).trace ^ 2 <
            4 * (rescaledJacobian γ δ m ε 0 0 x y).det) := rfl

/-- **Exact characterization of region `R₁`**: for `0 < γ, δ, ε` and `m < δ`, the system at
`ξ = 0` has no interior equilibrium in `posQuad` if and only if `(δ - m) * γ^2 ≤ m`. -/
theorem regionR1_iff_noAddFood_le {γ δ m ε : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hε : 0 < ε) (hδm : m < δ) :
    regionR1 γ δ m ε ↔ (δ - m) * γ ^ 2 ≤ m := by
  rw [regionR1_def]
  refine ⟨fun ⟨_, _, _, _, hno⟩ ↦ ?_, fun hle ↦ ⟨hγ, hδ, hε.le, hδm, fun x y hxy heq ↦ ?_⟩⟩
  · by_contra hgt; push Not at hgt
    have hcond : -(γ ^ 2 * (δ - m)) < δ * 0 - m * (1 + 0 * 0) := by nlinarith
    obtain ⟨x, y, hx, _, hy, _, _, _, heq⟩ :=
      exists_interiorEquilibrium hγ hε le_rfl le_rfl hcond
    exact hno x y ⟨hx, hy⟩ heq
  · rw [mem_posQuad_iff] at hxy
    obtain ⟨hpy, -, -⟩ := (interiorEquilibrium_iff hγ hε le_rfl le_rfl hxy.1 hxy.2).mp heq
    have hx_lt : x < γ := (preyNullcline_pos_iff hγ le_rfl le_rfl hxy.1).mp (hpy ▸ hxy.2)
    have hsnd : δ * (x ^ 2 + 0) * y / (1 + x ^ 2 + 0 * 0) - m * y - ε * y ^ 2 = 0 := by
      simpa [rescaledField_apply, rescaledSnd_def] using congrArg Prod.snd heq
    have hden : 0 < 1 + x ^ 2 := by positivity
    have hmul : y * (δ * x ^ 2 - m * (1 + x ^ 2) - ε * y * (1 + x ^ 2)) = 0 := by
      have hsnd' : δ * x ^ 2 * y / (1 + x ^ 2) - m * y - ε * y ^ 2 = 0 := by
        simpa only [add_zero, zero_mul] using hsnd
      field_simp [hden.ne'] at hsnd'
      linarith
    rcases mul_eq_zero.mp hmul with hy0 | hlin
    · exact hy0.not_gt hxy.2
    · have hxsq : x ^ 2 < γ ^ 2 := pow_lt_pow_left₀ hx_lt hxy.1.le (by norm_num)
      have h1 : (δ - m) * x ^ 2 < (δ - m) * γ ^ 2 :=
        mul_lt_mul_of_pos_left hxsq (sub_pos.mpr hδm)
      have hpos : 0 < ε * y * (1 + x ^ 2) := mul_pos (mul_pos hε hxy.2) (by positivity)
      have h3 : δ * x ^ 2 - m * (1 + x ^ 2) = (δ - m) * x ^ 2 - m := by ring
      linarith

/-- Concrete witness inhabiting region `R₁` (`γ = 1, δ = 2, m = 1, ε = 1`). -/
theorem regionR1_witness : regionR1 1 2 1 1 :=
  (regionR1_iff_noAddFood_le one_pos two_pos one_pos one_lt_two).mpr (by norm_num)

private lemma regionR2_witness_disc {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (heq : rescaledField (5 / 4) 2 1 2 0 0 (x, y) = 0)
    (hx_gt_119 : (119 : ℝ) / 100 < x) (hx_lt_65 : x < 6 / 5)
    (hy_gt_18 : (1 : ℝ) / 18 < y) (hy_lt_9 : y < 1 / 9)
    (hxy_ub : x * y < 118 / 1000) :
    4 * (rescaledJacobian (5 / 4) 2 1 2 0 0 x y).det <
      (rescaledJacobian (5 / 4) 2 1 2 0 0 x y).trace ^ 2 := by
  have htr_eq := rescaledJacobian_trace_eq_of_interior (γ := 5 / 4) (δ := 2) (m := 1)
    (ε := 2) (α := 0) (ξ := 0) (by norm_num) le_rfl le_rfl hx.ne' hy.ne' heq
  have hdet_eq := rescaledJacobian_det_eq_of_interior (γ := 5 / 4) (δ := 2) (m := 1)
    (ε := 2) (α := 0) (ξ := 0) (by norm_num) le_rfl le_rfl hx.ne' hy.ne' heq
  rw [htr_eq, hdet_eq]
  simp only [zero_mul, add_zero, sub_zero]
  have hden : 0 < 1 + x ^ 2 := by positivity
  have hx2_lo : (119 / 100 : ℝ) ^ 2 < x ^ 2 := by nlinarith only [hx_gt_119]
  have hx2_hi : x ^ 2 < (6 / 5 : ℝ) ^ 2 := by nlinarith only [hx_lt_65, hx]
  have hden2 : (145 / 64 : ℝ) ^ 2 < (1 + x ^ 2) ^ 2 := by nlinarith only [hx2_lo, hden]
  have htr_hi : -2 * y - x / (5 / 4) + x * y * (x ^ 2 - 1) / (1 + x ^ 2) ^ 2 < -104 / 100 := by
    have hnum_ub : x * y * (x ^ 2 - 1) < (118 / 1000) * (9 / 16) := by
      nlinarith only [hxy_ub, hx2_hi, mul_pos hx hy]
    have hterm : x * y * (x ^ 2 - 1) / (1 + x ^ 2) ^ 2 < 3 / 200 := by
      rw [div_lt_iff₀ (pow_pos hden 2)]; linarith only [hnum_ub, hden2]
    linarith only [hy_gt_18, hx_gt_119, hterm]
  have htr_neg : -2 * y - x / (5 / 4) + x * y * (x ^ 2 - 1) / (1 + x ^ 2) ^ 2 < 0 := by
    linarith only [htr_hi]
  have htr_sq : (104 / 100 : ℝ) ^ 2 <
      (-2 * y - x / (5 / 4) + x * y * (x ^ 2 - 1) / (1 + x ^ 2) ^ 2) ^ 2 := by
    nlinarith only [htr_hi]
  have hdet_ub : 4 * (2 * 2 * x ^ 3 * y * 1 / (1 + x ^ 2) ^ 3 +
      2 * x * y * (1 / (5 / 4) + (1 - x ^ 2) * y / (1 + x ^ 2) ^ 2)) < 108 / 100 := by
    have ht1 : 2 * 2 * x ^ 3 * y * 1 / (1 + x ^ 2) ^ 3 < 8 / 100 := by
      rw [div_lt_iff₀ (pow_pos hden 3)]
      have hx3 : x ^ 3 < 125 / 64 := by nlinarith only [hx, hx2_hi]
      have hx3y : x ^ 3 * y < (125 / 64) * (1 / 9) := by
        nlinarith only [hx3, hy_lt_9, pow_pos hx 3, hy]
      have hden3 : 11 < (1 + x ^ 2) ^ 3 := by
        have : (1 + x ^ 2) ^ 3 = (1 + x ^ 2) * (1 + x ^ 2) ^ 2 := by ring
        nlinarith only [this, hx2_lo, hden2]
      linarith only [hx3y, hden3]
    have ht2 : 2 * x * y * (1 / (5 / 4) + (1 - x ^ 2) * y / (1 + x ^ 2) ^ 2) < 19 / 100 := by
      have hsub : (1 - x ^ 2) * y / (1 + x ^ 2) ^ 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by nlinarith only [hx2_lo, hy]) (sq_nonneg _)
      have h1 : 2 * x * y * (1 / (5 / 4) + (1 - x ^ 2) * y / (1 + x ^ 2) ^ 2) ≤
          2 * x * y * (1 / (5 / 4)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hsub]) (by positivity)
      have h2 : 2 * x * y * (1 / (5 / 4)) < 19 / 100 := by linarith only [hxy_ub]
      linarith only [h1, h2]
    linarith only [ht1, ht2]
  linarith only [htr_sq, hdet_ub]

/-- Concrete witness inhabiting region `R₂` (stable node at `ξ = 0`,
`γ = 5/4, δ = 2, m = 1, ε = 2`). -/
theorem regionR2_witness : regionR2 (5 / 4) 2 1 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hcond : -(((5 : ℝ) / 4) ^ 2 * (2 - 1)) < 2 * 0 - 1 * (1 + 0 * 0) := by norm_num
  obtain ⟨x, y, hx, hx_lt, hy, _, hprey, _, heq⟩ :=
    exists_interiorEquilibrium (by norm_num : (0 : ℝ) < 5 / 4) (by norm_num : (0 : ℝ) < 2)
      le_rfl le_rfl hcond
  have hy_eq : y = (1 - x / (5 / 4)) * (1 + x ^ 2) / x := by
    rw [hprey, preyNullcline_def]; ring
  have hsnd : 2 * x ^ 2 * y / (1 + x ^ 2) - 1 * y - 2 * y ^ 2 = 0 := by
    have h1 := congrArg Prod.snd heq
    simpa [rescaledField_apply, rescaledSnd_def] using h1
  have hden : 0 < 1 + x ^ 2 := by positivity
  have hy_val : 2 * y = (x ^ 2 - 1) / (1 + x ^ 2) := by
    have hmul : y * (2 * y * (1 + x ^ 2) - (x ^ 2 - 1)) = 0 := by
      field_simp [hden.ne'] at hsnd
      linarith
    rcases mul_eq_zero.mp hmul with hy0 | hlin
    · exact absurd hy0 hy.ne'
    · rw [eq_div_iff hden.ne']; linarith
  have hx_gt_98 : (9 : ℝ) / 8 < x := by
    by_contra hle; push Not at hle
    have hy_gt : 29 / 144 ≤ y := by
      have h4 : 29 / 144 ≤ (1 - x / (5 / 4)) * (1 + x ^ 2) / x := by
        rw [le_div_iff₀ hx]; nlinarith [sq_nonneg (x - 9 / 8)]
      linarith
    have hy_lt : y ≤ 17 / 290 := by
      have h4 : 2 * y ≤ 17 / 145 := by
        rw [hy_val, div_le_div_iff₀ hden (by norm_num)]; nlinarith [sq_nonneg x]
      linarith
    linarith
  have hx2_lo : 81 / 64 < x ^ 2 := by nlinarith [hx_gt_98]
  have hx2_hi : x ^ 2 < 25 / 16 := by nlinarith [hx_lt]
  have hy_gt_18 : (1 : ℝ) / 18 < y := by
    have h4 : 1 / 9 < 2 * y := by
      rw [hy_val, div_lt_div_iff₀ (by norm_num) hden]; nlinarith
    linarith
  have hy_lt_9 : y < 1 / 9 := by
    have h4 : 2 * y < 2 / 9 := by
      rw [hy_val, div_lt_div_iff₀ hden (by norm_num)]; nlinarith
    linarith
  have hx_gt_119 : (119 : ℝ) / 100 < x := by
    by_contra hle; push Not at hle
    have hx2_u : x ^ 2 ≤ (119 / 100) ^ 2 := by nlinarith
    have hy_u : y < 431 / 5000 := by
      have h4 : 2 * y < 431 / 2500 := by
        rw [hy_val, div_lt_div_iff₀ hden (by norm_num)]; nlinarith
      linarith
    have hxy_u : x * y < 103 / 1000 := by nlinarith [hx_gt_98, hy_gt_18]
    have hxy_l : 103 / 1000 ≤ x * y := by
      rw [hy_eq, mul_div_cancel₀ _ hx.ne']; nlinarith
    linarith
  have hx_lt_65 : x < 6 / 5 := by
    by_contra hge; push Not at hge
    have hx2_l : (6 / 5 : ℝ) ^ 2 ≤ x ^ 2 := by nlinarith
    have hy_l : 9 / 100 < y := by
      have h4 : 9 / 50 < 2 * y := by
        rw [hy_val, div_lt_div_iff₀ (by norm_num) hden]; nlinarith
      linarith
    have hxy_l : 108 / 1000 < x * y := by nlinarith [hx_gt_98, hy_gt_18]
    have hxy_u : x * y ≤ 108 / 1000 := by
      rw [hy_eq, mul_div_cancel₀ _ hx.ne']; nlinarith
    linarith
  have hxy_ub : x * y < 118 / 1000 := by
    rw [hy_eq, mul_div_cancel₀ _ hx.ne']; nlinarith
  have htr : (rescaledJacobian (5 / 4) 2 1 2 0 0 x y).trace < 0 := by
    rw [rescaledJacobian_trace_eq_of_interior (by norm_num) le_rfl le_rfl hx.ne' hy.ne' heq]
    simp only [zero_mul, add_zero, sub_zero]
    have hx2_eq : x ^ 2 - 1 = 2 * y * (1 + x ^ 2) := by
      rw [hy_val, div_mul_cancel₀ _ hden.ne']
    have h1 : x * y * (x ^ 2 - 1) / (1 + x ^ 2) ^ 2 < 2 * y + x / (5 / 4) := by
      rw [hx2_eq, div_lt_iff₀ (pow_pos hden 2)]
      nlinarith [sq_pos_of_pos hx, sq_pos_of_pos hy, hden]
    linarith
  have hdet : 0 < (rescaledJacobian (5 / 4) 2 1 2 0 0 x y).det := by
    rw [rescaledJacobian_det_eq_of_interior (by norm_num) le_rfl le_rfl hx.ne' hy.ne' heq]
    simp only [zero_mul, add_zero, sub_zero]
    have hq : (x ^ 2 - 1) * y / (1 + x ^ 2) ^ 2 < 1 / (5 / 4) := by
      rw [div_lt_iff₀ (pow_pos hden 2)]
      nlinarith [hx2_lo, hx2_hi, hden]
    have hnum : 0 < 1 / (5 / 4) + (1 - x ^ 2) * y / (1 + x ^ 2) ^ 2 := by
      have heq' : (1 - x ^ 2) * y / (1 + x ^ 2) ^ 2 = -((x ^ 2 - 1) * y / (1 + x ^ 2) ^ 2) := by
        ring
      linarith
    have ht1 : 0 < 2 * 2 * x ^ 3 * y * 1 / (1 + x ^ 2) ^ 3 := by positivity
    have ht2 : 0 < 2 * x * y * (1 / (5 / 4) + (1 - x ^ 2) * y / (1 + x ^ 2) ^ 2) := by positivity
    linarith
  have hdisc := regionR2_witness_disc hx hy heq hx_gt_119 hx_lt_65 hy_gt_18 hy_lt_9 hxy_ub
  exact ⟨x, y, ⟨hx, hy⟩, heq, htr, hdet, hdisc⟩

/-- Concrete witness inhabiting region `R₃` (stable focus at `ξ = 0`,
`γ = 4, δ = 2, m = 1, ε = 1/2`). -/
theorem regionR3_witness : regionR3 4 2 1 (1 / 2) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hcond : -((4 : ℝ) ^ 2 * (2 - 1)) < 2 * 0 - 1 * (1 + 0 * 0) := by norm_num
  obtain ⟨x, y, hx, hx_lt, hy, _, hprey, _, heq⟩ :=
    exists_interiorEquilibrium (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 1 / 2)
      le_rfl le_rfl hcond
  have hy_eq : y = (1 - x / 4) * (1 + x ^ 2) / x := by
    rw [hprey, preyNullcline_def]; ring
  have hsnd : 2 * x ^ 2 * y / (1 + x ^ 2) - 1 * y - (1 / 2) * y ^ 2 = 0 := by
    have h1 := congrArg Prod.snd heq
    simpa [rescaledField_apply, rescaledSnd_def] using h1
  have hden : 0 < 1 + x ^ 2 := by positivity
  have hy_val : y / 2 = (x ^ 2 - 1) / (1 + x ^ 2) := by
    have hmul : y * ((y / 2) * (1 + x ^ 2) - (x ^ 2 - 1)) = 0 := by
      field_simp [hden.ne'] at hsnd
      linarith
    rcases mul_eq_zero.mp hmul with hy0 | hlin
    · exact absurd hy0 hy.ne'
    · rw [eq_div_iff hden.ne']; linarith
  have hx_gt_two : 2 < x := by
    by_contra hle; push Not at hle
    have hy_gt : 5 / 4 ≤ y := by
      have h4 : 5 / 4 ≤ (1 - x / 4) * (1 + x ^ 2) / x := by
        rw [le_div_iff₀ hx]; nlinarith [sq_nonneg (x - 2)]
      linarith
    have hy_lt : y ≤ 6 / 5 := by
      have h4 : y / 2 ≤ 3 / 5 := by
        rw [hy_val, div_le_div_iff₀ hden (by norm_num)]; nlinarith [sq_nonneg x]
      linarith
    linarith
  have hx_lt_52 : x < 5 / 2 := by
    by_contra hge; push Not at hge
    have hy_lt : y ≤ 87 / 80 := by
      have h4 : (1 - x / 4) * (1 + x ^ 2) / x ≤ 87 / 80 := by
        rw [div_le_iff₀ hx]; nlinarith [sq_nonneg (x - 5 / 2)]
      linarith
    have hy_gt : 42 / 29 ≤ y := by
      have h4 : 21 / 29 ≤ y / 2 := by
        rw [hy_val, div_le_div_iff₀ (by norm_num) hden]; nlinarith [sq_nonneg (x - 5 / 2)]
      linarith
    linarith
  have hx_lt_2110 : x < 21 / 10 := by
    by_contra hge; push Not at hge
    have hx2_l : (21 / 10 : ℝ) ^ 2 ≤ x ^ 2 := by nlinarith only [hge]
    have hy_gt : 63 / 50 < y := by
      have h4 : 63 / 100 < y / 2 := by
        rw [hy_val, div_lt_div_iff₀ (by norm_num) hden]; nlinarith only [hx2_l]
      linarith only [h4]
    have hy_lt : y < 63 / 50 := by
      have hxy : x * y = (1 - x / 4) * (1 + x ^ 2) := by
        rw [hy_eq, mul_div_cancel₀ _ hx.ne']
      set t := x - 23 / 10
      have ht_lo : -(1 / 5 : ℝ) ≤ t := by simp only [t]; linarith only [hge]
      have ht_hi : t ≤ 1 / 5 := by simp only [t]; linarith only [hx_lt_52]
      have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
      have ht2 : t ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by nlinarith only [ht_lo, ht_hi]
      have ht3_lo : -(1 / 5 : ℝ) ^ 3 ≤ t ^ 3 := by nlinarith only [ht_lo, ht2]
      have hx_eq : x = 23 / 10 + t := by simp only [t]; ring
      have hpoly_lt : (1 - (23 / 10 + t) / 4) * (1 + (23 / 10 + t) ^ 2) <
          (63 / 50) * (23 / 10 + t) := by
        ring_nf
        linarith only [ht_lo, ht_hi, ht2_nn, ht3_lo]
      rw [← hx_eq] at hpoly_lt
      nlinarith only [hxy, hpoly_lt, hx_gt_two]
    linarith only [hy_gt, hy_lt]
  have hx2_lo : 4 < x ^ 2 := by nlinarith only [hx_gt_two]
  have hx2_hi : x ^ 2 < 441 / 100 := by nlinarith only [hx_lt_2110, hx]
  have hy_gt_1110 : 11 / 10 < y := by
    have h4 : 11 / 20 < y / 2 := by
      rw [hy_val, div_lt_div_iff₀ (by norm_num) hden]; nlinarith only [hx2_lo]
    linarith only [h4]
  have hy_lt_75 : y < 7 / 5 := by
    have h4 : y / 2 < 7 / 10 := by
      rw [hy_val, div_lt_div_iff₀ hden (by norm_num)]; nlinarith only [hx2_hi]
    linarith only [h4]
  have hx2_eq : x ^ 2 - 1 = (y / 2) * (1 + x ^ 2) := by
    rw [hy_val, div_mul_cancel₀ _ hden.ne']
  have htr : (rescaledJacobian 4 2 1 (1 / 2) 0 0 x y).trace < 0 := by
    rw [rescaledJacobian_trace_eq_of_interior (by norm_num) le_rfl le_rfl hx.ne' hy.ne' heq]
    simp only [zero_mul, add_zero, sub_zero]
    have hxy_lt : x * y < 15 / 4 := by nlinarith only [hx_lt_52, hy_lt_75, hx, hy]
    have hxyy2 : x * y * (y / 2) < 45 / 16 := by nlinarith only [hxy_lt, hy_lt_75, mul_pos hx hy]
    have h1 : x * y * (x ^ 2 - 1) / (1 + x ^ 2) ^ 2 < 1 / 2 * y + x / 4 := by
      rw [hx2_eq, div_lt_iff₀ (pow_pos hden 2)]
      have hlhs : x * y * (y / 2 * (1 + x ^ 2)) = x * y * (y / 2) * (1 + x ^ 2) := by ring
      nlinarith only [hlhs, hxyy2, hx2_lo, hden, hy_gt_1110, hx_gt_two]
    linarith only [h1]
  have hdet : 0 < (rescaledJacobian 4 2 1 (1 / 2) 0 0 x y).det := by
    rw [rescaledJacobian_det_eq_of_interior (by norm_num) le_rfl le_rfl hx.ne' hy.ne' heq]
    simp only [zero_mul, add_zero, sub_zero]
    have hy2 : y ^ 2 < 9 / 4 := by nlinarith only [hy_lt_75, hy]
    have hq : (x ^ 2 - 1) * y / (1 + x ^ 2) ^ 2 < 1 / 4 := by
      rw [hx2_eq, div_lt_iff₀ (pow_pos hden 2)]
      have hlhs : y / 2 * (1 + x ^ 2) * y = (y ^ 2 / 2) * (1 + x ^ 2) := by ring
      nlinarith only [hlhs, hy2, hx2_lo, hden]
    have hnum : 0 < 1 / 4 + (1 - x ^ 2) * y / (1 + x ^ 2) ^ 2 := by
      have heq' : (1 - x ^ 2) * y / (1 + x ^ 2) ^ 2 = -((x ^ 2 - 1) * y / (1 + x ^ 2) ^ 2) := by
        ring
      linarith only [hq, heq']
    have ht1 : 0 < 2 * 2 * x ^ 3 * y * 1 / (1 + x ^ 2) ^ 3 := by positivity
    have ht2 : 0 < 1 / 2 * x * y * (1 / 4 + (1 - x ^ 2) * y / (1 + x ^ 2) ^ 2) := by
      positivity
    linarith only [ht1, ht2]
  have hdisc : (rescaledJacobian 4 2 1 (1 / 2) 0 0 x y).trace ^ 2 <
      4 * (rescaledJacobian 4 2 1 (1 / 2) 0 0 x y).det := by
    rw [rescaledJacobian_trace_eq_of_interior (by norm_num) le_rfl le_rfl hx.ne' hy.ne' heq,
      rescaledJacobian_det_eq_of_interior (by norm_num) le_rfl le_rfl hx.ne' hy.ne' heq]
    simp only [zero_mul, add_zero, sub_zero]
    have hden2 : (1 + x ^ 2) ^ 2 < (541 / 100) ^ 2 := by nlinarith only [hx2_hi, hden]
    have htr_lo : -(101 : ℝ) / 100 < -1 / 2 * y - x / 4 +
        x * y * (x ^ 2 - 1) / (1 + x ^ 2) ^ 2 := by
      have hnum_lo : 33 / 5 < x * y * (x ^ 2 - 1) := by
        have hxy : (2 : ℝ) * (11 / 10) < x * y := by nlinarith only [hx_gt_two, hy_gt_1110]
        nlinarith only [hxy, hx2_lo]
      have hpos : 22 / 100 < x * y * (x ^ 2 - 1) / (1 + x ^ 2) ^ 2 := by
        rw [lt_div_iff₀ (pow_pos hden 2)]; linarith only [hnum_lo, hden2]
      linarith only [hy_lt_75, hx_lt_2110, hpos]
    have htr_neg : -1 / 2 * y - x / 4 + x * y * (x ^ 2 - 1) / (1 + x ^ 2) ^ 2 < 0 := by
      have htr' := htr
      have htr_eq := rescaledJacobian_trace_eq_of_interior (by norm_num) le_rfl le_rfl
        hx.ne' hy.ne' heq
      rw [htr_eq] at htr'
      simp only [zero_mul, add_zero, sub_zero] at htr'
      linarith only [htr']
    have htr_sq : (-1 / 2 * y - x / 4 + x * y * (x ^ 2 - 1) / (1 + x ^ 2) ^ 2) ^ 2 <
        103 / 100 := by
      nlinarith only [htr_lo, htr_neg]
    have hdet_lb : 103 / 100 < 4 * (2 * 2 * x ^ 3 * y * 1 / (1 + x ^ 2) ^ 3 +
        1 / 2 * x * y * (1 / 4 + (1 - x ^ 2) * y / (1 + x ^ 2) ^ 2)) := by
      have ht1 : 22 / 100 < 2 * 2 * x ^ 3 * y * 1 / (1 + x ^ 2) ^ 3 := by
        rw [lt_div_iff₀ (pow_pos hden 3)]
        have hx3 : 8 < x ^ 3 := by nlinarith only [hx_gt_two, hx2_lo]
        have hx3y : (8 : ℝ) * (11 / 10) < x ^ 3 * y := by
          nlinarith only [hx3, hy_gt_1110, pow_pos hx 3, hy]
        have hden3 : (1 + x ^ 2) ^ 3 < 159 := by
          have : (1 + x ^ 2) ^ 3 = (1 + x ^ 2) * (1 + x ^ 2) ^ 2 := by ring
          nlinarith only [this, hx2_hi, hden2]
        linarith only [hx3y, hden3]
      have ht2 : 5 / 100 < 1 / 2 * x * y * (1 / 4 + (1 - x ^ 2) * y / (1 + x ^ 2) ^ 2) := by
        have hy2 : y ^ 2 < 49 / 25 := by nlinarith only [hy_lt_75, hy]
        have hq : (x ^ 2 - 1) * y / (1 + x ^ 2) ^ 2 < 1 / 5 := by
          rw [hx2_eq, div_lt_iff₀ (pow_pos hden 2)]
          have hlhs : y / 2 * (1 + x ^ 2) * y = (y ^ 2 / 2) * (1 + x ^ 2) := by ring
          nlinarith only [hlhs, hy2, hx2_lo, hden]
        have hnum : 1 / 20 < 1 / 4 + (1 - x ^ 2) * y / (1 + x ^ 2) ^ 2 := by
          have heq' : (1 - x ^ 2) * y / (1 + x ^ 2) ^ 2 = -((x ^ 2 - 1) * y / (1 + x ^ 2) ^ 2) := by
            ring
          linarith only [hq, heq']
        have hxy : (2 : ℝ) * (11 / 10) < x * y := by nlinarith only [hx_gt_two, hy_gt_1110]
        nlinarith only [hxy, hnum]
      linarith only [ht1, ht2]
    linarith only [htr_sq, hdet_lb]
  exact ⟨x, y, ⟨hx, hy⟩, heq, htr, hdet, hdisc⟩

end InitialRegions

/-! ### 3. Stability and Existence Across `(α, ξ)` Subregions (Section 7) -/

section ParameterPlaneDynamics

/-- Whenever `φ₂(α, ξ) > 0` (`0 < γ, ε`, `0 ≤ α, ξ`), the axial equilibrium `E₁` is
a saddle and at least one interior equilibrium `E^* ∈ posQuad` exists. -/
theorem phiTwo_pos_imp_exists_interior_and_eqOne_saddle {γ δ m ε α ξ : ℝ}
    (hγ : 0 < γ) (hε : 0 < ε) (hα : 0 ≤ α) (hξ : 0 ≤ ξ)
    (hφ₂ : 0 < phiTwo γ δ m α ξ) :
    ¬ ODE.IsLyapunovStable (rescaledField γ δ m ε α ξ) (eqOne γ) ∧
    ∃ x y : ℝ, (x, y) ∈ posQuad ∧ rescaledField γ δ m ε α ξ (x, y) = 0 := by
  rw [phiTwo_def] at hφ₂
  refine ⟨(not_isLyapunovStable_eqOne hγ hα hξ (by linarith)).2, ?_⟩
  have hcond : -(γ ^ 2 * (δ - m)) < δ * ξ - m * (1 + α * ξ) := by
    have : γ ^ 2 * (δ - m) = (δ - m) * γ ^ 2 := by ring
    linarith
  obtain ⟨x, y, hx, _, hy, _, _, _, heq⟩ :=
    exists_interiorEquilibrium hγ hε hα hξ hcond
  exact ⟨x, y, ⟨hx, hy⟩, heq⟩

/-- Whenever `φ₂(α, ξ) < 0` (`0 < γ`, `m < δ`, `0 ≤ α, ξ`), `E₁` is locally asymptotically
stable, `φ₁(α, ξ) < 0`, `E₀` is a saddle, and `E₂` does not lie in `posQuad`. -/
theorem phiTwo_neg_imp_eqOne_stable_and_no_eqTwo {γ δ m ε α ξ : ℝ}
    (hγ : 0 < γ) (hδm : m < δ) (hα : 0 ≤ α) (hξ : 0 ≤ ξ)
    (hφ₂ : phiTwo γ δ m α ξ < 0) :
    ODE.IsLocallyAsymptoticallyStable (rescaledField γ δ m ε α ξ) (eqOne γ) ∧
    phiOne δ m α ξ < 0 ∧
    ¬ ODE.IsLyapunovStable (rescaledField γ δ m ε α ξ) eqZero ∧
    eqTwo δ m ε α ξ ∉ posQuad := by
  have hφ₁ : phiOne δ m α ξ < 0 := (phiOne_lt_phiTwo hγ.ne' hδm).trans hφ₂
  rw [phiTwo_def] at hφ₂
  rw [phiOne_def] at hφ₁
  refine ⟨isLocallyAsymptoticallyStable_eqOne hγ hα hξ (by linarith), hφ₁,
    (not_isLyapunovStable_eqZero_of_lt hα hξ hφ₁).2, ?_⟩
  simp [eqTwo_def, posQuad_def]

/-- Whenever `φ₁(α, ξ) > 0` (`0 < ε`, `0 ≤ α, ξ`), `E₀` is an unstable node and
`E₂` lies on the positive `y`-axis (`eqTwo δ m ε α ξ ∈ nonnegQuad` and `0 < (eqTwo δ m ε α ξ).2`)
and is a saddle. -/
theorem phiOne_pos_imp_eqZero_unstableNode_and_eqTwo_saddle {γ δ m ε α ξ : ℝ}
    (hε : 0 < ε) (hα : 0 ≤ α) (hξ : 0 ≤ ξ)
    (hφ₁ : 0 < phiOne δ m α ξ) :
    (∀ μ : ℂ,
      ((rescaledJacobian γ δ m ε α ξ 0 0).map Complex.ofReal).charpoly.eval μ = 0 →
        0 < μ.re) ∧
    eqTwo δ m ε α ξ ∈ nonnegQuad ∧
    0 < (eqTwo δ m ε α ξ).2 ∧
    ¬ ODE.IsLyapunovStable (rescaledField γ δ m ε α ξ) (eqTwo δ m ε α ξ) := by
  rw [phiOne_def] at hφ₁
  have hden : 0 < 1 + α * ξ := by nlinarith [mul_nonneg hα hξ]
  have hy2 : 0 < (eqTwo δ m ε α ξ).2 := by
    rw [eqTwo_snd]; exact div_pos hφ₁ (mul_pos hε hden)
  refine ⟨fun μ hμ ↦ ?_, ?_, hy2, (not_isLyapunovStable_eqTwo_of_pos hε hα hξ hφ₁).2.2⟩
  · change ((rescaledJacobian γ δ m ε α ξ eqZero.1 eqZero.2).map Complex.ofReal).charpoly.eval μ =
      0 at hμ
    rw [charpoly_rescaledJacobian_eqZero hden.ne'] at hμ
    rcases hμ with rfl | rfl
    · norm_num
    · exact div_pos hφ₁ hden
  · rw [mem_nonnegQuad_iff, eqTwo_fst]
    exact ⟨le_rfl, hy2.le⟩

/-- In subregions `A₁₁, A₂₁, A₃₁` (`φ₁(α, ξ) > 0` and `φ₃(α, ξ) < 0`) with zero intra-specific
competition (`ε = 0`), `E₀` is an unstable node, `E₁` and `E₂` are not Lyapunov stable, and every
interior equilibrium `E^* ∈ posQuad` has negative Jacobian determinant (saddle). -/
theorem regionA11_A21_A31_epsZero_saddle {γ δ m α ξ : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hδm : m < δ) (hα : 0 ≤ α) (hξ : 0 ≤ ξ)
    (hφ₁ : 0 < phiOne δ m α ξ) (hφ₃ : phiThree α ξ < 0) :
    (∀ μ : ℂ,
      ((rescaledJacobian γ δ m 0 α ξ 0 0).map Complex.ofReal).charpoly.eval μ = 0 →
        0 < μ.re) ∧
    ¬ ODE.IsLyapunovStable (rescaledField γ δ m 0 α ξ) (eqOne γ) ∧
    ¬ ODE.IsLyapunovStable (rescaledField γ δ m 0 α ξ) (eqTwo δ m 0 α ξ) ∧
    ∀ x y : ℝ, (x, y) ∈ posQuad → rescaledField γ δ m 0 α ξ (x, y) = 0 →
      (rescaledJacobian γ δ m 0 α ξ x y).det < 0 ∧
      ¬ ODE.IsLyapunovStable (rescaledField γ δ m 0 α ξ) (x, y) := by
  have hφ₂ : 0 < phiTwo γ δ m α ξ := hφ₁.trans (phiOne_lt_phiTwo hγ.ne' hδm)
  rw [phiOne_def] at hφ₁
  rw [phiTwo_def] at hφ₂
  rw [phiThree_def] at hφ₃
  have hden : 0 < 1 + α * ξ := by nlinarith [mul_nonneg hα hξ]
  have heq2 : eqTwo δ m 0 α ξ = eqZero := by ext <;> simp [eqTwo_def, eqZero_def]
  refine ⟨fun μ hμ ↦ ?_,
    (not_isLyapunovStable_eqOne hγ hα hξ (by linarith)).2,
    heq2 ▸ not_isLyapunovStable_eqZero hγ, fun x y hxy heq ↦ ?_⟩
  · change ((rescaledJacobian γ δ m 0 α ξ eqZero.1 eqZero.2).map Complex.ofReal).charpoly.eval μ =
      0 at hμ
    rw [charpoly_rescaledJacobian_eqZero hden.ne'] at hμ
    rcases hμ with rfl | rfl
    · norm_num
    · exact div_pos hφ₁ hden
  · rw [mem_posQuad_iff] at hxy
    exact not_isLyapunovStable_interior_of_eps_zero hγ hδ hα hξ hxy.1 hxy.2 heq hφ₃

end ParameterPlaneDynamics

/-! ### 4. Consequences of Providing Additional Food (Section 8) -/

section BiocontrolConsequences

/-- **Impossibility of stable pest eradication (Section 8)**: for all `0 < γ, δ, ε` and
`0 ≤ α, ξ`, neither the trivial equilibrium `E₀ = (0, 0)` nor the pest-free axial equilibrium
`E₂` (whenever `φ₁(α, ξ) ≥ 0`) is Lyapunov stable; in fact no prey-free equilibrium `(0, y)`
with `0 ≤ y` is ever Lyapunov stable. -/
theorem pest_eradication_impossible {γ δ m ε α ξ : ℝ}
    (hγ : 0 < γ) (hε : 0 < ε) (hα : 0 ≤ α) (hξ : 0 ≤ ξ) :
    ¬ ODE.IsLyapunovStable (rescaledField γ δ m ε α ξ) eqZero ∧
    (0 ≤ phiOne δ m α ξ →
      ¬ ODE.IsLyapunovStable (rescaledField γ δ m ε α ξ) (eqTwo δ m ε α ξ)) := by
  refine ⟨not_isLyapunovStable_eqZero hγ, fun hφ₁ ↦ ?_⟩
  rw [phiOne_def] at hφ₁
  exact not_isLyapunovStable_eqTwo_of_nonneg hγ hε hα hξ hφ₁

/-- **Avoidance of stable pest dominance (Section 8)**: whenever `φ₂(α, ξ) > 0` (`0 < γ, ε`,
`0 ≤ α, ξ`), the natural-enemy-free equilibrium `E₁ = (γ, 0)` is a saddle (not Lyapunov
stable) and at least one coexistence equilibrium `E^* ∈ posQuad` exists. -/
theorem pest_dominance_avoided_of_phiTwo_pos {γ δ m ε α ξ : ℝ}
    (hγ : 0 < γ) (hε : 0 < ε) (hα : 0 ≤ α) (hξ : 0 ≤ ξ)
    (hφ₂ : 0 < phiTwo γ δ m α ξ) :
    ¬ ODE.IsLyapunovStable (rescaledField γ δ m ε α ξ) (eqOne γ) ∧
    ∃ x y : ℝ, (x, y) ∈ posQuad ∧ rescaledField γ δ m ε α ξ (x, y) = 0 :=
  phiTwo_pos_imp_exists_interior_and_eqOne_saddle hγ hε hα hξ hφ₂

/-- Minimal pest equilibrium lower bound `ε / (δ - m + ε / γ)` (Section 8, line 642). -/
noncomputable def minPestEquilibriumBound (γ δ m ε : ℝ) : ℝ :=
  ε / (δ - m + ε / γ)

theorem minPestEquilibriumBound_def (γ δ m ε : ℝ) :
    minPestEquilibriumBound γ δ m ε = ε / (δ - m + ε / γ) := rfl

/-- When `0 < γ, ε` and `m < δ`, `0 < minPestEquilibriumBound γ δ m ε < γ`. -/
theorem minPestEquilibriumBound_pos_and_lt_gamma {γ δ m ε : ℝ}
    (hγ : 0 < γ) (hε : 0 < ε) (hδm : m < δ) :
    0 < minPestEquilibriumBound γ δ m ε ∧ minPestEquilibriumBound γ δ m ε < γ := by
  rw [minPestEquilibriumBound_def]
  have hden : 0 < δ - m + ε / γ := by linarith [sub_pos.mpr hδm, div_pos hε hγ]
  refine ⟨div_pos hε hden, (div_lt_iff₀ hden).mpr ?_⟩
  have hmul : γ * (δ - m + ε / γ) = γ * (δ - m) + ε := by
    field_simp [hγ.ne']
  linarith [mul_pos hγ (sub_pos.mpr hδm)]

/-- **Strict monotonicity in intra-specific competition `ε` (Section 8)**:
for fixed `0 < γ` and `m < δ`, `ε ↦ minPestEquilibriumBound γ δ m ε` is strictly increasing on
`(0, ∞)`, confirming that higher predator competition raises the minimal reachable pest level. -/
theorem strictMonoOn_minPestEquilibriumBound {γ δ m : ℝ} (hγ : 0 < γ) (hδm : m < δ) :
    StrictMonoOn (fun ε ↦ minPestEquilibriumBound γ δ m ε) (Ioi 0) := by
  intro ε₁ hε₁ ε₂ hε₂ hlt
  dsimp only
  rw [minPestEquilibriumBound_def, minPestEquilibriumBound_def]
  have hd₁ : 0 < δ - m + ε₁ / γ := by linarith [sub_pos.mpr hδm, div_pos hε₁ hγ]
  have hd₂ : 0 < δ - m + ε₂ / γ := by linarith [sub_pos.mpr hδm, div_pos hε₂ hγ]
  rw [div_lt_div_iff₀ hd₁ hd₂]
  have hdiff : ε₂ * (δ - m + ε₁ / γ) - ε₁ * (δ - m + ε₂ / γ) = (ε₂ - ε₁) * (δ - m) := by ring
  have hpos : 0 < (ε₂ - ε₁) * (δ - m) := mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hδm)
  linarith

/-- Whenever `1 ≤ α` (`0 < γ, δ, ε`, `m < δ`, `0 ≤ ξ`), every interior equilibrium
`(x^*, y^*) ∈ posQuad` satisfies `minPestEquilibriumBound γ δ m ε < x^* < γ`. -/
theorem minPestEquilibriumBound_lt_interior_fst {γ δ m ε α ξ x y : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hε : 0 < ε) (hα : 1 ≤ α) (hξ : 0 ≤ ξ) (hδm : m < δ)
    (hx : 0 < x) (hy : 0 < y) (heq : rescaledField γ δ m ε α ξ (x, y) = 0) :
    minPestEquilibriumBound γ δ m ε < x ∧ x < γ := by
  rw [minPestEquilibriumBound_def]
  exact interiorEquilibrium_fst_gt_of_one_le_alpha hγ hδ hε hα hξ hδm hx hy heq

end BiocontrolConsequences

end Papers.arxiv_2504_18035

end
