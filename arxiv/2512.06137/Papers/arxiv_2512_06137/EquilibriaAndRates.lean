module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Chen, Tejas Kotwal, Govind Menon,
   "Entropic Regularization in the Deep Linear Network", arXiv:2512.06137 (v1),
   https://arxiv.org/abs/2512.06137. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2512_06137.EuclideanConcavity
public import Papers.arxiv_2512_06137.ExactDiagonalFlow

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Free-Energy Equilibria, Symmetry Uniqueness, and Source Counterexamples

Equilibria and global minimization of the spectral-energy free energy `F_β = E - β⁻¹ S_N` on the
singular-value chamber `svChamber d` (`arXiv:2512.06137v1`): pairwise kernel monotonicity and
skewness (Lemmas 6.1–6.2), sharp uniqueness of the scalar balance solution `σ_⋆` (Lemma 6.3),
isotropic uniqueness and global minimization (Theorem 1.2), uniqueness by permutation symmetry,
together with counterexamples showing sharpness of hypotheses in Lemma 6.3 and Theorem 1.2.
(Local convergence rates in Subsection 6.4 and Theorem 1.3 are formalized in `LocalRates.lean`.)

## Main declarations

* `Papers.arxiv_2512_06137.strictAntiOn_rN_left`,
  `Papers.arxiv_2512_06137.rN_sub_rN_nonpos`,
  `Papers.arxiv_2512_06137.rN_sub_rN_eq_zero_iff`,
  `Papers.arxiv_2512_06137.rN_sub_rN_neg`: monotonicity and skewness of `r_N(a, b)`.
* `Papers.arxiv_2512_06137.IsBalanceSolution`, `Papers.arxiv_2512_06137.balanceSigma`,
  `Papers.arxiv_2512_06137.existsUnique_balance_solution`: sharp scalar balance condition and
  unique positive solution `σ_⋆`.
* `Papers.arxiv_2512_06137.chamberFlowRHS`,
  `Papers.arxiv_2512_06137.chamberFlowVec`,
  `Papers.arxiv_2512_06137.hasFDerivAt_evalChamber`,
  `Papers.arxiv_2512_06137.hasFDerivAt_freeEnergyChamber`,
  `Papers.arxiv_2512_06137.partial_freeEnergyChamber_eq`: chamber gradient flow vector field
  and Fréchet derivatives of `E.evalChamber` and `freeEnergyChamber`.
* `Papers.arxiv_2512_06137.equilibrium_and_minimizer_freeEnergyChamber`,
  `Papers.arxiv_2512_06137.schattenEquilibriumSigma_isBalanceSolution`,
  `Papers.arxiv_2512_06137.balanceSigma_schattenEnergy`,
  `Papers.arxiv_2512_06137.perm_fix_minimizer_of_strictConvexOn`: characterization of equilibria
  and global minimizers of `F_β` on `svChamber d`, Schatten-`p` matching with
  `schattenEquilibriumSigma`, and uniqueness by permutation symmetry.
* `Papers.arxiv_2512_06137.not_exists_balance_and_equilibrium_exp_neg`,
  `Papers.arxiv_2512_06137.exists_multiple_balance_solutions_nonconvex_g`,
  `Papers.arxiv_2512_06137.anisotropic_equilibrium_and_minimizer_schatten_one_two_two`:
  explicit `SpectralEnergy` counterexamples to unconditioned Lemma 6.3 and `(2, 2, 1)` Theorem 1.2.

## Source correspondence

* Section 1 (`\label{subsec:results}`, `chen_kotwal_menon-v2.tex`, lines 227–238):
  - Theorem 1.2 (`\label{thm:isotropic}`, `\label{eq:balance-equil}`):
    `IsBalanceSolution`, `equilibrium_and_minimizer_freeEnergyChamber`,
    `schattenEquilibriumSigma_isBalanceSolution`, `balanceSigma_schattenEnergy`.
* Section 6 (`\label{sec:equilibria-rates}`, `chen_kotwal_menon-v2.tex`, lines 1408–1570):
  - Lemma 6.1 (`\label{lem:monotone-summand}`): `strictAntiOn_rN_left`.
  - Lemma 6.2 (`\label{lem:skew}`, `\label{eq:skew-ineq}`): `rN_sub_rN_nonpos`,
    `rN_sub_rN_eq_zero_iff`, `rN_sub_rN_neg`.
  - Lemma 6.3 (`\label{lem:balance-unique}`, `\label{eq:balance-unique-1}`):
    `existsUnique_balance_solution`.
  - Remark (`Uniqueness by symmetry`, lines 1487–1494):
    `strictConvexOn_freeEnergyChamber_of_strictConvexOn`,
    `perm_fix_minimizer_of_strictConvexOn`.

## Formalization notes

* In Lemma 6.3 (`\label{lem:balance-unique}`, lines 1435–1442 & 1523–1569), the statement omits
  convexity of `g` and a growth/positivity assumption `∃ σ₁ > 0, 0 < g'(d f(σ₁)) f'(σ₁)`:
  - `not_exists_balance_and_equilibrium_exp_neg`: `g = id`, `f(σ) = exp (-σ)` satisfies
    Definition 1.1 (`g'' ≥ 0`, `f'' > 0`) yet has no balance solution, no critical point, and no
    minimizer.
  - `exists_multiple_balance_solutions_nonconvex_g`: `g(s) = 2 arctan s`, `f = id` satisfies
    Definition 1.1 (`g' > 0`, `f'' ≥ 0`) yet has two distinct balance solutions
    `(2 ± √3) / 2` and no minimizer on `svChamber 2`.
* In Theorem 1.2 (`\label{thm:isotropic}`, lines 227–238), when `(N, d, p) = (2, 2, 1)`, `F_β`
  fails to be strictly convex (`g = id`, `f(σ) = σ` is affine, `S_2` is constant on
  `σ₁ + σ₂ = const`), admitting anisotropic equilibria and minimizers such as `(3/(8β), 1/(8β))`
  (`anisotropic_equilibrium_and_minimizer_schatten_one_two_two`).
-/

public section

namespace Papers.arxiv_2512_06137

open Filter Matrix Topology
open scoped BigOperators

/-! ### 1. Monotonicity and Skewness of the Pairwise Kernel `r_N` (Lemmas 6.1–6.2) -/

/-- Lemma 6.1: For `2 ≤ N` and fixed `b > 0`, the map `a ↦ r_N(a, b)` is strictly decreasing on
`(0, ∞)`. -/
theorem strictAntiOn_rN_left {N : ℕ} (hN : 2 ≤ N) {b : ℝ} (hb : 0 < b) :
    StrictAntiOn (fun a : ℝ ↦ rN N a b) (Set.Ioi 0) := by
  have hN1 : 1 ≤ N := by omega
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun a ha ↦ (hasDerivAt_rN_left hN1 ha hb).continuousAt.continuousWithinAt) fun a ha ↦ ?_
  rw [interior_Ioi] at ha
  rw [(hasDerivAt_rN_left hN1 ha hb).deriv]
  exact qN_neg hN ha hb

private lemma strictly_convex_rpow_aux {c : ℝ} (hc1 : 1 < c) {r : ℝ} (hr : 1 < r) :
    0 < r ^ c - c * r + (c - 1) := by
  have hsc : StrictConvexOn ℝ (Set.Ici 0) (fun t : ℝ ↦ t ^ c) := strictConvexOn_rpow hc1
  have hslope := hsc.lt_slope_of_hasDerivAt (Set.mem_Ici.mpr zero_le_one)
    (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ r)) hr
    (Real.hasDerivAt_rpow_const (Or.inl one_ne_zero))
  simp only [Real.one_rpow, mul_one, slope_def_field] at hslope
  have hden : 0 < r - 1 := sub_pos.mpr hr
  have hmul := (lt_div_iff₀ hden).mp hslope
  linarith

private lemma skew_bracket_identity {N : ℕ} (hN : 2 ≤ N) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : b < a) :
    rN N a b - rN N b a =
      (1 / (b * (a / b - 1))) *
        (1 - (1 / (N : ℝ)) * (((a / b) ^ ((2 : ℝ) / N - 1) + 1) * (a / b - 1) /
          ((a / b) ^ ((2 : ℝ) / N) - 1))) := by
  set α := (2 : ℝ) / N
  set r := a / b
  have hr : 1 < r := (one_lt_div hb).mpr hab
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα : 0 < α := by positivity
  have ha_eq : a = r * b := (div_mul_cancel₀ a hb.ne').symm
  have hr_sub : r - 1 ≠ 0 := (sub_pos.mpr hr).ne'
  have hrα_gt : 1 < r ^ α := Real.one_lt_rpow hr hα
  have hrα_sub : r ^ α - 1 ≠ 0 := (sub_pos.mpr hrα_gt).ne'
  have hab_ne : a ≠ b := hab.ne'
  rw [rN_of_ne N hab_ne, rN_of_ne N hab_ne.symm]
  have hpart1 : a / (a ^ 2 - b ^ 2) - b / (b ^ 2 - a ^ 2) = 1 / (b * (r - 1)) := by
    rw [ha_eq]
    have hden1 : (r * b) ^ 2 - b ^ 2 = b ^ 2 * (r - 1) * (r + 1) := by ring
    have hden2 : b ^ 2 - (r * b) ^ 2 = -(b ^ 2 * (r - 1) * (r + 1)) := by ring
    rw [hden1, hden2]
    have hr1 : r + 1 ≠ 0 := by linarith
    field_simp [hb.ne', hr_sub, hr1]
    ring
  have haα_eq : a ^ α = r ^ α * b ^ α := by
    rw [ha_eq, Real.mul_rpow (by positivity : 0 ≤ r) hb.le]
  have haα1_eq : a ^ (α - 1) = r ^ (α - 1) * b ^ (α - 1) := by
    rw [ha_eq, Real.mul_rpow (by positivity : 0 ≤ r) hb.le]
  have hb_rpow : b ^ (α - 1) = b ^ α / b := Real.rpow_sub_one hb.ne' α
  have hpart2 :
      a ^ (α - 1) / ((N : ℝ) * (a ^ α - b ^ α)) -
        b ^ (α - 1) / ((N : ℝ) * (b ^ α - a ^ α)) =
      (1 / (b * (r - 1))) *
        ((1 / (N : ℝ)) * ((r ^ (α - 1) + 1) * (r - 1) / (r ^ α - 1))) := by
    rw [haα1_eq, haα_eq, hb_rpow]
    have hbα : b ^ α ≠ 0 := (Real.rpow_pos_of_pos hb α).ne'
    have hd1 : (N : ℝ) * (r ^ α * b ^ α - b ^ α) = (N : ℝ) * b ^ α * (r ^ α - 1) := by ring
    have hd2 : (N : ℝ) * (b ^ α - r ^ α * b ^ α) = -((N : ℝ) * b ^ α * (r ^ α - 1)) := by ring
    rw [hd1, hd2]
    field_simp [hNpos.ne', hb.ne', hbα, hrα_sub, hr_sub]
    ring
  change (a / (a ^ 2 - b ^ 2) - a ^ (α - 1) / ((N : ℝ) * (a ^ α - b ^ α))) -
      (b / (b ^ 2 - a ^ 2) - b ^ (α - 1) / ((N : ℝ) * (b ^ α - a ^ α))) = _
  calc
    (a / (a ^ 2 - b ^ 2) - a ^ (α - 1) / ((N : ℝ) * (a ^ α - b ^ α))) -
        (b / (b ^ 2 - a ^ 2) - b ^ (α - 1) / ((N : ℝ) * (b ^ α - a ^ α)))
        = (a / (a ^ 2 - b ^ 2) - b / (b ^ 2 - a ^ 2)) -
            (a ^ (α - 1) / ((N : ℝ) * (a ^ α - b ^ α)) -
              b ^ (α - 1) / ((N : ℝ) * (b ^ α - a ^ α))) := by ring
    _ = 1 / (b * (r - 1)) - (1 / (b * (r - 1))) *
          ((1 / (N : ℝ)) * ((r ^ (α - 1) + 1) * (r - 1) / (r ^ α - 1))) := by rw [hpart1, hpart2]
    _ = _ := by ring

/-- Lemma 6.2 (strict inequality for `3 ≤ N`): for `3 ≤ N` and `0 < b < a`,
`r_N(a, b) - r_N(b, a) < 0`. -/
theorem rN_sub_rN_neg {N : ℕ} (hN : 3 ≤ N) {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    rN N a b - rN N b a < 0 := by
  have ha : 0 < a := hb.trans hab
  set α : ℝ := (2 : ℝ) / N
  set r : ℝ := a / b
  have hr : 1 < r := (one_lt_div hb).mpr hab
  have hN_real : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hα_pos : 0 < α := by positivity
  have hα_lt : α < 1 := by dsimp [α]; rw [div_lt_one (by linarith)]; linarith
  let ψ : ℝ → ℝ := fun t ↦ (α / 2) * (1 + t ^ (α - 1)) * (t - 1) - (t ^ α - 1)
  have hψ_deriv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt ψ ((α / 2) * t ^ (α - 2) * (t ^ (2 - α) - (2 - α) * t + (1 - α))) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hp : HasDerivAt (fun x : ℝ ↦ (α / 2) * (1 + x ^ (α - 1)))
        ((α / 2) * ((α - 1) * t ^ (α - 2))) t := by
      have hp0 := (hasDerivAt_const t (1 : ℝ)).add
        (Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl ht0))
      have hp1 := hp0.const_mul (α / 2)
      simpa [show α - 1 - 1 = α - 2 by ring] using hp1
    have hlin : HasDerivAt (fun x : ℝ ↦ x - 1) 1 t := (hasDerivAt_id t).sub_const (1 : ℝ)
    have hd1 : HasDerivAt (fun x : ℝ ↦ ((α / 2) * (1 + x ^ (α - 1))) * (x - 1))
        (((α / 2) * ((α - 1) * t ^ (α - 2))) * (t - 1) +
          ((α / 2) * (1 + t ^ (α - 1))) * 1) t :=
      hp.fun_mul hlin
    have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ α - 1) (α * t ^ (α - 1)) t :=
      (Real.hasDerivAt_rpow_const (p := α) (Or.inl ht0)).sub_const 1
    refine (hd1.sub hd2).congr_deriv ?_
    have hmul : t ^ (α - 2) * t ^ (2 - α) = 1 := by
      rw [← Real.rpow_add ht, show α - 2 + (2 - α) = 0 by ring, Real.rpow_zero]
    have hmul1 : t ^ (α - 2) * t = t ^ (α - 1) := by
      calc
        t ^ (α - 2) * t = t ^ (α - 2) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = t ^ ((α - 2) + 1) := (Real.rpow_add ht _ _).symm
        _ = t ^ (α - 1) := by congr 1; ring
    calc
      (α / 2) * ((α - 1) * t ^ (α - 2)) * (t - 1) + (α / 2) * (1 + t ^ (α - 1)) * 1 -
          α * t ^ (α - 1)
          = (α / 2) * (α - 1) * (t ^ (α - 2) * t) - (α / 2) * (α - 1) * t ^ (α - 2) +
              (α / 2) * 1 + (α / 2) * t ^ (α - 1) - α * t ^ (α - 1) := by ring
      _ = (α / 2) * (t ^ (α - 2) * t ^ (2 - α)) - (α / 2) * (2 - α) * (t ^ (α - 2) * t) +
            (α / 2) * (1 - α) * t ^ (α - 2) := by
          rw [hmul, hmul1]; ring
      _ = (α / 2) * t ^ (α - 2) * (t ^ (2 - α) - (2 - α) * t + (1 - α)) := by ring
  have hψ_strictMono : StrictMonoOn ψ (Set.Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 1) (fun t ht ↦ ?_) fun t ht ↦ ?_
    · have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
      exact (hψ_deriv t ht0).continuousAt.continuousWithinAt
    · rw [interior_Ici] at ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      rw [(hψ_deriv t ht0).deriv]
      have hc1 : 1 < 2 - α := by linarith
      have hconv : 0 < t ^ (2 - α) - (2 - α) * t + (1 - α) := by
        simpa [show (2 - α) - 1 = 1 - α by ring] using strictly_convex_rpow_aux hc1 ht
      have htpow : 0 < t ^ (α - 2) := Real.rpow_pos_of_pos ht0 _
      exact mul_pos (mul_pos (by positivity) htpow) hconv
  have hψ_pos : 0 < ψ r := by
    have hψ1 : ψ 1 = 0 := by simp [ψ]
    rw [← hψ1]
    exact hψ_strictMono (Set.mem_Ici.mpr le_rfl) (le_of_lt hr) hr
  have hrα_pos : 0 < r ^ α - 1 := sub_pos.mpr (Real.one_lt_rpow hr hα_pos)
  have hN_inv : (1 / (N : ℝ)) = α / 2 := by dsimp [α]; field_simp
  have hgt_one : 1 < (1 / (N : ℝ)) * ((r ^ (α - 1) + 1) * (r - 1) / (r ^ α - 1)) := by
    rw [hN_inv, show (α / 2) * ((r ^ (α - 1) + 1) * (r - 1) / (r ^ α - 1)) =
        ((α / 2) * (1 + r ^ (α - 1)) * (r - 1)) / (r ^ α - 1) by ring, one_lt_div hrα_pos]
    dsimp [ψ] at hψ_pos
    linarith
  rw [skew_bracket_identity (by omega) ha hb hab]
  have hpref : 0 < 1 / (b * (r - 1)) := div_pos one_pos (mul_pos hb (sub_pos.mpr hr))
  exact mul_neg_of_pos_of_neg hpref (sub_neg.mpr hgt_one)

/-- Lemma 6.2 (equality case): for `2 ≤ N` and `0 < b ≤ a`,
`r_N(a, b) - r_N(b, a) = 0 ↔ N = 2 ∨ a = b`. -/
theorem rN_sub_rN_eq_zero_iff {N : ℕ} (hN : 2 ≤ N) {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    rN N a b - rN N b a = 0 ↔ N = 2 ∨ a = b := by
  rcases eq_or_lt_of_le hba with rfl | hab
  · simp
  · have ha : 0 < a := hb.trans hab
    rcases eq_or_lt_of_le hN with rfl | hN3
    · constructor
      · intro _; exact Or.inl rfl
      · intro _
        rw [skew_bracket_identity le_rfl ha hb hab]
        norm_num
        have hsub : a / b - 1 ≠ 0 := (sub_pos.mpr ((one_lt_div hb).mpr hab)).ne'
        right
        rw [show (2 : ℝ) * (a / b - 1) / (a / b - 1) = 2 by
          rw [mul_div_assoc, div_self hsub, mul_one]]
        norm_num
    · have hneg := rN_sub_rN_neg hN3 hb hab
      constructor
      · intro h0; exact False.elim (hneg.ne h0)
      · rintro (rfl | rfl)
        · omega
        · exact False.elim (hab.ne rfl)

/-- Lemma 6.2 (nonpositivity): for `2 ≤ N` and `0 < b ≤ a`, `r_N(a, b) - r_N(b, a) ≤ 0`. -/
theorem rN_sub_rN_nonpos {N : ℕ} (hN : 2 ≤ N) {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    rN N a b - rN N b a ≤ 0 := by
  rcases eq_or_lt_of_le hba with rfl | hab
  · simp
  · rcases eq_or_lt_of_le hN with rfl | hN3
    · rw [(rN_sub_rN_eq_zero_iff le_rfl hb hab.le).mpr (Or.inl rfl)]
    · exact (rN_sub_rN_neg hN3 hb hab).le

/-! ### 2. Scalar Balance Equation and Lemma 6.3 -/

/-- Scalar balance equation `g'(d f(σ)) f'(σ) = β⁻¹ ((d - 1) / (2 σ)) (1 - 1 / N)` from
Theorem 1.2 / Lemma 6.3. -/
noncomputable def IsBalanceSolution (E : SpectralEnergy) (N d : ℕ) (β σ : ℝ) : Prop :=
  deriv E.g ((d : ℝ) * E.f σ) * deriv E.f σ =
    β⁻¹ * (((d : ℝ) - 1) / (2 * σ)) * (1 - 1 / (N : ℝ))

/-- Definitional equivalence for `IsBalanceSolution`. -/
@[simp]
theorem isBalanceSolution_iff (E : SpectralEnergy) (N d : ℕ) (β σ : ℝ) :
    IsBalanceSolution E N d β σ ↔
      deriv E.g ((d : ℝ) * E.f σ) * deriv E.f σ =
        β⁻¹ * (((d : ℝ) - 1) / (2 * σ)) * (1 - 1 / (N : ℝ)) := by rfl

private lemma convexOn_comp_const_mul_f {E : SpectralEnergy} {d : ℕ}
    (hg_conv : ConvexOn ℝ Set.univ E.g) :
    ConvexOn ℝ (Set.Ioi 0) (fun σ : ℝ ↦ E.g ((d : ℝ) * E.f σ)) := by
  have hd_nonneg : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  have hdf_conv : ConvexOn ℝ (Set.Ioi 0) (fun σ : ℝ ↦ (d : ℝ) * E.f σ) :=
    E.f_convex.smul hd_nonneg
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hf_le := hdf_conv.2 hx hy ha hb hab
  have hg_mono := E.g_mono hf_le
  have hg_le := hg_conv.2 (Set.mem_univ ((d : ℝ) * E.f x)) (Set.mem_univ ((d : ℝ) * E.f y))
    ha hb hab
  exact hg_mono.trans hg_le

private lemma convexOn_eval_const_mul_f {E : SpectralEnergy} {d : ℕ} (hd : 1 ≤ d)
    (hg_conv : ConvexOn ℝ Set.univ E.g) (hg_diff : Differentiable ℝ E.g)
    (hf_diff : DifferentiableOn ℝ E.f (Set.Ioi 0)) :
    MonotoneOn (fun σ : ℝ ↦ deriv E.g ((d : ℝ) * E.f σ) * deriv E.f σ) (Set.Ioi 0) := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcomp_conv : ConvexOn ℝ (Set.Ioi 0) (fun σ : ℝ ↦ E.g ((d : ℝ) * E.f σ)) :=
    convexOn_comp_const_mul_f hg_conv
  have hf_diffAt : ∀ σ ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ E.f σ := fun σ hσ ↦
    (hf_diff σ hσ).differentiableAt (isOpen_Ioi.mem_nhds hσ)
  have hcomp_diff : ∀ σ ∈ Set.Ioi (0 : ℝ),
      DifferentiableAt ℝ (fun τ : ℝ ↦ E.g ((d : ℝ) * E.f τ)) σ := fun σ hσ ↦
    (hg_diff _).comp σ ((hf_diffAt σ hσ).const_mul (d : ℝ))
  have hmono := hcomp_conv.monotoneOn_deriv hcomp_diff
  intro x hx y hy hxy
  have hdx : deriv (fun τ : ℝ ↦ E.g ((d : ℝ) * E.f τ)) x =
      (d : ℝ) * (deriv E.g ((d : ℝ) * E.f x) * deriv E.f x) := by
    have hd1 := ((hg_diff ((d : ℝ) * E.f x)).hasDerivAt.comp x
      ((hf_diffAt x hx).hasDerivAt.const_mul (d : ℝ))).deriv
    change deriv (fun τ : ℝ ↦ E.g ((d : ℝ) * E.f τ)) x = _ at hd1
    rw [hd1]; ring
  have hdy : deriv (fun τ : ℝ ↦ E.g ((d : ℝ) * E.f τ)) y =
      (d : ℝ) * (deriv E.g ((d : ℝ) * E.f y) * deriv E.f y) := by
    have hd1 := ((hg_diff ((d : ℝ) * E.f y)).hasDerivAt.comp y
      ((hf_diffAt y hy).hasDerivAt.const_mul (d : ℝ))).deriv
    change deriv (fun τ : ℝ ↦ E.g ((d : ℝ) * E.f τ)) y = _ at hd1
    rw [hd1]; ring
  have hineq := hmono hx hy hxy
  rw [hdx, hdy] at hineq
  exact (mul_le_mul_iff_right₀ hd_pos).mp hineq

/-- Lemma 6.3 (sharp hypotheses): under convexity and `C¹` regularity of `g` on `ℝ` and `f` on
`(0, ∞)`, plus `∃ σ₁ > 0, 0 < g'(d f(σ₁)) f'(σ₁)`, the balance equation `IsBalanceSolution` has a
unique positive solution `σ_⋆ > 0` whenever `2 ≤ N`, `2 ≤ d`, and `0 < β`. -/
theorem existsUnique_balance_solution {E : SpectralEnergy} {N d : ℕ} (hN : 2 ≤ N) (hd : 2 ≤ d)
    {β : ℝ} (hβ : 0 < β) (hg_conv : ConvexOn ℝ Set.univ E.g)
    (hg_diff : Differentiable ℝ E.g) (hg_cont : Continuous (deriv E.g))
    (hf_diff : DifferentiableOn ℝ E.f (Set.Ioi 0))
    (hf_cont : ContinuousOn (deriv E.f) (Set.Ioi 0))
    (hpos_witness : ∃ σ₁ : ℝ, 0 < σ₁ ∧ 0 < deriv E.g ((d : ℝ) * E.f σ₁) * deriv E.f σ₁) :
    ∃! σStar : ℝ, 0 < σStar ∧ IsBalanceSolution E N d β σStar := by
  let c : ℝ := β⁻¹ * (((d : ℝ) - 1) / 2) * (1 - 1 / (N : ℝ))
  have hc : 0 < c := by
    have hd1 : 0 < (d : ℝ) - 1 := by
      have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hN1 : 0 < 1 - 1 / (N : ℝ) := by
      have hN_r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have : 1 / (N : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      linarith
    exact mul_pos (mul_pos (inv_pos.mpr hβ) (by positivity)) hN1
  let L : ℝ → ℝ := fun σ ↦ deriv E.g ((d : ℝ) * E.f σ) * deriv E.f σ
  let R : ℝ → ℝ := fun σ ↦ c / σ
  have hR_eq : ∀ σ : ℝ, R σ = β⁻¹ * (((d : ℝ) - 1) / (2 * σ)) * (1 - 1 / (N : ℝ)) := fun σ ↦ by
    dsimp only [R, c]; ring
  have hL_mono : MonotoneOn L (Set.Ioi 0) :=
    convexOn_eval_const_mul_f (by omega) hg_conv hg_diff hf_diff
  have hR_anti : StrictAntiOn R (Set.Ioi 0) := fun x hx y hy hxy ↦
    div_lt_div_of_pos_left hc hx hxy
  have hdiff_smono : StrictMonoOn (fun σ ↦ L σ - R σ) (Set.Ioi 0) := fun x hx y hy hxy ↦ by
    have h1 := hL_mono hx hy hxy.le
    have h2 := hR_anti hx hy hxy
    linarith
  have hL_cont : ContinuousOn L (Set.Ioi 0) := by
    have hf_cont_Ioi : ContinuousOn E.f (Set.Ioi 0) := hf_diff.continuousOn
    exact (hg_cont.comp_continuousOn (continuousOn_const.mul hf_cont_Ioi)).mul hf_cont
  have hR_cont : ContinuousOn R (Set.Ioi 0) :=
    continuousOn_const.div continuousOn_id fun σ hσ ↦ ne_of_gt hσ
  have hdiff_cont : ContinuousOn (fun σ ↦ L σ - R σ) (Set.Ioi 0) := hL_cont.sub hR_cont
  rcases hpos_witness with ⟨σ₁, hσ₁_pos, hL₁⟩
  let a : ℝ := min σ₁ (c / (2 * L σ₁))
  let b : ℝ := max σ₁ (2 * c / L σ₁)
  have ha_pos : 0 < a := lt_min hσ₁_pos (by positivity)
  have ha_le : a ≤ σ₁ := min_le_left _ _
  have hb_ge : σ₁ ≤ b := le_max_left _ _
  have hab : a ≤ b := ha_le.trans hb_ge
  have hLa_le : L a ≤ L σ₁ := hL_mono ha_pos hσ₁_pos ha_le
  have hLb_ge : L σ₁ ≤ L b := hL_mono hσ₁_pos (hσ₁_pos.trans_le hb_ge) hb_ge
  have ha_lt_R : L a < R a := by
    have ha_le2 : a ≤ c / (2 * L σ₁) := min_le_right _ _
    have hRa : 2 * L σ₁ ≤ R a := by
      dsimp only [R]
      rw [le_div_iff₀ ha_pos]
      have hmul := mul_le_mul_of_nonneg_left ha_le2 (by positivity : 0 ≤ 2 * L σ₁)
      have hsimp : 2 * L σ₁ * (c / (2 * L σ₁)) = c := mul_div_cancel₀ c (by positivity)
      linarith
    linarith
  have hRb_lt : R b < L b := by
    have hb_ge2 : 2 * c / L σ₁ ≤ b := le_max_right _ _
    have hb_pos : 0 < b := hσ₁_pos.trans_le hb_ge
    have hRb : R b ≤ L σ₁ / 2 := by
      dsimp only [R]
      rw [div_le_iff₀ hb_pos]
      have hmul := mul_le_mul_of_nonneg_left hb_ge2 (by positivity : 0 ≤ L σ₁ / 2)
      have hL1_ne : L σ₁ ≠ 0 := hL₁.ne'
      have hsimp : L σ₁ / 2 * (2 * c / L σ₁) = c := by
        calc
          L σ₁ / 2 * (2 * c / L σ₁) = (L σ₁ / L σ₁) * c := by ring
          _ = 1 * c := by rw [div_self hL1_ne]
          _ = c := one_mul c
      linarith
    linarith
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (L a - R a) (L b - R b) :=
    ⟨sub_nonpos.mpr ha_lt_R.le, sub_nonneg.mpr hRb_lt.le⟩
  have hIcc_sub : Set.Icc a b ⊆ Set.Ioi 0 := fun _ h ↦ lt_of_lt_of_le ha_pos h.1
  obtain ⟨σStar, hσStar_mem, hσStar_zero⟩ :=
    intermediate_value_Icc hab (hdiff_cont.mono hIcc_sub) hzero_mem
  have hσStar_pos : 0 < σStar := lt_of_lt_of_le ha_pos hσStar_mem.1
  have hσStar_sol : IsBalanceSolution E N d β σStar := by
    rw [isBalanceSolution_iff, ← hR_eq]
    exact sub_eq_zero.mp hσStar_zero
  refine ⟨σStar, ⟨hσStar_pos, hσStar_sol⟩, fun τ ⟨hτ_pos, hτ_sol⟩ ↦ ?_⟩
  rw [isBalanceSolution_iff, ← hR_eq] at hτ_sol
  have hτ_zero : L τ - R τ = 0 := sub_eq_zero.mpr hτ_sol
  rcases lt_trichotomy τ σStar with hlt | rfl | hgt
  · linarith [hdiff_smono hτ_pos hσStar_pos hlt]
  · rfl
  · linarith [hdiff_smono hσStar_pos hτ_pos hgt]

/-- Canonical positive solution `σ_⋆` of `IsBalanceSolution E N d β` when it exists. -/
noncomputable def balanceSigma (E : SpectralEnergy) (N d : ℕ) (β : ℝ) : ℝ :=
  Classical.epsilon fun σStar : ℝ ↦ 0 < σStar ∧ IsBalanceSolution E N d β σStar

/-- Definitional expansion of `balanceSigma`. -/
theorem balanceSigma_def (E : SpectralEnergy) (N d : ℕ) (β : ℝ) :
    balanceSigma E N d β =
      Classical.epsilon fun σStar : ℝ ↦ 0 < σStar ∧ IsBalanceSolution E N d β σStar := by rfl

/-- `balanceSigma` satisfies `0 < balanceSigma` and `IsBalanceSolution` whenever a positive
solution exists. -/
theorem balanceSigma_spec {E : SpectralEnergy} {N d : ℕ} {β : ℝ}
    (h : ∃ σStar : ℝ, 0 < σStar ∧ IsBalanceSolution E N d β σStar) :
    0 < balanceSigma E N d β ∧ IsBalanceSolution E N d β (balanceSigma E N d β) :=
  Classical.epsilon_spec h

/-- Any positive solution of `IsBalanceSolution` equals `balanceSigma` when solutions are unique. -/
theorem eq_balanceSigma_of_existsUnique {E : SpectralEnergy} {N d : ℕ} {β : ℝ}
    (hu : ∃! σStar : ℝ, 0 < σStar ∧ IsBalanceSolution E N d β σStar)
    {σ : ℝ} (hσ_pos : 0 < σ) (hσ_sol : IsBalanceSolution E N d β σ) :
    σ = balanceSigma E N d β := by
  obtain ⟨σ₀, hσ₀, huniq⟩ := hu
  have h1 := huniq σ ⟨hσ_pos, hσ_sol⟩
  have h2 := huniq (balanceSigma E N d β) (balanceSigma_spec ⟨σ₀, hσ₀⟩)
  exact h1.trans h2.symm

/-! ### 3. Chamber Gradient Flow, Theorem 1.2, and Permutation Symmetry -/

/-- `i`-th coordinate of the chamber gradient flow vector field
`-N σ_i^{2 - 2/N} ∂_{σ_i} F_β(σ)`. -/
noncomputable def chamberFlowRHS (E : SpectralEnergy) (N d : ℕ) (β : ℝ) (σ : Fin d → ℝ)
    (i : Fin d) : ℝ :=
  -(N : ℝ) * (σ i) ^ (2 - (2 : ℝ) / N) *
    fderiv ℝ (freeEnergyChamber E N d β) σ (Pi.single i 1)

@[simp]
theorem chamberFlowRHS_apply (E : SpectralEnergy) (N d : ℕ) (β : ℝ) (σ : Fin d → ℝ)
    (i : Fin d) :
    chamberFlowRHS E N d β σ i =
      -(N : ℝ) * (σ i) ^ (2 - (2 : ℝ) / N) *
        fderiv ℝ (freeEnergyChamber E N d β) σ (Pi.single i 1) := by rfl

/-- Vector-valued chamber gradient flow right-hand side `σ ↦ fun i ↦ chamberFlowRHS E N d β σ i`. -/
noncomputable def chamberFlowVec (E : SpectralEnergy) (N d : ℕ) (β : ℝ) (σ : Fin d → ℝ) :
    Fin d → ℝ :=
  fun i ↦ chamberFlowRHS E N d β σ i

@[simp]
theorem chamberFlowVec_apply (E : SpectralEnergy) (N d : ℕ) (β : ℝ) (σ : Fin d → ℝ) (i : Fin d) :
    chamberFlowVec E N d β σ i = chamberFlowRHS E N d β σ i := by rfl

/-- Fréchet derivative of `E.evalChamber` at `σ` when `E.g` is differentiable at `∑ E.f (σ k)`
and `E.f` is differentiable at each `σ k`. -/
theorem hasFDerivAt_evalChamber {E : SpectralEnergy} {d : ℕ} {σ : Fin d → ℝ}
    (hg : DifferentiableAt ℝ E.g (∑ k : Fin d, E.f (σ k)))
    (hf : ∀ k : Fin d, DifferentiableAt ℝ E.f (σ k)) :
    HasFDerivAt E.evalChamber
      (∑ k : Fin d, (deriv E.g (∑ m : Fin d, E.f (σ m)) * deriv E.f (σ k)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k) σ := by
  have hcoord : ∀ k : Fin d, HasFDerivAt (fun τ : Fin d → ℝ ↦ E.f (τ k))
      (deriv E.f (σ k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k) σ := by
    intro k
    have h1 := (hf k).hasDerivAt.comp_hasFDerivAt σ
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k).hasFDerivAt
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hsum : HasFDerivAt (fun τ : Fin d → ℝ ↦ ∑ k : Fin d, E.f (τ k))
      (∑ k : Fin d, deriv E.f (σ k) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k) σ :=
    HasFDerivAt.fun_sum fun k _ ↦ hcoord k
  have hcomp := (hg.hasDerivAt.comp_hasFDerivAt σ hsum).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ E.evalChamber_apply τ)
  convert hcomp using 1
  ext v
  simp [Finset.mul_sum, mul_assoc]

/-- Fréchet derivative of `freeEnergyChamber E N d β` at `σ` with `∀ i, 0 < σ i` (`1 ≤ N`). -/
theorem hasFDerivAt_freeEnergyChamber {E : SpectralEnergy} {N d : ℕ} (hN : 1 ≤ N)
    (β : ℝ) {σ : Fin d → ℝ} (hpos : ∀ i, 0 < σ i)
    (hg : DifferentiableAt ℝ E.g (∑ k : Fin d, E.f (σ k)))
    (hf : ∀ k : Fin d, DifferentiableAt ℝ E.f (σ k)) :
    HasFDerivAt (freeEnergyChamber E N d β)
      (∑ i : Fin d,
        (deriv E.g (∑ m : Fin d, E.f (σ m)) * deriv E.f (σ i) -
          β⁻¹ * ∑ k ∈ Finset.univ.erase i, rN N (σ i) (σ k)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) σ := by
  have hE := hasFDerivAt_evalChamber hg hf
  have hS := (hasFDerivAt_dlnEntropyChamber hN hpos).const_smul β⁻¹
  have hF := (hE.sub hS).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ freeEnergyChamber_def E N d β τ)
  convert hF using 1
  ext v
  simp only [sub_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib, sub_mul, mul_assoc]

/-- Coordinate partial derivative `∂_{σ_i} F_β(σ)` of `freeEnergyChamber E N d β` (`1 ≤ N`). -/
theorem partial_freeEnergyChamber_eq {E : SpectralEnergy} {N d : ℕ} (hN : 1 ≤ N)
    (β : ℝ) {σ : Fin d → ℝ} (hpos : ∀ i, 0 < σ i)
    (hg : DifferentiableAt ℝ E.g (∑ k : Fin d, E.f (σ k)))
    (hf : ∀ k : Fin d, DifferentiableAt ℝ E.f (σ k)) (i : Fin d) :
    fderiv ℝ (freeEnergyChamber E N d β) σ (Pi.single i 1) =
      deriv E.g (∑ m : Fin d, E.f (σ m)) * deriv E.f (σ i) -
        β⁻¹ * ∑ k ∈ Finset.univ.erase i, rN N (σ i) (σ k) := by
  rw [(hasFDerivAt_freeEnergyChamber hN β hpos hg hf).fderiv]
  simp [Pi.single_apply, Finset.sum_ite_eq']

/-- On `{σ : Fin d → ℝ | ∀ i, 0 < σ i}` (and in particular `svChamber d`) with `1 ≤ N`, vanishing
of `chamberFlowRHS E N d β σ i` is equivalent to vanishing of `∂_{σ_i} F_β(σ)`. -/
theorem chamberFlowRHS_eq_zero_iff_partial_eq_zero {E : SpectralEnergy} {N d : ℕ} (hN : 1 ≤ N)
    (β : ℝ) {σ : Fin d → ℝ} (hpos : ∀ i, 0 < σ i) (i : Fin d) :
    chamberFlowRHS E N d β σ i = 0 ↔
      fderiv ℝ (freeEnergyChamber E N d β) σ (Pi.single i 1) = 0 := by
  rw [chamberFlowRHS_apply]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : (σ i) ^ (2 - (2 : ℝ) / N) ≠ 0 := (Real.rpow_pos_of_pos (hpos i) _).ne'
  have hpref : -(N : ℝ) * (σ i) ^ (2 - (2 : ℝ) / N) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hN0) hpow
  exact mul_eq_zero_iff_left hpref

/-- On `svChamber d` with `1 ≤ N`, `(∀ i, chamberFlowRHS E N d β σ i = 0) ↔
fderiv ℝ (freeEnergyChamber E N d β) σ = 0`. -/
theorem chamberFlowRHS_eq_zero_iff_fderiv_eq_zero {E : SpectralEnergy} {N d : ℕ} (hN : 1 ≤ N)
    (β : ℝ) {σ : Fin d → ℝ} (hσ : σ ∈ svChamber d) :
    (∀ i : Fin d, chamberFlowRHS E N d β σ i = 0) ↔
      fderiv ℝ (freeEnergyChamber E N d β) σ = 0 := by
  have hpos := (mem_svChamber_iff.mp hσ).2
  constructor
  · intro hzero
    ext v
    have hv : v = ∑ i : Fin d, v i • Pi.single i (1 : ℝ) := by ext k; simp [Pi.single_apply]
    rw [hv, map_sum, zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, (chamberFlowRHS_eq_zero_iff_partial_eq_zero hN β hpos i).mp (hzero i), smul_zero]
  · intro hf0 i
    exact (chamberFlowRHS_eq_zero_iff_partial_eq_zero hN β hpos i).mpr (by rw [hf0]; simp)

/-- Convexity of `E.evalChamber` on `{σ : Fin d → ℝ | ∀ i, 0 < σ i}` when `E.g` is convex on
`ℝ`. -/
theorem convexOn_evalChamber {E : SpectralEnergy} {d : ℕ} (hg_conv : ConvexOn ℝ Set.univ E.g) :
    ConvexOn ℝ {σ : Fin d → ℝ | ∀ i, 0 < σ i} E.evalChamber := by
  have hconv_pos : Convex ℝ {σ : Fin d → ℝ | ∀ i, 0 < σ i} := by
    intro x hx y hy a b ha hb hab i
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; subst hab; simpa using hy i
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx i)) (mul_nonneg hb (hy i).le)
  refine ⟨hconv_pos, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hsum_le : ∑ i : Fin d, E.f ((a • x + b • y) i) ≤
      a * (∑ i : Fin d, E.f (x i)) + b * (∑ i : Fin d, E.f (y i)) := by
    have hle : ∀ i : Fin d, E.f ((a • x + b • y) i) ≤ a * E.f (x i) + b * E.f (y i) := fun i ↦
      E.f_convex.2 (hx i) (hy i) ha hb hab
    simpa [Finset.sum_add_distrib, Finset.mul_sum] using Finset.sum_le_sum fun i _ ↦ hle i
  have hg1 := E.g_mono hsum_le
  have hg2 := hg_conv.2 (Set.mem_univ (∑ i : Fin d, E.f (x i)))
    (Set.mem_univ (∑ i : Fin d, E.f (y i))) ha hb hab
  simpa only [SpectralEnergy.evalChamber_apply, smul_eq_mul] using hg1.trans hg2

/-- Convexity of `freeEnergyChamber E N d β` on `svChamber d` when `1 ≤ N`, `0 < β`, and `E.g`
is convex on `ℝ`. -/
theorem convexOn_freeEnergyChamber {E : SpectralEnergy} {N d : ℕ} (hN : 1 ≤ N) {β : ℝ}
    (hβ : 0 < β) (hg_conv : ConvexOn ℝ Set.univ E.g) :
    ConvexOn ℝ (svChamber d) (freeEnergyChamber E N d β) := by
  have hE : ConvexOn ℝ (svChamber d) E.evalChamber :=
    (convexOn_evalChamber hg_conv).subset (fun _ h ↦ (mem_svChamber_iff.mp h).2)
      (convex_svChamber d)
  have hS : ConcaveOn ℝ (svChamber d) (fun σ ↦ β⁻¹ * dlnEntropyChamber N d σ) :=
    (concaveOn_dlnEntropyChamber hN).smul (inv_pos.mpr hβ).le
  exact (hE.sub hS).congr fun _ _ ↦ (freeEnergyChamber_def E N d β _).symm

/-- Strict convexity of `freeEnergyChamber E N d β` on `svChamber d` when `(N, d) ≠ (2, 2)`,
`2 ≤ N`, `2 ≤ d`, `0 < β`, and `E.g` is convex on `ℝ`. -/
theorem strictConvexOn_freeEnergyChamber_of_ne {E : SpectralEnergy} {N d : ℕ} (hN : 2 ≤ N)
    (hd : 2 ≤ d) (hNd : (N, d) ≠ (2, 2)) {β : ℝ} (hβ : 0 < β)
    (hg_conv : ConvexOn ℝ Set.univ E.g) :
    StrictConvexOn ℝ (svChamber d) (freeEnergyChamber E N d β) := by
  have hE : ConvexOn ℝ (svChamber d) E.evalChamber :=
    (convexOn_evalChamber hg_conv).subset (fun _ h ↦ (mem_svChamber_iff.mp h).2)
      (convex_svChamber d)
  have hS_raw := strictConcaveOn_dlnEntropyChamber hN hd hNd
  have hS : StrictConcaveOn ℝ (svChamber d) (fun σ ↦ β⁻¹ * dlnEntropyChamber N d σ) := by
    refine ⟨hS_raw.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    have hmul := mul_lt_mul_of_pos_left (hS_raw.2 hx hy hxy ha hb hab) (inv_pos.mpr hβ)
    simpa [smul_eq_mul, mul_add, mul_left_comm, mul_assoc] using hmul
  exact (hE.sub_strictConcaveOn hS).congr fun _ _ ↦ (freeEnergyChamber_def E N d β _).symm

/-- Remark (`Uniqueness by symmetry`): if `E.g` is convex and strictly increasing, and `E.f` is
strictly convex on `(0, ∞)`, then `freeEnergyChamber E N d β` is strictly convex on
`svChamber d` (`1 ≤ N`, `0 < β`). -/
theorem strictConvexOn_freeEnergyChamber_of_strictConvexOn {E : SpectralEnergy} {N d : ℕ}
    (hN : 1 ≤ N) {β : ℝ} (hβ : 0 < β) (hg_conv : ConvexOn ℝ Set.univ E.g)
    (hg_smono : StrictMono E.g) (hf_sconv : StrictConvexOn ℝ (Set.Ioi 0) E.f) :
    StrictConvexOn ℝ (svChamber d) (freeEnergyChamber E N d β) := by
  have hE : StrictConvexOn ℝ (svChamber d) E.evalChamber := by
    refine ⟨convex_svChamber d, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    have hx_pos := (mem_svChamber_iff.mp hx).2
    have hy_pos := (mem_svChamber_iff.mp hy).2
    have hsum_lt : ∑ i : Fin d, E.f ((a • x + b • y) i) <
        a * (∑ i : Fin d, E.f (x i)) + b * (∑ i : Fin d, E.f (y i)) := by
      have hle : ∀ i : Fin d, E.f ((a • x + b • y) i) ≤ a * E.f (x i) + b * E.f (y i) := fun i ↦
        E.f_convex.2 (hx_pos i) (hy_pos i) ha.le hb.le hab
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hxy
      have hlt : E.f ((a • x + b • y) i₀) < a * E.f (x i₀) + b * E.f (y i₀) :=
        hf_sconv.2 (hx_pos i₀) (hy_pos i₀) hi₀ ha hb hab
      have hsum_lt' := Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, hlt⟩
      simpa [Finset.sum_add_distrib, Finset.mul_sum] using hsum_lt'
    have hg_le := hg_conv.2 (Set.mem_univ (∑ i : Fin d, E.f (x i)))
      (Set.mem_univ (∑ i : Fin d, E.f (y i))) ha.le hb.le hab
    simpa only [SpectralEnergy.evalChamber_apply, smul_eq_mul] using
      (hg_smono hsum_lt).trans_le hg_le
  have hS : ConcaveOn ℝ (svChamber d) (fun σ ↦ β⁻¹ * dlnEntropyChamber N d σ) :=
    (concaveOn_dlnEntropyChamber hN).smul (inv_pos.mpr hβ).le
  exact (hE.sub_concaveOn hS).congr fun _ _ ↦ (freeEnergyChamber_def E N d β _).symm

/-- Permutation invariance of `freeEnergyChamber` (`σ ∘ π` has the same free energy as `σ`). -/
theorem freeEnergyChamber_comp_perm {E : SpectralEnergy} {N d : ℕ} (β : ℝ)
    (π : Equiv.Perm (Fin d)) (σ : Fin d → ℝ) :
    freeEnergyChamber E N d β (σ ∘ π) = freeEnergyChamber E N d β σ := by
  rw [freeEnergyChamber_def, freeEnergyChamber_def]
  have hE : E.evalChamber (σ ∘ π) = E.evalChamber σ := by
    simp only [SpectralEnergy.evalChamber_apply, Function.comp_apply]
    rw [Equiv.sum_comp π (fun i ↦ E.f (σ i))]
  have hS : dlnEntropyChamber N d (σ ∘ π) = dlnEntropyChamber N d σ := by
    rw [dlnEntropyChamber_def, dlnEntropyChamber_def]
    congr 2
    let f : Fin d → Fin d → ℝ := fun i j ↦
      Real.log (phiN N (σ i ^ ((1 : ℝ) / N)) (σ j ^ ((1 : ℝ) / N)))
    have hdouble (τ : Fin d → ℝ) :
        2 * ∑ i : Fin d, ∑ j ∈ Finset.Ioi i,
            Real.log (phiN N (τ i ^ ((1 : ℝ) / N)) (τ j ^ ((1 : ℝ) / N))) =
          ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
            Real.log (phiN N (τ i ^ ((1 : ℝ) / N)) (τ j ^ ((1 : ℝ) / N))) := by
      have hswap :
          ∑ i : Fin d, ∑ j ∈ Finset.Ioi i,
              Real.log (phiN N (τ i ^ ((1 : ℝ) / N)) (τ j ^ ((1 : ℝ) / N))) =
            ∑ i : Fin d, ∑ j ∈ Finset.Iio i,
              Real.log (phiN N (τ i ^ ((1 : ℝ) / N)) (τ j ^ ((1 : ℝ) / N))) := by
        have h1 : ∀ i : Fin d, (∑ j ∈ Finset.Ioi i,
              Real.log (phiN N (τ i ^ ((1 : ℝ) / N)) (τ j ^ ((1 : ℝ) / N)))) =
            ∑ j : Fin d, if i < j then
              Real.log (phiN N (τ i ^ ((1 : ℝ) / N)) (τ j ^ ((1 : ℝ) / N))) else 0 := fun i ↦ by
          rw [← Finset.sum_filter]; congr 1; ext j; simp
        have h2 : ∀ i : Fin d, (∑ j ∈ Finset.Iio i,
              Real.log (phiN N (τ i ^ ((1 : ℝ) / N)) (τ j ^ ((1 : ℝ) / N)))) =
            ∑ j : Fin d, if j < i then
              Real.log (phiN N (τ i ^ ((1 : ℝ) / N)) (τ j ^ ((1 : ℝ) / N))) else 0 := fun i ↦ by
          rw [← Finset.sum_filter]; congr 1; ext j; simp
        simp_rw [h1, h2]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> simp [phiN_symm]
      rw [two_mul]
      nth_rw 2 [hswap]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hunion : Finset.Ioi i ∪ Finset.Iio i = Finset.univ.erase i := by
        ext k; simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase,
          Finset.mem_univ, and_true]
        exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ (lt_or_gt_of_ne h).symm⟩
      have hdisj : Disjoint (Finset.Ioi i) (Finset.Iio i) :=
        Finset.disjoint_left.mpr fun _ hm1 hm2 ↦
          lt_asymm (Finset.mem_Ioi.mp hm1) (Finset.mem_Iio.mp hm2)
      rw [← hunion, Finset.sum_union hdisj]
    have hbij :
        ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, f (π i) (π j) =
          ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, f i j := by
      have hinner : ∀ i : Fin d,
          ∑ j ∈ Finset.univ.erase i, f (π i) (π j) =
            ∑ j ∈ Finset.univ.erase (π i), f (π i) j := fun i ↦ by
        refine Finset.sum_bij (fun j _ ↦ π j) ?_ ?_ ?_ ?_
        · intro j hj
          exact Finset.mem_erase.mpr
            ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (π.injective h), Finset.mem_univ _⟩
        · intro j₁ _ j₂ _ h; exact π.injective h
        · intro k hk
          refine ⟨π.symm k, Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩, by simp⟩
          exact (Finset.mem_erase.mp hk).1 (by rw [← h]; simp)
        · intro j _; rfl
      simp_rw [hinner]
      exact Equiv.sum_comp π (fun i ↦ ∑ j ∈ Finset.univ.erase i, f i j)
    have hd1 := hdouble (σ ∘ π)
    have hd2 := hdouble σ
    dsimp only [f, Function.comp_apply] at hbij
    dsimp only [Function.comp_apply] at hd1 ⊢
    linarith
  rw [hE, hS]

private lemma concaveOn_dlnEntropyChamber_posOrthant {N d : ℕ} (hN : 1 ≤ N) :
    ConcaveOn ℝ {σ : Fin d → ℝ | ∀ i, 0 < σ i} (dlnEntropyChamber N d) := by
  let U : Set (Fin d → ℝ) := {σ | ∀ i, 0 < σ i}
  have hU_conv : Convex ℝ U := (convexOn_evalChamber (E := schattenEnergy 1 le_rfl)
    (by simpa [schattenEnergy_g] using (convexOn_id convex_univ : ConvexOn ℝ Set.univ id))).1
  refine ⟨hU_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let γ : ℝ → Fin d → ℝ := fun s ↦ (1 - s) • x + s • y
  have hpos_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin d, 0 < γ t i := fun t ht i ↦ by
    dsimp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simpa using hx i
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr ht.2) (hx i).le) (mul_pos ht0 (hy i))
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ dlnEntropyChamber N d (γ s))
        (fderiv ℝ (dlnEntropyChamber N d) (γ t) (y - x)) t ∧
      HasDerivAt (fun s : ℝ ↦ fderiv ℝ (dlnEntropyChamber N d) (γ s) (y - x))
        (-(star (y - x) ⬝ᵥ ((-entropyEuclideanHessian N d (γ t)) *ᵥ (y - x)))) t := by
    intro t ht
    have hγ : HasDerivAt γ (y - x) t := by
      have hraw : HasDerivAt γ (((0 : ℝ) - 1) • x + (1 : ℝ) • y) t :=
        (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const x).add
          ((hasDerivAt_id t).smul_const y)
      have hvec : ((0 : ℝ) - 1) • x + (1 : ℝ) • y = y - x := by ext i; simp; ring
      rwa [hvec] at hraw
    have hf1 := hasFDerivAt_dlnEntropyChamber hN (hpos_seg t ht)
    have hd1 : HasDerivAt (fun s ↦ dlnEntropyChamber N d (γ s))
        (fderiv ℝ (dlnEntropyChamber N d) (γ t) (y - x)) t := by
      rw [hf1.fderiv]; exact hf1.comp_hasDerivAt t hγ
    let ev : ((Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (y - x)
    have hf2 := hasFDerivAt_fderiv_dlnEntropyChamber hN (hpos_seg t ht)
    have hd2_raw : HasDerivAt (fun s ↦ ev (fderiv ℝ (dlnEntropyChamber N d) (γ s)))
        (ev (fderiv ℝ (fderiv ℝ (dlnEntropyChamber N d)) (γ t) (y - x))) t := by
      have hc := (ev.hasFDerivAt.comp (γ t) hf2).comp_hasDerivAt t hγ
      rwa [← hf2.fderiv] at hc
    have hquad : ev (fderiv ℝ (fderiv ℝ (dlnEntropyChamber N d)) (γ t) (y - x)) =
        -(star (y - x) ⬝ᵥ ((-entropyEuclideanHessian N d (γ t)) *ᵥ (y - x))) := by
      change fderiv ℝ (fderiv ℝ (dlnEntropyChamber N d)) (γ t) (y - x) (y - x) = _
      rw [fderiv_fderiv_dlnEntropyChamber_apply, Matrix.neg_mulVec, dotProduct_neg, neg_neg,
        star_trivial, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hquad] at hd2_raw
    exact ⟨hd1, hd2_raw⟩
  let g : ℝ → ℝ := fun s ↦ dlnEntropyChamber N d (γ s)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := fun t ht ↦
    (hderiv t ht).1.continuousAt.continuousWithinAt
  have hg_conc : ConcaveOn ℝ (Set.Icc 0 1) g :=
    concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1) hg_cont
      (fun t ht ↦ (hderiv t (interior_subset ht)).1.hasDerivWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).2.hasDerivWithinAt)
      fun t ht ↦ neg_nonpos.mpr ((posSemidef_neg_entropyEuclideanHessian hN
        (hpos_seg t (interior_subset ht))).dotProduct_mulVec_nonneg (y - x))
  have hineq := hg_conc.2 (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) ha hb hab
  have hg0 : g 0 = dlnEntropyChamber N d x := by simp [g, γ]
  have hg1 : g 1 = dlnEntropyChamber N d y := by simp [g, γ]
  have hgb : g (a • (0 : ℝ) + b • (1 : ℝ)) = dlnEntropyChamber N d (a • x + b • y) := by
    have h1b : 1 - (a • (0 : ℝ) + b • (1 : ℝ)) = a := by simp; linarith
    have hb' : a • (0 : ℝ) + b • (1 : ℝ) = b := by simp
    dsimp only [g, γ]; rw [h1b, hb']
  rwa [hg0, hg1, hgb] at hineq

/-- Remark (`Uniqueness by symmetry`): on the positive orthant `{σ : Fin d → ℝ | ∀ i, 0 < σ i}`,
strict convexity and permutation invariance of `F_β` force any minimizer to satisfy `σ ∘ π = σ` for
every permutation `π`, hence `σ ∈ diagonalChamber d`. -/
theorem perm_fix_minimizer_of_strictConvexOn {E : SpectralEnergy} {N d : ℕ} (hN : 1 ≤ N)
    {β : ℝ} (hβ : 0 < β) (hg_conv : ConvexOn ℝ Set.univ E.g) (hg_smono : StrictMono E.g)
    (hf_sconv : StrictConvexOn ℝ (Set.Ioi 0) E.f) {σ : Fin d → ℝ}
    (hpos : ∀ i, 0 < σ i)
    (hmin : IsMinOn (freeEnergyChamber E N d β) {τ : Fin d → ℝ | ∀ i, 0 < τ i} σ) :
    σ ∈ diagonalChamber d := by
  let U : Set (Fin d → ℝ) := {τ | ∀ i, 0 < τ i}
  have hU_conv : Convex ℝ U := (convexOn_evalChamber hg_conv).1
  have hF_sconv : StrictConvexOn ℝ U (freeEnergyChamber E N d β) := by
    have hE : StrictConvexOn ℝ U E.evalChamber := by
      refine ⟨hU_conv, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
      have hsum_lt : ∑ i : Fin d, E.f ((a • x + b • y) i) <
          a * (∑ i : Fin d, E.f (x i)) + b * (∑ i : Fin d, E.f (y i)) := by
        have hle : ∀ i : Fin d, E.f ((a • x + b • y) i) ≤ a * E.f (x i) + b * E.f (y i) := fun i ↦
          E.f_convex.2 (hx i) (hy i) ha.le hb.le hab
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hxy
        have hlt := hf_sconv.2 (hx i₀) (hy i₀) hi₀ ha hb hab
        simpa [Finset.sum_add_distrib, Finset.mul_sum] using
          Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, hlt⟩
      have hg_le := hg_conv.2 (Set.mem_univ (∑ i : Fin d, E.f (x i)))
        (Set.mem_univ (∑ i : Fin d, E.f (y i))) ha.le hb.le hab
      simpa only [SpectralEnergy.evalChamber_apply, smul_eq_mul] using
        (hg_smono hsum_lt).trans_le hg_le
    have hS : ConcaveOn ℝ U (fun τ ↦ β⁻¹ * dlnEntropyChamber N d τ) :=
      (concaveOn_dlnEntropyChamber_posOrthant hN).smul (inv_pos.mpr hβ).le
    exact (hE.sub_concaveOn hS).congr fun _ _ ↦ (freeEnergyChamber_def E N d β _).symm
  have hfix : ∀ π : Equiv.Perm (Fin d), σ ∘ π = σ := fun π ↦ by
    have hπ_mem : σ ∘ π ∈ U := fun i ↦ hpos (π i)
    have hπ_min : IsMinOn (freeEnergyChamber E N d β) U (σ ∘ π) := fun τ hτ ↦ by
      change freeEnergyChamber E N d β (σ ∘ π) ≤ freeEnergyChamber E N d β τ
      rw [freeEnergyChamber_comp_perm β π σ]
      exact hmin hτ
    exact hF_sconv.eq_of_isMinOn hπ_min hmin hπ_mem hpos
  refine mem_diagonalChamber_iff.mpr ⟨mem_svChamber_iff.mpr ⟨fun i j _ ↦ ?_, hpos⟩, fun i j ↦ ?_⟩
  · have h := congrFun (hfix (Equiv.swap i j)) i
    simp only [Function.comp_apply, Equiv.swap_apply_left] at h
    exact le_of_eq h
  · have h := congrFun (hfix (Equiv.swap i j)) i
    simp only [Function.comp_apply, Equiv.swap_apply_left] at h
    exact h.symm

private lemma isMinOn_freeEnergyChamber_of_fderiv_eq_zero {E : SpectralEnergy} {N d : ℕ}
    (hN : 1 ≤ N) {β : ℝ} (hβ : 0 < β) (hg_conv : ConvexOn ℝ Set.univ E.g)
    (hg_diff : Differentiable ℝ E.g) (hf_diff : DifferentiableOn ℝ E.f (Set.Ioi 0))
    {σ : Fin d → ℝ} (hσ : σ ∈ svChamber d)
    (hf0 : fderiv ℝ (freeEnergyChamber E N d β) σ = 0) :
    IsMinOn (freeEnergyChamber E N d β) (svChamber d) σ := by
  let F := freeEnergyChamber E N d β
  have hconv : ConvexOn ℝ (svChamber d) F := convexOn_freeEnergyChamber hN hβ hg_conv
  have hpos : ∀ i, 0 < σ i := (mem_svChamber_iff.mp hσ).2
  have hf_at : DifferentiableAt ℝ F σ :=
    (hasFDerivAt_freeEnergyChamber hN β hpos (hg_diff _) fun k ↦
      (hf_diff _ (hpos k)).differentiableAt (isOpen_Ioi.mem_nhds (hpos k))).differentiableAt
  have hF_fderiv : HasFDerivAt F 0 σ := hf0 ▸ hf_at.hasFDerivAt
  intro τ hτ
  change F σ ≤ F τ
  let γ : ℝ → Fin d → ℝ := fun t ↦ σ + t • (τ - σ)
  have hγ : HasDerivAt γ (τ - σ) 0 := by
    have h0 : HasDerivAt (fun t : ℝ ↦ σ + t • (τ - σ)) ((0 : Fin d → ℝ) + (1 : ℝ) • (τ - σ)) 0 :=
      (hasDerivAt_const (0 : ℝ) σ).add ((hasDerivAt_id (0 : ℝ)).smul_const (τ - σ))
    exact h0.congr_deriv (by simp)
  have hγ0 : γ 0 = σ := by simp [γ]
  have hcomp : HasDerivAt (fun t : ℝ ↦ F (γ t)) 0 0 := by
    simpa [Function.comp_def] using (hγ0 ▸ hF_fderiv).comp_hasDerivAt 0 hγ
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (F (γ t) - F σ)) (𝓝[>] 0) (𝓝 0) := by
    simpa [γ, smul_eq_mul] using hcomp.tendsto_slope_zero_right
  have hIoo_mem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, zero_lt_one, fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
  have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (F (γ t) - F σ) ≤ F τ - F σ := by
    refine Filter.eventually_of_mem hIoo_mem fun t ht ↦ ?_
    have hγ_eq : γ t = (1 - t) • σ + t • τ := by ext i; simp [γ]; ring
    have hle := hconv.2 hσ hτ (by linarith [ht.2] : 0 ≤ 1 - t) ht.1.le (by ring)
    rw [← hγ_eq, smul_eq_mul, smul_eq_mul] at hle
    have hsub : F (γ t) - F σ ≤ t * (F τ - F σ) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsub (inv_pos.mpr ht.1).le
    rwa [← mul_assoc, inv_mul_cancel₀ ht.1.ne', one_mul] at hmul
  linarith [le_of_tendsto htend hle_ev]

/-- Theorem 1.2 (`\label{thm:isotropic}`): under convexity and `C¹` regularity of `g` on `ℝ` and
`f` on `(0, ∞)`, a positive witness `∃ σ₁ > 0, 0 < g'(d f(σ₁)) f'(σ₁)`, and either
`(N, d) ≠ (2, 2)` or strict convexity of `f` with `g' > 0`, `freeEnergyChamber E N d β` has a
unique equilibrium in `svChamber d`, namely the isotropic point `vecDiag d (balanceSigma E N d β)`,
which is also the unique global minimizer on `svChamber d`. -/
theorem equilibrium_and_minimizer_freeEnergyChamber {E : SpectralEnergy} {N d : ℕ}
    (hN : 2 ≤ N) (hd : 2 ≤ d) {β : ℝ} (hβ : 0 < β)
    (hg_conv : ConvexOn ℝ Set.univ E.g) (hg_diff : Differentiable ℝ E.g)
    (hg_cont : Continuous (deriv E.g))
    (hf_diff : DifferentiableOn ℝ E.f (Set.Ioi 0))
    (hf_cont : ContinuousOn (deriv E.f) (Set.Ioi 0))
    (hpos_witness : ∃ σ₁ : ℝ, 0 < σ₁ ∧ 0 < deriv E.g ((d : ℝ) * E.f σ₁) * deriv E.f σ₁)
    (hstrict : (N, d) ≠ (2, 2) ∨
      (StrictConvexOn ℝ (Set.Ioi 0) E.f ∧ ∀ x : ℝ, 0 < deriv E.g x)) :
    let σStar := balanceSigma E N d β
    vecDiag d σStar ∈ svChamber d ∧
      (∀ σ ∈ svChamber d, (∀ i : Fin d, chamberFlowRHS E N d β σ i = 0) ↔
        σ = vecDiag d σStar) ∧
      IsMinOn (freeEnergyChamber E N d β) (svChamber d) (vecDiag d σStar) ∧
      {σ ∈ svChamber d | IsMinOn (freeEnergyChamber E N d β) (svChamber d) σ} =
        {vecDiag d σStar} := by
  dsimp only
  set σStar := balanceSigma E N d β
  have hu := existsUnique_balance_solution hN hd hβ hg_conv hg_diff hg_cont hf_diff hf_cont
    hpos_witness
  obtain ⟨hσStar_pos, hσStar_sol⟩ := balanceSigma_spec hu.exists
  have hvec_mem : vecDiag d σStar ∈ svChamber d := vecDiag_mem_svChamber hσStar_pos
  have hf_diffAt : ∀ σ ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ E.f σ := fun σ hσ ↦
    (hf_diff σ hσ).differentiableAt (isOpen_Ioi.mem_nhds hσ)
  have hfoc_vec : ∀ i : Fin d, chamberFlowRHS E N d β (vecDiag d σStar) i = 0 := fun i ↦ by
    have hvec_pos : ∀ j : Fin d, 0 < vecDiag d σStar j := fun _ ↦ by
      rw [vecDiag_apply]; exact hσStar_pos
    rw [chamberFlowRHS_eq_zero_iff_partial_eq_zero (by omega) β hvec_pos i,
      partial_freeEnergyChamber_eq (by omega) β hvec_pos (hg_diff _)
        (fun j ↦ hf_diffAt _ (hvec_pos j))]
    simp only [vecDiag_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ i), Nat.cast_sub (by omega : 1 ≤ d),
      Nat.cast_one, rN_self]
    have hsol := (isBalanceSolution_iff E N d β σStar).mp hσStar_sol
    rw [hsol]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hβ.ne', hσStar_pos.ne', hN0]
    ring
  have hchar : ∀ σ ∈ svChamber d,
      (∀ i : Fin d, chamberFlowRHS E N d β σ i = 0) ↔ σ = vecDiag d σStar := by
    intro σ hσ
    constructor
    · intro hzero
      have hpos : ∀ i, 0 < σ i := (mem_svChamber_iff.mp hσ).2
      have hfoc : ∀ i : Fin d,
          deriv E.g (∑ m : Fin d, E.f (σ m)) * deriv E.f (σ i) =
            β⁻¹ * ∑ k ∈ Finset.univ.erase i, rN N (σ i) (σ k) := fun i ↦ by
        have hp := (chamberFlowRHS_eq_zero_iff_partial_eq_zero (by omega) β hpos i).mp (hzero i)
        rw [partial_freeEnergyChamber_eq (by omega) β hpos (hg_diff _)
          (fun k ↦ hf_diffAt _ (hpos k))] at hp
        exact sub_eq_zero.mp hp
      have hlt_contra : ∀ i j : Fin d, σ j < σ i → False := fun i j hji ↦ by
        have hij : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hji
        have hsum_i : ∑ k ∈ Finset.univ.erase i, rN N (σ i) (σ k) =
            rN N (σ i) (σ j) +
              ∑ k ∈ (Finset.univ.erase i).erase j, rN N (σ i) (σ k) :=
          (Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)).symm
        have hsum_j : ∑ k ∈ Finset.univ.erase j, rN N (σ j) (σ k) =
            rN N (σ j) (σ i) +
              ∑ k ∈ (Finset.univ.erase i).erase j, rN N (σ j) (σ k) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩),
            Finset.erase_right_comm]
        have hdiff_eq :
            deriv E.g (∑ m : Fin d, E.f (σ m)) * (deriv E.f (σ i) - deriv E.f (σ j)) =
              β⁻¹ * ((rN N (σ i) (σ j) - rN N (σ j) (σ i)) +
                ∑ k ∈ (Finset.univ.erase i).erase j,
                  (rN N (σ i) (σ k) - rN N (σ j) (σ k))) := by
          have hi := hfoc i
          have hj := hfoc j
          rw [hsum_i] at hi
          rw [hsum_j] at hj
          rw [mul_sub, hi, hj, ← mul_sub, ← sub_add_sub_comm, ← Finset.sum_sub_distrib]
        have hG_nonneg : 0 ≤ deriv E.g (∑ m : Fin d, E.f (σ m)) := E.g_mono.deriv_nonneg
        have hf_mono : MonotoneOn (deriv E.f) (Set.Ioi 0) :=
          E.f_convex.monotoneOn_deriv hf_diffAt
        have hLHS_nonneg :
            0 ≤ deriv E.g (∑ m : Fin d, E.f (σ m)) * (deriv E.f (σ i) - deriv E.f (σ j)) :=
          mul_nonneg hG_nonneg (sub_nonneg.mpr (hf_mono (hpos j) (hpos i) hji.le))
        have hskew_nonpos : rN N (σ i) (σ j) - rN N (σ j) (σ i) ≤ 0 :=
          rN_sub_rN_nonpos hN (hpos j) hji.le
        have hterm_neg : ∀ k : Fin d, rN N (σ i) (σ k) - rN N (σ j) (σ k) < 0 := fun k ↦
          sub_neg.mpr (strictAntiOn_rN_left hN (hpos k) (hpos j) (hpos i) hji)
        have hsum_nonpos :
            ∑ k ∈ (Finset.univ.erase i).erase j, (rN N (σ i) (σ k) - rN N (σ j) (σ k)) ≤ 0 :=
          Finset.sum_nonpos fun k _ ↦ (hterm_neg k).le
        have hRHS_nonpos :
            β⁻¹ * ((rN N (σ i) (σ j) - rN N (σ j) (σ i)) +
              ∑ k ∈ (Finset.univ.erase i).erase j,
                (rN N (σ i) (σ k) - rN N (σ j) (σ k))) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hβ).le
            (add_nonpos hskew_nonpos hsum_nonpos)
        rcases hstrict with hNd | ⟨hf_sconv, hg_pos⟩
        · have hRHS_neg :
              β⁻¹ * ((rN N (σ i) (σ j) - rN N (σ j) (σ i)) +
                ∑ k ∈ (Finset.univ.erase i).erase j,
                  (rN N (σ i) (σ k) - rN N (σ j) (σ k))) < 0 := by
            refine mul_neg_of_pos_of_neg (inv_pos.mpr hβ) ?_
            by_cases hN3 : 3 ≤ N
            · exact add_neg_of_neg_of_nonpos (rN_sub_rN_neg hN3 (hpos j) hji) hsum_nonpos
            · have hN2 : N = 2 := by omega
              have hd3 : 3 ≤ d := by
                by_contra hd_lt
                exact hNd (Prod.ext hN2 (by omega))
              have hcard : 0 < ((Finset.univ.erase i).erase j).card := by
                rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
                  Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
                omega
              obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp hcard
              have hsum_neg :
                  ∑ k ∈ (Finset.univ.erase i).erase j,
                    (rN N (σ i) (σ k) - rN N (σ j) (σ k)) < 0 := by
                rw [← Finset.add_sum_erase _ _ hk₀]
                exact add_neg_of_neg_of_nonpos (hterm_neg k₀)
                  (Finset.sum_nonpos fun k _ ↦ (hterm_neg k).le)
              linarith
          linarith
        · have hf_smono : StrictMonoOn (deriv E.f) (Set.Ioi 0) :=
            hf_sconv.strictMonoOn_deriv hf_diffAt
          have hLHS_pos :
              0 < deriv E.g (∑ m : Fin d, E.f (σ m)) * (deriv E.f (σ i) - deriv E.f (σ j)) :=
            mul_pos (hg_pos _) (sub_pos.mpr (hf_smono (hpos j) (hpos i) hji))
          linarith
      have hconst : ∀ i j : Fin d, σ i = σ j := fun i j ↦ by
        rcases lt_trichotomy (σ i) (σ j) with h | h | h
        · exact False.elim (hlt_contra j i h)
        · exact h
        · exact False.elim (hlt_contra i j h)
      let i₀ : Fin d := ⟨0, by omega⟩
      let s : ℝ := σ i₀
      have hs_eq : σ = vecDiag d s := by ext k; rw [vecDiag_apply]; exact hconst k i₀
      have hs_sol : IsBalanceSolution E N d β s := by
        have h0 := hfoc i₀
        rw [hs_eq] at h0
        simp only [vecDiag_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i₀),
          Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, rN_self] at h0
        rw [isBalanceSolution_iff, h0]
        have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hβ.ne', (hpos i₀).ne', hN0]
      have hs_star : s = σStar := eq_balanceSigma_of_existsUnique hu (hpos i₀) hs_sol
      rw [hs_eq, hs_star]
    · rintro rfl; exact hfoc_vec
  have hmin : IsMinOn (freeEnergyChamber E N d β) (svChamber d) (vecDiag d σStar) := by
    refine isMinOn_freeEnergyChamber_of_fderiv_eq_zero (by omega) hβ hg_conv hg_diff hf_diff
      hvec_mem ?_
    exact (chamberFlowRHS_eq_zero_iff_fderiv_eq_zero (by omega) β hvec_mem).mp hfoc_vec
  have hF_sconv : StrictConvexOn ℝ (svChamber d) (freeEnergyChamber E N d β) := by
    rcases hstrict with hNd | ⟨hf_sconv, hg_pos⟩
    · exact strictConvexOn_freeEnergyChamber_of_ne hN hd hNd hβ hg_conv
    · exact strictConvexOn_freeEnergyChamber_of_strictConvexOn (by omega) hβ hg_conv
        (strictMono_of_deriv_pos hg_pos) hf_sconv
  refine ⟨hvec_mem, hchar, hmin, ?_⟩
  ext σ
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨fun ⟨hσ_mem, hσ_min⟩ ↦ hF_sconv.eq_of_isMinOn hσ_min hmin hσ_mem hvec_mem,
    fun h ↦ h ▸ ⟨hvec_mem, hmin⟩⟩

/-- For any `2 ≤ N`, `2 ≤ d`, `1 ≤ p`, and `0 < β`, `schattenEquilibriumSigma N d p β` satisfies
`IsBalanceSolution (schattenEnergy p hp) N d β`. -/
theorem schattenEquilibriumSigma_isBalanceSolution {N d : ℕ} (hN : 2 ≤ N) (hd : 2 ≤ d)
    {p : ℝ} (hp : 1 ≤ p) {β : ℝ} (hβ : 0 < β) :
    IsBalanceSolution (schattenEnergy p hp) N d β (schattenEquilibriumSigma N d p β) := by
  set σStar := schattenEquilibriumSigma N d p β
  have hσ_pos : 0 < σStar := schattenEquilibriumSigma_pos hN hd p hβ
  have hp0 : p ≠ 0 := by linarith
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hN_cast : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set C : ℝ := ((d : ℝ) - 1) / (2 * β) * (1 - 1 / (N : ℝ))
  have hC_pos : 0 < C := by
    have hN1 : 0 < 1 - 1 / (N : ℝ) := by
      linarith [(div_lt_one (by linarith : (0 : ℝ) < N)).mpr (by linarith : (1 : ℝ) < N)]
    exact mul_pos (div_pos (by linarith) (by positivity)) hN1
  have hderiv_g : deriv (schattenEnergy p hp).g ((d : ℝ) * (schattenEnergy p hp).f σStar) = 1 := by
    rw [schattenEnergy_g, deriv_id]
  have hderiv_f : deriv (schattenEnergy p hp).f σStar = σStar ^ (p - 1) := by
    have hd0 := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hσ_pos.ne')).const_mul (1 / p)
    have hd1 : HasDerivAt (schattenEnergy p hp).f (σStar ^ (p - 1)) σStar := by
      refine (hd0.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ schattenEnergy_f p hp y)).congr_deriv ?_
      field_simp [hp0]
    exact hd1.deriv
  have hmul : σStar ^ (p - 1) * σStar = C := by
    calc
      σStar ^ (p - 1) * σStar
          = σStar ^ p := by rw [← Real.rpow_add_one hσ_pos.ne', sub_add_cancel]
      _ = (C ^ (1 / p)) ^ p := by dsimp only [σStar]; rw [schattenEquilibriumSigma_def]
      _ = C ^ ((1 / p) * p) := by rw [← Real.rpow_mul hC_pos.le]
      _ = C := by rw [one_div_mul_cancel hp0, Real.rpow_one]
  rw [isBalanceSolution_iff, hderiv_g, hderiv_f, one_mul]
  have hdiv : σStar ^ (p - 1) = C / σStar := (eq_div_iff hσ_pos.ne').mpr hmul
  rw [hdiv]
  dsimp only [C]
  field_simp [hσ_pos.ne', hβ.ne']

/-- For any `2 ≤ N`, `2 ≤ d`, `1 ≤ p`, and `0 < β`, `balanceSigma (schattenEnergy p hp) N d β`
agrees with `schattenEquilibriumSigma N d p β`. -/
theorem balanceSigma_schattenEnergy {N d : ℕ} (hN : 2 ≤ N) (hd : 2 ≤ d)
    {p : ℝ} (hp : 1 ≤ p) {β : ℝ} (hβ : 0 < β) :
    balanceSigma (schattenEnergy p hp) N d β = schattenEquilibriumSigma N d p β := by
  have hp0 : p ≠ 0 := by linarith
  have hg_conv : ConvexOn ℝ Set.univ (schattenEnergy p hp).g := by
    rw [schattenEnergy_g]; exact convexOn_id convex_univ
  have hg_diff : Differentiable ℝ (schattenEnergy p hp).g := by
    rw [schattenEnergy_g]; exact differentiable_id
  have hg_cont : Continuous (deriv (schattenEnergy p hp).g) := by
    have h : deriv (schattenEnergy p hp).g = fun _ ↦ 1 := by
      ext x; rw [schattenEnergy_g, deriv_id]
    rw [h]; exact continuous_const
  have hf_hasDeriv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (schattenEnergy p hp).f (x ^ (p - 1)) x := fun x hx ↦ by
    have hd0 := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')).const_mul (1 / p)
    refine (hd0.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ schattenEnergy_f p hp y)).congr_deriv ?_
    field_simp [hp0]
  have hf_diff : DifferentiableOn ℝ (schattenEnergy p hp).f (Set.Ioi 0) := fun x hx ↦
    (hf_hasDeriv x hx).differentiableAt.differentiableWithinAt
  have hf_cont : ContinuousOn (deriv (schattenEnergy p hp).f) (Set.Ioi 0) := by
    have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (p - 1)) (Set.Ioi 0) :=
      ContinuousOn.rpow continuousOn_id continuousOn_const fun _ hx ↦ Or.inl hx.ne'
    exact hcont.congr fun x hx ↦ (hf_hasDeriv x hx).deriv
  have hpos_witness : ∃ σ₁ : ℝ, 0 < σ₁ ∧
      0 < deriv (schattenEnergy p hp).g ((d : ℝ) * (schattenEnergy p hp).f σ₁) *
        deriv (schattenEnergy p hp).f σ₁ := by
    refine ⟨1, zero_lt_one, ?_⟩
    rw [schattenEnergy_g, deriv_id, one_mul, (hf_hasDeriv 1 zero_lt_one).deriv, Real.one_rpow]
    exact zero_lt_one
  have hu := existsUnique_balance_solution hN hd hβ hg_conv hg_diff hg_cont hf_diff hf_cont
    hpos_witness
  exact (eq_balanceSigma_of_existsUnique hu (schattenEquilibriumSigma_pos hN hd p hβ)
    (schattenEquilibriumSigma_isBalanceSolution hN hd hp hβ)).symm

/-! ### 4. Source Discrepancies and Sharpness Counterexamples -/

private lemma rN_two_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    rN 2 a b = 1 / (2 * (a + b)) := by
  by_cases hab : a = b
  · subst hab; rw [rN_self]; field_simp [ha.ne']; ring
  · rw [rN_of_ne 2 hab]
    have hexp1 : (2 : ℝ) / (2 : ℕ) = 1 := by norm_num
    rw [hexp1, sub_self, Real.rpow_one, Real.rpow_one, Real.rpow_zero]
    have hsub1 : a - b ≠ 0 := sub_ne_zero.mpr hab
    have hadd : a + b ≠ 0 := (add_pos ha hb).ne'
    have hsub2 : a ^ 2 - b ^ 2 ≠ 0 := by
      rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
      exact mul_ne_zero hsub1 hadd
    field_simp [hsub1, hsub2, hadd]
    ring

private lemma dlnEntropyChamber_two_two_vecDiag {t : ℝ} (ht : 0 < t) :
    dlnEntropyChamber 2 2 (vecDiag 2 t) =
      TauCeti.orthogonalGroupVolume 2 + (1 / 2 : ℝ) * Real.log (2 * t) := by
  rw [dlnEntropyChamber_def, Fin.sum_univ_two]
  have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  rw [h0, h1, Finset.sum_singleton, Finset.sum_empty, add_zero]
  simp only [vecDiag_apply, Nat.cast_ofNat, phiN_diag (by decide : 1 ≤ 2)]
  have hpow : (t ^ ((1 : ℝ) / 2)) ^ (2 * 2 - 2) = t := by
    rw [show 2 * 2 - 2 = 2 by rfl, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    norm_num
  rw [hpow]
  ring

/-- Erratum counterexample for Lemma 6.3 / Theorem 1.2: with `g = id` and `f(σ) = exp (-σ)`,
`E` satisfies Definition 1.1 (`g'' ≥ 0`, `f'' > 0`) on `(N, d, β) = (2, 2, 1)`, yet admits no
positive balance solution, no critical point of `F_β` in `svChamber 2`, and no minimizer of
`F_β` on `svChamber 2`. -/
theorem not_exists_balance_and_equilibrium_exp_neg :
    ∃ E : SpectralEnergy,
      E.g = id ∧ E.f = (fun σ : ℝ ↦ Real.exp (-σ)) ∧
        ConvexOn ℝ Set.univ E.g ∧ StrictMono E.g ∧ StrictConvexOn ℝ (Set.Ioi 0) E.f ∧
        (¬ ∃ σ : ℝ, 0 < σ ∧ IsBalanceSolution E 2 2 1 σ) ∧
        (¬ ∃ σ ∈ svChamber 2, fderiv ℝ (freeEnergyChamber E 2 2 1) σ = 0) ∧
        (¬ ∃ σ ∈ svChamber 2, IsMinOn (freeEnergyChamber E 2 2 1) (svChamber 2) σ) := by
  have hf_sc : StrictConvexOn ℝ Set.univ (fun σ : ℝ ↦ Real.exp (-σ)) := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    have hneg : -x ≠ -y := fun h ↦ hxy (neg_inj.mp h)
    have hexp := strictConvexOn_exp.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) hneg ha hb hab
    simpa [smul_eq_mul, neg_add, add_comm, mul_neg] using hexp
  have hf_sc_Ioi : StrictConvexOn ℝ (Set.Ioi 0) (fun σ : ℝ ↦ Real.exp (-σ)) :=
    hf_sc.subset (Set.subset_univ _) (convex_Ioi 0)
  let E : SpectralEnergy :=
    { g := id
      f := fun σ ↦ Real.exp (-σ)
      g_mono := monotone_id
      f_convex := hf_sc_Ioi.convexOn }
  refine ⟨E, rfl, rfl, convexOn_id convex_univ, strictMono_id, hf_sc_Ioi, ?_, ?_, ?_⟩
  · rintro ⟨σ, hσ_pos, hsol⟩
    rw [isBalanceSolution_iff] at hsol
    have hdg : deriv E.g ((2 : ℝ) * E.f σ) = 1 := by
      change deriv id _ = 1; exact deriv_id _
    have hdf : deriv E.f σ = -Real.exp (-σ) := by
      have h1 : HasDerivAt E.f (Real.exp (-σ) * -1) σ :=
        ((Real.hasDerivAt_exp (-σ)).comp σ (hasDerivAt_neg σ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      simpa using h1.deriv
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, hdg, hdf, one_mul] at hsol
    have hLHS : -Real.exp (-σ) < 0 := neg_lt_zero.mpr (Real.exp_pos (-σ))
    have hRHS : 0 < (1 : ℝ)⁻¹ * ((2 - 1) / (2 * σ)) * (1 - 1 / 2) := by
      have : (1 : ℝ)⁻¹ * ((2 - 1) / (2 * σ)) * (1 - 1 / 2) = 1 / (4 * σ) := by
        field_simp [hσ_pos.ne']; ring
      rw [this]
      positivity
    linarith
  · rintro ⟨σ, hσ_mem, hf0⟩
    have hpos : ∀ i : Fin 2, 0 < σ i := (mem_svChamber_iff.mp hσ_mem).2
    have hp := partial_freeEnergyChamber_eq (E := E) (by decide : 1 ≤ 2) 1 hpos
      (differentiable_id _) (fun k ↦ ((hasDerivAt_neg (σ k)).exp).differentiableAt) 0
    rw [hf0, zero_apply] at hp
    have hdg : deriv E.g (∑ m : Fin 2, E.f (σ m)) = 1 := by
      change deriv id _ = 1; exact deriv_id _
    have hdf : deriv E.f (σ 0) = -Real.exp (-(σ 0)) := by
      have h1 : HasDerivAt E.f (Real.exp (-(σ 0)) * -1) (σ 0) :=
        ((Real.hasDerivAt_exp (-(σ 0))).comp (σ 0)
          (hasDerivAt_neg (σ 0))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      simpa using h1.deriv
    have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    rw [hdg, hdf, one_mul, inv_one, one_mul, herase, Finset.sum_singleton,
      rN_two_eq (hpos 0) (hpos 1)] at hp
    have h1 : -Real.exp (-(σ 0)) < 0 := neg_lt_zero.mpr (Real.exp_pos (-(σ 0)))
    have h2 : 0 < 1 / (2 * (σ 0 + σ 1)) := by
      have : 0 < σ 0 + σ 1 := add_pos (hpos 0) (hpos 1)
      positivity
    linarith
  · rintro ⟨σ, hσ_mem, hσ_min⟩
    let M : ℝ := freeEnergyChamber E 2 2 1 σ
    let c : ℝ := TauCeti.orthogonalGroupVolume 2
    let t : ℝ := Real.exp (2 * (2 - c - M))
    have ht_pos : 0 < t := Real.exp_pos _
    have hvec_mem : vecDiag 2 t ∈ svChamber 2 := vecDiag_mem_svChamber ht_pos
    have hle := hσ_min hvec_mem
    change M ≤ freeEnergyChamber E 2 2 1 (vecDiag 2 t) at hle
    rw [freeEnergyChamber_def, dlnEntropyChamber_two_two_vecDiag ht_pos, inv_one, one_mul,
      SpectralEnergy.evalChamber_apply, Fin.sum_univ_two] at hle
    simp only [E, id_eq, vecDiag_apply] at hle
    have hexp_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht_pos)
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog_eq : Real.log (2 * t) = Real.log 2 + 2 * (2 - c - M) := by
      rw [Real.log_mul two_ne_zero ht_pos.ne', Real.log_exp]
    rw [hlog_eq] at hle
    linarith

/-- Erratum counterexample for Lemma 6.3: with nonconvex increasing `g(s) = 2 arctan s` and
`f = id` at `(N, d, β) = (2, 2, 1)`, `E` satisfies Definition 1.1 (`g' > 0`, `f'' ≥ 0`), yet
`IsBalanceSolution E 2 2 1` has two distinct positive solutions `(2 ± √3) / 2` and
`freeEnergyChamber E 2 2 1` has no minimizer on `svChamber 2`. -/
theorem exists_multiple_balance_solutions_nonconvex_g :
    ∃ E : SpectralEnergy,
      E.g = (fun s : ℝ ↦ 2 * Real.arctan s) ∧ E.f = id ∧
        (∀ s : ℝ, 0 < deriv E.g s) ∧ ConvexOn ℝ (Set.Ioi 0) E.f ∧
        let σ₁ : ℝ := (2 - Real.sqrt 3) / 2
        let σ₂ : ℝ := (2 + Real.sqrt 3) / 2
        0 < σ₁ ∧ 0 < σ₂ ∧ σ₁ ≠ σ₂ ∧
          IsBalanceSolution E 2 2 1 σ₁ ∧ IsBalanceSolution E 2 2 1 σ₂ ∧
          (¬ ∃ σ ∈ svChamber 2, IsMinOn (freeEnergyChamber E 2 2 1) (svChamber 2) σ) := by
  let E : SpectralEnergy :=
    { g := fun s ↦ 2 * Real.arctan s
      f := id
      g_mono := fun _ _ h ↦ mul_le_mul_of_nonneg_left (Real.arctan_mono h) (by norm_num)
      f_convex := convexOn_id (convex_Ioi 0) }
  have hg_deriv : ∀ s : ℝ, deriv E.g s = 2 / (1 + s ^ 2) := fun s ↦ by
    have hd : HasDerivAt E.g (2 * (1 / (1 + s ^ 2))) s :=
      (Real.hasDerivAt_arctan s).const_mul 2
    rw [hd.deriv, mul_one_div]
  refine ⟨E, rfl, rfl, fun s ↦ by rw [hg_deriv]; positivity, convexOn_id (convex_Ioi 0), ?_⟩
  dsimp only
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hσ₁_pos : 0 < (2 - Real.sqrt 3) / 2 := by linarith
  have hσ₂_pos : 0 < (2 + Real.sqrt 3) / 2 := by linarith
  have hne : (2 - Real.sqrt 3) / 2 ≠ (2 + Real.sqrt 3) / 2 := by linarith
  have hsol_of_quad : ∀ σ : ℝ, 0 < σ → 4 * σ ^ 2 - 8 * σ + 1 = 0 →
      IsBalanceSolution E 2 2 1 σ := fun σ hσ hq ↦ by
    rw [isBalanceSolution_iff, hg_deriv, show deriv E.f σ = 1 from deriv_id σ, mul_one]
    have hden1 : 1 + ((2 : ℝ) * E.f σ) ^ 2 ≠ 0 := by positivity
    have hσ_eq : E.f σ = σ := rfl
    rw [hσ_eq]
    have hN0 : (2 : ℝ) ≠ 0 := by norm_num
    field_simp [hden1, hσ.ne', hN0]
    linear_combination -hq
  have hq₁ : 4 * ((2 - Real.sqrt 3) / 2) ^ 2 - 8 * ((2 - Real.sqrt 3) / 2) + 1 = 0 := by
    linear_combination hsq
  have hq₂ : 4 * ((2 + Real.sqrt 3) / 2) ^ 2 - 8 * ((2 + Real.sqrt 3) / 2) + 1 = 0 := by
    linear_combination hsq
  refine ⟨hσ₁_pos, hσ₂_pos, hne, hsol_of_quad _ hσ₁_pos hq₁, hsol_of_quad _ hσ₂_pos hq₂, ?_⟩
  rintro ⟨σ, _, hσ_min⟩
  let M : ℝ := freeEnergyChamber E 2 2 1 σ
  let c : ℝ := TauCeti.orthogonalGroupVolume 2
  let t : ℝ := Real.exp (2 * (Real.pi - c - M))
  have ht_pos : 0 < t := Real.exp_pos _
  have hle := hσ_min (vecDiag_mem_svChamber ht_pos)
  change M ≤ freeEnergyChamber E 2 2 1 (vecDiag 2 t) at hle
  rw [freeEnergyChamber_def, dlnEntropyChamber_two_two_vecDiag ht_pos, inv_one, one_mul,
    SpectralEnergy.evalChamber_apply, Fin.sum_univ_two] at hle
  simp only [E, id_eq, vecDiag_apply] at hle
  have harctan : 2 * Real.arctan (t + t) < Real.pi := by
    linarith [Real.arctan_lt_pi_div_two (t + t)]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_eq : Real.log (2 * t) = Real.log 2 + 2 * (Real.pi - c - M) := by
    rw [Real.log_mul two_ne_zero ht_pos.ne', Real.log_exp]
  rw [hlog_eq] at hle
  linarith

/-- Sharpness counterexample for `(N, d, p) = (2, 2, 1)` in Theorem 1.2: for
`E = schattenEnergy 1 le_rfl`, the anisotropic point `![3 / (8 * β), 1 / (8 * β)]` lies in
`svChamberOpen 2`, has distinct singular values, is an equilibrium of `chamberFlowRHS E 2 2 β`,
and globally minimizes `freeEnergyChamber E 2 2 β` on `svChamber 2`. -/
theorem anisotropic_equilibrium_and_minimizer_schatten_one_two_two {β : ℝ} (hβ : 0 < β) :
    let E := schattenEnergy 1 le_rfl
    let σ_anis : Fin 2 → ℝ := ![3 / (8 * β), 1 / (8 * β)]
    σ_anis ∈ svChamberOpen 2 ∧ σ_anis 0 ≠ σ_anis 1 ∧
      (∀ i : Fin 2, chamberFlowRHS E 2 2 β σ_anis i = 0) ∧
      IsMinOn (freeEnergyChamber E 2 2 β) (svChamber 2) σ_anis := by
  dsimp only
  set E := schattenEnergy 1 le_rfl
  let σ_anis : Fin 2 → ℝ := ![3 / (8 * β), 1 / (8 * β)]
  have hσ0 : σ_anis 0 = 3 / (8 * β) := rfl
  have hσ1 : σ_anis 1 = 1 / (8 * β) := rfl
  have hpos : ∀ i : Fin 2, 0 < σ_anis i := fun i ↦ by
    fin_cases i
    · change 0 < σ_anis 0; rw [hσ0]; positivity
    · change 0 < σ_anis 1; rw [hσ1]; positivity
  have hlt : σ_anis 1 < σ_anis 0 := by
    rw [hσ0, hσ1]
    exact div_lt_div_of_pos_right (by norm_num) (by positivity)
  have hsanti : StrictAnti σ_anis := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hopen_mem : σ_anis ∈ svChamberOpen 2 := mem_svChamberOpen_iff.mpr ⟨hsanti, hpos⟩
  have hmem : σ_anis ∈ svChamber 2 := svChamberOpen_subset_svChamber 2 hopen_mem
  have hf_eq : E.f = id := by
    ext x
    simp [E, schattenEnergy_f]
  have hf_diff : DifferentiableOn ℝ E.f (Set.Ioi 0) := by
    rw [hf_eq]; exact differentiable_id.differentiableOn
  have hg_diff : Differentiable ℝ E.g := by
    rw [schattenEnergy_g]; exact differentiable_id
  have hg_conv : ConvexOn ℝ Set.univ E.g := by
    rw [schattenEnergy_g]; exact convexOn_id convex_univ
  have hfoc : ∀ i : Fin 2, chamberFlowRHS E 2 2 β σ_anis i = 0 := fun i ↦ by
    rw [chamberFlowRHS_eq_zero_iff_partial_eq_zero (by decide : 1 ≤ 2) β hpos i,
      partial_freeEnergyChamber_eq (by decide : 1 ≤ 2) β hpos (hg_diff _)
        (fun k ↦ (hf_diff _ (hpos k)).differentiableAt (isOpen_Ioi.mem_nhds (hpos k))) i]
    have hdg : deriv E.g (∑ m : Fin 2, E.f (σ_anis m)) = 1 := by
      rw [schattenEnergy_g, deriv_id]
    have hdf : deriv E.f (σ_anis i) = 1 := by
      rw [hf_eq, deriv_id]
    have hsum01 : σ_anis 0 + σ_anis 1 = 1 / (2 * β) := by
      rw [hσ0, hσ1]; field_simp [hβ.ne']; ring
    have herase : ∑ k ∈ Finset.univ.erase i, rN 2 (σ_anis i) (σ_anis k) = β := by
      fin_cases i
      · change ∑ k ∈ Finset.univ.erase (0 : Fin 2), rN 2 (σ_anis 0) (σ_anis k) = β
        rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.sum_singleton,
          rN_two_eq (hpos 0) (hpos 1), hsum01]
        field_simp [hβ.ne']
      · change ∑ k ∈ Finset.univ.erase (1 : Fin 2), rN 2 (σ_anis 1) (σ_anis k) = β
        rw [show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.sum_singleton,
          rN_two_eq (hpos 1) (hpos 0), add_comm, hsum01]
        field_simp [hβ.ne']
    rw [hdg, hdf, one_mul, herase, inv_mul_cancel₀ hβ.ne', sub_self]
  refine ⟨hopen_mem, hlt.ne', hfoc, ?_⟩
  exact isMinOn_freeEnergyChamber_of_fderiv_eq_zero (by decide : 1 ≤ 2) hβ hg_conv hg_diff hf_diff
    hmem ((chamberFlowRHS_eq_zero_iff_fderiv_eq_zero (by decide : 1 ≤ 2) β hmem).mp hfoc)

end Papers.arxiv_2512_06137
