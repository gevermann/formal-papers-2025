module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remi Abgrall, Yongle Liu, Mario Ricchiuto,
   "Positivity-preserving Well-balanced PAMPA Schemes with Global Flux quadrature for
   One-dimensional Shallow Water Models", arXiv:2510.26862 (v1),
   https://arxiv.org/abs/2510.26862. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_26862.HighOrderScheme
public import Mathlib.Analysis.Calculus.Taylor

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Module

/-!
# PAMPA Approximation Properties and Sub-Cell LobattoIII Fourth-Order Consistency

Quadratic PAMPA space properties, canonical Gauss–Lobatto quadrature/collocation bridges, and
fourth-order Taylor consistency of sub-cell LobattoIII collocation for `arXiv:2510.26862v1` under
standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2510.26862»`: `pampaBasis_sum_eq_one`, `integral_pampaCellEval_cell_average`,
  `pampaLimitedMidpoint_depth_nonneg`, `gaussLobattoUnitNodes_two`,
  `gaussLobattoUnitRule_two_weights`, `lobattoIIIAMatrix_eq_smul_lobattoCollocation`,
  `scLobattoIIICellHalf_exact_of_natDegree_le_three`,
  `scLobattoIIICellFull_exact_of_natDegree_le_three`, `norm_quarter_interp_taylor_error_le`,
  `norm_scLobattoIIICellFull_defect_le`, `sum_norm_scLobattoIIICellFull_defect_le`,
  `norm_scLobattoIIICellHalf_defect_le`, `scLobattoIII_fourth_order_consistency`,
  `sv_lake_at_rest_scLobattoIII_consistency`.

## Source correspondence
- `Abgrall_Liu_Ricchiuto.tex` (`arXiv:2510.26862v1`): `\label{2.1}` (L174–198), `\label{2.5}`–
  `\label{eq:scLIII2}` (L443–516), Proposition 2.1 `\label{pp:sc-lobattoIII}` (L518–522),
  `\label{h_C}` (L675–682), and Appendix A `\label{app:sc-lobattoIII}` (L1810–1884).
-/

public section

namespace Papers.arxiv_2510_26862

open scoped Polynomial
/-! ### 1. PAMPA Quadratic Space Properties and Positivity-Preserving Midpoint Limiter -/

/-- Partition of unity $\varphi_0(\xi) + \bar{\varphi}(\xi) + \varphi_1(\xi) = 1$. -/
theorem pampaBasis_sum_eq_one (ξ : ℝ) :
    pampaBasisLeft ξ + pampaBasisAvg ξ + pampaBasisRight ξ = 1 := by
  rw [pampaBasisLeft_apply, pampaBasisAvg_apply, pampaBasisRight_apply]; ring
/-- Left-endpoint interpolation $\varphi_0(0) = 1$. -/
theorem pampaBasisLeft_zero : pampaBasisLeft 0 = 1 := by norm_num [pampaBasisLeft_apply]
/-- Right-endpoint vanishing $\varphi_0(1) = 0$. -/
theorem pampaBasisLeft_one : pampaBasisLeft 1 = 0 := by norm_num [pampaBasisLeft_apply]
/-- Left-endpoint vanishing $\varphi_1(0) = 0$. -/
theorem pampaBasisRight_zero : pampaBasisRight 0 = 0 := by norm_num [pampaBasisRight_apply]
/-- Right-endpoint interpolation $\varphi_1(1) = 1$. -/
theorem pampaBasisRight_one : pampaBasisRight 1 = 1 := by norm_num [pampaBasisRight_apply]
/-- Left-endpoint vanishing $\bar{\varphi}(0) = 0$ of the cell-average basis function. -/
theorem pampaBasisAvg_zero : pampaBasisAvg 0 = 0 := by norm_num [pampaBasisAvg_apply]
/-- Right-endpoint vanishing $\bar{\varphi}(1) = 0$ of the cell-average basis function. -/
theorem pampaBasisAvg_one : pampaBasisAvg 1 = 0 := by norm_num [pampaBasisAvg_apply]

section PampaModule
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Nodal interpolation of `pampaCellEval` at the left cell boundary $x_j$. -/
theorem pampaCellEval_gridNode_left (x₀ dx : ℝ) (uL uAvg uR : E) (j : ℤ) :
    pampaCellEval x₀ dx uL uAvg uR j (gridNode x₀ dx j) = uL := by simp
/-- Nodal interpolation of `pampaCellEval` at $x_{j+1}$ when $\Delta x \ne 0$. -/
theorem pampaCellEval_gridNode_right (x₀ : ℝ) {dx : ℝ} (hdx : dx ≠ 0) (uL uAvg uR : E) (j : ℤ) :
    pampaCellEval x₀ dx uL uAvg uR j (gridNode x₀ dx (j + 1)) = uR := by
  rw [pampaCellEval_apply, show (gridNode x₀ dx (j + 1) - gridNode x₀ dx j) / dx = 1 by
    rw [gridNode_apply, gridNode_apply, Int.cast_add, Int.cast_one]; field_simp [hdx]; ring,
    pampaBasisLeft_one, pampaBasisRight_one, pampaBasisAvg_one]; simp
/-- Midpoint evaluation of `pampaCellEval` at $x_{j+1/2}$ recovers `pampaRawMidpoint`. -/
theorem pampaCellEval_cellMidpoint (x₀ : ℝ) {dx : ℝ} (hdx : dx ≠ 0) (uL uAvg uR : E) (j : ℤ) :
    pampaCellEval x₀ dx uL uAvg uR j (cellMidpoint x₀ dx j) = pampaRawMidpoint uL uAvg uR := by
  rw [pampaCellEval_apply, show (cellMidpoint x₀ dx j - gridNode x₀ dx j) / dx = 1 / 2 by
    rw [cellMidpoint_apply, gridNode_apply]; field_simp [hdx]; ring, pampaRawMidpoint_apply,
    pampaBasisLeft_apply, pampaBasisRight_apply, pampaBasisAvg_apply]; module
/-- Quarter-point evaluation of `pampaCellEval` at $x_{j+1/4}$ recovers `pampaQuarterPoint`. -/
theorem pampaCellEval_cellQuarter (x₀ : ℝ) {dx : ℝ} (hdx : dx ≠ 0) (uL uAvg uR : E) (j : ℤ) :
    pampaCellEval x₀ dx uL uAvg uR j (cellQuarter x₀ dx j) = pampaQuarterPoint uL uAvg uR := by
  rw [pampaCellEval_apply, show (cellQuarter x₀ dx j - gridNode x₀ dx j) / dx = 1 / 4 by
    rw [cellQuarter_apply, gridNode_apply]; field_simp [hdx]; ring, pampaQuarterPoint_apply,
    pampaBasisLeft_apply, pampaBasisRight_apply, pampaBasisAvg_apply]; module
/-- Under the Simpson cell average, `pampaRawMidpoint` reproduces $\mathbf{u}_{j+1/2}$. -/
theorem pampaRawMidpoint_of_simpson {uL uMid uR uAvg : E}
    (huAvg : uAvg = (1 / 6 : ℝ) • uL + (2 / 3 : ℝ) • uMid + (1 / 6 : ℝ) • uR) :
    pampaRawMidpoint uL uAvg uR = uMid := by rw [pampaRawMidpoint_apply, huAvg]; module
/-- Under the Simpson cell average, `pampaQuarterPoint` equals
$\frac{3}{8}\mathbf{u}_j + \frac{3}{4}\mathbf{u}_{j+1/2} - \frac{1}{8}\mathbf{u}_{j+1}$. -/
theorem pampaQuarterPoint_of_simpson {uL uMid uR uAvg : E}
    (huAvg : uAvg = (1 / 6 : ℝ) • uL + (2 / 3 : ℝ) • uMid + (1 / 6 : ℝ) • uR) :
    pampaQuarterPoint uL uAvg uR =
      (3 / 8 : ℝ) • uL + (3 / 4 : ℝ) • uMid - (1 / 8 : ℝ) • uR := by
  rw [pampaQuarterPoint_apply, huAvg]; module
end PampaModule
private theorem integral_quad (a b c₀ c₁ c₂ : ℝ) :
    ∫ x in a..b, (c₀ + c₁ * x + c₂ * x ^ 2) =
      (c₀ * b + c₁ / 2 * b ^ 2 + c₂ / 3 * b ^ 3) - (c₀ * a + c₁ / 2 * a ^ 2 + c₂ / 3 * a ^ 3) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ ((((hasDerivAt_id x).const_mul c₀).add
    ((hasDerivAt_pow 2 x).const_mul (c₁ / 2))).add ((hasDerivAt_pow 3 x).const_mul
    (c₂ / 3))).congr_deriv (by ring)) ((by fun_prop : Continuous _).intervalIntegrable _ _)
/-- Zero unit-interval mean $\int_0^1 \varphi_0(\xi)\,\mathrm{d}\xi = 0$. -/
theorem integral_pampaBasisLeft : ∫ ξ in (0 : ℝ)..1, pampaBasisLeft ξ = 0 := by
  rw [show pampaBasisLeft = fun ξ ↦ 1 + (-4) * ξ + 3 * ξ ^ 2 from
    funext fun ξ ↦ by rw [pampaBasisLeft_apply]; ring, integral_quad]; norm_num
/-- Zero unit-interval mean $\int_0^1 \varphi_1(\xi)\,\mathrm{d}\xi = 0$. -/
theorem integral_pampaBasisRight : ∫ ξ in (0 : ℝ)..1, pampaBasisRight ξ = 0 := by
  rw [show pampaBasisRight = fun ξ ↦ 0 + (-2) * ξ + 3 * ξ ^ 2 from
    funext fun ξ ↦ by rw [pampaBasisRight_apply]; ring, integral_quad]; norm_num
/-- Unit integral $\int_0^1 \bar{\varphi}(\xi)\,\mathrm{d}\xi = 1$. -/
theorem integral_pampaBasisAvg : ∫ ξ in (0 : ℝ)..1, pampaBasisAvg ξ = 1 := by
  rw [show pampaBasisAvg = fun ξ ↦ 0 + 6 * ξ + (-6) * ξ ^ 2 from
    funext fun ξ ↦ by rw [pampaBasisAvg_apply]; ring, integral_quad]; norm_num
/-- Exact Banach-space conservation: the cell average of `pampaCellEval` equals `uAvg`. -/
theorem integral_pampaCellEval_cell_average {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (x₀ : ℝ) {dx : ℝ} (hdx : dx ≠ 0) (uL uAvg uR : E) (j : ℤ) :
    dx⁻¹ • ∫ x in gridNode x₀ dx j..gridNode x₀ dx (j + 1),
      pampaCellEval x₀ dx uL uAvg uR j x = uAvg := by
  set a := gridNode x₀ dx j
  have hsub := (intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
    (f := pampaCellEval x₀ dx uL uAvg uR j) hdx a).symm
  rw [show dx * 0 + a = a by ring, show dx * 1 + a = gridNode x₀ dx (j + 1) by
    simp only [a, gridNode_apply, Int.cast_add, Int.cast_one]; ring] at hsub
  have hi {g : ℝ → E} (hg : Continuous g) : IntervalIntegrable g MeasureTheory.volume 0 1 :=
    hg.intervalIntegrable 0 1
  rw [hsub, intervalIntegral.integral_congr
      (g := fun ξ ↦ pampaBasisLeft ξ • uL + pampaBasisRight ξ • uR + pampaBasisAvg ξ • uAvg)
      fun ξ _ ↦ by
        rw [pampaCellEval_apply, show (dx * ξ + a - a) / dx = ξ by field_simp [hdx]; ring],
    intervalIntegral.integral_add
      (hi (by simp_rw [pampaBasisLeft_apply, pampaBasisRight_apply]; fun_prop))
      (hi (by simp_rw [pampaBasisAvg_apply]; fun_prop)),
    intervalIntegral.integral_add (hi (by simp_rw [pampaBasisLeft_apply]; fun_prop))
      (hi (by simp_rw [pampaBasisRight_apply]; fun_prop)),
    intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const,
    intervalIntegral.integral_smul_const, integral_pampaBasisLeft, integral_pampaBasisRight,
    integral_pampaBasisAvg]; simp

/-- Non-negativity of $\varepsilon_h = \min(10^{-13}, \bar{h})$ when $\bar{h} \ge 0$. -/
theorem pampaMidpointEps_nonneg {hAvg : ℝ} (hh : 0 ≤ hAvg) : 0 ≤ pampaMidpointEps hAvg := by
  rw [pampaMidpointEps_apply]; exact le_min (by positivity) hh
/-- The positivity floor $\varepsilon_h$ never exceeds the cell-average depth $\bar{h}$. -/
theorem pampaMidpointEps_le_self (hAvg : ℝ) : pampaMidpointEps hAvg ≤ hAvg := by
  rw [pampaMidpointEps_apply]; exact min_le_right _ _
/-- The local midpoint scaling factor $\eta$ lies in $[0, 1]$. -/
theorem pampaMidpointEta_mem_Icc (hAvg hRaw : ℝ) :
    pampaMidpointEta hAvg hRaw (pampaMidpointEps hAvg) ∈ Set.Icc (0 : ℝ) 1 := by
  rw [pampaMidpointEta_apply]; split_ifs with h1 h2
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · refine ⟨le_min zero_le_one (div_nonneg ?_ ?_), min_le_left _ _⟩ <;> linarith

/-- For $\bar{h}_{j+1/2} \ge 0$, limited midpoint depth is at least $\varepsilon_h \ge 0$. -/
theorem pampaLimitedMidpoint_depth_nonneg {n : ℕ} [NeZero n]
    {uL uAvg uR : Fin n → ℝ} (hh : 0 ≤ uAvg 0) :
    0 ≤ pampaMidpointEps (uAvg 0) ∧ pampaMidpointEps (uAvg 0) ≤ pampaLimitedMidpoint
      (pampaMidpointEta (uAvg 0) (pampaRawMidpoint uL uAvg uR 0) (pampaMidpointEps (uAvg 0)))
      uL uAvg uR 0 := by
  refine ⟨pampaMidpointEps_nonneg hh, ?_⟩
  set hAvg := uAvg 0; set hRaw := pampaRawMidpoint uL uAvg uR 0; set epsH := pampaMidpointEps hAvg
  have heps_le : epsH ≤ hAvg := pampaMidpointEps_le_self hAvg
  rw [pampaLimitedMidpoint_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, pampaMidpointEta_apply]; split_ifs with h1 h2 <;> try linarith
  have hpos : 0 < hAvg - hRaw := by linarith
  rw [min_eq_right ((div_le_one hpos).mpr (by linarith))]
  linarith [show (1 - (hAvg - epsH) / (hAvg - hRaw)) * hAvg +
    (hAvg - epsH) / (hAvg - hRaw) * hRaw = epsH by field_simp [hpos.ne']; ring]

/-! ### 2. Canonical Gauss–Lobatto Quadrature and Collocation Bridges -/

/-- Explicit $3$-point Gauss–Lobatto–Legendre nodes on $[0, 1]$: `![0, 1 / 2, 1]`. -/
theorem gaussLobattoUnitNodes_two :
    Quadrature.gaussLobattoUnitNodes 2 = ![(0 : ℝ), 1 / 2, 1] := by
  have h0 := Quadrature.gaussLobattoUnitNodes_zero 2
  have h2 : Quadrature.gaussLobattoUnitNodes 2 2 = 1 :=
    Quadrature.gaussLobattoUnitNodes_last (M := 2) (by decide)
  have hm := fun k hk ↦ Quadrature.UnitRule.isExactOfDegree_iff_pow.mp
    (Quadrature.isExactOfDegree_gaussLobattoUnitRule (M := 2) (by decide)) k hk
  simp only [Quadrature.UnitRule.eval_apply, Quadrature.gaussLobattoUnitRule_nodes] at hm
  generalize (Quadrature.gaussLobattoUnitRule 2).weights = w at hm
  have h1' := hm 1 (by decide); have h2' := hm 2 (by decide); have h3' := hm 3 (by decide)
  change (∑ x : Fin 3, _) = _ at h1' h2' h3'; rw [Fin.sum_univ_three] at h1' h2' h3'
  simp only [h0, h2, smul_eq_mul] at h1' h2' h3'; norm_num at h1' h2' h3'
  set c := Quadrature.gaussLobattoUnitNodes 2 1
  have hA : w 1 * (c - c ^ 2) = 1 / 6 := by linarith
  have hcA : c * (w 1 * (c - c ^ 2)) = 1 / 12 := by linear_combination h2' - h3'
  have h1 : c = 1 / 2 := by rw [hA] at hcA; linarith
  ext j; fin_cases j <;> simp [c, h0, h1, h2]
/-- Explicit Simpson weights `![1 / 6, 2 / 3, 1 / 6]` of `Quadrature.gaussLobattoUnitRule 2`. -/
theorem gaussLobattoUnitRule_two_weights :
    (Quadrature.gaussLobattoUnitRule 2).weights = ![(1 / 6 : ℝ), 2 / 3, 1 / 6] := by
  let Q : Quadrature.UnitRule 3 := ⟨Quadrature.gaussLobattoUnitNodes 2, ![1 / 6, 2 / 3, 1 / 6]⟩
  have hQ : Q.IsExactOfDegree 2 := Quadrature.UnitRule.isExactOfDegree_iff_pow.mpr fun k hk ↦ by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
      simp only [Q, gaussLobattoUnitNodes_two, Quadrature.UnitRule.eval_apply, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, smul_eq_mul,
        show (![(0 : ℝ), 1 / 2, 1] : Fin 3 → ℝ) 2 = 1 from rfl,
        show (![(1 / 6 : ℝ), 2 / 3, 1 / 6] : Fin 3 → ℝ) 2 = 1 / 6 from rfl] <;> norm_num
  exact (congrArg Quadrature.UnitRule.weights
    (Quadrature.eq_interpolatoryUnitRule_of_isExactOfDegree
      (Quadrature.injective_gaussLobattoUnitNodes 2) hQ)).symm
/-- Exact identification of `lobattoIIIAMatrix dx` with `dx • (lobattoCollocation 2).matrix`. -/
theorem lobattoIIIAMatrix_eq_smul_lobattoCollocation (dx : ℝ) :
    lobattoIIIAMatrix dx = dx • (ButcherTableau.lobattoCollocation 2).matrix := by
  have hrow0 := ButcherTableau.lobattoCollocation_matrix_zero_row 2
  have hrow2 (r : Fin 3) : (ButcherTableau.lobattoCollocation 2).matrix 2 r =
      ![(1 / 6 : ℝ), 2 / 3, 1 / 6] r := by
    rw [ButcherTableau.lobattoCollocation_def, show (2 : Fin 3) = Fin.last 2 by rfl,
      ButcherTableau.collocation_matrix_eq_weights_of_node_one
        (Quadrature.gaussLobattoUnitNodes_last (M := 2) (by decide)) r,
      ← ButcherTableau.lobattoCollocation_def,
      ButcherTableau.lobattoCollocation_weights_eq_gaussLobattoUnitRule,
      gaussLobattoUnitRule_two_weights]
  have hsum := fun (p : ℝ[X]) (hp : p.natDegree ≤ 2) ↦
    ButcherTableau.collocation_sum_matrix_mul_eval_poly
      (Quadrature.injective_gaussLobattoUnitNodes 2) hp (1 : Fin 3)
  have heq0 := hsum 1 (by simp); have heq2 := hsum (Polynomial.X ^ 2) (by simp)
  have heq1 := hsum Polynomial.X (Polynomial.natDegree_X_le.trans (by decide))
  rw [← ButcherTableau.lobattoCollocation_def, Fin.sum_univ_three] at heq0 heq1 heq2
  generalize (ButcherTableau.lobattoCollocation 2).matrix = A at hrow0 hrow2 heq0 heq1 heq2 ⊢
  simp only [gaussLobattoUnitNodes_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
    Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_pow, integral_pow,
    show (![(0 : ℝ), 1 / 2, 1] : Fin 3 → ℝ) 2 = 1 from rfl] at heq0 heq1 heq2
  norm_num at heq0 heq1 heq2; ext i j; fin_cases i <;> fin_cases j <;>
    simp [lobattoIIIAMatrix_apply, hrow0, hrow2, show A 1 0 = 5 / 24 by linarith,
      show A 1 1 = 1 / 3 by linarith, show A 1 2 = -1 / 24 by linarith]
/-- `lobattoIIIACellHalf` integrates polynomials of degree at most $2$ over $[x_j, x_{j+1/2}]$. -/
theorem lobattoIIIACellHalf_exact_of_natDegree_le_two (x₀ dx : ℝ) (uL uMid uR : ℝ) (j : ℤ)
    {p : ℝ[X]} (hp : p.natDegree ≤ 2) :
    lobattoIIIACellHalf (fun _ x ↦ p.eval x) x₀ dx uL uMid uR j =
      ∫ x in gridNode x₀ dx j..cellMidpoint x₀ dx j, p.eval x := by
  have hev (x : ℝ) : p.eval x = p.coeff 0 + p.coeff 1 * x + p.coeff 2 * x ^ 2 := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; ring
  rw [lobattoIIIACellHalf_apply]; simp_rw [hev]; rw [integral_quad]
  simp only [gridNode_apply, cellMidpoint_apply, Int.cast_add, Int.cast_one, smul_eq_mul]; ring
/-- Cubic non-exactness witness $(x - x_j)^3$ for `lobattoIIIACellHalf` when $\Delta x \ne 0$. -/
theorem lobattoIIIACellHalf_ne_integral_cubic_witness (x₀ : ℝ) {dx : ℝ} (hdx : dx ≠ 0)
    (uL uMid uR : ℝ) (j : ℤ) :
    lobattoIIIACellHalf (fun _ x ↦ ((Polynomial.X - Polynomial.C (gridNode x₀ dx j)) ^ 3).eval x)
        x₀ dx uL uMid uR j ≠
      ∫ x in gridNode x₀ dx j..cellMidpoint x₀ dx j,
        ((Polynomial.X - Polynomial.C (gridNode x₀ dx j)) ^ 3).eval x := by
  set a := gridNode x₀ dx j
  have hlhs : lobattoIIIACellHalf
      (fun _ x ↦ ((Polynomial.X - Polynomial.C a) ^ 3).eval x) x₀ dx uL uMid uR j = 0 := by
    rw [lobattoIIIACellHalf_apply]; simp only [a, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, gridNode_apply, cellMidpoint_apply, Int.cast_add,
      Int.cast_one, smul_eq_mul]; ring
  have hrhs : (∫ x in a..cellMidpoint x₀ dx j, ((Polynomial.X - Polynomial.C a) ^ 3).eval x) =
      dx ^ 4 / 64 := by
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [intervalIntegral.integral_comp_sub_right (fun y : ℝ ↦ y ^ 3) a, integral_pow]
    simp only [a, cellMidpoint_apply, gridNode_apply]; ring
  rw [hlhs, hrhs]; exact (div_ne_zero (pow_ne_zero 4 hdx) (by norm_num)).symm

/-- `scLobattoIIICellHalf` coincides with `(Quadrature.gaussLobattoUnitRule 2).evalInterval`. -/
theorem scLobattoIIICellHalf_eq_evalInterval {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : E → ℝ → E) (u : ℝ → E) (x₀ dx : ℝ) (j : ℤ) :
    scLobattoIIICellHalf S x₀ dx
        (u (gridNode x₀ dx j)) (u (cellQuarter x₀ dx j)) (u (cellMidpoint x₀ dx j)) j =
      (Quadrature.gaussLobattoUnitRule 2).evalInterval (gridNode x₀ dx j) (dx / 2)
        (fun x ↦ S (u x) x) := by
  rw [Quadrature.UnitRule.evalInterval_apply, Quadrature.gaussLobattoUnitRule_nodes,
    gaussLobattoUnitNodes_two, gaussLobattoUnitRule_two_weights, Fin.sum_univ_three,
    scLobattoIIICellHalf_apply, show (![(0 : ℝ), 1 / 2, 1] : Fin 3 → ℝ) 2 = 1 by rfl,
    show (![(1 / 6 : ℝ), 2 / 3, 1 / 6] : Fin 3 → ℝ) 2 = 1 / 6 by rfl]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, mul_zero, add_zero, mul_one,
    show gridNode x₀ dx j + dx / 2 * (1 / 2) = cellQuarter x₀ dx j by
      simp only [gridNode_apply, cellQuarter_apply]; ring,
    show gridNode x₀ dx j + dx / 2 = cellMidpoint x₀ dx j by
      simp only [gridNode_apply, cellMidpoint_apply]; ring]; module
/-- `scLobattoIIICellFull` coincides with `(Quadrature.gaussLobattoUnitRule 2).evalInterval`. -/
theorem scLobattoIIICellFull_eq_evalInterval {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : E → ℝ → E) (u : ℝ → E) (x₀ dx : ℝ) (j : ℤ) :
    scLobattoIIICellFull S x₀ dx
        (u (gridNode x₀ dx j)) (u (cellMidpoint x₀ dx j)) (u (gridNode x₀ dx (j + 1))) j =
      (Quadrature.gaussLobattoUnitRule 2).evalInterval (gridNode x₀ dx j) dx
        (fun x ↦ S (u x) x) := by
  rw [Quadrature.UnitRule.evalInterval_apply, Quadrature.gaussLobattoUnitRule_nodes,
    gaussLobattoUnitNodes_two, gaussLobattoUnitRule_two_weights, Fin.sum_univ_three,
    scLobattoIIICellFull_apply, show (![(0 : ℝ), 1 / 2, 1] : Fin 3 → ℝ) 2 = 1 by rfl,
    show (![(1 / 6 : ℝ), 2 / 3, 1 / 6] : Fin 3 → ℝ) 2 = 1 / 6 by rfl]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, mul_zero, add_zero, mul_one,
    show gridNode x₀ dx j + dx * (1 / 2) = cellMidpoint x₀ dx j by
      simp only [gridNode_apply, cellMidpoint_apply]; ring,
    show gridNode x₀ dx j + dx = gridNode x₀ dx (j + 1) by
      simp only [gridNode_apply, Int.cast_add, Int.cast_one]; ring]

/-- Cubic exactness of `scLobattoIIICellHalf` for all `p : ℝ[X]` of degree at most $3$. -/
theorem scLobattoIIICellHalf_exact_of_natDegree_le_three (x₀ dx : ℝ) (uL uQ uMid : ℝ) (j : ℤ)
    {p : ℝ[X]} (hp : p.natDegree ≤ 3) :
    scLobattoIIICellHalf (fun _ x ↦ p.eval x) x₀ dx uL uQ uMid j =
      ∫ x in gridNode x₀ dx j..cellMidpoint x₀ dx j, p.eval x := by
  rw [show scLobattoIIICellHalf (fun _ x ↦ p.eval x) x₀ dx uL uQ uMid j =
      scLobattoIIICellHalf (fun _ x ↦ p.eval x) x₀ dx 0 0 0 j by
        simp [scLobattoIIICellHalf_apply],
    scLobattoIIICellHalf_eq_evalInterval (fun _ x ↦ p.eval x) (fun _ ↦ 0),
    (Quadrature.isExactOfDegree_gaussLobattoUnitRule (M := 2) (by decide)).evalInterval_poly
      (gridNode x₀ dx j) (dx / 2) hp]
  congr 1; simp only [gridNode_apply, cellMidpoint_apply]; ring
/-- Cubic exactness of `scLobattoIIICellFull` for all `p : ℝ[X]` of degree at most $3$. -/
theorem scLobattoIIICellFull_exact_of_natDegree_le_three (x₀ dx : ℝ) (uL uMid uR : ℝ) (j : ℤ)
    {p : ℝ[X]} (hp : p.natDegree ≤ 3) :
    scLobattoIIICellFull (fun _ x ↦ p.eval x) x₀ dx uL uMid uR j =
      ∫ x in gridNode x₀ dx j..gridNode x₀ dx (j + 1), p.eval x := by
  rw [show scLobattoIIICellFull (fun _ x ↦ p.eval x) x₀ dx uL uMid uR j =
      scLobattoIIICellFull (fun _ x ↦ p.eval x) x₀ dx 0 0 0 j by
        simp [scLobattoIIICellFull_apply],
    scLobattoIIICellFull_eq_evalInterval (fun _ x ↦ p.eval x) (fun _ ↦ 0),
    (Quadrature.isExactOfDegree_gaussLobattoUnitRule (M := 2) (by decide)).evalInterval_poly
      (gridNode x₀ dx j) dx hp]
  congr 1; simp only [gridNode_apply, Int.cast_add, Int.cast_one]; ring

/-! ### 3. Taylor Truncation Analysis and Fourth-Order Consistency of Sub-Cell LobattoIII -/

section Consistency
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem norm_sub_taylor_three_le {g : ℝ → E} {a b M y δ : ℝ} (_hab : a ≤ b)
    (hg : ContDiffOn ℝ 4 g (Set.Icc a b)) (hy : y ∈ Set.Icc a b) (hδ : y - a = δ)
    (hM : ∀ z ∈ Set.Icc a b, ‖iteratedDerivWithin 4 g (Set.Icc a b) z‖ ≤ M) :
    ‖g y - (g a + δ • iteratedDerivWithin 1 g (Set.Icc a b) a +
        (δ ^ 2 / 2) • iteratedDerivWithin 2 g (Set.Icc a b) a +
        (δ ^ 3 / 6) • iteratedDerivWithin 3 g (Set.Icc a b) a)‖ ≤ M * δ ^ 4 / 6 := by
  have h := taylor_mean_remainder_bound hg hy hM
  rw [taylor_within_apply, hδ, show (Nat.factorial 3 : ℝ) = 6 by norm_num] at h
  refine (le_of_eq (congrArg norm (congrArg (g y - ·) ?_))).trans h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, Nat.cast_one, inv_one, pow_zero, mul_one, pow_one, one_mul,
    iteratedDerivWithin_zero]; module
private theorem iteratedDerivWithin_subset_Icc {a₀ b₀ a₁ b₁ : ℝ} {n k : ℕ} {g : ℝ → E}
    (ha : a₀ ≤ a₁) (hab₁ : a₁ < b₁) (hb : b₁ ≤ b₀)
    (hg : ContDiffOn ℝ n g (Set.Icc a₀ b₀)) (hk : k ≤ n) {y : ℝ} (hy : y ∈ Set.Icc a₁ b₁) :
    iteratedDerivWithin k g (Set.Icc a₁ b₁) y = iteratedDerivWithin k g (Set.Icc a₀ b₀) y := by
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_subset (Set.Icc_subset_Icc ha hb) (uniqueDiffOn_Icc hab₁)
      (uniqueDiffOn_Icc (lt_of_le_of_lt ha (lt_of_lt_of_le hab₁ hb)))
      (hg.of_le (by exact_mod_cast hk)) hy]
private theorem gridCell_bounds {a b : ℝ} {N k : ℕ} (hab : a < b) (hN : 1 ≤ N) (hk : k < N) :
    let dx := (b - a) / (N : ℝ)
    0 < dx ∧ a ≤ gridNode a dx (k : ℤ) ∧
      gridNode a dx (k : ℤ) < gridNode a dx ((k : ℤ) + 1) ∧ gridNode a dx ((k : ℤ) + 1) ≤ b := by
  intro dx
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hdx : 0 < dx := div_pos (sub_pos.mpr hab) hN0
  have hk1 : (k : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hk
  simp only [gridNode_apply, Int.cast_add, Int.cast_natCast, Int.cast_one]
  exact ⟨hdx, by linarith [mul_nonneg (Nat.cast_nonneg k) hdx.le], by linarith,
    by linarith [mul_le_mul_of_nonneg_right hk1 hdx.le, mul_div_cancel₀ (b - a) hN0.ne']⟩
private theorem exists_deriv_bound {n m : ℕ} {a b : ℝ} {g : ℝ → E} (hab : a < b)
    (hg : ContDiffOn ℝ n g (Set.Icc a b)) (hm : m ≤ n) :
    ∃ M > (0 : ℝ), ∀ y ∈ Set.Icc a b, ‖iteratedDerivWithin m g (Set.Icc a b) y‖ ≤ M := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuousOn_iteratedDerivWithin (by exact_mod_cast hm) (uniqueDiffOn_Icc hab))
  exact ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun y hy ↦ (hB y hy).trans (le_max_left _ _)⟩

/-- **Quarter-point quadratic interpolation asymptotic Taylor error** on $[x_j, x_{j+1}]$. -/
theorem norm_quarter_interp_taylor_error_le {u : ℝ → E} {x₀ dx M₄ : ℝ} {j : ℤ} (hdx : 0 < dx)
    (hu : ContDiffOn ℝ 4 u (Set.Icc (gridNode x₀ dx j) (gridNode x₀ dx (j + 1))))
    (hM₄ : ∀ y ∈ Set.Icc (gridNode x₀ dx j) (gridNode x₀ dx (j + 1)),
      ‖iteratedDerivWithin 4 u (Set.Icc (gridNode x₀ dx j) (gridNode x₀ dx (j + 1))) y‖ ≤ M₄) :
    ‖((3 / 8 : ℝ) • u (gridNode x₀ dx j) + (3 / 4 : ℝ) • u (cellMidpoint x₀ dx j) -
          (1 / 8 : ℝ) • u (gridNode x₀ dx (j + 1))) - u (cellQuarter x₀ dx j) +
        (dx ^ 3 / 128) • iteratedDerivWithin 3 u
          (Set.Icc (gridNode x₀ dx j) (gridNode x₀ dx (j + 1))) (gridNode x₀ dx j)‖ ≤
      (15 / 512 : ℝ) * M₄ * dx ^ 4 := by
  set a := gridNode x₀ dx j; set b := gridNode x₀ dx (j + 1); set I := Set.Icc a b
  have hsb : b - a = dx := by simp only [a, b, gridNode_apply, Int.cast_add, Int.cast_one]; ring
  have hsm : cellMidpoint x₀ dx j - a = dx / 2 := by
    simp only [a, gridNode_apply, cellMidpoint_apply]; ring
  have hsq : cellQuarter x₀ dx j - a = dx / 4 := by
    simp only [a, gridNode_apply, cellQuarter_apply]; ring
  set P := fun δ : ℝ ↦ u a + δ • iteratedDerivWithin 1 u I a +
    (δ ^ 2 / 2) • iteratedDerivWithin 2 u I a + (δ ^ 3 / 6) • iteratedDerivWithin 3 u I a
  set rm := u (cellMidpoint x₀ dx j) - P (dx / 2)
  set rq := u (cellQuarter x₀ dx j) - P (dx / 4); set rb := u b - P dx
  have hrm := norm_sub_taylor_three_le (by linarith) hu ⟨by linarith, by linarith⟩ hsm hM₄
  have hrq := norm_sub_taylor_three_le (by linarith) hu ⟨by linarith, by linarith⟩ hsq hM₄
  have hrb := norm_sub_taylor_three_le (by linarith) hu ⟨by linarith, le_rfl⟩ hsb hM₄
  rw [show ((3 / 8 : ℝ) • u a + (3 / 4 : ℝ) • u (cellMidpoint x₀ dx j) - (1 / 8 : ℝ) • u b) -
      u (cellQuarter x₀ dx j) + (dx ^ 3 / 128) • iteratedDerivWithin 3 u I a =
      (3 / 4 : ℝ) • rm - (1 / 8 : ℝ) • rb - rq by simp only [rm, rq, rb, P]; module]
  refine ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans ?_
  simp only [norm_smul, Real.norm_eq_abs]; norm_num
  linarith [show (3 / 4 : ℝ) * (M₄ * (dx / 2) ^ 4 / 6) + (1 / 8 : ℝ) * (M₄ * dx ^ 4 / 6) +
    M₄ * (dx / 4) ^ 4 / 6 = (15 / 512 : ℝ) * M₄ * dx ^ 4 by ring]
/-- **Third-order quarter-point interpolation error bound** on $[x_j, x_{j+1}]$. -/
theorem norm_quarter_interp_sub_le {u : ℝ → E} {x₀ dx M₃ M₄ : ℝ} {j : ℤ} (hdx : 0 < dx)
    (hu : ContDiffOn ℝ 4 u (Set.Icc (gridNode x₀ dx j) (gridNode x₀ dx (j + 1))))
    (hM₃ : ‖iteratedDerivWithin 3 u (Set.Icc (gridNode x₀ dx j) (gridNode x₀ dx (j + 1)))
      (gridNode x₀ dx j)‖ ≤ M₃)
    (hM₄ : ∀ y ∈ Set.Icc (gridNode x₀ dx j) (gridNode x₀ dx (j + 1)),
      ‖iteratedDerivWithin 4 u (Set.Icc (gridNode x₀ dx j) (gridNode x₀ dx (j + 1))) y‖ ≤ M₄) :
    ‖((3 / 8 : ℝ) • u (gridNode x₀ dx j) + (3 / 4 : ℝ) • u (cellMidpoint x₀ dx j) -
          (1 / 8 : ℝ) • u (gridNode x₀ dx (j + 1))) - u (cellQuarter x₀ dx j)‖ ≤
      (M₃ / 128) * dx ^ 3 + (15 / 512 : ℝ) * M₄ * dx ^ 4 := by
  set err := ((3 / 8 : ℝ) • u (gridNode x₀ dx j) + (3 / 4 : ℝ) • u (cellMidpoint x₀ dx j) -
    (1 / 8 : ℝ) • u (gridNode x₀ dx (j + 1))) - u (cellQuarter x₀ dx j)
  set lead := (dx ^ 3 / 128) • iteratedDerivWithin 3 u
    (Set.Icc (gridNode x₀ dx j) (gridNode x₀ dx (j + 1))) (gridNode x₀ dx j)
  have hlead : ‖lead‖ ≤ (M₃ / 128) * dx ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hM₃ (by positivity : (0 : ℝ) ≤ dx ^ 3 / 128)]
  exact (le_of_eq (congrArg norm (add_sub_cancel_right err lead).symm)).trans
    ((norm_sub_le _ _).trans (by linarith [norm_quarter_interp_taylor_error_le hdx hu hM₄]))

/-- **Local fifth-order full-cell Simpson consistency defect**: bounded by
$\frac{11}{144} M_5 \Delta x^5$. -/
theorem norm_scLobattoIIICellFull_defect_le {F u : ℝ → E} {S : E → ℝ → E} {x₀ dx M₅ : ℝ} {j : ℤ}
    (hdx : 0 < dx) (hF : ContDiffOn ℝ 5 F (Set.Icc (gridNode x₀ dx j) (gridNode x₀ dx (j + 1))))
    (hODE : ∀ x ∈ Set.Icc (gridNode x₀ dx j) (gridNode x₀ dx (j + 1)),
      derivWithin F (Set.Icc (gridNode x₀ dx j) (gridNode x₀ dx (j + 1))) x = S (u x) x)
    (hM₅ : ∀ y ∈ Set.Icc (gridNode x₀ dx j) (gridNode x₀ dx (j + 1)),
      ‖iteratedDerivWithin 5 F (Set.Icc (gridNode x₀ dx j) (gridNode x₀ dx (j + 1))) y‖ ≤ M₅) :
    ‖F (gridNode x₀ dx (j + 1)) - F (gridNode x₀ dx j) - scLobattoIIICellFull S x₀ dx
        (u (gridNode x₀ dx j)) (u (cellMidpoint x₀ dx j)) (u (gridNode x₀ dx (j + 1))) j‖ ≤
      (11 / 144 : ℝ) * M₅ * dx ^ 5 := by
  set a := gridNode x₀ dx j; set b := gridNode x₀ dx (j + 1); set I := Set.Icc a b
  have hsm : cellMidpoint x₀ dx j - a = dx / 2 := by
    simp only [a, gridNode_apply, cellMidpoint_apply]; ring
  have hsb : b - a = dx := by simp only [a, b, gridNode_apply, Int.cast_add, Int.cast_one]; ring
  have hab_lt : a < b := by linarith
  have hm_mem : cellMidpoint x₀ dx j ∈ I := ⟨by linarith, by linarith⟩
  set G := derivWithin F I
  have hG_cd : ContDiffOn ℝ 4 G I := hF.derivWithin (uniqueDiffOn_Icc hab_lt) (by norm_cast)
  have hG_M₅ : ∀ y ∈ I, ‖iteratedDerivWithin 4 G I y‖ ≤ M₅ := fun y hy ↦ by
    rw [← iteratedDerivWithin_succ']; exact hM₅ y hy
  set PG := fun δ : ℝ ↦ G a + δ • iteratedDerivWithin 1 G I a +
    (δ ^ 2 / 2) • iteratedDerivWithin 2 G I a + (δ ^ 3 / 6) • iteratedDerivWithin 3 G I a
  set rF := F b - taylorWithinEval F 4 I a b
  set rGm := G (cellMidpoint x₀ dx j) - PG (dx / 2); set rGb := G b - PG dx
  have hrF : ‖rF‖ ≤ M₅ * dx ^ 5 / 24 := by
    simpa only [hsb, show (Nat.factorial 4 : ℝ) = 24 by norm_num] using
      taylor_mean_remainder_bound hF ⟨hab_lt.le, le_rfl⟩ hM₅
  have hrGm := norm_sub_taylor_three_le hab_lt.le hG_cd hm_mem hsm hG_M₅
  have hrGb := norm_sub_taylor_three_le hab_lt.le hG_cd ⟨hab_lt.le, le_rfl⟩ hsb hG_M₅
  have hTF : taylorWithinEval F 4 I a b = F a + dx • G a +
      (dx ^ 2 / 2) • iteratedDerivWithin 1 G I a + (dx ^ 3 / 6) • iteratedDerivWithin 2 G I a +
      (dx ^ 4 / 24) • iteratedDerivWithin 3 G I a := by
    rw [taylor_within_apply, hsb]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, Nat.cast_one, inv_one, pow_zero, mul_one, pow_one, one_mul,
      iteratedDerivWithin_zero, iteratedDerivWithin_succ', G]; module
  rw [show F b - F a - scLobattoIIICellFull S x₀ dx (u a) (u (cellMidpoint x₀ dx j)) (u b) j =
      rF - dx • ((2 / 3 : ℝ) • rGm + (1 / 6 : ℝ) • rGb) by
    rw [scLobattoIIICellFull_apply, ← hODE a ⟨le_rfl, hab_lt.le⟩, ← hODE _ hm_mem,
      ← hODE b ⟨hab_lt.le, le_rfl⟩]; simp only [rF, rGm, rGb, PG, hTF]; module]
  refine ((norm_sub_le _ _).trans (add_le_add le_rfl ?_)).trans
    ((by gcongr : ‖rF‖ + dx * ((2 / 3 : ℝ) * ‖rGm‖ + (1 / 6 : ℝ) * ‖rGb‖) ≤
      M₅ * dx ^ 5 / 24 + dx * ((2 / 3 : ℝ) * (M₅ * (dx / 2) ^ 4 / 6) +
        (1 / 6 : ℝ) * (M₅ * dx ^ 4 / 6))).trans_eq (by ring))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hdx]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hdx.le
  simp only [norm_smul, Real.norm_eq_abs]; norm_num
private theorem full_defect_of_sub {F u : ℝ → E} {S : E → ℝ → E} {a b x₀ dx M₅ : ℝ} {j : ℤ}
    (hdx : 0 < dx) (ha : a ≤ gridNode x₀ dx j) (hb : gridNode x₀ dx (j + 1) ≤ b)
    (hF : ContDiffOn ℝ 5 F (Set.Icc a b)) (hODE : ∀ x ∈ Set.Icc a b, HasDerivAt F (S (u x) x) x)
    (hM₅ : ∀ y ∈ Set.Icc a b, ‖iteratedDerivWithin 5 F (Set.Icc a b) y‖ ≤ M₅) :
    ‖F (gridNode x₀ dx (j + 1)) - F (gridNode x₀ dx j) - scLobattoIIICellFull S x₀ dx
        (u (gridNode x₀ dx j)) (u (cellMidpoint x₀ dx j)) (u (gridNode x₀ dx (j + 1))) j‖ ≤
      (11 / 144 : ℝ) * M₅ * dx ^ 5 := by
  have hab_j : gridNode x₀ dx j < gridNode x₀ dx (j + 1) := by
    simp only [gridNode_apply, Int.cast_add, Int.cast_one]; linarith
  have hsub := Set.Icc_subset_Icc ha hb
  exact norm_scLobattoIIICellFull_defect_le hdx (hF.mono hsub)
    (fun x hx ↦ (hODE x (hsub hx)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab_j x hx))
    fun y hy ↦ (iteratedDerivWithin_subset_Icc ha hab_j hb hF le_rfl hy).symm ▸ hM₅ y (hsub hy)
/-- **Global $N$-cell cumulative Simpson consistency bound** on $[a, b]$. -/
theorem sum_norm_scLobattoIIICellFull_defect_le {F u : ℝ → E} {S : E → ℝ → E} {a b M₅ : ℝ}
    {N : ℕ} (hab : a < b) (hN : 1 ≤ N) (hF : ContDiffOn ℝ 5 F (Set.Icc a b))
    (hODE : ∀ x ∈ Set.Icc a b, HasDerivAt F (S (u x) x) x)
    (hM₅ : ∀ y ∈ Set.Icc a b, ‖iteratedDerivWithin 5 F (Set.Icc a b) y‖ ≤ M₅) :
    let dx := (b - a) / (N : ℝ)
    (∑ k ∈ Finset.range N, ‖F (gridNode a dx ((k : ℤ) + 1)) - F (gridNode a dx (k : ℤ)) -
        scLobattoIIICellFull S a dx (u (gridNode a dx (k : ℤ))) (u (cellMidpoint a dx (k : ℤ)))
          (u (gridNode a dx ((k : ℤ) + 1))) (k : ℤ)‖) ≤
      (11 / 144 : ℝ) * M₅ * (b - a) * ((b - a) / (N : ℝ)) ^ 4 := by
  intro dx
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hN)
  calc _ ≤ ∑ _ ∈ Finset.range N, (11 / 144 : ℝ) * M₅ * dx ^ 5 := Finset.sum_le_sum fun k hk ↦ by
        obtain ⟨hdx, ha_k, _, hb_k⟩ := gridCell_bounds hab hN (Finset.mem_range.mp hk)
        exact full_defect_of_sub hdx ha_k hb_k hF hODE hM₅
    _ = (11 / 144 : ℝ) * M₅ * ((N : ℝ) * dx) * dx ^ 4 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ = (11 / 144 : ℝ) * M₅ * (b - a) * dx ^ 4 := by rw [mul_div_cancel₀ (b - a) hN_ne]

/-- **Local fourth-order half-cell sub-cell LobattoIII consistency defect**. -/
theorem norm_scLobattoIIICellHalf_defect_le {f : E → E} {S : E → ℝ → E} {u : ℝ → E}
    {a b x₀ dx L_S M₃ M₄ M₅ : ℝ} {j : ℤ}
    (hdx : 0 < dx) (ha : a ≤ gridNode x₀ dx j) (hb : gridNode x₀ dx (j + 1) ≤ b) (hL_S : 0 ≤ L_S)
    (hu : ContDiffOn ℝ 4 u (Set.Icc a b)) (hfu : ContDiffOn ℝ 5 (f ∘ u) (Set.Icc a b))
    (hODE : ∀ x ∈ Set.Icc a b, HasDerivAt (f ∘ u) (S (u x) x) x)
    (hLip : ∀ v w x, x ∈ Set.Icc a b → ‖S v x - S w x‖ ≤ L_S * ‖v - w‖)
    (hM₃ : ∀ y ∈ Set.Icc a b, ‖iteratedDerivWithin 3 u (Set.Icc a b) y‖ ≤ M₃)
    (hM₄ : ∀ y ∈ Set.Icc a b, ‖iteratedDerivWithin 4 u (Set.Icc a b) y‖ ≤ M₄)
    (hM₅ : ∀ y ∈ Set.Icc a b, ‖iteratedDerivWithin 5 (f ∘ u) (Set.Icc a b) y‖ ≤ M₅) :
    let uQ := (3 / 8 : ℝ) • u (gridNode x₀ dx j) + (3 / 4 : ℝ) • u (cellMidpoint x₀ dx j) -
      (1 / 8 : ℝ) • u (gridNode x₀ dx (j + 1))
    ‖f (u (cellMidpoint x₀ dx j)) - f (u (gridNode x₀ dx j)) -
        scLobattoIIICellHalf S x₀ dx (u (gridNode x₀ dx j)) uQ (u (cellMidpoint x₀ dx j)) j‖ ≤
      (L_S * M₃ / 384 + ((5 / 512 : ℝ) * L_S * M₄ + (11 / 4608 : ℝ) * M₅) * (b - a)) *
        dx ^ 4 := by
  intro uQ; set xL := gridNode x₀ dx j; set xM := cellMidpoint x₀ dx j
  set xQ := cellQuarter x₀ dx j; set xR := gridNode x₀ dx (j + 1)
  have hxR_eq : xR = xL + dx := by
    simp only [xL, xR, gridNode_apply, Int.cast_add, Int.cast_one]; ring
  have hcell_lt : xL < xR := by linarith
  have hsub_cell := Set.Icc_subset_Icc ha hb
  have hM₄_nn : 0 ≤ M₄ := (norm_nonneg _).trans (hM₄ xL (hsub_cell ⟨le_rfl, hcell_lt.le⟩))
  have hM₅_nn : 0 ≤ M₅ := (norm_nonneg _).trans (hM₅ xL (hsub_cell ⟨le_rfl, hcell_lt.le⟩))
  have hhalf_simpson :
      ‖f (u xM) - f (u xL) - scLobattoIIICellHalf S x₀ dx (u xL) (u xQ) (u xM) j‖ ≤
        (11 / 144 : ℝ) * M₅ * (dx / 2) ^ 5 := by
    have hg0 : gridNode xL (dx / 2) 0 = xL := by simp [gridNode_apply]
    have hgm : cellMidpoint xL (dx / 2) 0 = xQ := by
      simp only [xL, xQ, gridNode_apply, cellQuarter_apply, cellMidpoint_apply, Int.cast_zero]
      ring
    have hg1 : gridNode xL (dx / 2) (0 + 1) = xM := by
      simp only [xL, xM, gridNode_apply, cellMidpoint_apply, zero_add, Int.cast_one]; ring
    refine (le_of_eq (congrArg norm ?_)).trans (full_defect_of_sub (F := f ∘ u) (x₀ := xL)
      (dx := dx / 2) (j := 0) (by linarith) (hg0.symm ▸ ha)
      (by rw [hg1]; simp only [xM, xR, gridNode_apply, cellMidpoint_apply, Int.cast_add,
        Int.cast_one] at hb ⊢; linarith) hfu hODE hM₅)
    simp only [Function.comp_apply, scLobattoIIICellHalf_apply, scLobattoIIICellFull_apply,
      hg0, hgm, hg1]; module
  have huQ_err : ‖uQ - u xQ‖ ≤ (M₃ / 128) * dx ^ 3 + (15 / 512 : ℝ) * M₄ * dx ^ 4 :=
    norm_quarter_interp_sub_le hdx (hu.mono hsub_cell)
      ((iteratedDerivWithin_subset_Icc ha hcell_lt hb hu (by decide : 3 ≤ 4)
        ⟨le_rfl, hcell_lt.le⟩).symm ▸ hM₃ xL (hsub_cell ⟨le_rfl, hcell_lt.le⟩))
      fun y hy ↦ (iteratedDerivWithin_subset_Icc ha hcell_lt hb hu le_rfl hy).symm ▸
        hM₄ y (hsub_cell hy)
  have hpert : ‖(dx / 3 : ℝ) • (S (u xQ) xQ - S uQ xQ)‖ ≤
      (L_S * M₃ / 384) * dx ^ 4 + (5 / 512 : ℝ) * L_S * M₄ * dx ^ 5 := by
    have hxQ_mem : xQ ∈ Set.Icc a b := hsub_cell ⟨by
      simp only [xL, xQ, gridNode_apply, cellQuarter_apply]; linarith, by
      simp only [xQ, xR, gridNode_apply, cellQuarter_apply, Int.cast_add, Int.cast_one]; linarith⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hLipQ := hLip (u xQ) uQ xQ hxQ_mem; rw [norm_sub_rev (u xQ)] at hLipQ
    exact (mul_le_mul_of_nonneg_left
      (hLipQ.trans (mul_le_mul_of_nonneg_left huQ_err hL_S)) (by positivity)).trans_eq (by ring)
  have hdx5_le : ((5 / 512 : ℝ) * L_S * M₄ + (11 / 4608 : ℝ) * M₅) * dx ^ 5 ≤
      ((5 / 512 : ℝ) * L_S * M₄ + (11 / 4608 : ℝ) * M₅) * (b - a) * dx ^ 4 := by
    rw [show dx ^ 5 = dx * dx ^ 4 by ring, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)
  rw [show f (u xM) - f (u xL) - scLobattoIIICellHalf S x₀ dx (u xL) uQ (u xM) j =
      (f (u xM) - f (u xL) - scLobattoIIICellHalf S x₀ dx (u xL) (u xQ) (u xM) j) +
        (dx / 3 : ℝ) • (S (u xQ) xQ - S uQ xQ) by simp only [scLobattoIIICellHalf_apply]; module]
  exact (norm_add_le _ _).trans (by linarith [hhalf_simpson, hpert, hdx5_le])
/-- **Fourth-order consistency of the sub-cell LobattoIII collocation method**: packages the
$\mathcal{O}(\Delta x^4)$ half-cell defect together with the local $\mathcal{O}(\Delta x^5)$ and
cumulative $N$-cell $\mathcal{O}(\Delta x^4)$ full-cell defects on $[a, b]$. -/
theorem scLobattoIII_fourth_order_consistency {f : E → E} {S : E → ℝ → E} {u : ℝ → E}
    {a b L_S : ℝ} (hab : a < b) (hu : ContDiffOn ℝ 5 u (Set.Icc a b))
    (hfu : ContDiffOn ℝ 5 (f ∘ u) (Set.Icc a b))
    (hODE : ∀ x ∈ Set.Icc a b, HasDerivAt (f ∘ u) (S (u x) x) x)
    (hLip : ∀ v w x, x ∈ Set.Icc a b → ‖S v x - S w x‖ ≤ L_S * ‖v - w‖) :
    ∃ C_half > 0, ∃ C_full > 0, ∀ N : ℕ, 1 ≤ N →
      let dx := (b - a) / (N : ℝ)
      (∀ k < N, let j : ℤ := k
        let uQ := (3 / 8 : ℝ) • u (gridNode a dx j) + (3 / 4 : ℝ) • u (cellMidpoint a dx j) -
          (1 / 8 : ℝ) • u (gridNode a dx (j + 1))
        ‖f (u (cellMidpoint a dx j)) - f (u (gridNode a dx j)) - scLobattoIIICellHalf S a dx
            (u (gridNode a dx j)) uQ (u (cellMidpoint a dx j)) j‖ ≤ C_half * dx ^ 4) ∧
      (∀ k < N, let j : ℤ := k
        ‖f (u (gridNode a dx (j + 1))) - f (u (gridNode a dx j)) - scLobattoIIICellFull S a dx
            (u (gridNode a dx j)) (u (cellMidpoint a dx j)) (u (gridNode a dx (j + 1))) j‖ ≤
          C_full * dx ^ 5) ∧
      (∑ k ∈ Finset.range N,
        ‖f (u (gridNode a dx ((k : ℤ) + 1))) - f (u (gridNode a dx (k : ℤ))) -
          scLobattoIIICellFull S a dx (u (gridNode a dx (k : ℤ))) (u (cellMidpoint a dx (k : ℤ)))
            (u (gridNode a dx ((k : ℤ) + 1))) (k : ℤ)‖ ≤ C_full * (b - a) * dx ^ 4) := by
  obtain ⟨M₃, hM₃0, hM₃⟩ := exists_deriv_bound (m := 3) hab hu (by decide)
  obtain ⟨M₄, hM₄0, hM₄⟩ := exists_deriv_bound (m := 4) hab hu (by decide)
  obtain ⟨M₅, hM₅0, hM₅⟩ := exists_deriv_bound (m := 5) hab hfu le_rfl
  set L' := max L_S 0; have hL' : 0 ≤ L' := le_max_right _ _
  have hba : 0 < b - a := sub_pos.mpr hab
  have hLip' : ∀ v w x, x ∈ Set.Icc a b → ‖S v x - S w x‖ ≤ L' * ‖v - w‖ := fun v w x hx ↦
    (hLip v w x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  refine ⟨L' * M₃ / 384 + ((5 / 512 : ℝ) * L' * M₄ + (11 / 4608 : ℝ) * M₅) * (b - a),
    by positivity, (11 / 144 : ℝ) * M₅, by positivity, fun N hN ↦ ⟨?_, ?_, ?_⟩⟩
  · intro k hk; obtain ⟨hdx, ha_k, _, hb_k⟩ := gridCell_bounds hab hN hk
    exact norm_scLobattoIIICellHalf_defect_le hdx ha_k hb_k hL' (hu.of_le (by norm_cast)) hfu
      hODE hLip' hM₃ hM₄ hM₅
  · intro k hk; obtain ⟨hdx, ha_k, _, hb_k⟩ := gridCell_bounds hab hN hk
    simpa only [Function.comp_apply, mul_assoc] using
      full_defect_of_sub (F := f ∘ u) hdx ha_k hb_k hfu hODE hM₅
  · simpa only [Function.comp_apply, mul_assoc] using
      sum_norm_scLobattoIIICellFull_defect_le (F := f ∘ u) hab hN hfu hODE hM₅
end Consistency
/-- **Intended-domain Saint–Venant non-vacuity witness**: positive-depth lake-at-rest state
$\mathbf{u}(x) = (2 - x / 2,\; 0)^\top$ over sloping topography $B(x) = x / 2$ on $[0, 1]$. -/
theorem sv_lake_at_rest_scLobattoIII_consistency :
    let u : ℝ → Fin 2 → ℝ := fun x ↦ ![2 - x / 2, 0]; let dB : ℝ → ℝ := fun _ ↦ 1 / 2
    (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < u x 0) ∧ ∃ C > 0, ∀ N : ℕ, 1 ≤ N → ∀ k < N,
      let dx := (1 : ℝ) / (N : ℝ); let j : ℤ := k
      let uQ := (3 / 8 : ℝ) • u (gridNode 0 dx j) + (3 / 4 : ℝ) • u (cellMidpoint 0 dx j) -
        (1 / 8 : ℝ) • u (gridNode 0 dx (j + 1))
      ‖svFlux 1 (u (cellMidpoint 0 dx j)) - svFlux 1 (u (gridNode 0 dx j)) - scLobattoIIICellHalf
          (svSource 1 0 dB) 0 dx (u (gridNode 0 dx j)) uQ (u (cellMidpoint 0 dx j)) j‖ ≤
        C * dx ^ 4 := by
  intro u dB
  have hfu : svFlux 1 ∘ u = fun x : ℝ ↦ ![(0 : ℝ), (1 / 2 : ℝ) * (2 - x / 2) ^ 2] := by
    ext x i; fin_cases i <;> simp [u, svFlux_zero, svFlux_one]
  have hu_cd : ContDiffOn ℝ 5 u (Set.Icc 0 1) := contDiffOn_pi.mpr fun i ↦ by
    fin_cases i <;> simp only [u, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> fun_prop
  have hfu_cd : ContDiffOn ℝ 5 (svFlux 1 ∘ u) (Set.Icc 0 1) := hfu ▸ contDiffOn_pi.mpr fun i ↦ by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> fun_prop
  have hODE : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (svFlux 1 ∘ u) (svSource 1 0 dB (u x) x) x :=
    fun x _ ↦ hfu ▸ hasDerivAt_pi.mpr fun i ↦ by
      fin_cases i
      · simpa [Fin.zero_eta, svSource_zero] using hasDerivAt_const x (0 : ℝ)
      · exact ((((hasDerivAt_const x (2 : ℝ)).sub ((hasDerivAt_id x).div_const 2)).pow
          2).const_mul (1 / 2 : ℝ)).congr_deriv
          (by simp only [Fin.mk_one, svSource_one, manningFriction_apply, u, dB]; norm_num; ring)
  have hLip : ∀ v w : Fin 2 → ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ‖svSource 1 0 dB v x - svSource 1 0 dB w x‖ ≤ (1 / 2 : ℝ) * ‖v - w‖ := fun v w x _ ↦
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
      fin_cases i
      · simp [svSource_zero, norm_nonneg]
      · have h0 (z : Fin 2 → ℝ) : manningFriction 1 0 z = 0 := by
          rw [manningFriction_apply]; split_ifs <;> norm_num
        simp only [Fin.mk_one, Pi.sub_apply, svSource_one, h0, sub_zero, dB, Real.norm_eq_abs,
          show -1 * v 0 * (1 / 2) - -1 * w 0 * (1 / 2) = -(1 / 2 : ℝ) * (v 0 - w 0) by ring,
          abs_mul, show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (v - w) 0) (by norm_num)
  obtain ⟨Ch, hCh, _, _, hmain⟩ :=
    scLobattoIII_fourth_order_consistency (L_S := 1 / 2) zero_lt_one hu_cd hfu_cd hODE hLip
  exact ⟨fun x hx ↦ by simp only [u, Matrix.cons_val_zero]; linarith [hx.1, hx.2],
    Ch, hCh, fun N hN k hk ↦ by simpa [sub_zero] using (hmain N hN).1 k hk⟩

end Papers.arxiv_2510_26862
