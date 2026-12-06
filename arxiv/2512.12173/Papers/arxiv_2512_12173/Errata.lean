module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Khare, Avadh Saxena, "Linear
   Superposition of Quadratic Functions in a Fifth Order KdV-Type Equation", arXiv:2512.12173
   (v1), https://arxiv.org/abs/2512.12173v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12173.SingleSolutions
public import Papers.arxiv_2512_12173.PTNegativeSuperpositions

/-!
# Source Discrepancy Counterexamples (arXiv:2512.12173v1)

Constructs concrete counterexamples demonstrating the exact typographical discrepancies in
Eqs. (3), (12), (14), (26), and (36) of Avinash Khare and Avadh Saxena, "Linear Superposition
of Quadratic Functions in a Fifth Order KdV-Type Equation" (`arXiv:2512.12173v1`).

## Main declarations

- `Papers.arxiv_2512_12173.paperPrintedODEOperator`: printed Eq. (3) operator
  $-v U_y + \alpha U^2 U_y + \beta \eta^2 U_{yyy} + \gamma U_{yyyyy}$ omitting $\eta^4$.
- `Papers.arxiv_2512_12173.counterexample_eq3_missing_eta_pow_four`: Solution IV with $\eta = 2$
  solves the exact PDE-derived ODE (`IsTravellingWaveODESol`) and PDE (`IsFifthOrderKdVSol`),
  yet fails `paperPrintedODEOperator` at $y = 0$.
- `Papers.arxiv_2512_12173.counterexample_eq12_missing_gamma_eta_pow_four`: Solution IV with
  printed $\beta \eta^2 = 10(2m - 1)$ (omitting $\gamma \eta^4$) fails `IsTravellingWaveODESol`
  at $y = 0$ for $\eta = 2$.
- `Papers.arxiv_2512_12173.counterexample_eq14_velocity_m_sq`: Solution V with printed
  $v = [11 - 64(1 - m)]\gamma\eta^4$ (with $11$ instead of $11 m^2$) fails
  `IsTravellingWaveODESol` at $y = 0$ even when $\gamma = \eta = 1$.
- `Papers.arxiv_2512_12173.counterexample_eq26_velocity_sign`: Solution XI with printed
  $v = -[4 - 11 m(1 - m)]\gamma\eta^4$ fails `IsTravellingWaveODESol` at $y = 0$.
- `Papers.arxiv_2512_12173.counterexample_eq36_velocity_sign`: Solution XVI with printed
  $v = -[4 - 11 m(1 - m)]\gamma\eta^4$ fails `IsTravellingWaveODESol` at $y = 0$.
- `Papers.arxiv_2512_12173.counterexample_solII_velocity_sign`: Solution II at $k = 1/4$
  ($m = 1/16$) solves the ODE/PDE with $\alpha, \beta < 0 < \gamma$, yet $v > 0$, refuting the
  prose sign remark (`quadsup3.tex:155-156`) for small $m$.
- `Papers.arxiv_2512_12173.counterexample_solV_velocity_sign`: Solution V at $k = 7/8$
  ($m = 49/64 > 1/2$) solves the ODE/PDE with $\alpha, \beta, \gamma > 0$, yet $v < 0$, refuting
  the prose sign remark (`quadsup3.tex:195-196`) for $m \le (24\sqrt{3} - 32)/11$.

## Source correspondence

- `quadsup3.tex`, Eqs. (3), (12), (14), (26), and (36), and Section 2 sign remarks
  (`quadsup3.tex:155-156`, `quadsup3.tex:195-196`).
-/

public section

namespace Papers.arxiv_2512_12173

/-- The printed Eq. (3) left-hand side $-v U_y + \alpha U^2 U_y + \beta \eta^2 U_{yyy} +
\gamma U_{yyyyy}$, omitting the $\eta^4$ factor on the fifth-order derivative term. -/
@[expose] noncomputable def paperPrintedODEOperator
    (α β γ : ℂ) (η v : ℝ) (U : ℝ → ℂ) (y : ℝ) : ℂ :=
  -(v : ℂ) * iteratedDeriv 1 U y +
    α * U y ^ 2 * iteratedDeriv 1 U y +
    β * ((η : ℂ) ^ 2) * iteratedDeriv 3 U y +
    γ * iteratedDeriv 5 U y

lemma paperPrintedODEOperator_def (α β γ : ℂ) (η v : ℝ) (U : ℝ → ℂ) (y : ℝ) :
    paperPrintedODEOperator α β γ η v U y =
      -(v : ℂ) * iteratedDeriv 1 U y +
        α * U y ^ 2 * iteratedDeriv 1 U y +
        β * ((η : ℂ) ^ 2) * iteratedDeriv 3 U y +
        γ * iteratedDeriv 5 U y :=
  rfl

private lemma solutionIV_derivs_zero (A k : ℝ) (hk : k ^ 2 < 1) :
    solutionIV A k 0 = 0 ∧
      iteratedDeriv 1 (solutionIV A k) 0 = ((A * k : ℝ) : ℂ) ∧
      iteratedDeriv 3 (solutionIV A k) 0 =
        ((A * k * (-(4 * k ^ 2 + 1)) : ℝ) : ℂ) ∧
      iteratedDeriv 5 (solutionIV A k) 0 =
        ((A * k * (16 * k ^ 4 + 44 * k ^ 2 + 1) : ℝ) : ℂ) := by
  have hs0 : TauCeti.Real.jacobiSn k 0 = 0 := TauCeti.Real.jacobiSn_zero k
  have hc0 : TauCeti.Real.jacobiCn k 0 = 1 := TauCeti.Real.jacobiCn_zero k
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hs0]
  · rw [solutionIV_eq_quadCombination,
      iteratedDeriv_quadCombination (isEllipticTriple_jacobi hk) _ _ _ _ (by decide : 1 ≤ 5) 0]
    rcases iteratedDeriv_quadSD (isEllipticTriple_jacobi hk) 0 with ⟨hd1, _, _⟩
    simp [hd1, hs0, hc0]
  · rw [solutionIV_eq_quadCombination,
      iteratedDeriv_quadCombination (isEllipticTriple_jacobi hk) _ _ _ _ (by decide : 3 ≤ 5) 0]
    rcases iteratedDeriv_quadSD (isEllipticTriple_jacobi hk) 0 with ⟨_, hd3, _⟩
    simp only [hd3, hs0, hc0, zero_mul, add_zero, zero_add]
    push_cast
    ring
  · rw [solutionIV_eq_quadCombination,
      iteratedDeriv_quadCombination (isEllipticTriple_jacobi hk) _ _ _ _ (by decide : 5 ≤ 5) 0]
    rcases iteratedDeriv_quadSD (isEllipticTriple_jacobi hk) 0 with ⟨_, _, hd5⟩
    simp only [hd5, hs0, hc0, zero_mul, add_zero, zero_add]
    push_cast
    ring

/-- Counterexample to printed Eq. (3): for $k = 1/2$, $A = 1$, $\gamma = 1$, $\eta = 2$,
$\alpha = 5760$, $\beta = -20$, $v = 368$, Solution IV solves the PDE-consistent
travelling-wave ODE (`IsTravellingWaveODESol`) and the full PDE (`IsFifthOrderKdVSol`),
but `paperPrintedODEOperator` is non-zero at $y = 0$. -/
theorem counterexample_eq3_missing_eta_pow_four :
    let k : ℝ := 1 / 2
    let A : ℝ := 1
    let η : ℝ := 2
    let α : ℂ := 5760
    let β : ℂ := -20
    let γ : ℂ := 1
    let v : ℝ := 368
    IsTravellingWaveODESol α β γ η v (solutionIV A k) ∧
      IsFifthOrderKdVSol α β γ (travellingWaveProfile (solutionIV A k) η v) ∧
      paperPrintedODEOperator α β γ η v (solutionIV A k) 0 ≠ 0 := by
  dsimp only
  have hk : ((1 / 2 : ℝ) ^ 2) < 1 := by norm_num
  have hp : IsSolIVParams 5760 (-20) 1 1 (1 / 2) 2 368 := by
    rw [isSolIVParams_iff]
    dsimp only
    refine ⟨?_, ?_, ?_⟩ <;> (push_cast; norm_num)
  refine ⟨isTravellingWaveODESol_solutionIV hk hp, isFifthOrderKdVSol_solutionIV hk hp, ?_⟩
  rcases solutionIV_derivs_zero 1 (1 / 2) hk with ⟨h0, h1, h3, h5⟩
  rw [paperPrintedODEOperator_def, h0, h1, h3, h5]
  intro hzero
  norm_cast at hzero
  ring_nf at hzero
  norm_num at hzero

/-- Counterexample to printed Eq. (12): taking $\beta \eta^2 = 10(2m - 1)$ without $\gamma \eta^4$
at $k = 1/2$ ($m = 1/4$), $A = 1$, $\gamma = 1$, $\eta = 2$, $\alpha = 5760$, $\beta = -5/4$,
$v = 368$ violates the travelling-wave ODE at $y = 0$. -/
theorem counterexample_eq12_missing_gamma_eta_pow_four :
    let k : ℝ := 1 / 2
    let m : ℝ := k ^ 2
    let A : ℝ := 1
    let η : ℝ := 2
    let α : ℂ := 5760
    let β : ℂ := -5 / 4
    let γ : ℂ := 1
    let v : ℝ := 368
    α * (A : ℂ) ^ 2 = 360 * γ * ((η : ℂ) ^ 4) ∧
      β * ((η : ℂ) ^ 2) = ((10 * (2 * m - 1) : ℝ) : ℂ) ∧
      (v : ℂ) = ((11 + 64 * m * (1 - m) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) ∧
      ¬ IsTravellingWaveODESol α β γ η v (solutionIV A k) := by
  dsimp only
  have hk : ((1 / 2 : ℝ) ^ 2) < 1 := by norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, fun hODE ↦ ?_⟩
  have hres := ((isTravellingWaveODESol_iff ..).mp hODE).2 0
  rcases solutionIV_derivs_zero 1 (1 / 2) hk with ⟨h0, h1, h3, h5⟩
  rw [travellingWaveODEOperator_def, h0, h1, h3, h5] at hres
  norm_num at hres

/-- Counterexample to printed Eq. (14): even with $\gamma = \eta = 1$, taking $k = 1/2$
($m = 1/4$), $A = 1$, $\alpha = 360$, $\beta = 35/2$, and the printed velocity
$v = 11 - 64(1 - m) = -37$ violates the travelling-wave ODE at $y = 0$. -/
theorem counterexample_eq14_velocity_m_sq :
    let k : ℝ := 1 / 2
    let m : ℝ := k ^ 2
    let A : ℝ := 1
    let η : ℝ := 1
    let α : ℂ := 360
    let β : ℂ := 35 / 2
    let γ : ℂ := 1
    let v : ℝ := -37
    α * (A : ℂ) ^ 2 = 360 * γ * ((η : ℂ) ^ 4) ∧
      β * ((η : ℂ) ^ 2) = ((10 * (2 - m) : ℝ) : ℂ) ∧
      (v : ℂ) = ((11 - 64 * (1 - m) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) ∧
      ¬ IsTravellingWaveODESol α β γ η v (solutionV A k) := by
  dsimp only
  have hk : ((1 / 2 : ℝ) ^ 2) < 1 := by norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, fun hODE ↦ ?_⟩
  have hres := ((isTravellingWaveODESol_iff ..).mp hODE).2 0
  have hs0 : TauCeti.Real.jacobiSn (1 / 2) 0 = 0 := TauCeti.Real.jacobiSn_zero (1 / 2)
  have hd0 : TauCeti.Real.jacobiDn (1 / 2) 0 = 1 := TauCeti.Real.jacobiDn_zero (1 / 2)
  have h0 : solutionV 1 (1 / 2) 0 = 0 := by simp
  have h1 : iteratedDeriv 1 (solutionV 1 (1 / 2)) 0 = (1 / 4 : ℂ) := by
    rw [solutionV_eq_quadCombination,
      iteratedDeriv_quadCombination (isEllipticTriple_jacobi hk) _ _ _ _ (by decide : 1 ≤ 5) 0]
    rcases iteratedDeriv_quadSC (isEllipticTriple_jacobi hk) 0 with ⟨hd1, _, _⟩
    simp only [hd1, hs0, hd0, zero_mul, add_zero, zero_add]
    push_cast
    norm_num
  have h3 : iteratedDeriv 3 (solutionV 1 (1 / 2)) 0 = (-17 / 16 : ℂ) := by
    rw [solutionV_eq_quadCombination,
      iteratedDeriv_quadCombination (isEllipticTriple_jacobi hk) _ _ _ _ (by decide : 3 ≤ 5) 0]
    rcases iteratedDeriv_quadSC (isEllipticTriple_jacobi hk) 0 with ⟨_, hd3, _⟩
    simp only [hd3, hs0, hd0, zero_mul, add_zero, zero_add]
    push_cast
    norm_num
  have h5 : iteratedDeriv 5 (solutionV 1 (1 / 2)) 0 = (433 / 64 : ℂ) := by
    rw [solutionV_eq_quadCombination,
      iteratedDeriv_quadCombination (isEllipticTriple_jacobi hk) _ _ _ _ (by decide : 5 ≤ 5) 0]
    rcases iteratedDeriv_quadSC (isEllipticTriple_jacobi hk) 0 with ⟨_, _, hd5⟩
    simp only [hd5, hs0, hd0, zero_mul, add_zero, zero_add]
    push_cast
    norm_num
  rw [travellingWaveODEOperator_def, h0, h1, h3, h5] at hres
  norm_num at hres

/-- Counterexample to printed Eq. (26) (Solution XI): with $k = 1/2$ ($m = 1/4$),
$A = B = 1$, $\gamma = \eta = 1$, $\alpha = -90$, $\beta = 5/2$, the printed velocity
$v = -[4 - 11 m(1 - m)] = -31/16$ violates the travelling-wave ODE at $y = 0$. -/
theorem counterexample_eq26_velocity_sign :
    let k : ℝ := 1 / 2
    let m : ℝ := k ^ 2
    let A : ℝ := 1
    let B : ℝ := 1
    let η : ℝ := 1
    let α : ℂ := -90
    let β : ℂ := 5 / 2
    let γ : ℂ := 1
    let v : ℝ := -31 / 16
    B = A ∧
      α * (A : ℂ) ^ 2 = -90 * γ * ((η : ℂ) ^ 4) ∧
      β * ((η : ℂ) ^ 2) = ((-5 * (2 * m - 1) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) ∧
      (v : ℂ) = ((-(4 - 11 * m * (1 - m)) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) ∧
      ¬ IsTravellingWaveODESol α β γ η v (solutionXI A B k) := by
  dsimp only
  have hk : ((1 / 2 : ℝ) ^ 2) < 1 := by norm_num
  refine ⟨rfl, by norm_num, by norm_num, by norm_num, fun hODE ↦ ?_⟩
  have hres := ((isTravellingWaveODESol_iff ..).mp hODE).2 0
  have hs0 : TauCeti.Real.jacobiSn (1 / 2) 0 = 0 := TauCeti.Real.jacobiSn_zero (1 / 2)
  have hc0 : TauCeti.Real.jacobiCn (1 / 2) 0 = 1 := TauCeti.Real.jacobiCn_zero (1 / 2)
  have hd0 : TauCeti.Real.jacobiDn (1 / 2) 0 = 1 := TauCeti.Real.jacobiDn_zero (1 / 2)
  have h0 : solutionXI 1 1 (1 / 2) 0 = (1 / 2 : ℂ) := by
    simp only [solutionXI_apply, hs0, hc0, hd0]
    push_cast
    norm_num
  have h1 : iteratedDeriv 1 (solutionXI 1 1 (1 / 2)) 0 = Complex.I * (1 / 4 : ℂ) := by
    rw [solutionXI_eq_quadCombination,
      iteratedDeriv_quadCombination (isEllipticTriple_jacobi hk) _ _ _ _ (by decide : 1 ≤ 5) 0]
    rcases iteratedDeriv_quadCD (isEllipticTriple_jacobi hk) 0 with ⟨hd1_2, _, _⟩
    rcases iteratedDeriv_quadSC (isEllipticTriple_jacobi hk) 0 with ⟨hd1_4, _, _⟩
    simp only [hd1_2, hd1_4, hs0, hd0, zero_mul, add_zero, zero_add]
    push_cast
    ring
  have h3 : iteratedDeriv 3 (solutionXI 1 1 (1 / 2)) 0 = Complex.I * (-17 / 16 : ℂ) := by
    rw [solutionXI_eq_quadCombination,
      iteratedDeriv_quadCombination (isEllipticTriple_jacobi hk) _ _ _ _ (by decide : 3 ≤ 5) 0]
    rcases iteratedDeriv_quadCD (isEllipticTriple_jacobi hk) 0 with ⟨_, hd3_2, _⟩
    rcases iteratedDeriv_quadSC (isEllipticTriple_jacobi hk) 0 with ⟨_, hd3_4, _⟩
    simp only [hd3_2, hd3_4, hs0, hd0, zero_mul, add_zero, zero_add]
    push_cast
    ring
  have h5 : iteratedDeriv 5 (solutionXI 1 1 (1 / 2)) 0 = Complex.I * (433 / 64 : ℂ) := by
    rw [solutionXI_eq_quadCombination,
      iteratedDeriv_quadCombination (isEllipticTriple_jacobi hk) _ _ _ _ (by decide : 5 ≤ 5) 0]
    rcases iteratedDeriv_quadCD (isEllipticTriple_jacobi hk) 0 with ⟨_, _, hd5_2⟩
    rcases iteratedDeriv_quadSC (isEllipticTriple_jacobi hk) 0 with ⟨_, _, hd5_4⟩
    simp only [hd5_2, hd5_4, hs0, hd0, zero_mul, add_zero, zero_add]
    push_cast
    ring
  rw [travellingWaveODEOperator_def, h0, h1, h3, h5] at hres
  have hIm := congr_arg Complex.im hres
  norm_num at hIm

/-- Counterexample to printed Eq. (36) (Solution XVI): with $k = 1/2$ ($m = 1/4$),
$A = B = 1$, $\gamma = \eta = 1$, $\alpha = 90$, $\beta = 5/2$, the printed velocity
$v = -[4 - 11 m(1 - m)] = -31/16$ violates the travelling-wave ODE at $y = 0$. -/
theorem counterexample_eq36_velocity_sign :
    let k : ℝ := 1 / 2
    let m : ℝ := k ^ 2
    let A : ℝ := 1
    let B : ℝ := 1
    let η : ℝ := 1
    let α : ℂ := 90
    let β : ℂ := 5 / 2
    let γ : ℂ := 1
    let v : ℝ := -31 / 16
    B = A ∧
      α * (A : ℂ) ^ 2 = 90 * γ * ((η : ℂ) ^ 4) ∧
      β * ((η : ℂ) ^ 2) = ((-5 * (2 * m - 1) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) ∧
      (v : ℂ) = ((-(4 - 11 * m * (1 - m)) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) ∧
      ¬ IsTravellingWaveODESol α β γ η v (solutionXVI A B k) := by
  dsimp only
  have hk : ((1 / 2 : ℝ) ^ 2) < 1 := by norm_num
  refine ⟨rfl, by norm_num, by norm_num, by norm_num, fun hODE ↦ ?_⟩
  have hres := ((isTravellingWaveODESol_iff ..).mp hODE).2 0
  have hs0 : TauCeti.Real.jacobiSn (1 / 2) 0 = 0 := TauCeti.Real.jacobiSn_zero (1 / 2)
  have hc0 : TauCeti.Real.jacobiCn (1 / 2) 0 = 1 := TauCeti.Real.jacobiCn_zero (1 / 2)
  have hd0 : TauCeti.Real.jacobiDn (1 / 2) 0 = 1 := TauCeti.Real.jacobiDn_zero (1 / 2)
  have h0 : solutionXVI 1 1 (1 / 2) 0 = Complex.I * (1 / 2 : ℂ) := by
    simp only [solutionXVI_apply, hs0, hc0, hd0]
    push_cast
    norm_num
  have h1 : iteratedDeriv 1 (solutionXVI 1 1 (1 / 2)) 0 = (1 / 4 : ℂ) := by
    rw [solutionXVI_eq_quadCombination,
      iteratedDeriv_quadCombination (isEllipticTriple_jacobi hk) _ _ _ _ (by decide : 1 ≤ 5) 0]
    rcases iteratedDeriv_quadCD (isEllipticTriple_jacobi hk) 0 with ⟨hd1_2, _, _⟩
    rcases iteratedDeriv_quadSC (isEllipticTriple_jacobi hk) 0 with ⟨hd1_4, _, _⟩
    simp only [hd1_2, hd1_4, hs0, hd0, zero_mul, add_zero, zero_add]
    push_cast
    norm_num
  have h3 : iteratedDeriv 3 (solutionXVI 1 1 (1 / 2)) 0 = (-17 / 16 : ℂ) := by
    rw [solutionXVI_eq_quadCombination,
      iteratedDeriv_quadCombination (isEllipticTriple_jacobi hk) _ _ _ _ (by decide : 3 ≤ 5) 0]
    rcases iteratedDeriv_quadCD (isEllipticTriple_jacobi hk) 0 with ⟨_, hd3_2, _⟩
    rcases iteratedDeriv_quadSC (isEllipticTriple_jacobi hk) 0 with ⟨_, hd3_4, _⟩
    simp only [hd3_2, hd3_4, hs0, hd0, zero_mul, add_zero, zero_add]
    push_cast
    norm_num
  have h5 : iteratedDeriv 5 (solutionXVI 1 1 (1 / 2)) 0 = (433 / 64 : ℂ) := by
    rw [solutionXVI_eq_quadCombination,
      iteratedDeriv_quadCombination (isEllipticTriple_jacobi hk) _ _ _ _ (by decide : 5 ≤ 5) 0]
    rcases iteratedDeriv_quadCD (isEllipticTriple_jacobi hk) 0 with ⟨_, _, hd5_2⟩
    rcases iteratedDeriv_quadSC (isEllipticTriple_jacobi hk) 0 with ⟨_, _, hd5_4⟩
    simp only [hd5_2, hd5_4, hs0, hd0, zero_mul, add_zero, zero_add]
    push_cast
    norm_num
  rw [travellingWaveODEOperator_def, h0, h1, h3, h5] at hres
  have hI : (Complex.I * (1 / 2 : ℂ)) ^ 2 = -(1 / 4 : ℂ) := by
    calc (Complex.I * (1 / 2 : ℂ)) ^ 2 = Complex.I ^ 2 * (1 / 4 : ℂ) := by ring
      _ = (-1 : ℂ) * (1 / 4 : ℂ) := by rw [Complex.I_sq]
      _ = -(1 / 4 : ℂ) := by ring
  rw [hI] at hres
  have hRe := congr_arg Complex.re hres
  norm_num at hRe

/-- Counterexample to the Section 2 sign remark for Solution II (`quadsup3.tex:155-156`):
at $k = 1/4$ ($m = 1/16$), $A = 1$, $\eta = 1$, $\gamma = 1$, $\alpha = -360$, $\beta = -85/8$,
$v = 1451/256$, Solution II solves the travelling-wave ODE and fifth-order KdV PDE with
$\alpha, \beta < 0 < \gamma$, yet $v > 0$ (same sign as $\gamma$, contradicting $v \gamma < 0$). -/
theorem counterexample_solII_velocity_sign :
    let k : ℝ := 1 / 4
    let A : ℝ := 1
    let η : ℝ := 1
    let α : ℝ := -360
    let β : ℝ := -85 / 8
    let γ : ℝ := 1
    let v : ℝ := 1451 / 256
    k ^ 2 < 1 ∧
      IsSolIIParams (α : ℂ) (β : ℂ) (γ : ℂ) A k η v ∧
      IsTravellingWaveODESol (α : ℂ) (β : ℂ) (γ : ℂ) η v (solutionII A k) ∧
      IsFifthOrderKdVSol (α : ℂ) (β : ℂ) (γ : ℂ)
        (travellingWaveProfile (solutionII A k) η v) ∧
      α * γ < 0 ∧ β * γ < 0 ∧ 0 < v * γ := by
  dsimp only
  have hk : ((1 / 4 : ℝ) ^ 2) < 1 := by norm_num
  have hp : IsSolIIParams ((-360 : ℝ) : ℂ) ((-85 / 8 : ℝ) : ℂ) ((1 : ℝ) : ℂ)
      1 (1 / 4) 1 (1451 / 256) := by
    rw [isSolIIParams_iff]
    dsimp only
    refine ⟨?_, ?_, ?_⟩ <;> (push_cast; norm_num)
  exact ⟨hk, hp, isTravellingWaveODESol_solutionII hk hp, isFifthOrderKdVSol_solutionII hk hp,
    by norm_num, by norm_num, by norm_num⟩

/-- Counterexample to the Section 2 sign remark for Solution V (`quadsup3.tex:195-196`):
even for $m > 1/2$, taking $k = 7/8$ ($m = 49/64$), $A = 1$, $\eta = 1$, $\gamma = 1$,
$\alpha = 360$, $\beta = 395/32$, $v = -35029/4096$, Solution V solves the travelling-wave ODE
and fifth-order KdV PDE with $\alpha, \beta, \gamma > 0$, yet $v < 0$ (opposite sign to $\gamma$,
contradicting $0 < v \gamma$). -/
theorem counterexample_solV_velocity_sign :
    let k : ℝ := 7 / 8
    let A : ℝ := 1
    let η : ℝ := 1
    let α : ℝ := 360
    let β : ℝ := 395 / 32
    let γ : ℝ := 1
    let v : ℝ := -35029 / 4096
    k ^ 2 < 1 ∧
      1 / 2 < k ^ 2 ∧
      IsSolVParams (α : ℂ) (β : ℂ) (γ : ℂ) A k η v ∧
      IsTravellingWaveODESol (α : ℂ) (β : ℂ) (γ : ℂ) η v (solutionV A k) ∧
      IsFifthOrderKdVSol (α : ℂ) (β : ℂ) (γ : ℂ)
        (travellingWaveProfile (solutionV A k) η v) ∧
      0 < α * γ ∧ 0 < β * γ ∧ v * γ < 0 := by
  dsimp only
  have hk : ((7 / 8 : ℝ) ^ 2) < 1 := by norm_num
  have hp : IsSolVParams ((360 : ℝ) : ℂ) ((395 / 32 : ℝ) : ℂ) ((1 : ℝ) : ℂ)
      1 (7 / 8) 1 (-35029 / 4096) := by
    rw [isSolVParams_iff]
    dsimp only
    refine ⟨?_, ?_, ?_⟩ <;> (push_cast; norm_num)
  exact ⟨hk, by norm_num, hp, isTravellingWaveODESol_solutionV hk hp,
    isFifthOrderKdVSol_solutionV hk hp, by norm_num, by norm_num, by norm_num⟩

end Papers.arxiv_2512_12173
