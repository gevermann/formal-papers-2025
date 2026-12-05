module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manh Tuan Hoang and Matthias Ehrhardt,
"A Generalized Second-Order Positivity-Preserving Numerical Method for Non-Autonomous Dynamical
Systems with Applications", arXiv:2510.03420 (v1), https://arxiv.org/abs/2510.03420.
Original paper copyright (c) 2025 Manh Tuan Hoang and Matthias Ehrhardt, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2510_03420.SirModel

/-!
# Six Second-Order NSFD Schemes and Bohner–Streipert–Torres SIR Benchmark

This module completes Section 4 of Manh Tuan Hoang and Matthias Ehrhardt, *A Generalized
Second-Order Positivity-Preserving Numerical Method for Non-Autonomous Dynamical Systems with
Applications* (`arXiv:2510.03420v1`), building on `Papers.arxiv_2510_03420.SirModel`:

1. **Table 1 state-dependent SIR NSFD schemes (`2dPNSFD1`–`2dPNSFD3`)**:
   `Papers.arxiv_2510_03420.sir2PNSFD1`, `Papers.arxiv_2510_03420.sir2PNSFD2`, and
   `Papers.arxiv_2510_03420.sir2PNSFD3` using `sir2ProdDest` with `(polyDenom, idWeight)`,
   `(expDenom, idWeight)`, and `(cubicRatDenom, expWeight τ)`, proving unconditional positivity
   preservation and $\mathcal{O}(\Delta t^3)$ local truncation error via
   `genNSFD_positivity_and_order_two_consistent`.
2. **Bounded-coefficient system and Table 2 constant-denominator schemes (`2dPNSFD4`–`2dPNSFD6`)**:
   `Papers.arxiv_2510_03420.sir2BoundedProdDest` under uniform upper bounds $0 \le b(t) \le b^*$
   and $0 \le c(t) \le c^*$, non-degeneracy witness
   `Papers.arxiv_2510_03420.sir2BoundedProdDest_bohner_witness`, discrepancy witness
   `Papers.arxiv_2510_03420.sir2_printed_b1_discrepancy` for the printed bound
   $\max_{t \ge 0} b(t) = c^*$, and `Papers.arxiv_2510_03420.sir2PNSFD4`,
   `Papers.arxiv_2510_03420.sir2PNSFD5`, and `Papers.arxiv_2510_03420.sir2PNSFD6`, proving
   step-only denominator invariance, unconditional positivity, and $\mathcal{O}(\Delta t^3)$ local
   error.
3. **Bohner–Streipert–Torres exact-solution benchmark, grid error, ROC, and Remark 4.1**:
   variable coefficients `Papers.arxiv_2510_03420.bohnerB` ($1 / (1 + t)$) and
   `Papers.arxiv_2510_03420.bohnerC` ($2 / (1 + t)$), exact positive trajectory
   `Papers.arxiv_2510_03420.bohnerExactSol` (`bohnerExactSol_properties`), counterexample
   `Papers.arxiv_2510_03420.not_bohnerExactSol_printed_c` for the printed $2 / (2 + t)$,
   analytical grid error `Papers.arxiv_2510_03420.sir2GridError` (norm comparison
   `sir2GridError_le_sqrt_two_mul_norm` and global order-2 convergence
   `sir2GridError_global_error_order_two`), empirical rate of convergence
   `Papers.arxiv_2510_03420.sir2ROC` (`sir2ROC_of_order`), joint intended-domain verification
   `Papers.arxiv_2510_03420.bohner_benchmark_all_six_schemes_verified` certifying all six
   schemes simultaneously on $(4/5, 1/5)$ with $b^* = 1, c^* = 2, \tau = 5$, and the nullcline
   characterization `Papers.arxiv_2510_03420.sir2RHS_snd_ne_zero_iff`.

## Main declarations

- `Papers.arxiv_2510_03420.sir2PNSFD1`, `Papers.arxiv_2510_03420.sir2PNSFD2`,
  `Papers.arxiv_2510_03420.sir2PNSFD3`,
  `Papers.arxiv_2510_03420.sir2PNSFD1_positivity_and_order_two`,
  `Papers.arxiv_2510_03420.sir2PNSFD2_positivity_and_order_two`,
  `Papers.arxiv_2510_03420.sir2PNSFD3_positivity_and_order_two`.
- `Papers.arxiv_2510_03420.sir2BoundedProdDest`,
  `Papers.arxiv_2510_03420.sir2BoundedProdDest_bohner_witness`,
  `Papers.arxiv_2510_03420.sir2PNSFD4`, `Papers.arxiv_2510_03420.sir2PNSFD5`,
  `Papers.arxiv_2510_03420.sir2PNSFD6`,
  `Papers.arxiv_2510_03420.sir2PNSFD4_positivity_and_order_two`,
  `Papers.arxiv_2510_03420.sir2PNSFD5_positivity_and_order_two`,
  `Papers.arxiv_2510_03420.sir2PNSFD6_positivity_and_order_two`.
- `Papers.arxiv_2510_03420.bohnerB`, `Papers.arxiv_2510_03420.bohnerC`,
  `Papers.arxiv_2510_03420.bohnerExactSol`,
  `Papers.arxiv_2510_03420.bohnerExactSol_properties`,
  `Papers.arxiv_2510_03420.sir2GridError`,
  `Papers.arxiv_2510_03420.sir2GridError_le_sqrt_two_mul_norm`,
  `Papers.arxiv_2510_03420.sir2GridError_global_error_order_two`,
  `Papers.arxiv_2510_03420.norm_le_sir2GridError`,
  `Papers.arxiv_2510_03420.sir2ROC`, `Papers.arxiv_2510_03420.sir2ROC_of_order`,
  `Papers.arxiv_2510_03420.sir2ROC_of_nat_pow`,
  `Papers.arxiv_2510_03420.sir2_printed_b1_discrepancy`,
  `Papers.arxiv_2510_03420.not_bohnerExactSol_printed_c`,
  `Papers.arxiv_2510_03420.bohner_benchmark_all_six_schemes_verified`,
  `Papers.arxiv_2510_03420.sir2RHS_snd_ne_zero_iff`,
  `Papers.arxiv_2510_03420.sir2RHS_fst_ne_zero_iff`,
  `Papers.arxiv_2510_03420.sir2RHS_bohner_ne_zero`,
  `Papers.arxiv_2510_03420.sir2RHS_snd_nullcline_witness`.

## Source correspondence

- Source preprint: `arXiv:2510.03420v1`, Section 4:
  - `\label{Table1}`: `sir2PNSFD1`, `sir2PNSFD2`, `sir2PNSFD3`.
  - `\eqref{eq:B1}`, `\eqref{eq:Model1e}`, `\eqref{eq:Model1f}`, `\label{Table2}`:
    `sir2BoundedProdDest`, `sir2BoundedProdDest_bohner_witness`,
    `sir2_printed_b1_discrepancy`, `sir2PNSFD4`, `sir2PNSFD5`, `sir2PNSFD6`.
  - Bohner–Streipert–Torres benchmark (`\label{Table3}`–`\label{Table5}`) and Remark 4.1:
    `bohnerB`, `bohnerC`, `bohnerExactSol`, `bohnerExactSol_properties`,
    `sir2GridError`, `sir2ROC`, `bohner_benchmark_all_six_schemes_verified`,
    `sir2RHS_snd_ne_zero_iff`.

## Formalization notes

Two statement discrepancies in the second half of Section 4 of `arXiv:2510.03420v1` are repaired:

1. In `\eqref{eq:B1}` (`arXiv:2510.03420v1`, p. 10, line 608), the second uniform bound prints
   $\max_{t \ge 0} b(t) = c^* > 0$ rather than $\max_{t \ge 0} c(t) = c^* > 0$; setting
   $c^* = \max_{t \ge 0} b(t) = 1$ on the Bohner–Streipert–Torres rates yields a negative
   production rate $f_2(0, (4/5, 1/5)) = -1/25 < 0$ (`sir2_printed_b1_discrepancy`), so
   `sir2BoundedProdDest` requires $0 \le b(t) \le b^*$ and $0 \le c(t) \le c^*$.
2. In the Bohner–Streipert–Torres test problem (`arXiv:2510.03420v1`, p. 10, line 655), $c(t)$ is
   printed as $2 / (2 + t)$, whereas the displayed exact solution on lines 660–662 and the stated
   bound $c^* = 2$ on line 665 correspond to $c(t) = 2 / (1 + t)$
   (`not_bohnerExactSol_printed_c`). -/

@[expose] public section

open Filter Function Metric Real Set
open scoped Asymptotics ContDiff Topology

namespace Papers.arxiv_2510_03420

/-- Coordinatewise construction of `HasDerivAt` for curves in `EuclideanSpace ℝ (Fin n)`. -/
private theorem hasDerivAt_euclideanSpace_sir {n : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin n)} {v : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hu : ∀ i, HasDerivAt (fun s ↦ u s i) (v i) t) :
    HasDerivAt u v t := by
  have hu_eq : u = fun s ↦ ∑ i : Fin n, u s i • EuclideanSpace.single i (1 : ℝ) := by
    ext s i; simp [Pi.single_apply]
  have hv_eq : v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext i; simp [Pi.single_apply]
  rw [hu_eq, hv_eq]
  exact HasDerivAt.fun_sum fun i _ ↦ (hu i).smul_const (EuclideanSpace.single i (1 : ℝ))

/-! ## 1. Six Second-Order Positivity-Preserving SIR NSFD Schemes (`2dPNSFD1`–`2dPNSFD6`) -/

section SixSchemes

/-- Common helper certifying positivity and `O(h^3)` local truncation error for any generalized
NSFD scheme built on a `ProductionDestructionSystem 2` whose right-hand side equals `sir2RHS b c`
with `sir2JetA`/`sir2JetB`. -/
private theorem sir2_scheme_positivity_and_order_two
    {b c b_pos b_neg c_pos c_neg : ℝ → ℝ}
    {S : ProductionDestructionSystem 2} (hSrhs : S.rhs = sir2RHS b c)
    {ϕ : Fin 2 → ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {φ : Fin 2 → ℝ → ℝ} {κ : Fin 2 → ℝ}
    (hbc_nonneg : ∀ t ≥ 0, 0 ≤ b t ∧ 0 ≤ c t)
    (hb_diff : ∀ t ≥ 0, DifferentiableAt ℝ b t)
    (hc_diff : ∀ t ≥ 0, DifferentiableAt ℝ c t)
    (hb_dec : (b_pos, b_neg) ∈ NonnegDecomposition (Ici 0) (deriv b))
    (hc_dec : (c_pos, c_neg) ∈ NonnegDecomposition (Ici 0) (deriv c))
    (hϕ : ∀ i, IsDenominatorFun (ϕ i))
    (hϕ2 : ∀ i, ∀ t ≥ 0, ∀ y ∈ interior (ODE.nonnegOrthant (Fin 2)),
      iteratedDeriv 2 (fun h ↦ ϕ i h t y) 0 = 2 * S.g i t y)
    (hϕ_cd : ∀ i t y, ContDiffAt ℝ 3 (fun h ↦ ϕ i h t y) 0)
    (hφ : ∀ i, IsWeightFun (φ i) (κ i))
    (hφ_cd : ∀ i, ContDiffAt ℝ 2 (φ i) 0) :
    let step := genNSFDStep S ϕ φ (sir2JetA b c b_pos b_neg c_neg κ)
      (sir2JetB b c b_pos b_neg c_pos κ)
    IsPositivityPreserving step ∧
      (∀ (y : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ),
        0 ≤ t → y t ∈ interior (ODE.nonnegOrthant (Fin 2)) →
        (∀ i, ContDiffAt ℝ 3 (fun s ↦ y s i) t) →
        (∀ᶠ s in 𝓝 t, HasDerivAt y (sir2RHS b c s (y s)) s) →
        (fun h ↦ ‖step h t (y t) - y (t + h)‖) =O[𝓝[>] 0] (fun h ↦ h ^ 3)) := by
  have hAB : ∀ i,
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ sir2JetA b c b_pos b_neg c_neg κ i p.1 p.2,
        fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ sir2JetB b c b_pos b_neg c_pos κ i p.1 p.2) ∈
        NonnegDecomposition (posTimeStateDomain 2)
          (fun p ↦ trajectoryJet S.rhs i p.1 p.2 / (2 * κ i)) := fun i ↦ by
    rw [hSrhs]
    exact sir2JetAB_mem_nonnegDecomposition hbc_nonneg hb_diff hc_diff hb_dec hc_dec
      (fun j ↦ (hφ j).kappa_pos) i
  have hmain := genNSFD_positivity_and_order_two_consistent hϕ hϕ2 hφ hAB
  refine ⟨hmain.1, fun y t ht hyt hy_cd hy_sol ↦
    hmain.2 y t ht hyt (fun i ↦ hϕ_cd i t (y t)) hφ_cd hy_cd (hSrhs.symm ▸ hy_sol)
      (fun i ↦ hSrhs.symm ▸ differentiableAt_sir2RHS_coord (hb_diff t ht) (hc_diff t ht) hyt i)⟩

/-- Second-order SIR NSFD scheme `2dPNSFD1`: `sir2ProdDest` with state-dependent quadratic
polynomial denominators `polyDenom (S.g i)` and linear weights `idWeight`. -/
noncomputable def sir2PNSFD1 (b c b_pos b_neg c_pos c_neg : ℝ → ℝ)
    (hb : ∀ t ≥ 0, 0 ≤ b t) (hc : ∀ t ≥ 0, 0 ≤ c t) :
    ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  let S := sir2ProdDest b c hb hc
  genNSFDStep S (fun i ↦ polyDenom (S.g i)) (fun _ ↦ idWeight)
    (sir2JetA b c b_pos b_neg c_neg (fun _ ↦ 1))
    (sir2JetB b c b_pos b_neg c_pos (fun _ ↦ 1))

/-- Defining equality for `Papers.arxiv_2510_03420.sir2PNSFD1`. -/
theorem sir2PNSFD1_def (b c b_pos b_neg c_pos c_neg : ℝ → ℝ)
    (hb : ∀ t ≥ 0, 0 ≤ b t) (hc : ∀ t ≥ 0, 0 ≤ c t) :
    sir2PNSFD1 b c b_pos b_neg c_pos c_neg hb hc =
      genNSFDStep (sir2ProdDest b c hb hc) (fun i ↦ polyDenom ((sir2ProdDest b c hb hc).g i))
        (fun _ ↦ idWeight) (sir2JetA b c b_pos b_neg c_neg (fun _ ↦ 1))
        (sir2JetB b c b_pos b_neg c_pos (fun _ ↦ 1)) := rfl

/-- Second-order SIR NSFD scheme `2dPNSFD2`: `sir2ProdDest` with state-dependent exponential
denominators `expDenom (S.g i)` and linear weights `idWeight`. -/
noncomputable def sir2PNSFD2 (b c b_pos b_neg c_pos c_neg : ℝ → ℝ)
    (hb : ∀ t ≥ 0, 0 ≤ b t) (hc : ∀ t ≥ 0, 0 ≤ c t) :
    ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  let S := sir2ProdDest b c hb hc
  genNSFDStep S (fun i ↦ expDenom (S.g i)) (fun _ ↦ idWeight)
    (sir2JetA b c b_pos b_neg c_neg (fun _ ↦ 1))
    (sir2JetB b c b_pos b_neg c_pos (fun _ ↦ 1))

/-- Defining equality for `Papers.arxiv_2510_03420.sir2PNSFD2`. -/
theorem sir2PNSFD2_def (b c b_pos b_neg c_pos c_neg : ℝ → ℝ)
    (hb : ∀ t ≥ 0, 0 ≤ b t) (hc : ∀ t ≥ 0, 0 ≤ c t) :
    sir2PNSFD2 b c b_pos b_neg c_pos c_neg hb hc =
      genNSFDStep (sir2ProdDest b c hb hc) (fun i ↦ expDenom ((sir2ProdDest b c hb hc).g i))
        (fun _ ↦ idWeight) (sir2JetA b c b_pos b_neg c_neg (fun _ ↦ 1))
        (sir2JetB b c b_pos b_neg c_pos (fun _ ↦ 1)) := rfl

/-- Second-order SIR NSFD scheme `2dPNSFD3`: `sir2ProdDest` with state-dependent cubic rational
denominators `cubicRatDenom (S.g i)` and exponential weights `expWeight τ`. -/
noncomputable def sir2PNSFD3 (b c b_pos b_neg c_pos c_neg : ℝ → ℝ) (τ : ℝ)
    (hb : ∀ t ≥ 0, 0 ≤ b t) (hc : ∀ t ≥ 0, 0 ≤ c t) :
    ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  let S := sir2ProdDest b c hb hc
  genNSFDStep S (fun i ↦ cubicRatDenom (S.g i)) (fun _ ↦ expWeight τ)
    (sir2JetA b c b_pos b_neg c_neg (fun _ ↦ τ))
    (sir2JetB b c b_pos b_neg c_pos (fun _ ↦ τ))

/-- Defining equality for `Papers.arxiv_2510_03420.sir2PNSFD3`. -/
theorem sir2PNSFD3_def (b c b_pos b_neg c_pos c_neg : ℝ → ℝ) (τ : ℝ)
    (hb : ∀ t ≥ 0, 0 ≤ b t) (hc : ∀ t ≥ 0, 0 ≤ c t) :
    sir2PNSFD3 b c b_pos b_neg c_pos c_neg τ hb hc =
      genNSFDStep (sir2ProdDest b c hb hc) (fun i ↦ cubicRatDenom ((sir2ProdDest b c hb hc).g i))
        (fun _ ↦ expWeight τ) (sir2JetA b c b_pos b_neg c_neg (fun _ ↦ τ))
        (sir2JetB b c b_pos b_neg c_pos (fun _ ↦ τ)) := rfl

/-- **Unconditional positivity and `O(h^3)` local error for `sir2PNSFD1` (`2dPNSFD1`)**. -/
theorem sir2PNSFD1_positivity_and_order_two {b c b_pos b_neg c_pos c_neg : ℝ → ℝ}
    (hb : ∀ t ≥ 0, 0 ≤ b t) (hc : ∀ t ≥ 0, 0 ≤ c t)
    (hb_diff : ∀ t ≥ 0, DifferentiableAt ℝ b t) (hc_diff : ∀ t ≥ 0, DifferentiableAt ℝ c t)
    (hb_dec : (b_pos, b_neg) ∈ NonnegDecomposition (Ici 0) (deriv b))
    (hc_dec : (c_pos, c_neg) ∈ NonnegDecomposition (Ici 0) (deriv c)) :
    IsPositivityPreserving (sir2PNSFD1 b c b_pos b_neg c_pos c_neg hb hc) ∧
      (∀ (y : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ),
        0 ≤ t → y t ∈ interior (ODE.nonnegOrthant (Fin 2)) →
        (∀ i, ContDiffAt ℝ 3 (fun s ↦ y s i) t) →
        (∀ᶠ s in 𝓝 t, HasDerivAt y (sir2RHS b c s (y s)) s) →
        (fun h ↦ ‖sir2PNSFD1 b c b_pos b_neg c_pos c_neg hb hc h t (y t) - y (t + h)‖)
          =O[𝓝[>] 0] (fun h ↦ h ^ 3)) :=
  sir2_scheme_positivity_and_order_two (sir2ProdDest_rhs_eq_sir2RHS b c hb hc)
    (fun t ht ↦ ⟨hb t ht, hc t ht⟩) hb_diff hc_diff hb_dec hc_dec
    (fun i ↦ isDenominatorFun_polyDenom ((sir2ProdDest b c hb hc).g_nonneg i))
    (fun _ t _ y _ ↦ iteratedDeriv_two_polyDenom_zero _ t y)
    (fun _ t y ↦ (contDiff_polyDenom _ t y).contDiffAt)
    (fun _ ↦ isWeightFun_idWeight) (fun _ ↦ contDiff_idWeight.contDiffAt)

/-- **Unconditional positivity and `O(h^3)` local error for `sir2PNSFD2` (`2dPNSFD2`)**. -/
theorem sir2PNSFD2_positivity_and_order_two {b c b_pos b_neg c_pos c_neg : ℝ → ℝ}
    (hb : ∀ t ≥ 0, 0 ≤ b t) (hc : ∀ t ≥ 0, 0 ≤ c t)
    (hb_diff : ∀ t ≥ 0, DifferentiableAt ℝ b t) (hc_diff : ∀ t ≥ 0, DifferentiableAt ℝ c t)
    (hb_dec : (b_pos, b_neg) ∈ NonnegDecomposition (Ici 0) (deriv b))
    (hc_dec : (c_pos, c_neg) ∈ NonnegDecomposition (Ici 0) (deriv c)) :
    IsPositivityPreserving (sir2PNSFD2 b c b_pos b_neg c_pos c_neg hb hc) ∧
      (∀ (y : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ),
        0 ≤ t → y t ∈ interior (ODE.nonnegOrthant (Fin 2)) →
        (∀ i, ContDiffAt ℝ 3 (fun s ↦ y s i) t) →
        (∀ᶠ s in 𝓝 t, HasDerivAt y (sir2RHS b c s (y s)) s) →
        (fun h ↦ ‖sir2PNSFD2 b c b_pos b_neg c_pos c_neg hb hc h t (y t) - y (t + h)‖)
          =O[𝓝[>] 0] (fun h ↦ h ^ 3)) :=
  sir2_scheme_positivity_and_order_two (sir2ProdDest_rhs_eq_sir2RHS b c hb hc)
    (fun t ht ↦ ⟨hb t ht, hc t ht⟩) hb_diff hc_diff hb_dec hc_dec
    (fun i ↦ isDenominatorFun_expDenom ((sir2ProdDest b c hb hc).g i))
    (fun _ t _ y _ ↦ iteratedDeriv_two_expDenom_zero _ t y)
    (fun _ t y ↦ (contDiff_expDenom _ t y).contDiffAt)
    (fun _ ↦ isWeightFun_idWeight) (fun _ ↦ contDiff_idWeight.contDiffAt)

/-- **Unconditional positivity and `O(h^3)` local error for `sir2PNSFD3` (`2dPNSFD3`)**. -/
theorem sir2PNSFD3_positivity_and_order_two {b c b_pos b_neg c_pos c_neg : ℝ → ℝ} {τ : ℝ}
    (hτ : 0 < τ) (hb : ∀ t ≥ 0, 0 ≤ b t) (hc : ∀ t ≥ 0, 0 ≤ c t)
    (hb_diff : ∀ t ≥ 0, DifferentiableAt ℝ b t) (hc_diff : ∀ t ≥ 0, DifferentiableAt ℝ c t)
    (hb_dec : (b_pos, b_neg) ∈ NonnegDecomposition (Ici 0) (deriv b))
    (hc_dec : (c_pos, c_neg) ∈ NonnegDecomposition (Ici 0) (deriv c)) :
    IsPositivityPreserving (sir2PNSFD3 b c b_pos b_neg c_pos c_neg τ hb hc) ∧
      (∀ (y : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ),
        0 ≤ t → y t ∈ interior (ODE.nonnegOrthant (Fin 2)) →
        (∀ i, ContDiffAt ℝ 3 (fun s ↦ y s i) t) →
        (∀ᶠ s in 𝓝 t, HasDerivAt y (sir2RHS b c s (y s)) s) →
        (fun h ↦ ‖sir2PNSFD3 b c b_pos b_neg c_pos c_neg τ hb hc h t (y t) - y (t + h)‖)
          =O[𝓝[>] 0] (fun h ↦ h ^ 3)) :=
  sir2_scheme_positivity_and_order_two (sir2ProdDest_rhs_eq_sir2RHS b c hb hc)
    (fun t ht ↦ ⟨hb t ht, hc t ht⟩) hb_diff hc_diff hb_dec hc_dec
    (fun i ↦ isDenominatorFun_cubicRatDenom ((sir2ProdDest b c hb hc).g_nonneg i))
    (fun _ t _ y _ ↦ iteratedDeriv_two_cubicRatDenom_zero _ t y)
    (fun _ t y ↦ contDiffAt_cubicRatDenom_zero _ t y)
    (fun _ ↦ isWeightFun_expWeight hτ) (fun _ ↦ (contDiff_expWeight τ).contDiffAt)

/-! ### Bounded-Coefficient System and Constant-Denominator Schemes (`2dPNSFD4`–`2dPNSFD6`) -/

/-- Constant-destruction production–destruction system for `sir2RHS b c` under uniform bounds
`0 ≤ b t ≤ bStar` and `0 ≤ c t ≤ cStar`:
`f_0(t, y) = -b(t) y_0 y_1 / (y_0 + y_1) + bStar y_0`, `g_0 = bStar`,
`f_1(t, y) = b(t) y_0 y_1 / (y_0 + y_1) - c(t) y_1 + cStar y_1`, `g_1 = cStar`. -/
noncomputable def sir2BoundedProdDest (b c : ℝ → ℝ) (bStar cStar : ℝ)
    (hb : ∀ t ≥ 0, 0 ≤ b t ∧ b t ≤ bStar) (hc : ∀ t ≥ 0, 0 ≤ c t ∧ c t ≤ cStar) :
    ProductionDestructionSystem 2 :=
  ProductionDestructionSystem.ofLinearLowerBound (sir2RHS b c) ![bStar, cStar]
    (fun i ↦ by
      fin_cases i
      · exact (hb 0 le_rfl).1.trans (hb 0 le_rfl).2
      · exact (hc 0 le_rfl).1.trans (hc 0 le_rfl).2)
    (fun i t ht y hy ↦ by
      have hy0 : 0 < y 0 := mem_interior_nonnegOrthant_iff.mp hy 0
      have hy1 : 0 < y 1 := mem_interior_nonnegOrthant_iff.mp hy 1
      obtain ⟨hbt0, hbtU⟩ := hb t ht
      obtain ⟨hct0, hctU⟩ := hc t ht
      fin_cases i
      · simp only [Fin.zero_eta, sir2RHS_apply_zero, Matrix.cons_val_zero]
        have hsum_pos : 0 < y 0 + y 1 := add_pos hy0 hy1
        have hle : b t * y 0 * y 1 / (y 0 + y 1) ≤ bStar * y 0 := by
          rw [div_le_iff₀ hsum_pos]
          have h1 : b t * y 0 * y 1 ≤ bStar * y 0 * y 1 := by gcongr
          have h2 : 0 ≤ bStar * y 0 * y 0 := by
            have hbS : 0 ≤ bStar := hbt0.trans hbtU
            positivity
          linarith
        linarith [show -b t * y 0 * y 1 / (y 0 + y 1) = -(b t * y 0 * y 1 / (y 0 + y 1)) by ring]
      · simp only [Fin.mk_one, sir2RHS_apply_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        have hinc : 0 ≤ b t * y 0 * y 1 / (y 0 + y 1) := by positivity
        nlinarith)

/-- Defining equality for `Papers.arxiv_2510_03420.sir2BoundedProdDest`. -/
theorem sir2BoundedProdDest_def (b c : ℝ → ℝ) (bStar cStar : ℝ)
    (hb : ∀ t ≥ 0, 0 ≤ b t ∧ b t ≤ bStar) (hc : ∀ t ≥ 0, 0 ≤ c t ∧ c t ≤ cStar) :
    sir2BoundedProdDest b c bStar cStar hb hc =
      { f := fun i t y ↦ sir2RHS b c t y i + (![bStar, cStar] : Fin 2 → ℝ) i * y i
        g := fun i _ _ ↦ (![bStar, cStar] : Fin 2 → ℝ) i
        f_nonneg := (sir2BoundedProdDest b c bStar cStar hb hc).f_nonneg
        g_nonneg := (sir2BoundedProdDest b c bStar cStar hb hc).g_nonneg } := rfl

@[simp, grind =]
theorem sir2BoundedProdDest_f_zero (b c : ℝ → ℝ) (bStar cStar : ℝ)
    (hb : ∀ t ≥ 0, 0 ≤ b t ∧ b t ≤ bStar) (hc : ∀ t ≥ 0, 0 ≤ c t ∧ c t ≤ cStar)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    (sir2BoundedProdDest b c bStar cStar hb hc).f 0 t y =
      -b t * y 0 * y 1 / (y 0 + y 1) + bStar * y 0 := rfl

@[simp, grind =]
theorem sir2BoundedProdDest_f_one (b c : ℝ → ℝ) (bStar cStar : ℝ)
    (hb : ∀ t ≥ 0, 0 ≤ b t ∧ b t ≤ bStar) (hc : ∀ t ≥ 0, 0 ≤ c t ∧ c t ≤ cStar)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    (sir2BoundedProdDest b c bStar cStar hb hc).f 1 t y =
      b t * y 0 * y 1 / (y 0 + y 1) - c t * y 1 + cStar * y 1 := rfl

@[simp, grind =]
theorem sir2BoundedProdDest_g_zero (b c : ℝ → ℝ) (bStar cStar : ℝ)
    (hb : ∀ t ≥ 0, 0 ≤ b t ∧ b t ≤ bStar) (hc : ∀ t ≥ 0, 0 ≤ c t ∧ c t ≤ cStar)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    (sir2BoundedProdDest b c bStar cStar hb hc).g 0 t y = bStar := rfl

@[simp, grind =]
theorem sir2BoundedProdDest_g_one (b c : ℝ → ℝ) (bStar cStar : ℝ)
    (hb : ∀ t ≥ 0, 0 ≤ b t ∧ b t ≤ bStar) (hc : ∀ t ≥ 0, 0 ≤ c t ∧ c t ≤ cStar)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    (sir2BoundedProdDest b c bStar cStar hb hc).g 1 t y = cStar := rfl

@[simp, grind =]
theorem sir2BoundedProdDest_rhs_eq (b c : ℝ → ℝ) (bStar cStar : ℝ)
    (hb : ∀ t ≥ 0, 0 ≤ b t ∧ b t ≤ bStar) (hc : ∀ t ≥ 0, 0 ≤ c t ∧ c t ≤ cStar) :
    (sir2BoundedProdDest b c bStar cStar hb hc).rhs = sir2RHS b c :=
  rhs_ofLinearLowerBound_eq_self _ _ _ _

/-- Strict positivity `(sir2BoundedProdDest b c bStar cStar hb hc).f 0 t y > 0` whenever
`0 < bStar`, `t ≥ 0`, and `y ∈ interior (ODE.nonnegOrthant (Fin 2))`. -/
theorem sir2BoundedProdDest_f_zero_pos {b c : ℝ → ℝ} {bStar cStar : ℝ}
    (hb : ∀ t ≥ 0, 0 ≤ b t ∧ b t ≤ bStar) (hc : ∀ t ≥ 0, 0 ≤ c t ∧ c t ≤ cStar)
    (hbStar : 0 < bStar) {t : ℝ} (ht : 0 ≤ t) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ interior (ODE.nonnegOrthant (Fin 2))) :
    0 < (sir2BoundedProdDest b c bStar cStar hb hc).f 0 t y := by
  have hy0 : 0 < y 0 := mem_interior_nonnegOrthant_iff.mp hy 0
  have hy1 : 0 < y 1 := mem_interior_nonnegOrthant_iff.mp hy 1
  have hbt := (hb t ht).2
  have hsum_pos : 0 < y 0 + y 1 := add_pos hy0 hy1
  rw [sir2BoundedProdDest_f_zero]
  have h1 : b t * y 0 * y 1 ≤ bStar * y 0 * y 1 := by gcongr
  have h2 : 0 < bStar * y 0 * y 0 := by positivity
  have hlt : b t * y 0 * y 1 < bStar * y 0 * (y 0 + y 1) := by linarith
  have hdiv : b t * y 0 * y 1 / (y 0 + y 1) < bStar * y 0 := (div_lt_iff₀ hsum_pos).mpr hlt
  linarith [show -b t * y 0 * y 1 / (y 0 + y 1) = -(b t * y 0 * y 1 / (y 0 + y 1)) by ring]

/-- Second-order SIR NSFD scheme `2dPNSFD4`: `sir2BoundedProdDest` with constant-coefficient
polynomial denominators and linear weights `idWeight`. -/
noncomputable def sir2PNSFD4 (b c b_pos b_neg c_pos c_neg : ℝ → ℝ) (bStar cStar : ℝ)
    (hb : ∀ t ≥ 0, 0 ≤ b t ∧ b t ≤ bStar) (hc : ∀ t ≥ 0, 0 ≤ c t ∧ c t ≤ cStar) :
    ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  let S := sir2BoundedProdDest b c bStar cStar hb hc
  genNSFDStep S (fun i ↦ polyDenom (S.g i)) (fun _ ↦ idWeight)
    (sir2JetA b c b_pos b_neg c_neg (fun _ ↦ 1))
    (sir2JetB b c b_pos b_neg c_pos (fun _ ↦ 1))

/-- Defining equality for `Papers.arxiv_2510_03420.sir2PNSFD4`. -/
theorem sir2PNSFD4_def (b c b_pos b_neg c_pos c_neg : ℝ → ℝ) (bStar cStar : ℝ)
    (hb : ∀ t ≥ 0, 0 ≤ b t ∧ b t ≤ bStar) (hc : ∀ t ≥ 0, 0 ≤ c t ∧ c t ≤ cStar) :
    sir2PNSFD4 b c b_pos b_neg c_pos c_neg bStar cStar hb hc =
      let S := sir2BoundedProdDest b c bStar cStar hb hc
      genNSFDStep S (fun i ↦ polyDenom (S.g i)) (fun _ ↦ idWeight)
        (sir2JetA b c b_pos b_neg c_neg (fun _ ↦ 1))
        (sir2JetB b c b_pos b_neg c_pos (fun _ ↦ 1)) := rfl

/-- Second-order SIR NSFD scheme `2dPNSFD5`: `sir2BoundedProdDest` with constant-coefficient
exponential denominators and linear weights `idWeight`. -/
noncomputable def sir2PNSFD5 (b c b_pos b_neg c_pos c_neg : ℝ → ℝ) (bStar cStar : ℝ)
    (hb : ∀ t ≥ 0, 0 ≤ b t ∧ b t ≤ bStar) (hc : ∀ t ≥ 0, 0 ≤ c t ∧ c t ≤ cStar) :
    ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  let S := sir2BoundedProdDest b c bStar cStar hb hc
  genNSFDStep S (fun i ↦ expDenom (S.g i)) (fun _ ↦ idWeight)
    (sir2JetA b c b_pos b_neg c_neg (fun _ ↦ 1))
    (sir2JetB b c b_pos b_neg c_pos (fun _ ↦ 1))

/-- Defining equality for `Papers.arxiv_2510_03420.sir2PNSFD5`. -/
theorem sir2PNSFD5_def (b c b_pos b_neg c_pos c_neg : ℝ → ℝ) (bStar cStar : ℝ)
    (hb : ∀ t ≥ 0, 0 ≤ b t ∧ b t ≤ bStar) (hc : ∀ t ≥ 0, 0 ≤ c t ∧ c t ≤ cStar) :
    sir2PNSFD5 b c b_pos b_neg c_pos c_neg bStar cStar hb hc =
      let S := sir2BoundedProdDest b c bStar cStar hb hc
      genNSFDStep S (fun i ↦ expDenom (S.g i)) (fun _ ↦ idWeight)
        (sir2JetA b c b_pos b_neg c_neg (fun _ ↦ 1))
        (sir2JetB b c b_pos b_neg c_pos (fun _ ↦ 1)) := rfl

/-- Second-order SIR NSFD scheme `2dPNSFD6`: `sir2BoundedProdDest` with constant-coefficient
exponential denominators and exponential weights `expWeight τ`. -/
noncomputable def sir2PNSFD6 (b c b_pos b_neg c_pos c_neg : ℝ → ℝ) (bStar cStar τ : ℝ)
    (hb : ∀ t ≥ 0, 0 ≤ b t ∧ b t ≤ bStar) (hc : ∀ t ≥ 0, 0 ≤ c t ∧ c t ≤ cStar) :
    ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  let S := sir2BoundedProdDest b c bStar cStar hb hc
  genNSFDStep S (fun i ↦ expDenom (S.g i)) (fun _ ↦ expWeight τ)
    (sir2JetA b c b_pos b_neg c_neg (fun _ ↦ τ))
    (sir2JetB b c b_pos b_neg c_pos (fun _ ↦ τ))

/-- Defining equality for `Papers.arxiv_2510_03420.sir2PNSFD6`. -/
theorem sir2PNSFD6_def (b c b_pos b_neg c_pos c_neg : ℝ → ℝ) (bStar cStar τ : ℝ)
    (hb : ∀ t ≥ 0, 0 ≤ b t ∧ b t ≤ bStar) (hc : ∀ t ≥ 0, 0 ≤ c t ∧ c t ≤ cStar) :
    sir2PNSFD6 b c b_pos b_neg c_pos c_neg bStar cStar τ hb hc =
      let S := sir2BoundedProdDest b c bStar cStar hb hc
      genNSFDStep S (fun i ↦ expDenom (S.g i)) (fun _ ↦ expWeight τ)
        (sir2JetA b c b_pos b_neg c_neg (fun _ ↦ τ))
        (sir2JetB b c b_pos b_neg c_pos (fun _ ↦ τ)) := rfl

/-- **Step-only denominator invariance, unconditional positivity, and `O(h^3)` local error for
`sir2PNSFD4` (`2dPNSFD4`)**. -/
theorem sir2PNSFD4_positivity_and_order_two {b c b_pos b_neg c_pos c_neg : ℝ → ℝ}
    {bStar cStar : ℝ}
    (hb : ∀ t ≥ 0, 0 ≤ b t ∧ b t ≤ bStar) (hc : ∀ t ≥ 0, 0 ≤ c t ∧ c t ≤ cStar)
    (hb_diff : ∀ t ≥ 0, DifferentiableAt ℝ b t) (hc_diff : ∀ t ≥ 0, DifferentiableAt ℝ c t)
    (hb_dec : (b_pos, b_neg) ∈ NonnegDecomposition (Ici 0) (deriv b))
    (hc_dec : (c_pos, c_neg) ∈ NonnegDecomposition (Ici 0) (deriv c)) :
    (∀ i h t₁ y₁ t₂ y₂,
      polyDenom ((sir2BoundedProdDest b c bStar cStar hb hc).g i) h t₁ y₁ =
        polyDenom ((sir2BoundedProdDest b c bStar cStar hb hc).g i) h t₂ y₂) ∧
      IsPositivityPreserving (sir2PNSFD4 b c b_pos b_neg c_pos c_neg bStar cStar hb hc) ∧
      (∀ (y : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ),
        0 ≤ t → y t ∈ interior (ODE.nonnegOrthant (Fin 2)) →
        (∀ i, ContDiffAt ℝ 3 (fun s ↦ y s i) t) →
        (∀ᶠ s in 𝓝 t, HasDerivAt y (sir2RHS b c s (y s)) s) →
        (fun h ↦ ‖sir2PNSFD4 b c b_pos b_neg c_pos c_neg bStar cStar hb hc h t (y t) - y (t + h)‖)
          =O[𝓝[>] 0] (fun h ↦ h ^ 3)) :=
  ⟨fun i h _ _ _ _ ↦ by fin_cases i <;> simp,
    sir2_scheme_positivity_and_order_two (sir2BoundedProdDest_rhs_eq b c bStar cStar hb hc)
      (fun t ht ↦ ⟨(hb t ht).1, (hc t ht).1⟩) hb_diff hc_diff hb_dec hc_dec
      (fun i ↦ isDenominatorFun_polyDenom ((sir2BoundedProdDest b c bStar cStar hb hc).g_nonneg i))
      (fun _ t _ y _ ↦ iteratedDeriv_two_polyDenom_zero _ t y)
      (fun _ t y ↦ (contDiff_polyDenom _ t y).contDiffAt)
      (fun _ ↦ isWeightFun_idWeight) (fun _ ↦ contDiff_idWeight.contDiffAt)⟩

/-- **Step-only denominator invariance, unconditional positivity, and `O(h^3)` local error for
`sir2PNSFD5` (`2dPNSFD5`)**. -/
theorem sir2PNSFD5_positivity_and_order_two {b c b_pos b_neg c_pos c_neg : ℝ → ℝ}
    {bStar cStar : ℝ}
    (hb : ∀ t ≥ 0, 0 ≤ b t ∧ b t ≤ bStar) (hc : ∀ t ≥ 0, 0 ≤ c t ∧ c t ≤ cStar)
    (hb_diff : ∀ t ≥ 0, DifferentiableAt ℝ b t) (hc_diff : ∀ t ≥ 0, DifferentiableAt ℝ c t)
    (hb_dec : (b_pos, b_neg) ∈ NonnegDecomposition (Ici 0) (deriv b))
    (hc_dec : (c_pos, c_neg) ∈ NonnegDecomposition (Ici 0) (deriv c)) :
    (∀ i h t₁ y₁ t₂ y₂,
      expDenom ((sir2BoundedProdDest b c bStar cStar hb hc).g i) h t₁ y₁ =
        expDenom ((sir2BoundedProdDest b c bStar cStar hb hc).g i) h t₂ y₂) ∧
      IsPositivityPreserving (sir2PNSFD5 b c b_pos b_neg c_pos c_neg bStar cStar hb hc) ∧
      (∀ (y : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ),
        0 ≤ t → y t ∈ interior (ODE.nonnegOrthant (Fin 2)) →
        (∀ i, ContDiffAt ℝ 3 (fun s ↦ y s i) t) →
        (∀ᶠ s in 𝓝 t, HasDerivAt y (sir2RHS b c s (y s)) s) →
        (fun h ↦ ‖sir2PNSFD5 b c b_pos b_neg c_pos c_neg bStar cStar hb hc h t (y t) - y (t + h)‖)
          =O[𝓝[>] 0] (fun h ↦ h ^ 3)) :=
  ⟨fun i h _ _ _ _ ↦ by
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, expDenom_def,
        sir2BoundedProdDest_g_zero, sir2BoundedProdDest_g_one]; all_goals rfl,
    sir2_scheme_positivity_and_order_two (sir2BoundedProdDest_rhs_eq b c bStar cStar hb hc)
      (fun t ht ↦ ⟨(hb t ht).1, (hc t ht).1⟩) hb_diff hc_diff hb_dec hc_dec
      (fun i ↦ isDenominatorFun_expDenom ((sir2BoundedProdDest b c bStar cStar hb hc).g i))
      (fun _ t _ y _ ↦ iteratedDeriv_two_expDenom_zero _ t y)
      (fun _ t y ↦ (contDiff_expDenom _ t y).contDiffAt)
      (fun _ ↦ isWeightFun_idWeight) (fun _ ↦ contDiff_idWeight.contDiffAt)⟩

/-- **Step-only denominator invariance, unconditional positivity, and `O(h^3)` local error for
`sir2PNSFD6` (`2dPNSFD6`)**. -/
theorem sir2PNSFD6_positivity_and_order_two {b c b_pos b_neg c_pos c_neg : ℝ → ℝ}
    {bStar cStar τ : ℝ} (hτ : 0 < τ)
    (hb : ∀ t ≥ 0, 0 ≤ b t ∧ b t ≤ bStar) (hc : ∀ t ≥ 0, 0 ≤ c t ∧ c t ≤ cStar)
    (hb_diff : ∀ t ≥ 0, DifferentiableAt ℝ b t) (hc_diff : ∀ t ≥ 0, DifferentiableAt ℝ c t)
    (hb_dec : (b_pos, b_neg) ∈ NonnegDecomposition (Ici 0) (deriv b))
    (hc_dec : (c_pos, c_neg) ∈ NonnegDecomposition (Ici 0) (deriv c)) :
    (∀ i h t₁ y₁ t₂ y₂,
      expDenom ((sir2BoundedProdDest b c bStar cStar hb hc).g i) h t₁ y₁ =
        expDenom ((sir2BoundedProdDest b c bStar cStar hb hc).g i) h t₂ y₂) ∧
      IsPositivityPreserving (sir2PNSFD6 b c b_pos b_neg c_pos c_neg bStar cStar τ hb hc) ∧
      (∀ (y : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ),
        0 ≤ t → y t ∈ interior (ODE.nonnegOrthant (Fin 2)) →
        (∀ i, ContDiffAt ℝ 3 (fun s ↦ y s i) t) →
        (∀ᶠ s in 𝓝 t, HasDerivAt y (sir2RHS b c s (y s)) s) →
        (fun h ↦
          ‖sir2PNSFD6 b c b_pos b_neg c_pos c_neg bStar cStar τ hb hc h t (y t) - y (t + h)‖)
          =O[𝓝[>] 0] (fun h ↦ h ^ 3)) :=
  ⟨fun i h _ _ _ _ ↦ by
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, expDenom_def,
        sir2BoundedProdDest_g_zero, sir2BoundedProdDest_g_one]; all_goals rfl,
    sir2_scheme_positivity_and_order_two (sir2BoundedProdDest_rhs_eq b c bStar cStar hb hc)
      (fun t ht ↦ ⟨(hb t ht).1, (hc t ht).1⟩) hb_diff hc_diff hb_dec hc_dec
      (fun i ↦ isDenominatorFun_expDenom ((sir2BoundedProdDest b c bStar cStar hb hc).g i))
      (fun _ t _ y _ ↦ iteratedDeriv_two_expDenom_zero _ t y)
      (fun _ t y ↦ (contDiff_expDenom _ t y).contDiffAt)
      (fun _ ↦ isWeightFun_expWeight hτ) (fun _ ↦ (contDiff_expWeight τ).contDiffAt)⟩

end SixSchemes

/-! ## 2. Bohner–Streipert–Torres Benchmark, Joint Verification, and Nullcline Characterization -/

section BohnerBenchmarkAndRemark

/-- Bohner–Streipert–Torres transmission rate `b(t) = 1 / (1 + t)`. -/
noncomputable def bohnerB (t : ℝ) : ℝ := 1 / (1 + t)

/-- Defining equality for `Papers.arxiv_2510_03420.bohnerB`. -/
theorem bohnerB_def (t : ℝ) : bohnerB t = 1 / (1 + t) := rfl

@[simp, grind =]
theorem bohnerB_apply (t : ℝ) : bohnerB t = 1 / (1 + t) := rfl

/-- Bohner–Streipert–Torres recovery rate `c(t) = 2 / (1 + t)`. -/
noncomputable def bohnerC (t : ℝ) : ℝ := 2 / (1 + t)

/-- Defining equality for `Papers.arxiv_2510_03420.bohnerC`. -/
theorem bohnerC_def (t : ℝ) : bohnerC t = 2 / (1 + t) := rfl

@[simp, grind =]
theorem bohnerC_apply (t : ℝ) : bohnerC t = 2 / (1 + t) := rfl

/-- Exact analytical solution of the Bohner–Streipert–Torres SIR benchmark with initial data
`(y₁₀, y₂₀)`. -/
noncomputable def bohnerExactSol (y₁₀ y₂₀ t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![y₁₀ * ((y₂₀ / y₁₀) + 1 + t) / (((y₂₀ / y₁₀) + 1) * (t + 1)),
      y₂₀ * ((y₂₀ / y₁₀) + 1 + t) / (((y₂₀ / y₁₀) + 1) * (t + 1) ^ 2)]

/-- Defining equality for `Papers.arxiv_2510_03420.bohnerExactSol`. -/
theorem bohnerExactSol_def (y₁₀ y₂₀ t : ℝ) :
    bohnerExactSol y₁₀ y₂₀ t =
      WithLp.toLp 2
        ![y₁₀ * ((y₂₀ / y₁₀) + 1 + t) / (((y₂₀ / y₁₀) + 1) * (t + 1)),
          y₂₀ * ((y₂₀ / y₁₀) + 1 + t) / (((y₂₀ / y₁₀) + 1) * (t + 1) ^ 2)] := rfl

@[simp, grind =]
theorem bohnerExactSol_apply_zero (y₁₀ y₂₀ t : ℝ) :
    bohnerExactSol y₁₀ y₂₀ t 0 =
      y₁₀ * ((y₂₀ / y₁₀) + 1 + t) / (((y₂₀ / y₁₀) + 1) * (t + 1)) := rfl

@[simp, grind =]
theorem bohnerExactSol_apply_one (y₁₀ y₂₀ t : ℝ) :
    bohnerExactSol y₁₀ y₂₀ t 1 =
      y₂₀ * ((y₂₀ / y₁₀) + 1 + t) / (((y₂₀ / y₁₀) + 1) * (t + 1) ^ 2) := rfl

/-- Exact-solution verification for `bohnerExactSol`: for `0 < y₁₀`, `0 < y₂₀`, and `t ≥ 0`,
`bohnerExactSol y₁₀ y₂₀` satisfies the initial condition at `0`, lies in
`interior (ODE.nonnegOrthant (Fin 2))`, is `C^3` in each coordinate at `t`, and solves
`y'(s) = sir2RHS bohnerB bohnerC s (y s)` on a neighborhood of `t`. -/
theorem bohnerExactSol_properties {y₁₀ y₂₀ : ℝ} (hy₁ : 0 < y₁₀) (hy₂ : 0 < y₂₀) :
    bohnerExactSol y₁₀ y₂₀ 0 = WithLp.toLp 2 ![y₁₀, y₂₀] ∧
      ∀ t ≥ 0,
        bohnerExactSol y₁₀ y₂₀ t ∈ interior (ODE.nonnegOrthant (Fin 2)) ∧
          (∀ i, ContDiffAt ℝ 3 (fun s ↦ bohnerExactSol y₁₀ y₂₀ s i) t) ∧
          (∀ᶠ s in 𝓝 t,
            HasDerivAt (bohnerExactSol y₁₀ y₂₀)
              (sir2RHS bohnerB bohnerC s (bohnerExactSol y₁₀ y₂₀ s)) s) := by
  set r : ℝ := y₂₀ / y₁₀ + 1
  have hr_pos : 0 < r := by positivity
  have hr_mul : y₁₀ * r = y₁₀ + y₂₀ := by dsimp only [r]; field_simp [hy₁.ne']; ring
  refine ⟨?_, fun t ht ↦ ⟨?_, ?_, ?_⟩⟩
  · ext i; fin_cases i
    · rw [Fin.zero_eta, bohnerExactSol_apply_zero]
      change y₁₀ * (r + 0) / (r * (0 + 1)) = y₁₀
      field_simp [hr_pos.ne']; ring
    · rw [Fin.mk_one, bohnerExactSol_apply_one]
      change y₂₀ * (r + 0) / (r * (0 + 1) ^ 2) = y₂₀
      field_simp [hr_pos.ne']; ring
  · rw [mem_interior_nonnegOrthant_iff]
    intro i; fin_cases i
    · rw [Fin.zero_eta, bohnerExactSol_apply_zero]; positivity
    · rw [Fin.mk_one, bohnerExactSol_apply_one]; positivity
  · intro i
    have hden1 : r * (t + 1) ≠ 0 := mul_ne_zero hr_pos.ne' (by linarith)
    have hden2 : r * (t + 1) ^ 2 ≠ 0 := mul_ne_zero hr_pos.ne' (pow_ne_zero 2 (by linarith))
    fin_cases i
    · change ContDiffAt ℝ 3 (fun s ↦ y₁₀ * (r + s) / (r * (s + 1))) t
      exact ContDiffAt.div (by fun_prop) (by fun_prop) hden1
    · change ContDiffAt ℝ 3 (fun s ↦ y₂₀ * (r + s) / (r * (s + 1) ^ 2)) t
      exact ContDiffAt.div (by fun_prop) (by fun_prop) hden2
  · filter_upwards [Ioi_mem_nhds (by linarith : (-1 : ℝ) < t)] with s (hs : -1 < s)
    have hs1 : s + 1 ≠ 0 := by linarith
    have hs1' : 1 + s ≠ 0 := by linarith
    have hden1 : r * (s + 1) ≠ 0 := mul_ne_zero hr_pos.ne' hs1
    have hden2 : r * (s + 1) ^ 2 ≠ 0 := mul_ne_zero hr_pos.ne' (pow_ne_zero 2 hs1)
    have hrs_ne : r + s ≠ 0 := by
      have : 0 < y₂₀ / y₁₀ := div_pos hy₂ hy₁
      dsimp only [r]; linarith
    have hsum_id :
        bohnerExactSol y₁₀ y₂₀ s 0 + bohnerExactSol y₁₀ y₂₀ s 1 =
          y₁₀ * (r + s) ^ 2 / (r * (s + 1) ^ 2) := by
      rw [bohnerExactSol_apply_zero, bohnerExactSol_apply_one]
      change y₁₀ * (r + s) / (r * (s + 1)) + y₂₀ * (r + s) / (r * (s + 1) ^ 2) = _
      have hy2_eq : y₂₀ = y₁₀ * (r - 1) := by linear_combination -hr_mul
      rw [hy2_eq]
      field_simp [hr_pos.ne', hs1]; ring
    have hinc_id :
        bohnerB s * bohnerExactSol y₁₀ y₂₀ s 0 * bohnerExactSol y₁₀ y₂₀ s 1 /
          (bohnerExactSol y₁₀ y₂₀ s 0 + bohnerExactSol y₁₀ y₂₀ s 1) =
          y₂₀ / (r * (s + 1) ^ 2) := by
      rw [hsum_id, bohnerB_apply, bohnerExactSol_apply_zero, bohnerExactSol_apply_one]
      change 1 / (1 + s) * (y₁₀ * (r + s) / (r * (s + 1))) *
        (y₂₀ * (r + s) / (r * (s + 1) ^ 2)) / (y₁₀ * (r + s) ^ 2 / (r * (s + 1) ^ 2)) = _
      have h1s : 1 + s = s + 1 := add_comm 1 s
      rw [h1s]
      field_simp [hy₁.ne', hr_pos.ne', hs1, hrs_ne]
    refine hasDerivAt_euclideanSpace_sir fun i ↦ ?_
    fin_cases i
    · have hnum : HasDerivAt (fun u : ℝ ↦ y₁₀ * (r + u)) y₁₀ s := by
        convert ((hasDerivAt_id' s).const_add r).const_mul y₁₀ using 1; ring
      have hden : HasDerivAt (fun u : ℝ ↦ r * (u + 1)) r s := by
        convert ((hasDerivAt_id' s).add_const (1 : ℝ)).const_mul r using 1; ring
      refine (hnum.div hden hden1).congr_deriv ?_
      dsimp only
      rw [Fin.zero_eta, sir2RHS_apply_zero,
        show -bohnerB s * bohnerExactSol y₁₀ y₂₀ s 0 * bohnerExactSol y₁₀ y₂₀ s 1 /
            (bohnerExactSol y₁₀ y₂₀ s 0 + bohnerExactSol y₁₀ y₂₀ s 1) =
          -(bohnerB s * bohnerExactSol y₁₀ y₂₀ s 0 * bohnerExactSol y₁₀ y₂₀ s 1 /
            (bohnerExactSol y₁₀ y₂₀ s 0 + bohnerExactSol y₁₀ y₂₀ s 1)) by ring,
        hinc_id]
      have hy2_eq : y₂₀ = y₁₀ * (r - 1) := by linear_combination -hr_mul
      rw [hy2_eq]
      field_simp [hr_pos.ne', hs1]; ring
    · have hnum : HasDerivAt (fun u : ℝ ↦ y₂₀ * (r + u)) y₂₀ s := by
        convert ((hasDerivAt_id' s).const_add r).const_mul y₂₀ using 1; ring
      have hden : HasDerivAt (fun u : ℝ ↦ r * (u + 1) ^ 2) (2 * r * (s + 1)) s := by
        have hp : HasDerivAt (fun u : ℝ ↦ (u + 1) ^ 2) (2 * (s + 1)) s := by
          convert ((hasDerivAt_id' s).add_const (1 : ℝ)).pow 2 using 1; ring
        convert hp.const_mul r using 1; ring
      refine (hnum.div hden hden2).congr_deriv ?_
      dsimp only
      rw [Fin.mk_one, sir2RHS_apply_one, hinc_id, bohnerC_apply, bohnerExactSol_apply_one]
      have h1s : 1 + s = s + 1 := add_comm 1 s
      rw [h1s]
      change _ = y₂₀ / (r * (s + 1) ^ 2) - 2 / (s + 1) * (y₂₀ * (r + s) / (r * (s + 1) ^ 2))
      field_simp [hr_pos.ne', hs1]

/-- Initial-condition evaluation `bohnerExactSol y₁₀ y₂₀ 0 = WithLp.toLp 2 ![y₁₀, y₂₀]` for
`0 < y₁₀` and `0 < y₂₀`. -/
theorem bohnerExactSol_zero {y₁₀ y₂₀ : ℝ} (hy₁ : 0 < y₁₀) (hy₂ : 0 < y₂₀) :
    bohnerExactSol y₁₀ y₂₀ 0 = WithLp.toLp 2 ![y₁₀, y₂₀] :=
  (bohnerExactSol_properties hy₁ hy₂).1

/-- Strict positivity `bohnerExactSol y₁₀ y₂₀ t ∈ interior (ODE.nonnegOrthant (Fin 2))` for
`0 < y₁₀`, `0 < y₂₀`, and `t ≥ 0`. -/
theorem bohnerExactSol_mem_interior_nonnegOrthant {y₁₀ y₂₀ t : ℝ}
    (hy₁ : 0 < y₁₀) (hy₂ : 0 < y₂₀) (ht : 0 ≤ t) :
    bohnerExactSol y₁₀ y₂₀ t ∈ interior (ODE.nonnegOrthant (Fin 2)) :=
  ((bohnerExactSol_properties hy₁ hy₂).2 t ht).1

/-- Coordinatewise `C^3` regularity `ContDiffAt ℝ 3 (fun s ↦ bohnerExactSol y₁₀ y₂₀ s i) t` for
`0 < y₁₀`, `0 < y₂₀`, and `t ≥ 0`. -/
theorem contDiffAt_bohnerExactSol_coord {y₁₀ y₂₀ t : ℝ}
    (hy₁ : 0 < y₁₀) (hy₂ : 0 < y₂₀) (ht : 0 ≤ t) (i : Fin 2) :
    ContDiffAt ℝ 3 (fun s ↦ bohnerExactSol y₁₀ y₂₀ s i) t :=
  ((bohnerExactSol_properties hy₁ hy₂).2 t ht).2.1 i

/-- Local ODE solution certificate `∀ᶠ s in 𝓝 t, HasDerivAt (bohnerExactSol y₁₀ y₂₀) ...` for
`0 < y₁₀`, `0 < y₂₀`, and `t ≥ 0`. -/
theorem eventually_hasDerivAt_bohnerExactSol {y₁₀ y₂₀ t : ℝ}
    (hy₁ : 0 < y₁₀) (hy₂ : 0 < y₂₀) (ht : 0 ≤ t) :
    ∀ᶠ s in 𝓝 t,
      HasDerivAt (bohnerExactSol y₁₀ y₂₀)
        (sir2RHS bohnerB bohnerC s (bohnerExactSol y₁₀ y₂₀ s)) s :=
  ((bohnerExactSol_properties hy₁ hy₂).2 t ht).2.2

/-- Non-degenerate joint-hypothesis witness for `sir2BoundedProdDest` on the
Bohner–Streipert–Torres parameters `(bohnerB, bohnerC)` with `bStar = 1`, `cStar = 2`, at
`t = 0` and `y₀ = (4/5, 1/5)`: both uniform bounds hold for `t ≥ 0`, all production and destruction
rates `f_i(0, y₀)` and `g_i(0, y₀)` are strictly positive, and `S.rhs 0 y₀` agrees with
`sir2RHS bohnerB bohnerC 0 y₀`. -/
theorem sir2BoundedProdDest_bohner_witness :
    let hbB : ∀ t ≥ 0, 0 ≤ bohnerB t ∧ bohnerB t ≤ 1 := fun t ht ↦
      ⟨by rw [bohnerB_apply]; positivity,
        by rw [bohnerB_apply, div_le_one (by linarith)]; linarith⟩
    let hcB : ∀ t ≥ 0, 0 ≤ bohnerC t ∧ bohnerC t ≤ 2 := fun t ht ↦
      ⟨by rw [bohnerC_apply]; positivity,
        by rw [bohnerC_apply, div_le_iff₀ (by linarith)]; linarith⟩
    let S := sir2BoundedProdDest bohnerB bohnerC 1 2 hbB hcB
    let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4 / 5, 1 / 5]
    y₀ ∈ interior (ODE.nonnegOrthant (Fin 2)) ∧
      S.f 0 0 y₀ = 16 / 25 ∧ 0 < S.f 0 0 y₀ ∧
      S.f 1 0 y₀ = 4 / 25 ∧ 0 < S.f 1 0 y₀ ∧
      S.g 0 0 y₀ = 1 ∧ S.g 1 0 y₀ = 2 ∧
      S.rhs 0 y₀ = sir2RHS bohnerB bohnerC 0 y₀ := by
  intro hbB hcB S y₀
  have hy₀ : y₀ ∈ interior (ODE.nonnegOrthant (Fin 2)) := by
    rw [mem_interior_nonnegOrthant_iff]
    intro i; fin_cases i <;> simp [y₀]
  have hf0 : S.f 0 0 y₀ = 16 / 25 := by
    dsimp only [S, y₀]
    rw [sir2BoundedProdDest_f_zero, bohnerB_apply]
    norm_num
  have hf1 : S.f 1 0 y₀ = 4 / 25 := by
    dsimp only [S, y₀]
    rw [sir2BoundedProdDest_f_one, bohnerB_apply, bohnerC_apply]
    norm_num
  refine ⟨hy₀, hf0, by linarith, hf1, by linarith, ?_, ?_, ?_⟩
  · dsimp only [S]; rw [sir2BoundedProdDest_g_zero]
  · dsimp only [S]; rw [sir2BoundedProdDest_g_one]
  · dsimp only [S]; rw [sir2BoundedProdDest_rhs_eq]

/-! ### Grid Errors and Empirical Rates of Convergence -/

/-- Discrete $\ell_1$ grid error at terminal time `T` for `N` uniform steps of size `h = T / N`,
corresponding to `err(Δt) = |y_1^N - y_1(t_N)| + |y_2^N - y_2(t_N)|` (`t_N = T`, `Δt = T / N`) in
`arXiv:2510.03420v1`. -/
noncomputable def sir2GridError
    (step : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (y₀ : EuclideanSpace ℝ (Fin 2)) (yExact : ℝ → EuclideanSpace ℝ (Fin 2))
    (T : ℝ) (N : ℕ) : ℝ :=
  let h : ℝ := T / (N : ℝ)
  |nsfdTrajectory step h y₀ N 0 - yExact T 0| +
    |nsfdTrajectory step h y₀ N 1 - yExact T 1|

/-- Defining equality for `Papers.arxiv_2510_03420.sir2GridError`. -/
theorem sir2GridError_def
    (step : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (y₀ : EuclideanSpace ℝ (Fin 2)) (yExact : ℝ → EuclideanSpace ℝ (Fin 2))
    (T : ℝ) (N : ℕ) :
    sir2GridError step y₀ yExact T N =
      |nsfdTrajectory step (T / (N : ℝ)) y₀ N 0 - yExact T 0| +
        |nsfdTrajectory step (T / (N : ℝ)) y₀ N 1 - yExact T 1| := rfl

@[simp, grind =]
theorem sir2GridError_apply
    (step : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (y₀ : EuclideanSpace ℝ (Fin 2)) (yExact : ℝ → EuclideanSpace ℝ (Fin 2))
    (T : ℝ) (N : ℕ) :
    sir2GridError step y₀ yExact T N =
      |nsfdTrajectory step (T / (N : ℝ)) y₀ N 0 - yExact T 0| +
        |nsfdTrajectory step (T / (N : ℝ)) y₀ N 1 - yExact T 1| := rfl

/-- Nonnegativity `0 ≤ sir2GridError step y₀ yExact T N` of the discrete $\ell_1$ grid error. -/
theorem sir2GridError_nonneg
    (step : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (y₀ : EuclideanSpace ℝ (Fin 2)) (yExact : ℝ → EuclideanSpace ℝ (Fin 2))
    (T : ℝ) (N : ℕ) :
    0 ≤ sir2GridError step y₀ yExact T N := by
  rw [sir2GridError_apply]
  positivity

/-- Upper bound relating the discrete $\ell_1$ grid error `sir2GridError` to the Euclidean norm on
`EuclideanSpace ℝ (Fin 2)`:
`sir2GridError step y₀ yExact T N ≤ √2 * ‖nsfdTrajectory step (T / N) y₀ N - yExact T‖`. -/
theorem sir2GridError_le_sqrt_two_mul_norm
    (step : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (y₀ : EuclideanSpace ℝ (Fin 2)) (yExact : ℝ → EuclideanSpace ℝ (Fin 2))
    (T : ℝ) (N : ℕ) :
    sir2GridError step y₀ yExact T N ≤
      Real.sqrt 2 * ‖nsfdTrajectory step (T / (N : ℝ)) y₀ N - yExact T‖ := by
  set d : EuclideanSpace ℝ (Fin 2) := nsfdTrajectory step (T / (N : ℝ)) y₀ N - yExact T
  have hnorm_sq : ‖d‖ ^ 2 = d 0 ^ 2 + d 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hsq : sir2GridError step y₀ yExact T N ^ 2 ≤ (Real.sqrt 2 * ‖d‖) ^ 2 := by
    rw [sir2GridError_apply, mul_pow, Real.sq_sqrt (by norm_num), hnorm_sq]
    change (|d 0| + |d 1|) ^ 2 ≤ 2 * (d 0 ^ 2 + d 1 ^ 2)
    have hcross : 0 ≤ (|d 0| - |d 1|) ^ 2 := sq_nonneg _
    nlinarith [sq_abs (d 0), sq_abs (d 1)]
  have hL : 0 ≤ sir2GridError step y₀ yExact T N := sir2GridError_nonneg step y₀ yExact T N
  have hR : 0 ≤ Real.sqrt 2 * ‖d‖ := by positivity
  by_contra hlt
  push Not at hlt
  nlinarith

/-- Lower bound `‖nsfdTrajectory step (T / N) y₀ N - yExact T‖ ≤ sir2GridError step y₀ yExact T N`
comparing the Euclidean terminal error to the $\ell_1$ grid error. -/
theorem norm_le_sir2GridError
    (step : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (y₀ : EuclideanSpace ℝ (Fin 2)) (yExact : ℝ → EuclideanSpace ℝ (Fin 2))
    (T : ℝ) (N : ℕ) :
    ‖nsfdTrajectory step (T / (N : ℝ)) y₀ N - yExact T‖ ≤
      sir2GridError step y₀ yExact T N := by
  set d : EuclideanSpace ℝ (Fin 2) := nsfdTrajectory step (T / (N : ℝ)) y₀ N - yExact T
  have hnorm_sq : ‖d‖ ^ 2 = d 0 ^ 2 + d 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hsq : ‖d‖ ^ 2 ≤ sir2GridError step y₀ yExact T N ^ 2 := by
    rw [hnorm_sq, sir2GridError_apply]
    change d 0 ^ 2 + d 1 ^ 2 ≤ (|d 0| + |d 1|) ^ 2
    nlinarith [sq_abs (d 0), sq_abs (d 1), abs_nonneg (d 0), abs_nonneg (d 1)]
  have hL : 0 ≤ ‖d‖ := norm_nonneg d
  have hR : 0 ≤ sir2GridError step y₀ yExact T N := sir2GridError_nonneg step y₀ yExact T N
  by_contra hlt
  push Not at hlt
  nlinarith

/-- **Global second-order `O((T / N)^2)` bound on `sir2GridError`** under the tube-Lipschitz
and uniform third-order local truncation error hypotheses of
`nsfdTrajectory_global_error_order_two`. -/
theorem sir2GridError_global_error_order_two
    {step : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {yExact : ℝ → EuclideanSpace ℝ (Fin 2)} {T r h₀ Λ C_loc : ℝ}
    (hT : 0 < T) (hr : 0 < r) (hh₀ : 0 < h₀) (hΛ : 0 ≤ Λ) (hC : 0 ≤ C_loc)
    (hLip : ∀ h ∈ Ioc 0 h₀, ∀ t ∈ Icc 0 (T - h),
      ∀ u v : EuclideanSpace ℝ (Fin 2), ‖u - yExact t‖ ≤ r → ‖v - yExact t‖ ≤ r →
        ‖step h t u - step h t v‖ ≤ (1 + h * Λ) * ‖u - v‖)
    (hLoc : ∀ h ∈ Ioc 0 h₀, ∀ t ∈ Icc 0 (T - h),
      ‖step h t (yExact t) - yExact (t + h)‖ ≤ C_loc * h ^ 3) :
    ∃ h₁ > 0, ∃ C_err ≥ 0, ∀ N : ℕ, 0 < N → T / (N : ℝ) ≤ h₁ →
      sir2GridError step (yExact 0) yExact T N ≤ C_err * (T / (N : ℝ)) ^ 2 := by
  obtain ⟨h₁, hh₁, C_glob, hC_glob, hglob⟩ :=
    nsfdTrajectory_global_error_order_two hT hr hh₀ hΛ hC hLip hLoc
  refine ⟨h₁, hh₁, Real.sqrt 2 * C_glob, by positivity, fun N hN hstep ↦ ?_⟩
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hTN : (N : ℝ) * (T / (N : ℝ)) = T := mul_div_cancel₀ T hN_ne
  have hnorm := hglob N hN hstep N le_rfl
  rw [hTN] at hnorm
  calc sir2GridError step (yExact 0) yExact T N
    _ ≤ Real.sqrt 2 * ‖nsfdTrajectory step (T / (N : ℝ)) (yExact 0) N - yExact T‖ :=
          sir2GridError_le_sqrt_two_mul_norm step (yExact 0) yExact T N
    _ ≤ Real.sqrt 2 * (C_glob * (T / (N : ℝ)) ^ 2) := by gcongr
    _ = (Real.sqrt 2 * C_glob) * (T / (N : ℝ)) ^ 2 := by ring

/-- Empirical rate of convergence (ROC) between two step sizes `h₁` and `h₂` for an error
profile `err : ℝ → ℝ`: `ROC = log_{h₁ / h₂}(err h₁ / err h₂) = log(err h₁ / err h₂) / log(h₁ / h₂)`.
-/
noncomputable def sir2ROC (err : ℝ → ℝ) (h₁ h₂ : ℝ) : ℝ :=
  Real.log (err h₁ / err h₂) / Real.log (h₁ / h₂)

/-- Defining equality for `Papers.arxiv_2510_03420.sir2ROC`. -/
theorem sir2ROC_def (err : ℝ → ℝ) (h₁ h₂ : ℝ) :
    sir2ROC err h₁ h₂ = Real.log (err h₁ / err h₂) / Real.log (h₁ / h₂) := rfl

@[simp, grind =]
theorem sir2ROC_apply (err : ℝ → ℝ) (h₁ h₂ : ℝ) :
    sir2ROC err h₁ h₂ = Real.log (err h₁ / err h₂) / Real.log (h₁ / h₂) := rfl

/-- Symmetry of `sir2ROC` under swapping step sizes `h₁` and `h₂`. -/
theorem sir2ROC_symm (err : ℝ → ℝ) (h₁ h₂ : ℝ) :
    sir2ROC err h₁ h₂ = sir2ROC err h₂ h₁ := by
  rw [sir2ROC_apply, sir2ROC_apply,
    ← inv_div (err h₂) (err h₁), Real.log_inv,
    ← inv_div h₂ h₁, Real.log_inv]
  ring

/-- Exact recovery of the convergence order `p` by `sir2ROC` for a pure power-law error profile
`err h = C * h ^ p` (`C > 0`, `h₁ > 0`, `h₂ > 0`, `h₁ ≠ h₂`). -/
theorem sir2ROC_of_order {C p h₁ h₂ : ℝ}
    (hC : 0 < C) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hne : h₁ ≠ h₂) :
    sir2ROC (fun h ↦ C * h ^ p) h₁ h₂ = p := by
  rw [sir2ROC_apply]
  have hratio_err : (C * h₁ ^ p) / (C * h₂ ^ p) = (h₁ / h₂) ^ p := by
    rw [mul_div_mul_left _ _ hC.ne', Real.div_rpow hh₁.le hh₂.le]
  have hdiv_pos : 0 < h₁ / h₂ := div_pos hh₁ hh₂
  have hdiv_ne_one : h₁ / h₂ ≠ 1 := fun h ↦ hne (by have := (div_eq_iff hh₂.ne').mp h; linarith)
  have hlog_ne : Real.log (h₁ / h₂) ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hdiv_pos hdiv_ne_one
  rw [hratio_err, Real.log_rpow hdiv_pos, mul_div_cancel_right₀ p hlog_ne]

/-- Natural-power specialization of `sir2ROC_of_order`: for `err h = C * h ^ p` (`C > 0`,
`p : ℕ`), `sir2ROC` between distinct positive step sizes `h₁, h₂` equals `(p : ℝ)`. -/
theorem sir2ROC_of_nat_pow {C h₁ h₂ : ℝ} {p : ℕ}
    (hC : 0 < C) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hne : h₁ ≠ h₂) :
    sir2ROC (fun h ↦ C * h ^ p) h₁ h₂ = (p : ℝ) := by
  simpa only [Real.rpow_natCast] using sir2ROC_of_order (p := (p : ℝ)) hC hh₁ hh₂ hne

/-- **Discrepancy witness for setting `cStar` equal to `max_{t ≥ 0} b(t)`**: on the
Bohner–Streipert–Torres rates `(bohnerB, bohnerC)`, the transmission rate `bohnerB` attains its
maximum `1` on `[0, ∞)` at `t = 0`, yet choosing `cStar = 1` makes the second shifted production
rate `f_2(t, y) = b(t) y_0 y_1 / (y_0 + y_1) - c(t) y_1 + cStar y_1` equal to `-1 / 25 < 0` at
`t = 0` and `y = (4/5, 1/5) ∈ interior (ODE.nonnegOrthant (Fin 2))`, so no
`ProductionDestructionSystem 2` can have `f 1` equal to `f_2`. -/
theorem sir2_printed_b1_discrepancy :
    let cStar_printed : ℝ := 1
    let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4 / 5, 1 / 5]
    let f2_printed : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun t y ↦ bohnerB t * y 0 * y 1 / (y 0 + y 1) - bohnerC t * y 1 + cStar_printed * y 1
    bohnerB 0 = cStar_printed ∧
      (∀ t ≥ 0, bohnerB t ≤ cStar_printed) ∧
      y₀ ∈ interior (ODE.nonnegOrthant (Fin 2)) ∧
      f2_printed 0 y₀ = -1 / 25 ∧
      f2_printed 0 y₀ < 0 ∧
      ¬ (∃ S : ProductionDestructionSystem 2, S.f 1 = f2_printed) := by
  intro cStar_printed y₀ f2_printed
  have hy₀ : y₀ ∈ interior (ODE.nonnegOrthant (Fin 2)) := by
    rw [mem_interior_nonnegOrthant_iff]
    intro i; fin_cases i <;> simp [y₀]
  have hf2_val : f2_printed 0 y₀ = -1 / 25 := by
    dsimp only [f2_printed, cStar_printed, y₀]
    rw [bohnerB_apply, bohnerC_apply]
    norm_num
  refine ⟨by rw [bohnerB_apply]; norm_num, fun t ht ↦ ?_, hy₀, hf2_val, by linarith, ?_⟩
  · dsimp only [cStar_printed]
    rw [bohnerB_apply, div_le_one (by linarith)]
    linarith
  · rintro ⟨S, hSf⟩
    have hnonneg := S.f_nonneg 1 0 le_rfl y₀ hy₀
    rw [hSf, hf2_val] at hnonneg
    norm_num at hnonneg

/-- **Discrepancy witness for the recovery rate `c_printed(t) = 2 / (2 + t)`**:
at `(y₁₀, y₂₀) = (4/5, 1/5)` and `t = 0`, the derivative of `bohnerExactSol (4/5) (1/5) · 1`
differs from `sir2RHS bohnerB (fun t ↦ 2 / (2 + t)) 0 ... 1`. -/
theorem not_bohnerExactSol_printed_c :
    let c_printed : ℝ → ℝ := fun t ↦ 2 / (2 + t)
    deriv (fun s ↦ bohnerExactSol (4 / 5) (1 / 5) s 1) 0 ≠
      sir2RHS bohnerB c_printed 0 (bohnerExactSol (4 / 5) (1 / 5) 0) 1 := by
  intro c_printed
  have hd_vec := ((bohnerExactSol_properties (y₁₀ := 4 / 5) (y₂₀ := 1 / 5)
    (by norm_num) (by norm_num)).2 0 le_rfl).2.2.self_of_nhds
  have hd_one : HasDerivAt (fun s ↦ bohnerExactSol (4 / 5) (1 / 5) s 1)
      (sir2RHS bohnerB bohnerC 0 (bohnerExactSol (4 / 5) (1 / 5) 0) 1) 0 := by
    change HasDerivAt (EuclideanSpace.proj (1 : Fin 2) ∘ bohnerExactSol (4 / 5) (1 / 5))
      (EuclideanSpace.proj (1 : Fin 2)
        (sir2RHS bohnerB bohnerC 0 (bohnerExactSol (4 / 5) (1 / 5) 0))) 0
    exact (EuclideanSpace.proj (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 hd_vec
  rw [hd_one.deriv, sir2RHS_apply_one, sir2RHS_apply_one, bohnerB_apply, bohnerC_apply,
    bohnerExactSol_apply_zero, bohnerExactSol_apply_one]
  dsimp only [c_printed]; norm_num

/-- **Joint intended-domain verification of all six SIR NSFD schemes (`2dPNSFD1`–`2dPNSFD6`)** on
the Bohner–Streipert–Torres benchmark `(4/5, 1/5)` with `bohnerB`, `bohnerC`, `bStar = 1`,
`cStar = 2`, and `τ = 5`: all six schemes simultaneously satisfy `IsPositivityPreserving` and
`O(h^3)` local truncation error along `bohnerExactSol (4/5) (1/5)` at every `t ≥ 0`. -/
theorem bohner_benchmark_all_six_schemes_verified :
    let b_pos : ℝ → ℝ := fun _ ↦ 0
    let b_neg : ℝ → ℝ := fun t ↦ 1 / (1 + t) ^ 2
    let c_pos : ℝ → ℝ := fun _ ↦ 0
    let c_neg : ℝ → ℝ := fun t ↦ 2 / (1 + t) ^ 2
    let hb : ∀ t ≥ 0, 0 ≤ bohnerB t := fun t ht ↦ by rw [bohnerB_apply]; positivity
    let hc : ∀ t ≥ 0, 0 ≤ bohnerC t := fun t ht ↦ by rw [bohnerC_apply]; positivity
    let hbB : ∀ t ≥ 0, 0 ≤ bohnerB t ∧ bohnerB t ≤ 1 := fun t ht ↦
      ⟨hb t ht, by rw [bohnerB_apply, div_le_one (by linarith)]; linarith⟩
    let hcB : ∀ t ≥ 0, 0 ≤ bohnerC t ∧ bohnerC t ≤ 2 := fun t ht ↦
      ⟨hc t ht, by rw [bohnerC_apply, div_le_iff₀ (by linarith)]; linarith⟩
    let y := bohnerExactSol (4 / 5) (1 / 5)
    let s1 := sir2PNSFD1 bohnerB bohnerC b_pos b_neg c_pos c_neg hb hc
    let s2 := sir2PNSFD2 bohnerB bohnerC b_pos b_neg c_pos c_neg hb hc
    let s3 := sir2PNSFD3 bohnerB bohnerC b_pos b_neg c_pos c_neg 5 hb hc
    let s4 := sir2PNSFD4 bohnerB bohnerC b_pos b_neg c_pos c_neg 1 2 hbB hcB
    let s5 := sir2PNSFD5 bohnerB bohnerC b_pos b_neg c_pos c_neg 1 2 hbB hcB
    let s6 := sir2PNSFD6 bohnerB bohnerC b_pos b_neg c_pos c_neg 1 2 5 hbB hcB
    (IsPositivityPreserving s1 ∧ IsPositivityPreserving s2 ∧ IsPositivityPreserving s3 ∧
      IsPositivityPreserving s4 ∧ IsPositivityPreserving s5 ∧ IsPositivityPreserving s6) ∧
      ∀ t ≥ 0,
        ((fun h ↦ ‖s1 h t (y t) - y (t + h)‖) =O[𝓝[>] 0] (fun h ↦ h ^ 3)) ∧
        ((fun h ↦ ‖s2 h t (y t) - y (t + h)‖) =O[𝓝[>] 0] (fun h ↦ h ^ 3)) ∧
        ((fun h ↦ ‖s3 h t (y t) - y (t + h)‖) =O[𝓝[>] 0] (fun h ↦ h ^ 3)) ∧
        ((fun h ↦ ‖s4 h t (y t) - y (t + h)‖) =O[𝓝[>] 0] (fun h ↦ h ^ 3)) ∧
        ((fun h ↦ ‖s5 h t (y t) - y (t + h)‖) =O[𝓝[>] 0] (fun h ↦ h ^ 3)) ∧
        ((fun h ↦ ‖s6 h t (y t) - y (t + h)‖) =O[𝓝[>] 0] (fun h ↦ h ^ 3)) := by
  intro b_pos b_neg c_pos c_neg hb hc hbB hcB y s1 s2 s3 s4 s5 s6
  have hb_hd : ∀ t ≥ (0 : ℝ), HasDerivAt bohnerB (-1 / (1 + t) ^ 2) t := fun t ht ↦ by
    have h1t : 1 + t ≠ 0 := by linarith
    have hd : HasDerivAt (fun s : ℝ ↦ (1 + s)⁻¹) (-(1 / (1 + t) ^ 2)) t := by
      convert ((hasDerivAt_id' t).const_add (1 : ℝ)).inv h1t using 1; ring
    convert hd using 1
    · ext s; simp [bohnerB_apply, one_div]
    · ring
  have hc_hd : ∀ t ≥ (0 : ℝ), HasDerivAt bohnerC (-2 / (1 + t) ^ 2) t := fun t ht ↦ by
    have heq : bohnerC = fun s ↦ 2 * bohnerB s := by
      ext s; simp [bohnerB_apply, bohnerC_apply]; ring
    rw [heq]; convert (hb_hd t ht).const_mul 2 using 1; ring
  have hb_diff : ∀ t ≥ 0, DifferentiableAt ℝ bohnerB t := fun t ht ↦ (hb_hd t ht).differentiableAt
  have hc_diff : ∀ t ≥ 0, DifferentiableAt ℝ bohnerC t := fun t ht ↦ (hc_hd t ht).differentiableAt
  have hb_dec : (b_pos, b_neg) ∈ NonnegDecomposition (Ici 0) (deriv bohnerB) :=
    mem_nonnegDecomposition_iff.mpr
      ⟨fun _ _ ↦ le_rfl, fun t _ ↦ by dsimp [b_neg]; positivity,
        fun t ht ↦ by rw [(hb_hd t ht).deriv]; dsimp [b_pos, b_neg]; ring⟩
  have hc_dec : (c_pos, c_neg) ∈ NonnegDecomposition (Ici 0) (deriv bohnerC) :=
    mem_nonnegDecomposition_iff.mpr
      ⟨fun _ _ ↦ le_rfl, fun t _ ↦ by dsimp [c_neg]; positivity,
        fun t ht ↦ by rw [(hc_hd t ht).deriv]; dsimp [c_pos, c_neg]; ring⟩
  have h1 := sir2PNSFD1_positivity_and_order_two hb hc hb_diff hc_diff hb_dec hc_dec
  have h2 := sir2PNSFD2_positivity_and_order_two hb hc hb_diff hc_diff hb_dec hc_dec
  have h3 := sir2PNSFD3_positivity_and_order_two (by norm_num : (0 : ℝ) < 5)
    hb hc hb_diff hc_diff hb_dec hc_dec
  have h4 := sir2PNSFD4_positivity_and_order_two hbB hcB hb_diff hc_diff hb_dec hc_dec
  have h5 := sir2PNSFD5_positivity_and_order_two hbB hcB hb_diff hc_diff hb_dec hc_dec
  have h6 := sir2PNSFD6_positivity_and_order_two (by norm_num : (0 : ℝ) < 5)
    hbB hcB hb_diff hc_diff hb_dec hc_dec
  have hy_prop := (bohnerExactSol_properties (y₁₀ := 4 / 5) (y₂₀ := 1 / 5)
    (by norm_num) (by norm_num)).2
  refine ⟨⟨h1.1, h2.1, h3.1, h4.2.1, h5.2.1, h6.2.1⟩, fun t ht ↦ ?_⟩
  obtain ⟨hyt, hy_cd, hy_sol⟩ := hy_prop t ht
  exact ⟨h1.2 y t ht hyt hy_cd hy_sol, h2.2 y t ht hyt hy_cd hy_sol,
    h3.2 y t ht hyt hy_cd hy_sol, h4.2.2 y t ht hyt hy_cd hy_sol,
    h5.2.2 y t ht hyt hy_cd hy_sol, h6.2.2 y t ht hyt hy_cd hy_sol⟩

/-- **Infected-compartment nullcline characterization**: for any interior positive state
`y ∈ interior (ODE.nonnegOrthant (Fin 2))`, `sir2RHS b c t y 1 ≠ 0` if and only if
`(b t - c t) * y 0 ≠ c t * y 1`. -/
theorem sir2RHS_snd_ne_zero_iff {b c : ℝ → ℝ} {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ interior (ODE.nonnegOrthant (Fin 2))) :
    sir2RHS b c t y 1 ≠ 0 ↔ (b t - c t) * y 0 ≠ c t * y 1 := by
  have hy0 : 0 < y 0 := mem_interior_nonnegOrthant_iff.mp hy 0
  have hy1 : 0 < y 1 := mem_interior_nonnegOrthant_iff.mp hy 1
  have hsum : y 0 + y 1 ≠ 0 := (add_pos hy0 hy1).ne'
  rw [sir2RHS_apply_one]
  have hid : b t * y 0 * y 1 / (y 0 + y 1) - c t * y 1 =
      ((b t - c t) * y 0 - c t * y 1) * y 1 / (y 0 + y 1) := by
    field_simp [hsum]; ring
  rw [hid, ne_eq, div_eq_zero_iff, not_or, mul_eq_zero, not_or, sub_eq_zero]
  exact ⟨fun h ↦ h.1.1, fun h ↦ ⟨⟨h, hy1.ne'⟩, hsum⟩⟩

/-- **Susceptible-compartment nonvanishing characterization**: for any interior positive state
`y ∈ interior (ODE.nonnegOrthant (Fin 2))`, `sir2RHS b c t y 0 ≠ 0` if and only if `b t ≠ 0`. -/
theorem sir2RHS_fst_ne_zero_iff {b c : ℝ → ℝ} {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ interior (ODE.nonnegOrthant (Fin 2))) :
    sir2RHS b c t y 0 ≠ 0 ↔ b t ≠ 0 := by
  have hy0 : 0 < y 0 := mem_interior_nonnegOrthant_iff.mp hy 0
  have hy1 : 0 < y 1 := mem_interior_nonnegOrthant_iff.mp hy 1
  have hsum : y 0 + y 1 ≠ 0 := (add_pos hy0 hy1).ne'
  rw [sir2RHS_apply_zero, ne_eq, div_eq_zero_iff, mul_eq_zero, mul_eq_zero, neg_eq_zero]
  simp [hy0.ne', hy1.ne', hsum]

/-- On the Bohner–Streipert–Torres rates `(bohnerB, bohnerC)`, both right-hand side components
are nonzero throughout `[0, ∞) × interior (ODE.nonnegOrthant (Fin 2))`. -/
theorem sir2RHS_bohner_ne_zero {t : ℝ} (ht : 0 ≤ t) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ interior (ODE.nonnegOrthant (Fin 2))) :
    sir2RHS bohnerB bohnerC t y 0 ≠ 0 ∧ sir2RHS bohnerB bohnerC t y 1 ≠ 0 := by
  have hy0 : 0 < y 0 := mem_interior_nonnegOrthant_iff.mp hy 0
  have hy1 : 0 < y 1 := mem_interior_nonnegOrthant_iff.mp hy 1
  have h1t : 0 < 1 + t := by linarith
  refine ⟨(sir2RHS_fst_ne_zero_iff hy).mpr ?_, (sir2RHS_snd_ne_zero_iff hy).mpr ?_⟩
  · rw [bohnerB_apply]; positivity
  · rw [bohnerB_apply, bohnerC_apply]
    have hneg : (1 / (1 + t) - 2 / (1 + t)) * y 0 < 0 := by
      have hsub : 1 / (1 + t) - 2 / (1 + t) = -(1 / (1 + t)) := by ring
      rw [hsub]; nlinarith [div_pos one_pos h1t]
    have hpos : 0 < 2 / (1 + t) * y 1 := by positivity
    linarith

/-- **Nullcline witness for Remark 4.1**: with positive constant rates `b(t) = 2` and `c(t) = 1`
and interior state `y = (1, 1) ∈ interior (ODE.nonnegOrthant (Fin 2))`, the infected-compartment
nullcline condition `(b t - c t) * y 0 = c t * y 1` holds (so `sir2RHS b c 0 y 1 = 0`, violating
the Remark 4.1 applicability condition for Section 2 schemes), whereas `sir2PNSFD1` still remains
unconditionally positivity-preserving and second-order consistent. -/
theorem sir2RHS_snd_nullcline_witness :
    let b : ℝ → ℝ := fun _ ↦ 2
    let c : ℝ → ℝ := fun _ ↦ 1
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    y ∈ interior (ODE.nonnegOrthant (Fin 2)) ∧
      sir2RHS b c 0 y 1 = 0 ∧
      IsPositivityPreserving (sir2PNSFD1 b c (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)) := by
  intro b c y
  have hy : y ∈ interior (ODE.nonnegOrthant (Fin 2)) := by
    rw [mem_interior_nonnegOrthant_iff]
    intro i; fin_cases i <;> simp [y]
  have hz : sir2RHS b c 0 y 1 = 0 := by
    by_contra hne
    have hneq := (sir2RHS_snd_ne_zero_iff hy).mp hne
    simp only [b, c, y, Matrix.cons_val_zero, Matrix.cons_val_one] at hneq
    norm_num at hneq
  have hdec : (fun _ : ℝ ↦ (0 : ℝ), fun _ : ℝ ↦ (0 : ℝ)) ∈
      NonnegDecomposition (Ici 0) (deriv fun _ : ℝ ↦ (2 : ℝ)) :=
    mem_nonnegDecomposition_iff.mpr
      ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun t _ ↦ by rw [deriv_const]; ring⟩
  have hdec1 : (fun _ : ℝ ↦ (0 : ℝ), fun _ : ℝ ↦ (0 : ℝ)) ∈
      NonnegDecomposition (Ici 0) (deriv fun _ : ℝ ↦ (1 : ℝ)) :=
    mem_nonnegDecomposition_iff.mpr
      ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun t _ ↦ by rw [deriv_const]; ring⟩
  exact ⟨hy, hz, (sir2PNSFD1_positivity_and_order_two (fun _ _ ↦ by norm_num)
    (fun _ _ ↦ by norm_num) (fun _ _ ↦ differentiableAt_const _)
    (fun _ _ ↦ differentiableAt_const _) hdec hdec1).1⟩

end BohnerBenchmarkAndRemark

end Papers.arxiv_2510_03420
