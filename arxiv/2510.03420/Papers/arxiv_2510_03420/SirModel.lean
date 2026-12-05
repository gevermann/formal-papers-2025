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

public import Papers.arxiv_2510_03420.DenominatorFamilies

/-!
# Three-Compartment and Reduced SIR Models, Lemos–Silva NSFD, and Decompositions

This module formalizes the first half of Section 4 of Manh Tuan Hoang and Matthias Ehrhardt, *A
Generalized Second-Order Positivity-Preserving Numerical Method for Non-Autonomous Dynamical
Systems with Applications* (`arXiv:2510.03420v1`); the six second-order NSFD schemes and
Bohner–Streipert–Torres benchmark are formalized in `Papers.arxiv_2510_03420.SirBenchmark`:

1. **Three-compartment SIR model and Lemos–Silva first-order NSFD**: `sir3RHS`, boundary-inward
   property `isBoundaryInward_sir3RHS`, continuous population conservation
   `sir3_total_population_const`, implicit and explicit Lemos–Silva step (`IsLemosSilvaStep`,
   `lemosSilvaStep`, `isLemosSilvaStep_iff_eq`), unconditional positivity (`lemosSilvaStep_pos`,
   `isPositivityPreserving_lemosSilvaStep`), discrete conservation (`lemosSilvaStep_sum_eq`), and
   exact first-order local error on `b = 1, c = 1` (`lemosSilvaStep_local_error_order_one`,
   `not_lemosSilvaStep_order_two`).
2. **Reduced 2D SIR system, exact trajectory jet, and decompositions**: `sir2RHS`,
   `isBoundaryInward_sir2RHS`, reduction from `sir3RHS` trajectories
   (`hasDerivAt_sir2RHS_of_sir3RHS`), joint differentiability `differentiableAt_sir2RHS_coord`,
   exact closed-form trajectory jets `trajectoryJet_sir2RHS_zero` and `trajectoryJet_sir2RHS_one`,
   repaired production–destruction system `sir2ProdDest`, repaired nonnegative jet decomposition
   (`sir2JetA`, `sir2JetB`, `sir2JetAB_mem_nonnegDecomposition`), and discrepancy witnesses for
   `\eqref{eq:Model1c}` (`sir2_printed_model1c_discrepancy`) and `\eqref{eq:Model1d}`
   (`sir2_printed_model1d_discrepancy`).

## Main declarations

- `Papers.arxiv_2510_03420.sir3RHS`, `Papers.arxiv_2510_03420.isBoundaryInward_sir3RHS`,
  `Papers.arxiv_2510_03420.sir3_total_population_const`,
  `Papers.arxiv_2510_03420.IsLemosSilvaStep`, `Papers.arxiv_2510_03420.lemosSilvaStep`,
  `Papers.arxiv_2510_03420.isLemosSilvaStep_iff_eq`,
  `Papers.arxiv_2510_03420.lemosSilvaStep_pos`,
  `Papers.arxiv_2510_03420.isPositivityPreserving_lemosSilvaStep`,
  `Papers.arxiv_2510_03420.lemosSilvaStep_sum_eq`,
  `Papers.arxiv_2510_03420.sir3UnitSol`, `Papers.arxiv_2510_03420.hasDerivAt_sir3UnitSol`,
  `Papers.arxiv_2510_03420.lemosSilvaStep_local_error_order_one`,
  `Papers.arxiv_2510_03420.not_lemosSilvaStep_order_two`.
- `Papers.arxiv_2510_03420.sir2RHS`, `Papers.arxiv_2510_03420.isBoundaryInward_sir2RHS`,
  `Papers.arxiv_2510_03420.hasDerivAt_sir2RHS_of_sir3RHS`,
  `Papers.arxiv_2510_03420.differentiableAt_sir2RHS_coord`,
  `Papers.arxiv_2510_03420.trajectoryJet_sir2RHS_zero`,
  `Papers.arxiv_2510_03420.trajectoryJet_sir2RHS_one`,
  `Papers.arxiv_2510_03420.sir2ProdDest`,
  `Papers.arxiv_2510_03420.sir2_printed_model1c_discrepancy`,
  `Papers.arxiv_2510_03420.sir2JetA`, `Papers.arxiv_2510_03420.sir2JetB`,
  `Papers.arxiv_2510_03420.sir2JetAB_mem_nonnegDecomposition`,
  `Papers.arxiv_2510_03420.sir2_printed_model1d_discrepancy`.

## Source correspondence

- Source preprint: `arXiv:2510.03420v1`, Section 4:
  - `\eqref{eq:Model1}`, `\eqref{eq:Model1a}`, `\label{Table6}`: `sir3RHS`,
    `isBoundaryInward_sir3RHS`, `sir3_total_population_const`, `IsLemosSilvaStep`,
    `lemosSilvaStep`, `isLemosSilvaStep_iff_eq`, `lemosSilvaStep_pos`,
    `isPositivityPreserving_lemosSilvaStep`, `lemosSilvaStep_sum_eq`,
    `lemosSilvaStep_local_error_order_one`, `not_lemosSilvaStep_order_two`.
  - `\eqref{eq:Model1b}`, `\eqref{eq:Model1c}`, `\eqref{eq:Model1d}`: `sir2RHS`,
    `isBoundaryInward_sir2RHS`, `hasDerivAt_sir2RHS_of_sir3RHS`,
    `trajectoryJet_sir2RHS_zero`, `trajectoryJet_sir2RHS_one`, `sir2ProdDest`, `sir2JetA`,
    `sir2JetB`, `sir2JetAB_mem_nonnegDecomposition`.

## Formalization notes

Two statement discrepancies in the first half of Section 4 of `arXiv:2510.03420v1` are repaired:

1. In `\eqref{eq:Model1c}` (`arXiv:2510.03420v1`, p. 9, lines 561–563), the destruction rates
   print extra minus signs ($g_1 = -b y_2 / (y_1 + y_2)$, $g_2 = -c$), violating
   $f_i - y_i g_i = F_i$ and making `polyDenom` negative for $\Delta t > 1 / c(t)$
   (`sir2_printed_model1c_discrepancy`).
2. In `\eqref{eq:Model1d}` (`arXiv:2510.03420v1`, p. 9, lines 573, 580, 582), minus signs appear
   before $(b')_- y_1 y_2 / (y_1 + y_2)$ in $2 \kappa_1 A_1$, before $(c')_- y_2$ in
   $2 \kappa_2 A_2$, and before four terms of $2 \kappa_2 B_2$
   (`sir2_printed_model1d_discrepancy`).
-/

@[expose] public section

open Filter Function Metric Real Set
open scoped Asymptotics ContDiff Topology

namespace Papers.arxiv_2510_03420

private theorem iteratedDeriv_two_eq_deriv_deriv (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv 2 f x = deriv (deriv f) x := by
  simp only [iteratedDeriv_eq_iterate, Function.iterate_succ, Function.iterate_zero,
    Function.comp_apply]
  rfl

/-- Coordinatewise construction of `HasDerivAt` for curves in `EuclideanSpace ℝ (Fin n)`. -/
private theorem hasDerivAt_euclideanSpace {n : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin n)} {v : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hu : ∀ i, HasDerivAt (fun s ↦ u s i) (v i) t) :
    HasDerivAt u v t := by
  have hu_eq : u = fun s ↦ ∑ i : Fin n, u s i • EuclideanSpace.single i (1 : ℝ) := by
    ext s i; simp [Pi.single_apply]
  have hv_eq : v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext i; simp [Pi.single_apply]
  rw [hu_eq, hv_eq]
  exact HasDerivAt.fun_sum fun i _ ↦ (hu i).smul_const (EuclideanSpace.single i (1 : ℝ))

/-! ## 1. Three-Compartment Variable-Coefficient SIR Model and Lemos–Silva First-Order NSFD -/

section Sir3AndLemosSilva

/-- Right-hand side of the three-compartment variable-coefficient modified SIR epidemic model:
`y_1' = -b(t) y_1 y_2 / (y_1 + y_2)`, `y_2' = b(t) y_1 y_2 / (y_1 + y_2) - c(t) y_2`,
`y_3' = c(t) y_2`. -/
noncomputable def sir3RHS (b c : ℝ → ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![-b t * y 0 * y 1 / (y 0 + y 1),
      b t * y 0 * y 1 / (y 0 + y 1) - c t * y 1,
      c t * y 1]

/-- Defining equality for `Papers.arxiv_2510_03420.sir3RHS`. -/
theorem sir3RHS_def (b c : ℝ → ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    sir3RHS b c t y =
      WithLp.toLp 2
        ![-b t * y 0 * y 1 / (y 0 + y 1),
          b t * y 0 * y 1 / (y 0 + y 1) - c t * y 1,
          c t * y 1] := rfl

@[simp, grind =]
theorem sir3RHS_apply_zero (b c : ℝ → ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    sir3RHS b c t y 0 = -b t * y 0 * y 1 / (y 0 + y 1) := rfl

@[simp, grind =]
theorem sir3RHS_apply_one (b c : ℝ → ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    sir3RHS b c t y 1 = b t * y 0 * y 1 / (y 0 + y 1) - c t * y 1 := rfl

@[simp, grind =]
theorem sir3RHS_apply_two (b c : ℝ → ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    sir3RHS b c t y 2 = c t * y 1 := rfl

/-- When `c t ≥ 0` for all `t ≥ 0`, `sir3RHS b c` satisfies the boundary-inward condition
`IsBoundaryInward` on `ODE.nonnegOrthant (Fin 3)`. -/
theorem isBoundaryInward_sir3RHS {b c : ℝ → ℝ}
    (hc : ∀ t ≥ 0, 0 ≤ c t) :
    IsBoundaryInward (sir3RHS b c) := by
  rw [isBoundaryInward_iff]
  intro t ht y hy i
  have hct : 0 ≤ c t := hc t ht
  have hy1 : 0 ≤ y 1 := ODE.mem_nonnegOrthant_iff.mp hy 1
  fin_cases i <;> intro hyi
  · change y 0 = 0 at hyi
    rw [Fin.zero_eta, sir3RHS_apply_zero, hyi]
    simp
  · change y 1 = 0 at hyi
    rw [Fin.mk_one, sir3RHS_apply_one, hyi]
    simp
  · change 0 ≤ sir3RHS b c t y 2
    rw [sir3RHS_apply_two]
    exact mul_nonneg hct hy1

/-- **Exact continuous total-population conservation** for the three-compartment
variable-coefficient SIR model: along any continuous solution `y` on `Icc t₀ T` solving
`y'(t) = sir3RHS b c t (y t)` on `Ioo t₀ T`, the total population `y t 0 + y t 1 + y t 2` is
constant and equal to `y t₀ 0 + y t₀ 1 + y t₀ 2`. -/
theorem sir3_total_population_const {b c : ℝ → ℝ} {t₀ T : ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hy_cont : ContinuousOn y (Icc t₀ T))
    (hy_deriv : ∀ t ∈ Ioo t₀ T, HasDerivAt y (sir3RHS b c t (y t)) t) :
    ∀ t ∈ Icc t₀ T, y t 0 + y t 1 + y t 2 = y t₀ 0 + y t₀ 1 + y t₀ 2 := by
  intro t ht
  have hsum := ODE.sum_eq_const_of_sum_deriv_eq_zero hy_cont hy_deriv
    (fun s _ ↦ by
      rw [Fin.sum_univ_three]
      simp only [sir3RHS_apply_zero, sir3RHS_apply_one, sir3RHS_apply_two]
      ring) t ht
  simpa only [Fin.sum_univ_three] using hsum

/-- Implicit one-step relation of the Lemos–Silva first-order NSFD scheme for the constant-rate
three-compartment SIR model:
`(yNext_1 - y_1) / h = -b yNext_1 y_2 / (y_1 + y_2)`,
`(yNext_2 - y_2) / h = b yNext_1 y_2 / (y_1 + y_2) - c yNext_2`,
`(yNext_3 - y_3) / h = c yNext_2`. -/
def IsLemosSilvaStep (b c h : ℝ) (y yNext : EuclideanSpace ℝ (Fin 3)) : Prop :=
  (yNext 0 - y 0) / h = -b * yNext 0 * y 1 / (y 0 + y 1) ∧
    (yNext 1 - y 1) / h = b * yNext 0 * y 1 / (y 0 + y 1) - c * yNext 1 ∧
    (yNext 2 - y 2) / h = c * yNext 1

/-- Defining equality for `Papers.arxiv_2510_03420.IsLemosSilvaStep`. -/
theorem isLemosSilvaStep_def (b c h : ℝ) (y yNext : EuclideanSpace ℝ (Fin 3)) :
    IsLemosSilvaStep b c h y yNext =
      ((yNext 0 - y 0) / h = -b * yNext 0 * y 1 / (y 0 + y 1) ∧
        (yNext 1 - y 1) / h = b * yNext 0 * y 1 / (y 0 + y 1) - c * yNext 1 ∧
        (yNext 2 - y 2) / h = c * yNext 1) := rfl

@[simp, grind =]
theorem isLemosSilvaStep_iff {b c h : ℝ} {y yNext : EuclideanSpace ℝ (Fin 3)} :
    IsLemosSilvaStep b c h y yNext ↔
      (yNext 0 - y 0) / h = -b * yNext 0 * y 1 / (y 0 + y 1) ∧
        (yNext 1 - y 1) / h = b * yNext 0 * y 1 / (y 0 + y 1) - c * yNext 1 ∧
        (yNext 2 - y 2) / h = c * yNext 1 := Iff.rfl

/-- Explicit rational one-step update of the Lemos–Silva first-order NSFD scheme. -/
noncomputable def lemosSilvaStep (b c h : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  let y₁' := y 0 / (1 + h * b * y 1 / (y 0 + y 1))
  let y₂' := (y 1 + h * b * y₁' * y 1 / (y 0 + y 1)) / (1 + h * c)
  let y₃' := y 2 + h * c * y₂'
  WithLp.toLp 2 ![y₁', y₂', y₃']

/-- Defining equality for `Papers.arxiv_2510_03420.lemosSilvaStep`. -/
theorem lemosSilvaStep_def (b c h : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    lemosSilvaStep b c h y =
      WithLp.toLp 2
        ![y 0 / (1 + h * b * y 1 / (y 0 + y 1)),
          (y 1 + h * b * (y 0 / (1 + h * b * y 1 / (y 0 + y 1))) * y 1 / (y 0 + y 1)) /
            (1 + h * c),
          y 2 + h * c *
            ((y 1 + h * b * (y 0 / (1 + h * b * y 1 / (y 0 + y 1))) * y 1 / (y 0 + y 1)) /
              (1 + h * c))] := rfl

@[simp, grind =]
theorem lemosSilvaStep_apply_zero (b c h : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    lemosSilvaStep b c h y 0 = y 0 / (1 + h * b * y 1 / (y 0 + y 1)) := rfl

@[simp, grind =]
theorem lemosSilvaStep_apply_one (b c h : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    lemosSilvaStep b c h y 1 =
      (y 1 + h * b * lemosSilvaStep b c h y 0 * y 1 / (y 0 + y 1)) / (1 + h * c) := rfl

@[simp, grind =]
theorem lemosSilvaStep_apply_two (b c h : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    lemosSilvaStep b c h y 2 = y 2 + h * c * lemosSilvaStep b c h y 1 := rfl

/-- Equivalence between the implicit Lemos–Silva step relation `IsLemosSilvaStep` and the explicit
update `lemosSilvaStep` when `b, c, h > 0`, `0 ≤ y 1`, and `0 < y 0 + y 1`. -/
theorem isLemosSilvaStep_iff_eq {b c h : ℝ} {y yNext : EuclideanSpace ℝ (Fin 3)}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h)
    (hy1 : 0 ≤ y 1) (hy01 : 0 < y 0 + y 1) :
    IsLemosSilvaStep b c h y yNext ↔ yNext = lemosSilvaStep b c h y := by
  have hh_ne : h ≠ 0 := hh.ne'
  have hd1_pos : 0 < 1 + h * b * y 1 / (y 0 + y 1) := by positivity
  have hd2_pos : 0 < 1 + h * c := by positivity
  constructor
  · rintro ⟨h0, h1, h2⟩
    have heq0 : yNext 0 = lemosSilvaStep b c h y 0 := by
      rw [div_eq_iff hh_ne] at h0
      rw [lemosSilvaStep_apply_zero, eq_div_iff hd1_pos.ne']
      have hmul : yNext 0 * (h * b * y 1 / (y 0 + y 1)) =
          (-b * yNext 0 * y 1 / (y 0 + y 1)) * (-h) := by ring
      linear_combination h0 - hmul
    have heq1 : yNext 1 = lemosSilvaStep b c h y 1 := by
      rw [div_eq_iff hh_ne, heq0] at h1
      rw [lemosSilvaStep_apply_one, eq_div_iff hd2_pos.ne']
      have hmul : h * (b * lemosSilvaStep b c h y 0 * y 1 / (y 0 + y 1)) =
          h * b * lemosSilvaStep b c h y 0 * y 1 / (y 0 + y 1) := by ring
      linear_combination h1 + hmul
    have heq2 : yNext 2 = lemosSilvaStep b c h y 2 := by
      rw [div_eq_iff hh_ne, heq1] at h2
      rw [lemosSilvaStep_apply_two]
      linear_combination h2
    ext i
    fin_cases i
    · exact heq0
    · exact heq1
    · exact heq2
  · rintro rfl
    rw [isLemosSilvaStep_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [div_eq_iff hh_ne, lemosSilvaStep_apply_zero]
      have hclear := div_mul_cancel₀ (y 0) hd1_pos.ne'
      have hmul : y 0 / (1 + h * b * y 1 / (y 0 + y 1)) * (h * b * y 1 / (y 0 + y 1)) =
          -(-b * (y 0 / (1 + h * b * y 1 / (y 0 + y 1))) * y 1 / (y 0 + y 1) * h) := by ring
      linear_combination hclear + hmul
    · rw [div_eq_iff hh_ne, lemosSilvaStep_apply_one]
      have hclear := div_mul_cancel₀
        (y 1 + h * b * lemosSilvaStep b c h y 0 * y 1 / (y 0 + y 1)) hd2_pos.ne'
      linear_combination hclear
    · rw [div_eq_iff hh_ne, lemosSilvaStep_apply_two]
      ring

/-- **Unconditional positivity of the Lemos–Silva NSFD step**: whenever `b, c, h > 0`, `0 < y 0`,
`0 < y 1`, and `0 ≤ y 2`, all three coordinates of `lemosSilvaStep b c h y` are strictly
positive. -/
theorem lemosSilvaStep_pos {b c h : ℝ} {y : EuclideanSpace ℝ (Fin 3)}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h)
    (hy0 : 0 < y 0) (hy1 : 0 < y 1) (hy2 : 0 ≤ y 2) :
    0 < lemosSilvaStep b c h y 0 ∧
      0 < lemosSilvaStep b c h y 1 ∧
      0 < lemosSilvaStep b c h y 2 := by
  have hy01 : 0 < y 0 + y 1 := add_pos hy0 hy1
  have hnext0 : 0 < lemosSilvaStep b c h y 0 := by
    rw [lemosSilvaStep_apply_zero]
    positivity
  have hnext1 : 0 < lemosSilvaStep b c h y 1 := by
    rw [lemosSilvaStep_apply_one]
    positivity
  have hnext2 : 0 < lemosSilvaStep b c h y 2 := by
    rw [lemosSilvaStep_apply_two]
    positivity
  exact ⟨hnext0, hnext1, hnext2⟩

/-- When `0 < b` and `0 < c`, the Lemos–Silva one-step map preserves
`interior (ODE.nonnegOrthant (Fin 3))` across all steps (`IsPositivityPreserving`). -/
theorem isPositivityPreserving_lemosSilvaStep {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    IsPositivityPreserving (fun h _ y ↦ lemosSilvaStep b c h y) :=
  isPositivityPreserving_of_step_mem fun h hh _ _ y hy ↦ by
    obtain ⟨h0, h1, h2⟩ := lemosSilvaStep_pos hb hc hh
      (mem_interior_nonnegOrthant_iff.mp hy 0)
      (mem_interior_nonnegOrthant_iff.mp hy 1)
      (mem_interior_nonnegOrthant_iff.mp hy 2).le
    rw [mem_interior_nonnegOrthant_iff]
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

/-- **Exact discrete total-population conservation** for the Lemos–Silva NSFD step: when
`b, c, h > 0`, `0 ≤ y 1`, and `0 < y 0 + y 1`, the sum of the three compartments is preserved
identically in a single step. -/
theorem lemosSilvaStep_sum_eq {b c h : ℝ} {y : EuclideanSpace ℝ (Fin 3)}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h)
    (hy1 : 0 ≤ y 1) (hy01 : 0 < y 0 + y 1) :
    lemosSilvaStep b c h y 0 + lemosSilvaStep b c h y 1 + lemosSilvaStep b c h y 2 =
      y 0 + y 1 + y 2 := by
  obtain ⟨h0, h1, h2⟩ :=
    (isLemosSilvaStep_iff_eq hb hc hh hy1 hy01).mpr rfl
  have hh_ne : h ≠ 0 := hh.ne'
  rw [div_eq_iff hh_ne] at h0 h1 h2
  linear_combination h0 + h1 + h2

/-- If `h ↦ c * h ^ 2` is `O(h ^ 3)` along `𝓝[>] 0`, then `c = 0`. -/
private theorem eq_zero_of_mul_sq_isBigO_cube {c : ℝ}
    (hO : (fun h : ℝ ↦ c * h ^ 2) =O[𝓝[>] 0] (fun h ↦ h ^ 3)) : c = 0 := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hO
  have ht : Tendsto (fun _ : ℝ ↦ |c|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ |C| * h) ?_ ?_
    · filter_upwards [hC, self_mem_nhdsWithin] with h hh (hh_pos : 0 < h)
      rw [Real.norm_eq_abs, abs_abs]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, abs_of_pos hh_pos] at hh
      have hC_le : C * h ^ 3 ≤ (|C| * h) * h ^ 2 := by
        calc C * h ^ 3
          _ ≤ |C| * h ^ 3 := mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg hh_pos.le 3)
          _ = (|C| * h) * h ^ 2 := by ring
      exact le_of_mul_le_mul_right (hh.trans hC_le) (pow_pos hh_pos 2)
    · have hc : ContinuousAt (fun h : ℝ ↦ |C| * h) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact abs_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds ht)

/-- Exact positive trajectory `y(t) = (e^{-t/2}, e^{-t/2}, 3 - 2 e^{-t/2})` of the constant-rate
three-compartment SIR model `sir3RHS (fun _ ↦ 1) (fun _ ↦ 1)` starting at `(1, 1, 1)`. -/
noncomputable def sir3UnitSol (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.exp (-t / 2), Real.exp (-t / 2), 3 - 2 * Real.exp (-t / 2)]

/-- Defining equality for `Papers.arxiv_2510_03420.sir3UnitSol`. -/
theorem sir3UnitSol_def (t : ℝ) :
    sir3UnitSol t =
      WithLp.toLp 2 ![Real.exp (-t / 2), Real.exp (-t / 2), 3 - 2 * Real.exp (-t / 2)] := rfl

@[simp, grind =]
theorem sir3UnitSol_apply_zero (t : ℝ) : sir3UnitSol t 0 = Real.exp (-t / 2) := rfl

@[simp, grind =]
theorem sir3UnitSol_apply_one (t : ℝ) : sir3UnitSol t 1 = Real.exp (-t / 2) := rfl

@[simp, grind =]
theorem sir3UnitSol_apply_two (t : ℝ) : sir3UnitSol t 2 = 3 - 2 * Real.exp (-t / 2) := rfl

/-- `sir3UnitSol` stays in `interior (ODE.nonnegOrthant (Fin 3))` for all `t ≥ 0` and solves
`y'(t) = sir3RHS (fun _ ↦ 1) (fun _ ↦ 1) t (y t)` everywhere on `ℝ`. -/
theorem hasDerivAt_sir3UnitSol :
    (∀ t ≥ 0, sir3UnitSol t ∈ interior (ODE.nonnegOrthant (Fin 3))) ∧
      ∀ t : ℝ, HasDerivAt sir3UnitSol
        (sir3RHS (fun _ ↦ 1) (fun _ ↦ 1) t (sir3UnitSol t)) t := by
  refine ⟨fun t ht ↦ mem_interior_nonnegOrthant_iff.mpr fun i ↦ ?_, fun t ↦ ?_⟩
  · fin_cases i
    · rw [Fin.zero_eta, sir3UnitSol_apply_zero]; positivity
    · rw [Fin.mk_one, sir3UnitSol_apply_one]; positivity
    · change 0 < sir3UnitSol t 2
      rw [sir3UnitSol_apply_two]
      have hexp_le : Real.exp (-t / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
  · have hexp_d : HasDerivAt (fun s : ℝ ↦ Real.exp (-s / 2))
        (-Real.exp (-t / 2) / 2) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -s / 2) (-1 / 2 : ℝ) t := by
        convert ((hasDerivAt_id' t).neg).div_const (2 : ℝ) using 1
      convert hlin.exp using 1
      ring
    have hexp2_d : HasDerivAt (fun s : ℝ ↦ 3 - 2 * Real.exp (-s / 2))
        (Real.exp (-t / 2)) t := by
      convert (hexp_d.const_mul (2 : ℝ)).const_sub (3 : ℝ) using 1
      ring
    refine hasDerivAt_euclideanSpace fun i ↦ ?_
    fin_cases i
    · simp only [Fin.zero_eta, sir3UnitSol_apply_zero, sir3UnitSol_apply_one,
        sir3RHS_apply_zero]
      convert hexp_d using 1
      have hpos : 0 < Real.exp (-t / 2) := Real.exp_pos _
      field_simp [hpos.ne']
      ring
    · simp only [Fin.mk_one, sir3UnitSol_apply_zero, sir3UnitSol_apply_one,
        sir3RHS_apply_one]
      convert hexp_d using 1
      have hpos : 0 < Real.exp (-t / 2) := Real.exp_pos _
      field_simp [hpos.ne']
      ring
    · change HasDerivAt (fun s ↦ sir3UnitSol s 2)
        (sir3RHS (fun _ ↦ 1) (fun _ ↦ 1) t (sir3UnitSol t) 2) t
      simp only [sir3UnitSol_apply_two, sir3UnitSol_apply_one, sir3RHS_apply_two, one_mul]
      exact hexp2_d

/-- **First-order consistency (`O(h^2)` local error) of `lemosSilvaStep` on `b = 1, c = 1`**:
along the exact trajectory `sir3UnitSol` at `t = 0`, the Euclidean local truncation error of
`lemosSilvaStep 1 1` is `O(h^2)` as `h → 0⁺`. -/
theorem lemosSilvaStep_local_error_order_one :
    (fun h ↦ ‖lemosSilvaStep 1 1 h (sir3UnitSol 0) - sir3UnitSol h‖)
      =O[𝓝[>] 0] (fun h ↦ h ^ 2) := by
  have hexp_cd : ContDiffAt ℝ 2 (fun h : ℝ ↦ Real.exp (-h / 2)) 0 := by fun_prop
  have hd1 : deriv (fun h : ℝ ↦ Real.exp (-h / 2)) 0 = -1 / 2 := by
    have hd : HasDerivAt (fun h : ℝ ↦ Real.exp (-h / 2)) (-1 / 2 : ℝ) 0 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -s / 2) (-1 / 2 : ℝ) 0 := by
        convert ((hasDerivAt_id' (0 : ℝ)).neg).div_const (2 : ℝ) using 1
      convert hlin.exp using 1
      simp
    exact hd.deriv
  have hexp_tay : (fun h : ℝ ↦ Real.exp (-h / 2) - (1 - h / 2)) =O[𝓝[>] 0] (fun h ↦ h ^ 2) := by
    refine ((isBigO_pow_two_sub_taylor_one hexp_cd).mono nhdsWithin_le_nhds).congr'
      (Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
    rw [neg_zero, zero_div, Real.exp_zero, hd1]
    ring
  have hstep_tay : (fun h : ℝ ↦ (1 : ℝ) / (1 + h / 2) - (1 - h / 2))
      =O[𝓝[>] 0] (fun h ↦ h ^ 2) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1 / 4, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hden : 0 < 1 + h / 2 := by linarith
    have hid : (1 : ℝ) / (1 + h / 2) - (1 - h / 2) = (h ^ 2 / 4) / (1 + h / 2) := by
      field_simp [hden.ne']
      ring
    rw [hid, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity),
      abs_of_pos hden, abs_pow, abs_of_pos hh]
    calc (h ^ 2 / 4) / (1 + h / 2)
      _ ≤ (h ^ 2 / 4) / 1 := by gcongr; linarith
      _ = 1 / 4 * h ^ 2 := by ring
  have hdiff0 : (fun h : ℝ ↦ lemosSilvaStep 1 1 h (sir3UnitSol 0) 0 - sir3UnitSol h 0)
      =O[𝓝[>] 0] (fun h ↦ h ^ 2) := by
    refine (hstep_tay.sub hexp_tay).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with h _
    simp only [lemosSilvaStep_apply_zero, sir3UnitSol_apply_zero, sir3UnitSol_apply_one,
      neg_zero, zero_div, Real.exp_zero]
    ring
  have hstep1_eq : ∀ h > (0 : ℝ),
      lemosSilvaStep 1 1 h (sir3UnitSol 0) 1 = 1 / (1 + h / 2) := fun h hh ↦ by
    have hd1_ne : 1 + h / 2 ≠ 0 := by linarith
    have hd2_ne : 1 + h ≠ 0 := by linarith
    simp only [lemosSilvaStep_apply_one, lemosSilvaStep_apply_zero,
      sir3UnitSol_apply_zero, sir3UnitSol_apply_one, neg_zero, zero_div, Real.exp_zero]
    field_simp [hd1_ne, hd2_ne]
    ring
  have hdiff1 : (fun h : ℝ ↦ lemosSilvaStep 1 1 h (sir3UnitSol 0) 1 - sir3UnitSol h 1)
      =O[𝓝[>] 0] (fun h ↦ h ^ 2) := by
    refine (hstep_tay.sub hexp_tay).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [hstep1_eq h hh, sir3UnitSol_apply_one]
    ring
  have hdiff2 : (fun h : ℝ ↦ lemosSilvaStep 1 1 h (sir3UnitSol 0) 2 - sir3UnitSol h 2)
      =O[𝓝[>] 0] (fun h ↦ h ^ 2) := by
    refine ((hdiff0.add hdiff1).neg_left).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hcons := lemosSilvaStep_sum_eq (y := sir3UnitSol 0) zero_lt_one zero_lt_one hh
      (by simp) (by simp)
    have hcont : sir3UnitSol h 0 + sir3UnitSol h 1 + sir3UnitSol h 2 =
        sir3UnitSol 0 0 + sir3UnitSol 0 1 + sir3UnitSol 0 2 := by
      simp only [sir3UnitSol_apply_zero, sir3UnitSol_apply_one, sir3UnitSol_apply_two,
        neg_zero, zero_div, Real.exp_zero]
      ring
    linarith
  have hsum : (fun h ↦ ∑ i : Fin 3, ‖(lemosSilvaStep 1 1 h (sir3UnitSol 0) - sir3UnitSol h) i‖)
      =O[𝓝[>] 0] (fun h ↦ h ^ 2) := by
    refine ((hdiff0.norm_left.add hdiff1.norm_left).add hdiff2.norm_left).congr'
      (Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
    dsimp only
    rw [Fin.sum_univ_three]
    simp only [PiLp.sub_apply]
  refine (Asymptotics.isBigO_of_le _ fun h ↦ ?_).trans hsum
  set w := lemosSilvaStep 1 1 h (sir3UnitSol 0) - sir3UnitSol h
  have hw : w = ∑ i : Fin 3, w i • EuclideanSpace.single i (1 : ℝ) := by
    ext i; simp [Pi.single_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
  calc ‖w‖
    _ = ‖∑ i : Fin 3, w i • EuclideanSpace.single i (1 : ℝ)‖ := by rw [← hw]
    _ ≤ ∑ i : Fin 3, ‖w i • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
    _ = ∑ i : Fin 3, ‖w i‖ := Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, PiLp.norm_single, norm_one, mul_one]

/-- **The Lemos–Silva NSFD scheme is NOT second-order accurate**: on `b = 1, c = 1` along
`sir3UnitSol` at `t = 0`, neither the first-coordinate local error nor the Euclidean-norm local
error is `O(h^3)` along `𝓝[>] 0`. -/
theorem not_lemosSilvaStep_order_two :
    ¬ ((fun h ↦ lemosSilvaStep 1 1 h (sir3UnitSol 0) 0 - sir3UnitSol h 0)
        =O[𝓝[>] 0] (fun h ↦ h ^ 3)) ∧
      ¬ ((fun h ↦ ‖lemosSilvaStep 1 1 h (sir3UnitSol 0) - sir3UnitSol h‖)
        =O[𝓝[>] 0] (fun h ↦ h ^ 3)) := by
  have hnot0 : ¬ ((fun h ↦ lemosSilvaStep 1 1 h (sir3UnitSol 0) 0 - sir3UnitSol h 0)
      =O[𝓝[>] 0] (fun h ↦ h ^ 3)) := by
    intro hO
    have hexp_cd : ContDiffAt ℝ 3 (fun h : ℝ ↦ Real.exp (-h / 2)) 0 := by fun_prop
    have hd1 : deriv (fun s : ℝ ↦ Real.exp (-s / 2)) =
        fun h : ℝ ↦ -Real.exp (-h / 2) / 2 := by
      ext h
      have hlin : HasDerivAt (fun s : ℝ ↦ -s / 2) (-1 / 2 : ℝ) h := by
        convert ((hasDerivAt_id' h).neg).div_const (2 : ℝ) using 1
      have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s / 2)) (-Real.exp (-h / 2) / 2) h := by
        convert hlin.exp using 1
        ring
      exact hd.deriv
    have hd2 : iteratedDeriv 2 (fun s : ℝ ↦ Real.exp (-s / 2)) 0 = 1 / 4 := by
      rw [iteratedDeriv_two_eq_deriv_deriv, hd1]
      have hlin : HasDerivAt (fun s : ℝ ↦ -s / 2) (-1 / 2 : ℝ) 0 := by
        convert ((hasDerivAt_id' (0 : ℝ)).neg).div_const (2 : ℝ) using 1
      have hd : HasDerivAt (fun h : ℝ ↦ -Real.exp (-h / 2) / 2) (1 / 4 : ℝ) 0 := by
        convert (hlin.exp.neg).div_const (2 : ℝ) using 1
        simp; ring
      exact hd.deriv
    have hexp_tay :
        (fun h : ℝ ↦ Real.exp (-h / 2) - (1 - h / 2 + (1 / 8 : ℝ) * h ^ 2))
          =O[𝓝[>] 0] (fun h ↦ h ^ 3) := by
      refine (isBigO_pow_three_sub_taylor_two_nhdsGT hexp_cd).congr'
        (Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
      have hd1_0 : deriv (fun s : ℝ ↦ Real.exp (-s / 2)) 0 = -1 / 2 := by
        rw [hd1]; simp
      rw [neg_zero, zero_div, Real.exp_zero, hd1_0, hd2]
      ring
    have hstep_tay :
        (fun h : ℝ ↦ (1 : ℝ) / (1 + h / 2) - (1 - h / 2 + (1 / 4 : ℝ) * h ^ 2))
          =O[𝓝[>] 0] (fun h ↦ h ^ 3) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨1 / 8, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      have hden : 0 < 1 + h / 2 := by linarith
      have hid : (1 : ℝ) / (1 + h / 2) - (1 - h / 2 + (1 / 4 : ℝ) * h ^ 2) =
          -(h ^ 3 / 8) / (1 + h / 2) := by
        field_simp [hden.ne']
        ring
      rw [hid, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_neg,
        abs_of_pos (by positivity), abs_of_pos hden, abs_pow, abs_of_pos hh]
      calc (h ^ 3 / 8) / (1 + h / 2)
        _ ≤ (h ^ 3 / 8) / 1 := by gcongr; linarith
        _ = 1 / 8 * h ^ 3 := by ring
    have hquad : (fun h : ℝ ↦ (1 / 8 : ℝ) * h ^ 2) =O[𝓝[>] 0] (fun h ↦ h ^ 3) := by
      refine ((hO.sub hstep_tay).add hexp_tay).congr' ?_ EventuallyEq.rfl
      filter_upwards [self_mem_nhdsWithin] with h _
      simp only [lemosSilvaStep_apply_zero, sir3UnitSol_apply_zero, sir3UnitSol_apply_one,
        neg_zero, zero_div, Real.exp_zero]
      ring
    have hzero := eq_zero_of_mul_sq_isBigO_cube hquad
    norm_num at hzero
  refine ⟨hnot0, fun hOnorm ↦ hnot0 ?_⟩
  refine (Asymptotics.isBigO_of_le _ fun h ↦ ?_).trans hOnorm
  rw [norm_norm, ← PiLp.sub_apply]
  exact PiLp.norm_apply_le (lemosSilvaStep 1 1 h (sir3UnitSol 0) - sir3UnitSol h) 0

end Sir3AndLemosSilva

/-! ## 2. Reduced Two-Dimensional SIR System, Trajectory Jets, and Decompositions -/

section Sir2AndDecompositions

/-- Right-hand side of the reduced two-dimensional variable-coefficient SIR system:
`y_1' = -b(t) y_1 y_2 / (y_1 + y_2)`, `y_2' = b(t) y_1 y_2 / (y_1 + y_2) - c(t) y_2`. -/
noncomputable def sir2RHS (b c : ℝ → ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![-b t * y 0 * y 1 / (y 0 + y 1),
      b t * y 0 * y 1 / (y 0 + y 1) - c t * y 1]

/-- Defining equality for `Papers.arxiv_2510_03420.sir2RHS`. -/
theorem sir2RHS_def (b c : ℝ → ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    sir2RHS b c t y =
      WithLp.toLp 2
        ![-b t * y 0 * y 1 / (y 0 + y 1),
          b t * y 0 * y 1 / (y 0 + y 1) - c t * y 1] := rfl

@[simp, grind =]
theorem sir2RHS_apply_zero (b c : ℝ → ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    sir2RHS b c t y 0 = -b t * y 0 * y 1 / (y 0 + y 1) := rfl

@[simp, grind =]
theorem sir2RHS_apply_one (b c : ℝ → ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    sir2RHS b c t y 1 = b t * y 0 * y 1 / (y 0 + y 1) - c t * y 1 := rfl

/-- For any coefficient functions `b c : ℝ → ℝ`, `sir2RHS b c` satisfies the boundary-inward
condition `IsBoundaryInward` on `ODE.nonnegOrthant (Fin 2)`. -/
theorem isBoundaryInward_sir2RHS (b c : ℝ → ℝ) :
    IsBoundaryInward (sir2RHS b c) := by
  rw [isBoundaryInward_iff]
  intro t _ y _ i
  fin_cases i <;> intro hyi
  · change y 0 = 0 at hyi
    rw [Fin.zero_eta, sir2RHS_apply_zero, hyi]
    simp
  · change y 1 = 0 at hyi
    rw [Fin.mk_one, sir2RHS_apply_one, hyi]
    simp

/-- **Reduction from the 3-compartment SIR system to the reduced 2-compartment system**: if
`y : ℝ → EuclideanSpace ℝ (Fin 3)` satisfies `HasDerivAt y (sir3RHS b c t (y t)) t`, then the
first two components `s ↦ WithLp.toLp 2 ![y s 0, y s 1]` satisfy
`HasDerivAt _ (sir2RHS b c t _) t` (while the removed compartment `y 2` is recovered via total
population conservation `sir3_total_population_const`). -/
theorem hasDerivAt_sir2RHS_of_sir3RHS {b c : ℝ → ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hy : HasDerivAt y (sir3RHS b c t (y t)) t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 ![y s 0, y s 1])
      (sir2RHS b c t (WithLp.toLp 2 ![y t 0, y t 1])) t := by
  refine hasDerivAt_euclideanSpace fun i ↦ ?_
  have hd_i : HasDerivAt (fun s ↦ y s i.castSucc) (sir3RHS b c t (y t) i.castSucc) t := by
    change HasDerivAt (EuclideanSpace.proj i.castSucc ∘ y)
      (EuclideanSpace.proj i.castSucc (sir3RHS b c t (y t))) t
    exact (EuclideanSpace.proj i.castSucc).hasFDerivAt.comp_hasDerivAt t hy
  fin_cases i
  · simpa [sir3RHS_apply_zero, sir2RHS_apply_zero] using hd_i
  · simpa [sir3RHS_apply_one, sir2RHS_apply_one] using hd_i

/-- Joint Fréchet differentiability of `(s, z) ↦ sir2RHS b c s z i` at `(t, y)` for
`y ∈ interior (ODE.nonnegOrthant (Fin 2))` whenever `b` and `c` are differentiable at `t`. -/
theorem differentiableAt_sir2RHS_coord {b c : ℝ → ℝ} {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hb : DifferentiableAt ℝ b t) (hc : DifferentiableAt ℝ c t)
    (hy : y ∈ interior (ODE.nonnegOrthant (Fin 2))) (i : Fin 2) :
    DifferentiableAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ sir2RHS b c p.1 p.2 i) (t, y) := by
  have hy0 : 0 < y 0 := mem_interior_nonnegOrthant_iff.mp hy 0
  have hy1 : 0 < y 1 := mem_interior_nonnegOrthant_iff.mp hy 1
  have hsum_ne : y 0 + y 1 ≠ 0 := (add_pos hy0 hy1).ne'
  have hb_p : DifferentiableAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ b p.1) (t, y) :=
    hb.comp (t, y) (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))).differentiableAt
  have hc_p : DifferentiableAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ c p.1) (t, y) :=
    hc.comp (t, y) (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))).differentiableAt
  have hz0 : DifferentiableAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 0) (t, y) :=
    ((EuclideanSpace.proj (0 : Fin 2)).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2)))).differentiableAt
  have hz1 : DifferentiableAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 1) (t, y) :=
    ((EuclideanSpace.proj (1 : Fin 2)).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2)))).differentiableAt
  have hinv : DifferentiableAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (p.2 0 + p.2 1)⁻¹)
      (t, y) := (hz0.fun_add hz1).inv hsum_ne
  fin_cases i
  · have h : DifferentiableAt ℝ
        (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (-b p.1 * p.2 0 * p.2 1) * (p.2 0 + p.2 1)⁻¹)
        (t, y) := ((hb_p.fun_neg.fun_mul hz0).fun_mul hz1).fun_mul hinv
    simpa only [Fin.zero_eta, sir2RHS_apply_zero, div_eq_mul_inv] using h
  · have h : DifferentiableAt ℝ
        (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          (b p.1 * p.2 0 * p.2 1) * (p.2 0 + p.2 1)⁻¹ - c p.1 * p.2 1) (t, y) :=
      (((hb_p.fun_mul hz0).fun_mul hz1).fun_mul hinv).fun_sub (hc_p.fun_mul hz1)
    simpa only [Fin.mk_one, sir2RHS_apply_one, div_eq_mul_inv] using h

private theorem hasDerivAt_sirIncidence_zero {y : EuclideanSpace ℝ (Fin 2)}
    (hsum : y 0 + y 1 ≠ 0) :
    HasDerivAt
      (fun s : ℝ ↦
        (y + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 *
          (y + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 /
          ((y + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 +
            (y + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1))
      (y 1 ^ 2 / (y 0 + y 1) ^ 2) 0 := by
  have heq :
      (fun s : ℝ ↦
        (y + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 *
          (y + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 /
          ((y + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 +
            (y + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1)) =
        fun s : ℝ ↦ (y 0 + s) * y 1 / (y 0 + s + y 1) := by
    ext s; simp
  rw [heq]
  have hnum : HasDerivAt (fun s : ℝ ↦ (y 0 + s) * y 1) (y 1) 0 := by
    convert ((hasDerivAt_id' (0 : ℝ)).const_add (y 0)).mul_const (y 1) using 1
    ring
  have hden : HasDerivAt (fun s : ℝ ↦ y 0 + s + y 1) 1 0 := by
    convert ((hasDerivAt_id' (0 : ℝ)).const_add (y 0)).add_const (y 1) using 1
  convert hnum.div hden (by simpa only [add_zero] using hsum) using 1
  ring

private theorem hasDerivAt_sirIncidence_one {y : EuclideanSpace ℝ (Fin 2)}
    (hsum : y 0 + y 1 ≠ 0) :
    HasDerivAt
      (fun s : ℝ ↦
        (y + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 *
          (y + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 /
          ((y + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 +
            (y + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1))
      (y 0 ^ 2 / (y 0 + y 1) ^ 2) 0 := by
  have heq :
      (fun s : ℝ ↦
        (y + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 *
          (y + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 /
          ((y + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 +
            (y + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1)) =
        fun s : ℝ ↦ y 0 * (y 1 + s) / (y 0 + (y 1 + s)) := by
    ext s; simp
  rw [heq]
  have hnum : HasDerivAt (fun s : ℝ ↦ y 0 * (y 1 + s)) (y 0) 0 := by
    convert ((hasDerivAt_id' (0 : ℝ)).const_add (y 1)).const_mul (y 0) using 1
    ring
  have hden : HasDerivAt (fun s : ℝ ↦ y 0 + (y 1 + s)) 1 0 := by
    convert ((hasDerivAt_id' (0 : ℝ)).const_add (y 1)).const_add (y 0) using 1
  convert hnum.div hden (by simpa only [add_zero] using hsum) using 1
  ring

/-- **Exact closed-form formula for the first trajectory jet `v_1(t, y)`** of `sir2RHS b c`:
for `DifferentiableAt ℝ b t` and `y ∈ interior (ODE.nonnegOrthant (Fin 2))`,
`v_1(t, y) = -b'(t) y_1 y_2 / (y_1 + y_2) + b(t)^2 y_1 y_2^3 / (y_1 + y_2)^3
  - b(t)^2 y_1^3 y_2 / (y_1 + y_2)^3 + b(t) c(t) y_1^2 y_2 / (y_1 + y_2)^2`. -/
theorem trajectoryJet_sir2RHS_zero {b c : ℝ → ℝ} {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hb : DifferentiableAt ℝ b t) (hy : y ∈ interior (ODE.nonnegOrthant (Fin 2))) :
    trajectoryJet (sir2RHS b c) 0 t y =
      -deriv b t * y 0 * y 1 / (y 0 + y 1) +
        b t ^ 2 * y 0 * y 1 ^ 3 / (y 0 + y 1) ^ 3 -
        b t ^ 2 * y 0 ^ 3 * y 1 / (y 0 + y 1) ^ 3 +
        b t * c t * y 0 ^ 2 * y 1 / (y 0 + y 1) ^ 2 := by
  have hy0 : 0 < y 0 := mem_interior_nonnegOrthant_iff.mp hy 0
  have hy1 : 0 < y 1 := mem_interior_nonnegOrthant_iff.mp hy 1
  have hS : y 0 + y 1 ≠ 0 := (add_pos hy0 hy1).ne'
  have ht_d : deriv (fun s ↦ sir2RHS b c s y 0) t =
      -deriv b t * y 0 * y 1 / (y 0 + y 1) := by
    have hd : HasDerivAt (fun s ↦ -b s * y 0 * y 1 / (y 0 + y 1))
        (-deriv b t * y 0 * y 1 / (y 0 + y 1)) t :=
      (((hb.hasDerivAt.neg).mul_const (y 0)).mul_const (y 1)).div_const (y 0 + y 1)
    exact hd.deriv
  have hp0 : coordPartial (fun z ↦ sir2RHS b c t z 0) 0 y =
      -b t * (y 1 ^ 2 / (y 0 + y 1) ^ 2) := by
    refine HasDerivAt.coordPartial_eq ?_
    convert (hasDerivAt_sirIncidence_zero hS).const_mul (-b t) using 1
    ext s; simp only [sir2RHS_apply_zero]; ring
  have hp1 : coordPartial (fun z ↦ sir2RHS b c t z 0) 1 y =
      -b t * (y 0 ^ 2 / (y 0 + y 1) ^ 2) := by
    refine HasDerivAt.coordPartial_eq ?_
    convert (hasDerivAt_sirIncidence_one hS).const_mul (-b t) using 1
    ext s; simp only [sir2RHS_apply_zero]; ring
  rw [trajectoryJet_apply, Fin.sum_univ_two, ht_d, hp0, hp1,
    sir2RHS_apply_zero, sir2RHS_apply_one]
  field_simp [hS]
  ring

/-- **Exact closed-form formula for the second trajectory jet `v_2(t, y)`** of `sir2RHS b c`:
for `DifferentiableAt ℝ b t`, `DifferentiableAt ℝ c t`, and
`y ∈ interior (ODE.nonnegOrthant (Fin 2))`,
`v_2(t, y) = b'(t) y_1 y_2 / (y_1 + y_2) - c'(t) y_2 - b(t)^2 y_1 y_2^3 / (y_1 + y_2)^3
  + b(t)^2 y_1^3 y_2 / (y_1 + y_2)^3 - b(t) c(t) y_1^2 y_2 / (y_1 + y_2)^2
  - b(t) c(t) y_1 y_2 / (y_1 + y_2) + c(t)^2 y_2`. -/
theorem trajectoryJet_sir2RHS_one {b c : ℝ → ℝ} {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hb : DifferentiableAt ℝ b t) (hc : DifferentiableAt ℝ c t)
    (hy : y ∈ interior (ODE.nonnegOrthant (Fin 2))) :
    trajectoryJet (sir2RHS b c) 1 t y =
      deriv b t * y 0 * y 1 / (y 0 + y 1) - deriv c t * y 1 -
        b t ^ 2 * y 0 * y 1 ^ 3 / (y 0 + y 1) ^ 3 +
        b t ^ 2 * y 0 ^ 3 * y 1 / (y 0 + y 1) ^ 3 -
        b t * c t * y 0 ^ 2 * y 1 / (y 0 + y 1) ^ 2 -
        b t * c t * y 0 * y 1 / (y 0 + y 1) +
        c t ^ 2 * y 1 := by
  have hy0 : 0 < y 0 := mem_interior_nonnegOrthant_iff.mp hy 0
  have hy1 : 0 < y 1 := mem_interior_nonnegOrthant_iff.mp hy 1
  have hS : y 0 + y 1 ≠ 0 := (add_pos hy0 hy1).ne'
  have ht_d : deriv (fun s ↦ sir2RHS b c s y 1) t =
      deriv b t * y 0 * y 1 / (y 0 + y 1) - deriv c t * y 1 := by
    have hd : HasDerivAt (fun s ↦ b s * y 0 * y 1 / (y 0 + y 1) - c s * y 1)
        (deriv b t * y 0 * y 1 / (y 0 + y 1) - deriv c t * y 1) t :=
      (((hb.hasDerivAt.mul_const (y 0)).mul_const (y 1)).div_const (y 0 + y 1)).sub
        (hc.hasDerivAt.mul_const (y 1))
    exact hd.deriv
  have hp0 : coordPartial (fun z ↦ sir2RHS b c t z 1) 0 y =
      b t * (y 1 ^ 2 / (y 0 + y 1) ^ 2) := by
    refine HasDerivAt.coordPartial_eq ?_
    have hc0 : HasDerivAt
        (fun s : ℝ ↦ c t * (y + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1) 0 0 := by
      have heq : (fun s : ℝ ↦ c t * (y + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1) =
          fun _ : ℝ ↦ c t * y 1 := by ext s; simp
      rw [heq]
      exact hasDerivAt_const 0 (c t * y 1)
    convert ((hasDerivAt_sirIncidence_zero hS).const_mul (b t)).sub hc0 using 1
    · ext s; simp only [sir2RHS_apply_one, Pi.sub_apply]; ring
    · ring
  have hp1 : coordPartial (fun z ↦ sir2RHS b c t z 1) 1 y =
      b t * (y 0 ^ 2 / (y 0 + y 1) ^ 2) - c t := by
    refine HasDerivAt.coordPartial_eq ?_
    have hc1 : HasDerivAt
        (fun s : ℝ ↦ c t * (y + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1) (c t) 0 := by
      have heq : (fun s : ℝ ↦ c t * (y + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1) =
          fun s : ℝ ↦ c t * (y 1 + s) := by ext s; simp
      rw [heq]
      convert ((hasDerivAt_id' (0 : ℝ)).const_add (y 1)).const_mul (c t) using 1
      ring
    convert ((hasDerivAt_sirIncidence_one hS).const_mul (b t)).sub hc1 using 1
    ext s; simp only [sir2RHS_apply_one, Pi.sub_apply]; ring
  rw [trajectoryJet_apply, Fin.sum_univ_two, ht_d, hp0, hp1,
    sir2RHS_apply_zero, sir2RHS_apply_one]
  field_simp [hS]
  ring

/-! ### Production–Destruction System and Negated-Rate Discrepancy -/

/-- Production–destruction decomposition of the reduced two-dimensional SIR system with
`f_0(t, y) = 0`, `g_0(t, y) = b(t) y_1 / (y_0 + y_1)`, `f_1(t, y) = b(t) y_0 y_1 / (y_0 + y_1)`,
and `g_1(t, y) = c(t)`. -/
noncomputable def sir2ProdDest (b c : ℝ → ℝ)
    (hb : ∀ t ≥ 0, 0 ≤ b t) (hc : ∀ t ≥ 0, 0 ≤ c t) :
    ProductionDestructionSystem 2 where
  f := ![fun _ _ ↦ 0, fun t y ↦ b t * y 0 * y 1 / (y 0 + y 1)]
  g := ![fun t y ↦ b t * y 1 / (y 0 + y 1), fun t _ ↦ c t]
  f_nonneg i t ht y hy := by
    have hy0 : 0 < y 0 := mem_interior_nonnegOrthant_iff.mp hy 0
    have hy1 : 0 < y 1 := mem_interior_nonnegOrthant_iff.mp hy 1
    have hbt : 0 ≤ b t := hb t ht
    fin_cases i
    · simp
    · dsimp; positivity
  g_nonneg i t ht y hy := by
    have hy0 : 0 < y 0 := mem_interior_nonnegOrthant_iff.mp hy 0
    have hy1 : 0 < y 1 := mem_interior_nonnegOrthant_iff.mp hy 1
    have hbt : 0 ≤ b t := hb t ht
    fin_cases i
    · dsimp; positivity
    · exact hc t ht

/-- Defining equality for `Papers.arxiv_2510_03420.sir2ProdDest`. -/
theorem sir2ProdDest_def (b c : ℝ → ℝ)
    (hb : ∀ t ≥ 0, 0 ≤ b t) (hc : ∀ t ≥ 0, 0 ≤ c t) :
    sir2ProdDest b c hb hc =
      { f := ![fun _ _ ↦ 0, fun t y ↦ b t * y 0 * y 1 / (y 0 + y 1)]
        g := ![fun t y ↦ b t * y 1 / (y 0 + y 1), fun t _ ↦ c t]
        f_nonneg := (sir2ProdDest b c hb hc).f_nonneg
        g_nonneg := (sir2ProdDest b c hb hc).g_nonneg } := rfl

@[simp, grind =]
theorem sir2ProdDest_f_zero (b c : ℝ → ℝ) (hb : ∀ t ≥ 0, 0 ≤ b t) (hc : ∀ t ≥ 0, 0 ≤ c t)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    (sir2ProdDest b c hb hc).f 0 t y = 0 := rfl

@[simp, grind =]
theorem sir2ProdDest_f_one (b c : ℝ → ℝ) (hb : ∀ t ≥ 0, 0 ≤ b t) (hc : ∀ t ≥ 0, 0 ≤ c t)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    (sir2ProdDest b c hb hc).f 1 t y = b t * y 0 * y 1 / (y 0 + y 1) := rfl

@[simp, grind =]
theorem sir2ProdDest_g_zero (b c : ℝ → ℝ) (hb : ∀ t ≥ 0, 0 ≤ b t) (hc : ∀ t ≥ 0, 0 ≤ c t)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    (sir2ProdDest b c hb hc).g 0 t y = b t * y 1 / (y 0 + y 1) := rfl

@[simp, grind =]
theorem sir2ProdDest_g_one (b c : ℝ → ℝ) (hb : ∀ t ≥ 0, 0 ≤ b t) (hc : ∀ t ≥ 0, 0 ≤ c t)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    (sir2ProdDest b c hb hc).g 1 t y = c t := rfl

/-- The right-hand side of `sir2ProdDest b c hb hc` equals `sir2RHS b c` identically (in
particular on `interior (ODE.nonnegOrthant (Fin 2))`). -/
theorem sir2ProdDest_rhs_eq (b c : ℝ → ℝ) (hb : ∀ t ≥ 0, 0 ≤ b t) (hc : ∀ t ≥ 0, 0 ≤ c t)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    (sir2ProdDest b c hb hc).rhs t y = sir2RHS b c t y := by
  ext i
  fin_cases i
  · rw [Fin.zero_eta, ProductionDestructionSystem.rhs_apply, sir2ProdDest_f_zero,
      sir2ProdDest_g_zero, sir2RHS_apply_zero]
    ring
  · rw [Fin.mk_one, ProductionDestructionSystem.rhs_apply, sir2ProdDest_f_one,
      sir2ProdDest_g_one, sir2RHS_apply_one]
    ring

@[simp, grind =]
theorem sir2ProdDest_rhs_eq_sir2RHS (b c : ℝ → ℝ) (hb : ∀ t ≥ 0, 0 ≤ b t)
    (hc : ∀ t ≥ 0, 0 ≤ c t) :
    (sir2ProdDest b c hb hc).rhs = sir2RHS b c := by
  ext t y i
  rw [sir2ProdDest_rhs_eq]

/-- **Discrepancy witness for negated SIR destruction rates**: with the negated per-capita
destruction rates `g₁_printed(t, y) = -b(t) y_1 / (y_0 + y_1)` and `g₂_printed(t, y) = -c(t)`, for
every `t ≥ 0` and `y ∈ interior (ODE.nonnegOrthant (Fin 2))` with `0 < b t` and `0 < c t`, both
coordinate identities `f_i - y_i g_i = F_i` fail and the polynomial denominator
`polyDenom g₂_printed h t y` becomes strictly negative for every `h > 1 / c t` (so
`polyDenom g₂_printed` is not a denominator function). -/
theorem sir2_printed_model1c_discrepancy {b c : ℝ → ℝ} {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (ht : 0 ≤ t) (hy : y ∈ interior (ODE.nonnegOrthant (Fin 2)))
    (hbt : 0 < b t) (hct : 0 < c t) :
    let g1_printed : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun s z ↦ -b s * z 1 / (z 0 + z 1)
    let g2_printed : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun s _ ↦ -c s
    (0 - y 0 * g1_printed t y ≠ sir2RHS b c t y 0) ∧
      (b t * y 0 * y 1 / (y 0 + y 1) - y 1 * g2_printed t y ≠ sir2RHS b c t y 1) ∧
      (∀ h > 1 / c t, polyDenom g2_printed h t y < 0) ∧
      ¬ IsDenominatorFun (polyDenom g2_printed) := by
  intro g1_printed g2_printed
  have hy0 : 0 < y 0 := mem_interior_nonnegOrthant_iff.mp hy 0
  have hy1 : 0 < y 1 := mem_interior_nonnegOrthant_iff.mp hy 1
  have hinc_pos : 0 < b t * y 0 * y 1 / (y 0 + y 1) := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq
    rw [sir2RHS_apply_zero] at heq
    dsimp only [g1_printed] at heq
    have hsum_zero : 2 * (b t * y 0 * y 1 / (y 0 + y 1)) = 0 := by
      have halg : 2 * (b t * y 0 * y 1 / (y 0 + y 1)) =
          (0 - y 0 * (-b t * y 1 / (y 0 + y 1))) - (-b t * y 0 * y 1 / (y 0 + y 1)) := by ring
      rw [halg, heq, sub_self]
    linarith
  · intro heq
    rw [sir2RHS_apply_one] at heq
    dsimp only [g2_printed] at heq
    have hcy_pos : 0 < c t * y 1 := mul_pos hct hy1
    linarith
  · intro h hh
    have hh_pos : 0 < h := lt_trans (by positivity) hh
    have hch : 1 < c t * h := (div_lt_iff₀' hct).mp hh
    rw [polyDenom_apply]
    dsimp only [g2_printed]
    nlinarith
  · intro hden
    have hh_gt : 2 / c t > 1 / c t := by gcongr; norm_num
    have hh_pos : 0 < 2 / c t := by positivity
    have hpos := hden.pos hh_pos ht hy
    have hneg : polyDenom g2_printed (2 / c t) t y < 0 := by
      rw [polyDenom_apply]
      dsimp only [g2_printed]
      have hne : c t ≠ 0 := hct.ne'
      have hval : -c t * (2 / c t) ^ 2 + 2 / c t = -(2 / c t) := by
        field_simp [hne]; ring
      rw [hval]
      linarith
    linarith

/-! ### Nonnegative Jet Decompositions and Subtracted-Summand Discrepancy -/

/-- Positive-part jet decomposition `A_i(t, y)` for `sir2RHS b c` with all nonnegative summands. -/
noncomputable def sir2JetA (b c b_pos b_neg c_neg : ℝ → ℝ) (κ : Fin 2 → ℝ) :
    Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
  ![fun t y ↦
      (b_neg t * y 0 * y 1 / (y 0 + y 1) +
        b t ^ 2 * y 0 * y 1 ^ 3 / (y 0 + y 1) ^ 3 +
        b t * c t * y 0 ^ 2 * y 1 / (y 0 + y 1) ^ 2) / (2 * κ 0),
    fun t y ↦
      (b_pos t * y 0 * y 1 / (y 0 + y 1) + c_neg t * y 1 +
        b t ^ 2 * y 0 ^ 3 * y 1 / (y 0 + y 1) ^ 3 + c t ^ 2 * y 1) / (2 * κ 1)]

/-- Defining equality for `Papers.arxiv_2510_03420.sir2JetA`. -/
theorem sir2JetA_def (b c b_pos b_neg c_neg : ℝ → ℝ) (κ : Fin 2 → ℝ) :
    sir2JetA b c b_pos b_neg c_neg κ =
      ![fun t y ↦
          (b_neg t * y 0 * y 1 / (y 0 + y 1) +
            b t ^ 2 * y 0 * y 1 ^ 3 / (y 0 + y 1) ^ 3 +
            b t * c t * y 0 ^ 2 * y 1 / (y 0 + y 1) ^ 2) / (2 * κ 0),
        fun t y ↦
          (b_pos t * y 0 * y 1 / (y 0 + y 1) + c_neg t * y 1 +
            b t ^ 2 * y 0 ^ 3 * y 1 / (y 0 + y 1) ^ 3 + c t ^ 2 * y 1) / (2 * κ 1)] := rfl

@[simp, grind =]
theorem sir2JetA_apply_zero (b c b_pos b_neg c_neg : ℝ → ℝ) (κ : Fin 2 → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    sir2JetA b c b_pos b_neg c_neg κ 0 t y =
      (b_neg t * y 0 * y 1 / (y 0 + y 1) +
        b t ^ 2 * y 0 * y 1 ^ 3 / (y 0 + y 1) ^ 3 +
        b t * c t * y 0 ^ 2 * y 1 / (y 0 + y 1) ^ 2) / (2 * κ 0) := rfl

@[simp, grind =]
theorem sir2JetA_apply_one (b c b_pos b_neg c_neg : ℝ → ℝ) (κ : Fin 2 → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    sir2JetA b c b_pos b_neg c_neg κ 1 t y =
      (b_pos t * y 0 * y 1 / (y 0 + y 1) + c_neg t * y 1 +
        b t ^ 2 * y 0 ^ 3 * y 1 / (y 0 + y 1) ^ 3 + c t ^ 2 * y 1) / (2 * κ 1) := rfl

/-- Negative-part jet decomposition `B_i(t, y)` for `sir2RHS b c` with all nonnegative summands. -/
noncomputable def sir2JetB (b c b_pos b_neg c_pos : ℝ → ℝ) (κ : Fin 2 → ℝ) :
    Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
  ![fun t y ↦
      (b_pos t * y 0 * y 1 / (y 0 + y 1) +
        b t ^ 2 * y 0 ^ 3 * y 1 / (y 0 + y 1) ^ 3) / (2 * κ 0),
    fun t y ↦
      (b_neg t * y 0 * y 1 / (y 0 + y 1) + c_pos t * y 1 +
        b t ^ 2 * y 0 * y 1 ^ 3 / (y 0 + y 1) ^ 3 +
        b t * c t * y 0 ^ 2 * y 1 / (y 0 + y 1) ^ 2 +
        b t * c t * y 0 * y 1 / (y 0 + y 1)) / (2 * κ 1)]

/-- Defining equality for `Papers.arxiv_2510_03420.sir2JetB`. -/
theorem sir2JetB_def (b c b_pos b_neg c_pos : ℝ → ℝ) (κ : Fin 2 → ℝ) :
    sir2JetB b c b_pos b_neg c_pos κ =
      ![fun t y ↦
          (b_pos t * y 0 * y 1 / (y 0 + y 1) +
            b t ^ 2 * y 0 ^ 3 * y 1 / (y 0 + y 1) ^ 3) / (2 * κ 0),
        fun t y ↦
          (b_neg t * y 0 * y 1 / (y 0 + y 1) + c_pos t * y 1 +
            b t ^ 2 * y 0 * y 1 ^ 3 / (y 0 + y 1) ^ 3 +
            b t * c t * y 0 ^ 2 * y 1 / (y 0 + y 1) ^ 2 +
            b t * c t * y 0 * y 1 / (y 0 + y 1)) / (2 * κ 1)] := rfl

@[simp, grind =]
theorem sir2JetB_apply_zero (b c b_pos b_neg c_pos : ℝ → ℝ) (κ : Fin 2 → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    sir2JetB b c b_pos b_neg c_pos κ 0 t y =
      (b_pos t * y 0 * y 1 / (y 0 + y 1) +
        b t ^ 2 * y 0 ^ 3 * y 1 / (y 0 + y 1) ^ 3) / (2 * κ 0) := rfl

@[simp, grind =]
theorem sir2JetB_apply_one (b c b_pos b_neg c_pos : ℝ → ℝ) (κ : Fin 2 → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    sir2JetB b c b_pos b_neg c_pos κ 1 t y =
      (b_neg t * y 0 * y 1 / (y 0 + y 1) + c_pos t * y 1 +
        b t ^ 2 * y 0 * y 1 ^ 3 / (y 0 + y 1) ^ 3 +
        b t * c t * y 0 ^ 2 * y 1 / (y 0 + y 1) ^ 2 +
        b t * c t * y 0 * y 1 / (y 0 + y 1)) / (2 * κ 1) := rfl

/-- **Nonnegative decomposition verification for `sir2JetA` and `sir2JetB`**: when `b` and `c` are
nonnegative and differentiable on `[0, ∞)`,
`(b_pos, b_neg) ∈ NonnegDecomposition (Ici 0) (deriv b)`,
`(c_pos, c_neg) ∈ NonnegDecomposition (Ici 0) (deriv c)`, and `0 < κ i`, the pair
`(sir2JetA ... i, sir2JetB ... i)` belongs to
`NonnegDecomposition (posTimeStateDomain 2) (v_i / (2 * κ i))` for both coordinates `i : Fin 2`. -/
theorem sir2JetAB_mem_nonnegDecomposition {b c b_pos b_neg c_pos c_neg : ℝ → ℝ}
    {κ : Fin 2 → ℝ}
    (hbc_nonneg : ∀ t ≥ 0, 0 ≤ b t ∧ 0 ≤ c t)
    (hb_diff : ∀ t ≥ 0, DifferentiableAt ℝ b t)
    (hc_diff : ∀ t ≥ 0, DifferentiableAt ℝ c t)
    (hb_dec : (b_pos, b_neg) ∈ NonnegDecomposition (Ici 0) (deriv b))
    (hc_dec : (c_pos, c_neg) ∈ NonnegDecomposition (Ici 0) (deriv c))
    (hκ : ∀ i, 0 < κ i) (i : Fin 2) :
    (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ sir2JetA b c b_pos b_neg c_neg κ i p.1 p.2,
      fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ sir2JetB b c b_pos b_neg c_pos κ i p.1 p.2) ∈
      NonnegDecomposition (posTimeStateDomain 2)
        (fun p ↦ trajectoryJet (sir2RHS b c) i p.1 p.2 / (2 * κ i)) := by
  obtain ⟨hb_pos, hb_neg, hb_eq⟩ := mem_nonnegDecomposition_iff.mp hb_dec
  obtain ⟨hc_pos, hc_neg, hc_eq⟩ := mem_nonnegDecomposition_iff.mp hc_dec
  rw [mem_nonnegDecomposition_iff]
  refine ⟨fun ⟨t, y⟩ hp ↦ ?_, fun ⟨t, y⟩ hp ↦ ?_, fun ⟨t, y⟩ hp ↦ ?_⟩
  · obtain ⟨ht, hy⟩ := mem_posTimeStateDomain_iff.mp hp
    obtain ⟨hbt, hct⟩ := hbc_nonneg t ht
    have hy0 : 0 < y 0 := mem_interior_nonnegOrthant_iff.mp hy 0
    have hy1 : 0 < y 1 := mem_interior_nonnegOrthant_iff.mp hy 1
    have hbp : 0 ≤ b_pos t := hb_pos t ht
    have hbn : 0 ≤ b_neg t := hb_neg t ht
    have hcn : 0 ≤ c_neg t := hc_neg t ht
    fin_cases i
    · dsimp only
      rw [Fin.zero_eta, sir2JetA_apply_zero]
      have hκ0 : 0 < κ 0 := hκ 0
      positivity
    · dsimp only
      rw [Fin.mk_one, sir2JetA_apply_one]
      have hκ1 : 0 < κ 1 := hκ 1
      positivity
  · obtain ⟨ht, hy⟩ := mem_posTimeStateDomain_iff.mp hp
    obtain ⟨hbt, hct⟩ := hbc_nonneg t ht
    have hy0 : 0 < y 0 := mem_interior_nonnegOrthant_iff.mp hy 0
    have hy1 : 0 < y 1 := mem_interior_nonnegOrthant_iff.mp hy 1
    have hbp : 0 ≤ b_pos t := hb_pos t ht
    have hbn : 0 ≤ b_neg t := hb_neg t ht
    have hcp : 0 ≤ c_pos t := hc_pos t ht
    fin_cases i
    · dsimp only
      rw [Fin.zero_eta, sir2JetB_apply_zero]
      have hκ0 : 0 < κ 0 := hκ 0
      positivity
    · dsimp only
      rw [Fin.mk_one, sir2JetB_apply_one]
      have hκ1 : 0 < κ 1 := hκ 1
      positivity
  · obtain ⟨ht, hy⟩ := mem_posTimeStateDomain_iff.mp hp
    have hb_d : deriv b t = b_pos t - b_neg t := (hb_eq t ht).symm
    have hc_d : deriv c t = c_pos t - c_neg t := (hc_eq t ht).symm
    fin_cases i
    · dsimp only
      rw [Fin.zero_eta, sir2JetA_apply_zero, sir2JetB_apply_zero,
        trajectoryJet_sir2RHS_zero (hb_diff t ht) hy, hb_d]
      ring
    · dsimp only
      rw [Fin.mk_one, sir2JetA_apply_one, sir2JetB_apply_one,
        trajectoryJet_sir2RHS_one (hb_diff t ht) (hc_diff t ht) hy, hb_d, hc_d]
      ring

/-- **Discrepancy witness for subtracted summands in the SIR jet decomposition**: on the positive
variable-coefficient SIR parameters `b(t) = 1 / (1 + t)` and `c(t) = 2 / (1 + t)` with valid
nonnegative derivative decompositions `(0, 1 / (1 + t)^2) ∈ NonnegDecomposition (Ici 0) (deriv b)`
and `(0, 2 / (1 + t)^2) ∈ NonnegDecomposition (Ici 0) (deriv c)`, `κ = (1, 1)`, and positive state
`y = (4/5, 1/5)` at `t = 0`, negating the `b_neg` summand in `A_1`, the `c_neg` summand in `A_2`,
and the last four summands of `B_2` violates `NonnegDecomposition` in both coordinates (with
`B_2 < 0` at `(0, (4/5, 1/5))`). -/
theorem sir2_printed_model1d_discrepancy :
    let b : ℝ → ℝ := fun t ↦ 1 / (1 + t)
    let c : ℝ → ℝ := fun t ↦ 2 / (1 + t)
    let b_pos : ℝ → ℝ := fun _ ↦ 0
    let b_neg : ℝ → ℝ := fun t ↦ 1 / (1 + t) ^ 2
    let c_pos : ℝ → ℝ := fun _ ↦ 0
    let c_neg : ℝ → ℝ := fun t ↦ 2 / (1 + t) ^ 2
    let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4 / 5, 1 / 5]
    let A1_printed : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun ⟨t, y⟩ ↦
      (-b_neg t * y 0 * y 1 / (y 0 + y 1) +
        b t ^ 2 * y 0 * y 1 ^ 3 / (y 0 + y 1) ^ 3 +
        b t * c t * y 0 ^ 2 * y 1 / (y 0 + y 1) ^ 2) / 2
    let B1_printed : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun ⟨t, y⟩ ↦
      (b_pos t * y 0 * y 1 / (y 0 + y 1) +
        b t ^ 2 * y 0 ^ 3 * y 1 / (y 0 + y 1) ^ 3) / 2
    let A2_printed : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun ⟨t, y⟩ ↦
      (b_pos t * y 0 * y 1 / (y 0 + y 1) - c_neg t * y 1 +
        b t ^ 2 * y 0 ^ 3 * y 1 / (y 0 + y 1) ^ 3 + c t ^ 2 * y 1) / 2
    let B2_printed : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun ⟨t, y⟩ ↦
      (b_neg t * y 0 * y 1 / (y 0 + y 1) - c_pos t * y 1 -
        b t ^ 2 * y 0 * y 1 ^ 3 / (y 0 + y 1) ^ 3 -
        b t * c t * y 0 ^ 2 * y 1 / (y 0 + y 1) ^ 2 -
        b t * c t * y 0 * y 1 / (y 0 + y 1)) / 2
    (b_pos, b_neg) ∈ NonnegDecomposition (Ici 0) (deriv b) ∧
      (c_pos, c_neg) ∈ NonnegDecomposition (Ici 0) (deriv c) ∧
      (0, y₀) ∈ posTimeStateDomain 2 ∧
      B2_printed (0, y₀) < 0 ∧
      (A1_printed, B1_printed) ∉
        NonnegDecomposition (posTimeStateDomain 2)
          (fun p ↦ trajectoryJet (sir2RHS b c) 0 p.1 p.2 / (2 * 1)) ∧
      (A2_printed, B2_printed) ∉
        NonnegDecomposition (posTimeStateDomain 2)
          (fun p ↦ trajectoryJet (sir2RHS b c) 1 p.1 p.2 / (2 * 1)) := by
  intro b c b_pos b_neg c_pos c_neg y₀ A1_printed B1_printed A2_printed B2_printed
  have hb_hasDeriv : ∀ t ≥ (0 : ℝ), HasDerivAt b (-1 / (1 + t) ^ 2) t := fun t ht ↦ by
    have h1t : 1 + t ≠ 0 := by linarith
    have hd : HasDerivAt (fun s : ℝ ↦ (1 + s)⁻¹) (-(1 / (1 + t) ^ 2)) t := by
      convert ((hasDerivAt_id' t).const_add (1 : ℝ)).inv h1t using 1
      ring
    convert hd using 1
    · ext s; simp [b, one_div]
    · ring
  have hc_hasDeriv : ∀ t ≥ (0 : ℝ), HasDerivAt c (-2 / (1 + t) ^ 2) t := fun t ht ↦ by
    have heq : c = fun s ↦ 2 * b s := by ext s; dsimp [b, c]; ring
    rw [heq]
    convert (hb_hasDeriv t ht).const_mul 2 using 1
    ring
  have hy₀_mem : y₀ ∈ interior (ODE.nonnegOrthant (Fin 2)) := by
    rw [mem_interior_nonnegOrthant_iff]
    intro i; fin_cases i <;> simp [y₀]
  have hp₀ : (0, y₀) ∈ posTimeStateDomain 2 :=
    mem_posTimeStateDomain_iff.mpr ⟨le_rfl, hy₀_mem⟩
  have hB2_neg : B2_printed (0, y₀) < 0 := by
    dsimp only [B2_printed, b, c, b_neg, c_pos, y₀]
    norm_num
  refine ⟨?_, ?_, hp₀, hB2_neg, ?_, ?_⟩
  · rw [mem_nonnegDecomposition_iff]
    refine ⟨fun _ _ ↦ le_rfl, fun t _ ↦ by dsimp [b_neg]; positivity, fun t ht ↦ ?_⟩
    rw [(hb_hasDeriv t ht).deriv]
    dsimp [b_pos, b_neg]; ring
  · rw [mem_nonnegDecomposition_iff]
    refine ⟨fun _ _ ↦ le_rfl, fun t _ ↦ by dsimp [c_neg]; positivity, fun t ht ↦ ?_⟩
    rw [(hc_hasDeriv t ht).deriv]
    dsimp [c_pos, c_neg]; ring
  · intro hmem1
    have heq1 := (mem_nonnegDecomposition_iff.mp hmem1).2.2 (0, y₀) hp₀
    rw [trajectoryJet_sir2RHS_zero (hb_hasDeriv 0 le_rfl).differentiableAt hy₀_mem,
      (hb_hasDeriv 0 le_rfl).deriv] at heq1
    dsimp only [A1_printed, B1_printed, b, c, b_pos, b_neg, y₀] at heq1
    norm_num at heq1
  · intro hmem2
    have hnonneg2 := (mem_nonnegDecomposition_iff.mp hmem2).2.1 (0, y₀) hp₀
    linarith

end Sir2AndDecompositions

end Papers.arxiv_2510_03420
