module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Chico-Vázquez and I. M. Griffiths,
   "A mathematical model for optimal breakaways in cycling: balancing energy expenditure and crash
   risk", arXiv:2507.02992 (v1), https://arxiv.org/abs/2507.02992v1. Original paper copyright (c)
   2025 J. Chico-Vázquez, I. M. Griffiths, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (CC BY 4.0 Section
   5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Governing Equations, Non-Dimensionalization, Crash Dynamics, and Breakaway Objective

This module formalizes under standard Lean axioms the governing physical and probabilistic
foundations of the cycling breakaway model of J. Chico-Vázquez and I. M. Griffiths,
*A mathematical model for optimal breakaways in cycling: balancing energy expenditure and crash
risk* (`arXiv:2507.02992v1`):

1. **Peloton averaging and rectangular grid geometry**: arithmetic averaging across an `N`-rider
   peloton, linearity and strict-inequality laws, and front-of-peloton position across `N_∥` rows.
2. **Position-dependent aerodynamic drag and lurking power**: exponential drafting drag as a
   function of trailing distance `ζ` and rider index `i`, strict decrease along the peloton,
   peloton mean drag, and dimensionless drag `C_{d,i}` (equal to quasi-steady lurking power).
3. **Dimensional and dimensionless equations of motion and energy scaling**: Newton's second law in
   power form for individual riders and the peloton average, cumulative energy integrals, physical
   time, energy, and inertia scales, exact ODE and integral non-dimensionalization equivalences,
   and the quasi-steady unit-peloton trajectory.
4. **General and exponential crash propagation and spatial crash integrals**: distance-based crash
   propagation with arbitrary initiation distributions (zero-indexed and one-indexed), exponential
   backward propagation, closed-form conditional crash probability `H(i; ω)`, monotonicity in `i`
   and antitonicity in `ω`, and Lebesgue interval-integral evaluation for a simple breakaway.
5. **Breakaway objective function and finish-time-ahead convention**: finish-time advantage ahead
   of the peloton and risk-weighted objective function `M = -β Δt + (1 - β) P`.

## Main declarations

* `Papers.arxiv_2507_02992.pelotonAvg`, `Papers.arxiv_2507_02992.pelotonHeadPos` — peloton
  arithmetic average and front-of-peloton position relative to the peloton centre.
* `Papers.arxiv_2507_02992.dimDragProfile`, `Papers.arxiv_2507_02992.riderDimDrag`,
  `Papers.arxiv_2507_02992.pelotonMeanDrag`, `Papers.arxiv_2507_02992.dimlessDrag` —
  continuous and discrete dimensional drag, peloton mean drag, and dimensionless drag `C_{d,i}`.
* `Papers.arxiv_2507_02992.dimlessDrag_lt_dimlessDrag_one`,
  `Papers.arxiv_2507_02992.dimlessDrag_last_lt_one`,
  `Papers.arxiv_2507_02992.dimlessDrag_lt_one_iff`,
  `Papers.arxiv_2507_02992.dimlessDrag_two_gt_one_benchmark` — unconditional drafting bounds and
  exact threshold characterization for `C_{d,i} < 1`, plus the benchmark witness at `i = 2`.
* `Papers.arxiv_2507_02992.IsDimRiderTrajectory`,
  `Papers.arxiv_2507_02992.isDimRiderTrajectory_peloton_avg` — dimensional equation of motion and
  its exact peloton average.
* `Papers.arxiv_2507_02992.dimEnergy`, `Papers.arxiv_2507_02992.dimlessEnergy`,
  `Papers.arxiv_2507_02992.timeScale`, `Papers.arxiv_2507_02992.energyScale`,
  `Papers.arxiv_2507_02992.paperPrintedEnergyScale`, `Papers.arxiv_2507_02992.inertiaParam`,
  `Papers.arxiv_2507_02992.dimEnergy_rescaled_eq` — cumulative energy integrals, physical scales,
  and exact integral non-dimensionalization.
* `Papers.arxiv_2507_02992.IsDimlessPelotonTrajectory`,
  `Papers.arxiv_2507_02992.IsDimlessRiderTrajectory`,
  `Papers.arxiv_2507_02992.isDimRiderTrajectory_rescaled_iff`,
  `Papers.arxiv_2507_02992.quasiSteady_unit_peloton_vel_iff`,
  `Papers.arxiv_2507_02992.isDimlessPelotonTrajectory_quasiSteady_unit` — dimensionless ODEs,
  exact rescaling equivalence, and the quasi-steady unit-peloton solution.
* `Papers.arxiv_2507_02992.generalCrashPropagate`,
  `Papers.arxiv_2507_02992.generalCondCrashProbZero`,
  `Papers.arxiv_2507_02992.generalCondCrashProb`,
  `Papers.arxiv_2507_02992.expCrashPropagate`, `Papers.arxiv_2507_02992.condCrashProb` —
  general and exponential crash-propagation laws and conditional crash probabilities.
* `Papers.arxiv_2507_02992.raceCrashProb`, `Papers.arxiv_2507_02992.simpleAttackPosProfile`,
  `Papers.arxiv_2507_02992.simpleAttackCrashProb`,
  `Papers.arxiv_2507_02992.raceCrashProb_simpleAttack_eq`,
  `Papers.arxiv_2507_02992.hasDerivAt_simpleAttackCrashProb` — spatial crash integrals and the
  simple-breakaway closed form and derivative.
* `Papers.arxiv_2507_02992.timeAhead`, `Papers.arxiv_2507_02992.unitTimeAhead`,
  `Papers.arxiv_2507_02992.breakawayObjective` — finish-time advantage and risk-weighted
  breakaway objective function.

## Source correspondence

* `cycling_project.tex`, §2.1 (lines 180–220): `IsDimRiderTrajectory` (eq. (1)),
  `dimDragProfile` and `riderDimDrag` (eq. (2)), `pelotonAvg` (eq. (3)),
  `isDimRiderTrajectory_peloton_avg` (eq. (4)), `pelotonHeadPos` (line 210), and `dimEnergy`
  (eq. (5)).
* `cycling_project.tex`, §2.2 (lines 222–268): `timeScale`, `energyScale`, and
  `paperPrintedEnergyScale` (eq. (6)), `IsDimlessPelotonTrajectory` (eq. (7)),
  `inertiaParam` (eq. (8)), `IsDimlessRiderTrajectory` (eq. (9)), `pelotonLengthRatio`
  (eq. (10)), `dimlessEnergy` (eq. (11)), and the quasi-steady `ε = 0` regime (line 268).
* `cycling_project.tex`, §2.3 and §2.3.1 (lines 269–317): `expCrashPropagate` (eq. (12)),
  `condCrashProb` (eq. (13)), `raceCrashProb` (eq. (14)), `constRate_raceCrashProb_eq`
  (eq. (15)), and `simpleAttackPosProfile` / `simpleAttackCrashProb` /
  `raceCrashProb_simpleAttack_eq` (eq. (16)).
* `cycling_project.tex`, §2.4 (lines 318–326) and §3 (line 340, line 379): `timeAhead`,
  `unitTimeAhead`, `breakawayObjective` (eq. (17)), and lurking-power drag bounds.
* `sections/appendix_complex_crash.tex`, Appendix D (lines 3–16): `generalCrashPropagate`
  (eq. (52)) and `generalCondCrashProbZero` / `generalCondCrashProb` (eq. (53)).

## Formalization Notes

1. **Non-dimensional energy scale exponent (`cycling_project.tex`, §2.2, eq. (6), line 227)**: the
   printed scaling reads `Ê = (⟨Ĉ_d⟩ ρ A ⟨P̂(0)⟩ L^3 / 2)^{1/3} E` (`paperPrintedEnergyScale`),
   whereas substituting `P̂ = ⟨P̂(0)⟩ P` and `t̂ = T_0 t` into `Ê = ∫_0^{t̂} P̂ dt̂'` yields
   `⟨P̂(0)⟩^2` inside the cube root (`energyScale`, proved in
   `energyScale_eq_pZeroAvg_mul_timeScale` and `dimEnergy_rescaled_eq`). Both scales agree if and
   only if `⟨P̂(0)⟩ = 1` (`paperPrintedEnergyScale_eq_iff`), with concrete benchmark witness
   `paperPrintedEnergyScale_benchmark_discrepancy`.
2. **Prose sign of `Δt` (`cycling_project.tex`, §2.4, line 323 vs. §3, eq. (22), line 379)**: §2.4
   prose writes `Δt = t_f - t_p` while stating that `M = -β Δt + (1 - β) P` (eq. (17)) should be
   low when the rider finishes ahead of the peloton (`t_f < t_p`), whereas §3 eq. (22) and all
   subsequent equations use `Δt = 1 - t_f = t_p - t_f` (`timeAhead`). Theorems
   `timeAhead_prose_sign_discrepancy` and `timeAhead_prose_sign_benchmark` exhibit the sign
   reversal whenever `t_f < t_p` and `β > 0`.
3. **Lurking-power inequality for near-front riders (`cycling_project.tex`, §3, line 340)**: the
   remark that `P_{l,i} = C_{d,i} < 1` for every `i > 1` holds only past the mean-drag threshold
   (`dimlessDrag_lt_one_iff`) and unconditionally at the rear (`dimlessDrag_last_lt_one`), whereas
   `C_{d,i} < C_{d,1}` holds for every `i ≥ 2` (`dimlessDrag_lt_dimlessDrag_one`). On the paper's
   benchmark parameters `Ĉ_d^{min} = 0.05`, `Ĉ_d^{max} = 0.9`, `λ = 0.25`, `N = 75`, rider `i = 2`
   has `C_{d,2} > 1` (`dimlessDrag_two_gt_one_benchmark`).
-/

public section

namespace Papers.arxiv_2507_02992

/-! ### Peloton Averaging and Grid Geometry -/

/-- Arithmetic average `(1 / N) ∑_{i=1}^N f(i)` of a rider-indexed quantity across an `N`-rider
peloton indexed `1, …, N`. -/
noncomputable def pelotonAvg (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, f i

/-- Definitional unfolding of `pelotonAvg`. -/
theorem pelotonAvg_def (N : ℕ) (f : ℕ → ℝ) :
    pelotonAvg N f = (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, f i := by rfl

/-- At `N = 0`, the peloton average vanishes. -/
@[simp]
theorem pelotonAvg_zero (f : ℕ → ℝ) : pelotonAvg 0 f = 0 := by simp [pelotonAvg]

/-- For a single-rider peloton (`N = 1`), the peloton average evaluates to `f 1`. -/
@[simp]
theorem pelotonAvg_one (f : ℕ → ℝ) : pelotonAvg 1 f = f 1 := by simp [pelotonAvg]

/-- The peloton average of a constant quantity over `1 ≤ N` riders equals that constant. -/
@[simp]
theorem pelotonAvg_const {N : ℕ} (hN : 1 ≤ N) (c : ℝ) : pelotonAvg N (fun _ ↦ c) = c := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [pelotonAvg, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    inv_mul_cancel_left₀ hN0]

/-- Congruence of `pelotonAvg` when two rider profiles agree on `1, …, N`. -/
theorem pelotonAvg_congr {N : ℕ} {f g : ℕ → ℝ} (h : ∀ i ∈ Finset.Icc 1 N, f i = g i) :
    pelotonAvg N f = pelotonAvg N g := by
  rw [pelotonAvg, pelotonAvg, Finset.sum_congr rfl h]

/-- Linearity of `pelotonAvg` with respect to pointwise addition. -/
theorem pelotonAvg_add (N : ℕ) (f g : ℕ → ℝ) :
    pelotonAvg N (fun i ↦ f i + g i) = pelotonAvg N f + pelotonAvg N g := by
  rw [pelotonAvg, pelotonAvg, pelotonAvg, Finset.sum_add_distrib, mul_add]

/-- Linearity of `pelotonAvg` with respect to pointwise subtraction. -/
theorem pelotonAvg_sub (N : ℕ) (f g : ℕ → ℝ) :
    pelotonAvg N (fun i ↦ f i - g i) = pelotonAvg N f - pelotonAvg N g := by
  rw [pelotonAvg, pelotonAvg, pelotonAvg, Finset.sum_sub_distrib, mul_sub]

/-- Left scalar-multiplication linearity of `pelotonAvg`. -/
theorem pelotonAvg_mul_left (N : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    pelotonAvg N (fun i ↦ c * f i) = c * pelotonAvg N f := by
  rw [pelotonAvg, pelotonAvg, ← Finset.mul_sum]; ring

/-- Right scalar-multiplication linearity of `pelotonAvg`. -/
theorem pelotonAvg_mul_right (N : ℕ) (f : ℕ → ℝ) (c : ℝ) :
    pelotonAvg N (fun i ↦ f i * c) = pelotonAvg N f * c := by
  rw [pelotonAvg, pelotonAvg, ← Finset.sum_mul]; ring

/-- Normalization by a nonzero peloton average produces a rider profile with unit average. -/
theorem pelotonAvg_div_self {N : ℕ} {f : ℕ → ℝ} (hf : pelotonAvg N f ≠ 0) :
    pelotonAvg N (fun i ↦ f i / pelotonAvg N f) = 1 := by
  simp only [div_eq_mul_inv]; rw [pelotonAvg_mul_right, mul_inv_cancel₀ hf]

/-- Nonnegativity of `pelotonAvg` for pointwise nonnegative quantities on `1, …, N`. -/
theorem pelotonAvg_nonneg {N : ℕ} {f : ℕ → ℝ} (hf : ∀ i ∈ Finset.Icc 1 N, 0 ≤ f i) :
    0 ≤ pelotonAvg N f :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg hf)

/-- Strict positivity of `pelotonAvg` when `f ≥ 0` on `1, …, N` and `f i₀ > 0` for some rider. -/
theorem pelotonAvg_pos {N : ℕ} {f : ℕ → ℝ} (hf_nonneg : ∀ i ∈ Finset.Icc 1 N, 0 ≤ f i)
    {i₀ : ℕ} (hi₀ : i₀ ∈ Finset.Icc 1 N) (hf_pos : 0 < f i₀) :
    0 < pelotonAvg N f := by
  have hmem := Finset.mem_Icc.mp hi₀
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  exact mul_pos (inv_pos.mpr hN) (Finset.sum_pos' hf_nonneg ⟨i₀, hi₀, hf_pos⟩)

/-- Monotonicity of `pelotonAvg` under pointwise inequalities on `1, …, N`. -/
theorem pelotonAvg_mono {N : ℕ} {f g : ℕ → ℝ} (h : ∀ i ∈ Finset.Icc 1 N, f i ≤ g i) :
    pelotonAvg N f ≤ pelotonAvg N g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (inv_nonneg.mpr (Nat.cast_nonneg N))

/-- Strict upper bound `pelotonAvg N f < c` when `f ≤ c` on `1, …, N` and `f i < c` somewhere. -/
theorem pelotonAvg_lt_of_forall_le_exists_lt {N : ℕ} {f : ℕ → ℝ} {c : ℝ}
    (hle : ∀ i ∈ Finset.Icc 1 N, f i ≤ c) (hlt : ∃ i ∈ Finset.Icc 1 N, f i < c) :
    pelotonAvg N f < c := by
  rcases hlt with ⟨i₀, hi₀, hi₀_lt⟩
  have hmem := Finset.mem_Icc.mp hi₀
  have hN1 : 1 ≤ N := by omega
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← pelotonAvg_const hN1 c, pelotonAvg, pelotonAvg]
  exact mul_lt_mul_of_pos_left (Finset.sum_lt_sum hle ⟨i₀, hi₀, hi₀_lt⟩) (inv_pos.mpr hN_pos)

/-- Strict lower bound `c < pelotonAvg N f` when `c ≤ f` on `1, …, N` and `c < f i` somewhere. -/
theorem lt_pelotonAvg_of_forall_ge_exists_gt {N : ℕ} {f : ℕ → ℝ} {c : ℝ}
    (hge : ∀ i ∈ Finset.Icc 1 N, c ≤ f i) (hgt : ∃ i ∈ Finset.Icc 1 N, c < f i) :
    c < pelotonAvg N f := by
  rcases hgt with ⟨i₀, hi₀, hi₀_gt⟩
  have hmem := Finset.mem_Icc.mp hi₀
  have hN1 : 1 ≤ N := by omega
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← pelotonAvg_const hN1 c, pelotonAvg, pelotonAvg]
  exact mul_lt_mul_of_pos_left (Finset.sum_lt_sum hge ⟨i₀, hi₀, hi₀_gt⟩) (inv_pos.mpr hN_pos)

/-- Position of the front of a rectangular peloton with `nParallel` rows spaced by axle-to-axle
distance `d`, expressed in terms of the average longitudinal rider position `avgPos`. -/
noncomputable def pelotonHeadPos (avgPos : ℝ) (nParallel : ℕ) (d : ℝ) : ℝ :=
  avgPos + ((nParallel : ℝ) - 1) * d / 2

/-- Definitional unfolding of `pelotonHeadPos`. -/
theorem pelotonHeadPos_def (avgPos : ℝ) (nParallel : ℕ) (d : ℝ) :
    pelotonHeadPos avgPos nParallel d = avgPos + ((nParallel : ℝ) - 1) * d / 2 := by rfl

/-- For a single-row peloton (`nParallel = 1`), the front position coincides with `avgPos`. -/
@[simp]
theorem pelotonHeadPos_one_row (avgPos d : ℝ) : pelotonHeadPos avgPos 1 d = avgPos := by
  simp [pelotonHeadPos]

/-- Time differentiation preserves velocity when shifting from `avgPos` to `pelotonHeadPos`. -/
theorem hasDerivAt_pelotonHeadPos {avgPos : ℝ → ℝ} {v t : ℝ} (nParallel : ℕ) (d : ℝ)
    (h : HasDerivAt avgPos v t) :
    HasDerivAt (fun τ ↦ pelotonHeadPos (avgPos τ) nParallel d) v t := by
  simpa [pelotonHeadPos] using h.add_const (((nParallel : ℝ) - 1) * d / 2)

private lemma two_mul_sum_Icc_sub_one (n : ℕ) :
    2 * ∑ r ∈ Finset.Icc 1 n, ((r : ℝ) - 1) = (n : ℝ) * ((n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnotmem, mul_add, ih]; push_cast; ring

/-- Averaging longitudinal row positions `xHead - (r - 1) d` across `nParallel ≥ 1` rows and
applying `pelotonHeadPos` recovers the exact head position `xHead`. -/
theorem pelotonHeadPos_row_avg {nParallel : ℕ} (hn : 1 ≤ nParallel) (xHead d : ℝ) :
    pelotonHeadPos (pelotonAvg nParallel (fun r ↦ xHead - ((r : ℝ) - 1) * d)) nParallel d =
      xHead := by
  have hn0 : (nParallel : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [pelotonHeadPos, pelotonAvg_sub, pelotonAvg_const hn, pelotonAvg_mul_right, pelotonAvg]
  have hsum := two_mul_sum_Icc_sub_one nParallel
  have havg : (nParallel : ℝ)⁻¹ * ∑ r ∈ Finset.Icc 1 nParallel, ((r : ℝ) - 1) =
      ((nParallel : ℝ) - 1) / 2 := by field_simp [hn0]; linarith
  rw [havg]; ring

/-! ### Aerodynamic Drag Profile and Lurking Power -/

/-- Dimensional drag coefficient `Ĉ_d(ζ)` as a function of trailing distance `ζ` behind the front
of the peloton, decaying exponentially from `cMax` towards `cMin` for `ζ > 0` and taking `cMax`
for `ζ ≤ 0`. -/
noncomputable def dimDragProfile (cMin cMax lam d zeta : ℝ) : ℝ :=
  if 0 < zeta then cMin + (cMax - cMin) * Real.exp (-lam * (zeta / d)) else cMax

/-- Definitional unfolding of `dimDragProfile`. -/
theorem dimDragProfile_def (cMin cMax lam d zeta : ℝ) :
    dimDragProfile cMin cMax lam d zeta =
      if 0 < zeta then cMin + (cMax - cMin) * Real.exp (-lam * (zeta / d)) else cMax := by rfl

/-- Behind the peloton leader (`0 < zeta`), `dimDragProfile` follows exponential drafting decay. -/
theorem dimDragProfile_of_pos (cMin cMax lam d : ℝ) {zeta : ℝ} (h : 0 < zeta) :
    dimDragProfile cMin cMax lam d zeta =
      cMin + (cMax - cMin) * Real.exp (-lam * (zeta / d)) := by
  rw [dimDragProfile]; split_ifs; rfl

/-- At or ahead of the peloton leader (`zeta ≤ 0`), `dimDragProfile` equals the solo drag `cMax`. -/
theorem dimDragProfile_of_nonpos (cMin cMax lam d : ℝ) {zeta : ℝ} (h : zeta ≤ 0) :
    dimDragProfile cMin cMax lam d zeta = cMax := by
  rw [dimDragProfile]; split_ifs with hpos
  · linarith
  · rfl

/-- At the head of the peloton (`zeta = 0`), `dimDragProfile` equals `cMax`. -/
@[simp]
theorem dimDragProfile_zero (cMin cMax lam d : ℝ) : dimDragProfile cMin cMax lam d 0 = cMax :=
  dimDragProfile_of_nonpos cMin cMax lam d le_rfl

/-- Unified branch-free representation of `dimDragProfile` via `max zeta 0`. -/
theorem dimDragProfile_eq_max (cMin cMax lam d zeta : ℝ) :
    dimDragProfile cMin cMax lam d zeta =
      cMin + (cMax - cMin) * Real.exp (-lam * (max zeta 0 / d)) := by
  rw [dimDragProfile]; split_ifs with h
  · rw [max_eq_left h.le]
  · rw [max_eq_right (not_lt.mp h)]; simp

/-- Continuity of `dimDragProfile` across the peloton boundary `zeta = 0`, where both branches take
the common value `cMax`. -/
theorem continuous_dimDragProfile (cMin cMax lam d : ℝ) :
    Continuous (dimDragProfile cMin cMax lam d) := by
  have h_eq : dimDragProfile cMin cMax lam d =
      fun zeta ↦ cMin + (cMax - cMin) * Real.exp (-lam * (max zeta 0 / d)) := by
    ext zeta; exact dimDragProfile_eq_max cMin cMax lam d zeta
  rw [h_eq]
  refine continuous_const.add (continuous_const.mul (Real.continuous_exp.comp ?_))
  exact continuous_const.mul ((continuous_id.max continuous_const).div_const d)

/-- Strict decrease of `dimDragProfile` with trailing distance on `[0, ∞)` when `cMin < cMax`,
`0 < lam`, and `0 < d`. -/
theorem dimDragProfile_strictAntiOn_Ici {cMin cMax lam d : ℝ}
    (hc : cMin < cMax) (hlam : 0 < lam) (hd : 0 < d) :
    StrictAntiOn (dimDragProfile cMin cMax lam d) (Set.Ici 0) := by
  intro z₁ hz₁ z₂ hz₂ hzlt
  rw [Set.mem_Ici] at hz₁ hz₂
  rw [dimDragProfile_eq_max, dimDragProfile_eq_max, max_eq_left hz₁, max_eq_left hz₂]
  have hdiv : z₁ / d < z₂ / d := div_lt_div_of_pos_right hzlt hd
  have hexp : Real.exp (-lam * (z₂ / d)) < Real.exp (-lam * (z₁ / d)) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  linarith [mul_lt_mul_of_pos_left hexp (sub_pos.mpr hc)]

/-- Dimensional drag coefficient `Ĉ_{d,i}` of the rider at discrete drafting position `i`
(`i = 1 + ζ_i / d`). -/
noncomputable def riderDimDrag (cMin cMax lam : ℝ) (i : ℕ) : ℝ :=
  if 1 < i then cMin + (cMax - cMin) * Real.exp (-lam * ((i : ℝ) - 1)) else cMax

/-- Definitional unfolding of `riderDimDrag`. -/
theorem riderDimDrag_def (cMin cMax lam : ℝ) (i : ℕ) :
    riderDimDrag cMin cMax lam i =
      if 1 < i then cMin + (cMax - cMin) * Real.exp (-lam * ((i : ℝ) - 1)) else cMax := by rfl

/-- The leader at drafting position `i = 1` experiences full solo drag `cMax`. -/
@[simp]
theorem riderDimDrag_one (cMin cMax lam : ℝ) : riderDimDrag cMin cMax lam 1 = cMax := by
  simp [riderDimDrag]

/-- For every rider position `i ≥ 1`, `riderDimDrag` satisfies the unified exponential formula
`cMin + (cMax - cMin) * exp(-lam * (i - 1))`. -/
theorem riderDimDrag_eq_exp (cMin cMax lam : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    riderDimDrag cMin cMax lam i =
      cMin + (cMax - cMin) * Real.exp (-lam * ((i : ℝ) - 1)) := by
  rw [riderDimDrag]; split_ifs with hgt
  · rfl
  · obtain rfl : i = 1 := by omega
    simp

/-- Compatibility of discrete rider drag `riderDimDrag` with `dimDragProfile` under the spacing
relation `ζ_i = (i - 1) * d` (`i = 1 + ζ_i / d`). -/
theorem riderDimDrag_eq_dimDragProfile (cMin cMax lam : ℝ) {i : ℕ} (hi : 1 ≤ i)
    {d : ℝ} (hd : 0 < d) :
    riderDimDrag cMin cMax lam i = dimDragProfile cMin cMax lam d (((i : ℝ) - 1) * d) := by
  rw [riderDimDrag_eq_exp cMin cMax lam hi, dimDragProfile_eq_max]
  have hnonneg : 0 ≤ ((i : ℝ) - 1) * d :=
    mul_nonneg (sub_nonneg.mpr (Nat.one_le_cast.mpr hi)) hd.le
  rw [max_eq_left hnonneg, mul_div_cancel_right₀ _ hd.ne']

/-- Strict decrease of `riderDimDrag` along the peloton for `1 ≤ i < j` when `cMin < cMax` and
`0 < lam`. -/
theorem riderDimDrag_lt_of_lt {cMin cMax lam : ℝ} (hc : cMin < cMax) (hlam : 0 < lam)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    riderDimDrag cMin cMax lam j < riderDimDrag cMin cMax lam i := by
  rw [riderDimDrag_eq_exp cMin cMax lam hi, riderDimDrag_eq_exp cMin cMax lam (by omega)]
  have hijR : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  have hexp : Real.exp (-lam * ((j : ℝ) - 1)) < Real.exp (-lam * ((i : ℝ) - 1)) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  linarith [mul_lt_mul_of_pos_left hexp (sub_pos.mpr hc)]

/-- Weak decrease of `riderDimDrag` along the peloton for `1 ≤ i ≤ j`. -/
theorem riderDimDrag_le_of_le {cMin cMax lam : ℝ} (hc : cMin < cMax) (hlam : 0 < lam)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    riderDimDrag cMin cMax lam j ≤ riderDimDrag cMin cMax lam i := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (riderDimDrag_lt_of_lt hc hlam hi hlt).le

/-- Every rider's dimensional drag strictly exceeds `cMin` when `cMin < cMax`. -/
theorem cMin_lt_riderDimDrag {cMin cMax : ℝ} (hc : cMin < cMax) (lam : ℝ) (i : ℕ) :
    cMin < riderDimDrag cMin cMax lam i := by
  rw [riderDimDrag]; split_ifs
  · linarith [mul_pos (sub_pos.mpr hc) (Real.exp_pos (-lam * ((i : ℝ) - 1)))]
  · exact hc

/-- Every sheltered rider (`2 ≤ i`) experiences dimensional drag strictly below `cMax`. -/
theorem riderDimDrag_lt_cMax {cMin cMax lam : ℝ} (hc : cMin < cMax) (hlam : 0 < lam)
    {i : ℕ} (hi : 2 ≤ i) :
    riderDimDrag cMin cMax lam i < cMax := by
  simpa only [riderDimDrag_one] using riderDimDrag_lt_of_lt hc hlam le_rfl (by omega : 1 < i)

/-- Every rider experiences dimensional drag at most `cMax` when `cMin ≤ cMax` and `0 ≤ lam`. -/
theorem riderDimDrag_le_cMax {cMin cMax lam : ℝ} (hc : cMin ≤ cMax) (hlam : 0 ≤ lam) (i : ℕ) :
    riderDimDrag cMin cMax lam i ≤ cMax := by
  rw [riderDimDrag]; split_ifs with hi
  · have hiR : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hexp : Real.exp (-lam * ((i : ℝ) - 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith [sub_nonneg.mpr hc]
  · exact le_rfl

/-- Strict positivity of `riderDimDrag` when `0 ≤ cMin` and `cMin < cMax`. -/
theorem riderDimDrag_pos {cMin cMax : ℝ} (hc0 : 0 ≤ cMin) (hc : cMin < cMax) (lam : ℝ) (i : ℕ) :
    0 < riderDimDrag cMin cMax lam i :=
  lt_of_le_of_lt hc0 (cMin_lt_riderDimDrag hc lam i)

/-- Peloton-averaged dimensional drag coefficient `⟨Ĉ_d⟩` across an `N`-rider peloton. -/
noncomputable def pelotonMeanDrag (cMin cMax lam : ℝ) (N : ℕ) : ℝ :=
  pelotonAvg N (riderDimDrag cMin cMax lam)

/-- Definitional unfolding of `pelotonMeanDrag`. -/
theorem pelotonMeanDrag_def (cMin cMax lam : ℝ) (N : ℕ) :
    pelotonMeanDrag cMin cMax lam N = pelotonAvg N (riderDimDrag cMin cMax lam) := by rfl

/-- For a single-rider peloton (`N = 1`), the mean drag equals `cMax`. -/
@[simp]
theorem pelotonMeanDrag_one (cMin cMax lam : ℝ) : pelotonMeanDrag cMin cMax lam 1 = cMax := by
  simp [pelotonMeanDrag]

/-- Strict positivity of `pelotonMeanDrag` for `1 ≤ N` with `0 ≤ cMin` and `cMin < cMax`. -/
theorem pelotonMeanDrag_pos {cMin cMax : ℝ} (hc0 : 0 ≤ cMin) (hc : cMin < cMax) (lam : ℝ)
    {N : ℕ} (hN : 1 ≤ N) :
    0 < pelotonMeanDrag cMin cMax lam N :=
  pelotonAvg_pos (fun i _ ↦ (riderDimDrag_pos hc0 hc lam i).le)
    (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩) (riderDimDrag_pos hc0 hc lam 1)

/-- In any peloton of at least two riders (`2 ≤ N`), the rear rider `N` experiences dimensional
drag strictly below the peloton mean drag. -/
theorem riderDimDrag_last_lt_pelotonMeanDrag {cMin cMax lam : ℝ}
    (hc : cMin < cMax) (hlam : 0 < lam) {N : ℕ} (hN : 2 ≤ N) :
    riderDimDrag cMin cMax lam N < pelotonMeanDrag cMin cMax lam N :=
  lt_pelotonAvg_of_forall_ge_exists_gt
    (fun _ hi ↦ riderDimDrag_le_of_le hc hlam (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, riderDimDrag_lt_of_lt hc hlam le_rfl (by omega)⟩

/-- In any peloton of at least two riders (`2 ≤ N`), the peloton mean drag is strictly less than
the solo drag `cMax`. -/
theorem pelotonMeanDrag_lt_cMax {cMin cMax lam : ℝ}
    (hc : cMin < cMax) (hlam : 0 < lam) {N : ℕ} (hN : 2 ≤ N) :
    pelotonMeanDrag cMin cMax lam N < cMax :=
  pelotonAvg_lt_of_forall_le_exists_lt (fun i _ ↦ riderDimDrag_le_cMax hc.le hlam.le i)
    ⟨N, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, riderDimDrag_lt_cMax hc hlam hN⟩

/-- Dimensionless drag coefficient `C_{d,i} = Ĉ_{d,i} / ⟨Ĉ_d⟩` of rider `i` in an `N`-rider
peloton (equal to the rider's dimensionless quasi-steady lurking power `P_{l,i}`). -/
noncomputable def dimlessDrag (cMin cMax lam : ℝ) (N i : ℕ) : ℝ :=
  riderDimDrag cMin cMax lam i / pelotonMeanDrag cMin cMax lam N

/-- Definitional unfolding of `dimlessDrag`. -/
theorem dimlessDrag_def (cMin cMax lam : ℝ) (N i : ℕ) :
    dimlessDrag cMin cMax lam N i =
      riderDimDrag cMin cMax lam i / pelotonMeanDrag cMin cMax lam N := by rfl

/-- The peloton average of the dimensionless drag coefficients `C_{d,i}` equals `1`. -/
theorem pelotonAvg_dimlessDrag {cMin cMax : ℝ} (hc0 : 0 ≤ cMin) (hc : cMin < cMax) (lam : ℝ)
    {N : ℕ} (hN : 1 ≤ N) :
    pelotonAvg N (dimlessDrag cMin cMax lam N) = 1 :=
  pelotonAvg_div_self (pelotonMeanDrag_pos hc0 hc lam hN).ne'

/-- Strict positivity of `dimlessDrag` for every rider index when `0 ≤ cMin`, `cMin < cMax`, and
`1 ≤ N`. -/
theorem dimlessDrag_pos {cMin cMax : ℝ} (hc0 : 0 ≤ cMin) (hc : cMin < cMax) (lam : ℝ)
    {N : ℕ} (hN : 1 ≤ N) (i : ℕ) :
    0 < dimlessDrag cMin cMax lam N i :=
  div_pos (riderDimDrag_pos hc0 hc lam i) (pelotonMeanDrag_pos hc0 hc lam hN)

/-- Strict decrease of `dimlessDrag` along the peloton for `1 ≤ i < j`. -/
theorem dimlessDrag_lt_of_lt {cMin cMax lam : ℝ} (hc0 : 0 ≤ cMin) (hc : cMin < cMax)
    (hlam : 0 < lam) {N : ℕ} (hN : 1 ≤ N) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    dimlessDrag cMin cMax lam N j < dimlessDrag cMin cMax lam N i :=
  div_lt_div_of_pos_right (riderDimDrag_lt_of_lt hc hlam hi hij)
    (pelotonMeanDrag_pos hc0 hc lam hN)

/-- In a multi-rider peloton (`2 ≤ N`), the front rider's dimensionless drag strictly exceeds `1`
(`C_{d,1} > 1`). -/
theorem one_lt_dimlessDrag_one {cMin cMax lam : ℝ} (hc0 : 0 ≤ cMin) (hc : cMin < cMax)
    (hlam : 0 < lam) {N : ℕ} (hN : 2 ≤ N) :
    1 < dimlessDrag cMin cMax lam N 1 := by
  rw [dimlessDrag, riderDimDrag_one,
    one_lt_div (pelotonMeanDrag_pos hc0 hc lam (by omega : 1 ≤ N))]
  exact pelotonMeanDrag_lt_cMax hc hlam hN

/-- Every sheltered rider (`2 ≤ i`) unconditionally has dimensionless drag strictly smaller than
the leader's solo drag (`C_{d,i} < C_{d,1}`). -/
theorem dimlessDrag_lt_dimlessDrag_one {cMin cMax lam : ℝ} (hc0 : 0 ≤ cMin) (hc : cMin < cMax)
    (hlam : 0 < lam) {N : ℕ} (hN : 1 ≤ N) {i : ℕ} (hi : 2 ≤ i) :
    dimlessDrag cMin cMax lam N i < dimlessDrag cMin cMax lam N 1 :=
  dimlessDrag_lt_of_lt hc0 hc hlam hN le_rfl (by omega : 1 < i)

/-- In a multi-rider peloton (`2 ≤ N`), the rear rider's dimensionless drag is unconditionally
strictly less than `1` (`C_{d,N} < 1`). -/
theorem dimlessDrag_last_lt_one {cMin cMax lam : ℝ} (hc0 : 0 ≤ cMin) (hc : cMin < cMax)
    (hlam : 0 < lam) {N : ℕ} (hN : 2 ≤ N) :
    dimlessDrag cMin cMax lam N N < 1 := by
  rw [dimlessDrag, div_lt_one (pelotonMeanDrag_pos hc0 hc lam (by omega : 1 ≤ N))]
  exact riderDimDrag_last_lt_pelotonMeanDrag hc hlam hN

/-- Exact threshold characterization: `C_{d,i} < 1` if and only if rider `i`'s dimensional drag is
strictly below the peloton mean drag. -/
theorem dimlessDrag_lt_one_iff {cMin cMax : ℝ} (hc0 : 0 ≤ cMin) (hc : cMin < cMax) (lam : ℝ)
    {N : ℕ} (hN : 1 ≤ N) (i : ℕ) :
    dimlessDrag cMin cMax lam N i < 1 ↔
      riderDimDrag cMin cMax lam i < pelotonMeanDrag cMin cMax lam N :=
  div_lt_one (pelotonMeanDrag_pos hc0 hc lam hN)

/-- Concrete benchmark witness on the paper's representative parameters (`Ĉ_d^{min} = 1 / 20`,
`Ĉ_d^{max} = 9 / 10`, `λ = 1 / 4`, `N = 75`): the second rider (`i = 2 > 1`) still has
dimensionless drag strictly greater than `1`, showing that `C_{d,i} < 1` does not hold for all
`i > 1`. -/
theorem dimlessDrag_two_gt_one_benchmark :
    1 < dimlessDrag (1 / 20) (9 / 10) (1 / 4) 75 2 := by
  have hmean_pos : 0 < pelotonMeanDrag (1 / 20) (9 / 10) (1 / 4) 75 :=
    pelotonMeanDrag_pos (by norm_num) (by norm_num) (1 / 4) (by norm_num)
  rw [dimlessDrag, one_lt_div hmean_pos]
  have h2_lower : (11 / 16 : ℝ) ≤ riderDimDrag (1 / 20) (9 / 10) (1 / 4) 2 := by
    rw [riderDimDrag_eq_exp (1 / 20) (9 / 10) (1 / 4) (by norm_num : 1 ≤ 2)]
    have hexp : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4) * ((2 : ℝ) - 1)) := by
      have heq : -(1 / 4 : ℝ) * ((2 : ℝ) - 1) = -(1 / 4 : ℝ) := by norm_num
      rw [heq]; linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    linarith
  have hsplit : Finset.Icc 1 75 = Finset.Icc 1 9 ∪ Finset.Icc 10 75 := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 9) (Finset.Icc 10 75) :=
    Finset.disjoint_left.mpr fun _ hi1 hi2 ↦ by
      have h1 := Finset.mem_Icc.mp hi1; have h2 := Finset.mem_Icc.mp hi2; omega
  have hsum1 : ∑ i ∈ Finset.Icc 1 9, riderDimDrag (1 / 20) (9 / 10) (1 / 4) i ≤ 81 / 10 :=
    (Finset.sum_le_card_nsmul _ _ (9 / 10 : ℝ) fun i _ ↦
      riderDimDrag_le_cMax (by norm_num) (by norm_num) i).trans_eq (by norm_num [Nat.card_Icc])
  have hsum2 : ∑ i ∈ Finset.Icc 10 75, riderDimDrag (1 / 20) (9 / 10) (1 / 4) i ≤ 2673 / 130 := by
    refine (Finset.sum_le_card_nsmul _ _ (81 / 260 : ℝ) fun i hi ↦ ?_).trans_eq
      (by norm_num [Nat.card_Icc])
    have himem := Finset.mem_Icc.mp hi
    rw [riderDimDrag_eq_exp (1 / 20) (9 / 10) (1 / 4) (by omega : 1 ≤ i)]
    have hiR : (10 : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr himem.1
    have hexp_pos : (13 / 4 : ℝ) ≤ Real.exp ((1 / 4) * ((i : ℝ) - 1)) := by
      linarith [Real.add_one_le_exp ((1 / 4 : ℝ) * ((i : ℝ) - 1))]
    have hexp_neg : Real.exp (-(1 / 4) * ((i : ℝ) - 1)) ≤ 4 / 13 := by
      rw [neg_mul, Real.exp_neg]
      exact (inv_anti₀ (by norm_num) hexp_pos).trans_eq (by norm_num)
    linarith
  have hmean_upper : pelotonMeanDrag (1 / 20) (9 / 10) (1 / 4) 75 ≤ 621 / 1625 := by
    rw [pelotonMeanDrag, pelotonAvg, hsplit, Finset.sum_union hdisj]; linarith
  linarith

/-! ### Dimensional and Dimensionless Equations of Motion and Energy Scaling -/

/-- Dimensional flat-terrain trajectory predicate for an individual rider of mass `m` and drag
coefficient `cDrag` moving in air of density `rho` with frontal area `area` under power `P`:
at each time `t ∈ s`, `0 < v t`, `dx/dt = v`, and `dv/dt = a` satisfies
`m a = P(t) v(t)⁻¹ - (1 / 2) cDrag rho area v(t)^2`. -/
def IsDimRiderTrajectory (m rho area cDrag : ℝ) (P x v : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, 0 < v t ∧ HasDerivAt x (v t) t ∧
    ∃ a, HasDerivAt v a t ∧
      m * a = P t * (v t)⁻¹ - (1 / 2) * cDrag * rho * area * (v t) ^ 2

/-- Definitional equality for `IsDimRiderTrajectory`. -/
theorem isDimRiderTrajectory_def (m rho area cDrag : ℝ) (P x v : ℝ → ℝ) (s : Set ℝ) :
    IsDimRiderTrajectory m rho area cDrag P x v s =
      (∀ t ∈ s, 0 < v t ∧ HasDerivAt x (v t) t ∧
        ∃ a, HasDerivAt v a t ∧
          m * a = P t * (v t)⁻¹ - (1 / 2) * cDrag * rho * area * (v t) ^ 2) := by rfl

/-- Logical unfolding equivalence for `IsDimRiderTrajectory`. -/
theorem isDimRiderTrajectory_iff (m rho area cDrag : ℝ) (P x v : ℝ → ℝ) (s : Set ℝ) :
    IsDimRiderTrajectory m rho area cDrag P x v s ↔
      ∀ t ∈ s, 0 < v t ∧ HasDerivAt x (v t) t ∧
        ∃ a, HasDerivAt v a t ∧
          m * a = P t * (v t)⁻¹ - (1 / 2) * cDrag * rho * area * (v t) ^ 2 := by rfl

/-- Peloton averaging of the dimensional equation of motion: when `N ≥ 1` riders travel at a common
peloton velocity `vPeloton` with constant longitudinal offsets `offset i` behind `xPeloton`, the
head trajectory `xPeloton` satisfies the dimensional equation of motion with peloton-averaged mass,
drag coefficient, and power. -/
theorem isDimRiderTrajectory_peloton_avg {N : ℕ} (hN : 1 ≤ N)
    {m cDrag offset : ℕ → ℝ} {rho area : ℝ} {P : ℕ → ℝ → ℝ}
    {xPeloton vPeloton : ℝ → ℝ} {s : Set ℝ}
    (hriders : ∀ i ∈ Finset.Icc 1 N,
      IsDimRiderTrajectory (m i) rho area (cDrag i) (P i)
        (fun t ↦ xPeloton t - offset i) vPeloton s) :
    IsDimRiderTrajectory (pelotonAvg N m) rho area (pelotonAvg N cDrag)
      (fun t ↦ pelotonAvg N (fun i ↦ P i t)) xPeloton vPeloton s := by
  intro t ht
  rcases hriders 1 (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩) t ht with ⟨hv_pos, hx1, a, hva, _⟩
  have hx : HasDerivAt xPeloton (vPeloton t) t := by
    simpa only [sub_add_cancel] using hx1.add_const (offset 1)
  refine ⟨hv_pos, hx, a, hva, ?_⟩
  have h_eq : ∀ i ∈ Finset.Icc 1 N,
      m i * a = P i t * (vPeloton t)⁻¹ - (1 / 2) * cDrag i * rho * area * (vPeloton t) ^ 2 := by
    intro i hi
    rcases hriders i hi t ht with ⟨_, _, ai, hvai, heqi⟩
    rwa [hvai.unique hva] at heqi
  have havg := pelotonAvg_congr h_eq
  rw [pelotonAvg_mul_right, pelotonAvg_sub, pelotonAvg_mul_right] at havg
  have hdrag :
      pelotonAvg N (fun i ↦ 1 / 2 * cDrag i * rho * area * vPeloton t ^ 2) =
        1 / 2 * pelotonAvg N cDrag * rho * area * vPeloton t ^ 2 := by
    have hfun : (fun i ↦ 1 / 2 * cDrag i * rho * area * vPeloton t ^ 2) =
        (fun i ↦ cDrag i * ((1 / 2) * rho * area * vPeloton t ^ 2)) := by ext i; ring
    rw [hfun, pelotonAvg_mul_right]; ring
  rwa [hdrag] at havg

/-- Dimensional cumulative energy `Ê(t̂) = ∫_0^{t̂} P̂(τ) dτ` expended up to time `t`. -/
noncomputable def dimEnergy (P : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, P τ

/-- Definitional unfolding of `dimEnergy`. -/
theorem dimEnergy_def (P : ℝ → ℝ) (t : ℝ) : dimEnergy P t = ∫ τ in (0 : ℝ)..t, P τ := by rfl

/-- Zero dimensional energy is expended at the start time `t = 0`. -/
@[simp]
theorem dimEnergy_zero (P : ℝ → ℝ) : dimEnergy P 0 = 0 := by simp [dimEnergy]

/-- Dimensional energy expended under constant power `c` over `[0, t]` equals `c * t`. -/
theorem dimEnergy_const (c t : ℝ) : dimEnergy (fun _ ↦ c) t = c * t := by
  simp [dimEnergy, mul_comm]

/-- Dimensionless cumulative energy `E(t) = ∫_0^t P(τ) dτ` expended up to dimensionless time `t`. -/
noncomputable def dimlessEnergy (P : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, P τ

/-- Definitional unfolding of `dimlessEnergy`. -/
theorem dimlessEnergy_def (P : ℝ → ℝ) (t : ℝ) : dimlessEnergy P t = ∫ τ in (0 : ℝ)..t, P τ := by
  rfl

/-- Zero dimensionless energy is expended at the start time `t = 0`. -/
@[simp]
theorem dimlessEnergy_zero (P : ℝ → ℝ) : dimlessEnergy P 0 = 0 := by simp [dimlessEnergy]

/-- Dimensionless energy expended under constant power `c` over `[0, t]` equals `c * t`. -/
theorem dimlessEnergy_const (c t : ℝ) : dimlessEnergy (fun _ ↦ c) t = c * t := by
  simp [dimlessEnergy, mul_comm]

/-- Additivity of `dimlessEnergy` across an intermediate race time `t₁`. -/
theorem dimlessEnergy_add_adjacent {P : ℝ → ℝ} {t₁ t₂ : ℝ}
    (h₁ : IntervalIntegrable P MeasureTheory.volume 0 t₁)
    (h₂ : IntervalIntegrable P MeasureTheory.volume t₁ t₂) :
    dimlessEnergy P t₁ + ∫ τ in t₁..t₂, P τ = dimlessEnergy P t₂ :=
  intervalIntegral.integral_add_adjacent_intervals h₁ h₂

/-- Characteristic race time scale `T_0 = (⟨Ĉ_d⟩ ρ A L^3 / (2 ⟨P̂(0)⟩))^{1/3}`. -/
noncomputable def timeScale (cDragAvg rho area length pZeroAvg : ℝ) : ℝ :=
  (cDragAvg * rho * area * length ^ 3 / (2 * pZeroAvg)) ^ ((1 : ℝ) / 3)

/-- Definitional unfolding of `timeScale`. -/
theorem timeScale_def (cDragAvg rho area length pZeroAvg : ℝ) :
    timeScale cDragAvg rho area length pZeroAvg =
      (cDragAvg * rho * area * length ^ 3 / (2 * pZeroAvg)) ^ ((1 : ℝ) / 3) := by rfl

/-- Characteristic race energy scale `E_0 = (⟨Ĉ_d⟩ ρ A ⟨P̂(0)⟩^2 L^3 / 2)^{1/3}` consistent with
`Ê = ∫ P̂ dt̂` and `P̂ = ⟨P̂(0)⟩ P`, `t̂ = T_0 t`. -/
noncomputable def energyScale (cDragAvg rho area length pZeroAvg : ℝ) : ℝ :=
  (cDragAvg * rho * area * pZeroAvg ^ 2 * length ^ 3 / 2) ^ ((1 : ℝ) / 3)

/-- Definitional unfolding of `energyScale`. -/
theorem energyScale_def (cDragAvg rho area length pZeroAvg : ℝ) :
    energyScale cDragAvg rho area length pZeroAvg =
      (cDragAvg * rho * area * pZeroAvg ^ 2 * length ^ 3 / 2) ^ ((1 : ℝ) / 3) := by rfl

/-- Energy scale formula `(⟨Ĉ_d⟩ ρ A ⟨P̂(0)⟩ L^3 / 2)^{1/3}` as printed in the source display,
carrying exponent `1` rather than `2` on `⟨P̂(0)⟩`. -/
noncomputable def paperPrintedEnergyScale (cDragAvg rho area length pZeroAvg : ℝ) : ℝ :=
  (cDragAvg * rho * area * pZeroAvg * length ^ 3 / 2) ^ ((1 : ℝ) / 3)

/-- Definitional unfolding of `paperPrintedEnergyScale`. -/
theorem paperPrintedEnergyScale_def (cDragAvg rho area length pZeroAvg : ℝ) :
    paperPrintedEnergyScale cDragAvg rho area length pZeroAvg =
      (cDragAvg * rho * area * pZeroAvg * length ^ 3 / 2) ^ ((1 : ℝ) / 3) := by rfl

/-- Dimensionless inertia parameter `ε = 2 ⟨m⟩ / (L ⟨Ĉ_d⟩ ρ A)`. -/
noncomputable def inertiaParam (mAvg length cDragAvg rho area : ℝ) : ℝ :=
  2 * mAvg / (length * cDragAvg * rho * area)

/-- Definitional unfolding of `inertiaParam`. -/
theorem inertiaParam_def (mAvg length cDragAvg rho area : ℝ) :
    inertiaParam mAvg length cDragAvg rho area =
      2 * mAvg / (length * cDragAvg * rho * area) := by rfl

/-- Dimensionless peloton-spacing-to-course-length ratio `δ = d / L`. -/
noncomputable def pelotonLengthRatio (d length : ℝ) : ℝ :=
  d / length

/-- Definitional unfolding of `pelotonLengthRatio`. -/
theorem pelotonLengthRatio_def (d length : ℝ) : pelotonLengthRatio d length = d / length := by rfl

private lemma rpow_one_third_cubed {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

/-- Strict positivity of `timeScale` for positive physical parameters. -/
theorem timeScale_pos {cDragAvg rho area length pZeroAvg : ℝ}
    (hc : 0 < cDragAvg) (hrho : 0 < rho) (harea : 0 < area)
    (hL : 0 < length) (hp : 0 < pZeroAvg) :
    0 < timeScale cDragAvg rho area length pZeroAvg := by
  rw [timeScale]; positivity

/-- Cube of `timeScale` for nonnegative physical parameters with nonzero `pZeroAvg`. -/
theorem timeScale_cubed {cDragAvg rho area length pZeroAvg : ℝ}
    (hc : 0 ≤ cDragAvg) (hrho : 0 ≤ rho) (harea : 0 ≤ area)
    (hL : 0 ≤ length) (hp : 0 < pZeroAvg) :
    timeScale cDragAvg rho area length pZeroAvg ^ 3 =
      cDragAvg * rho * area * length ^ 3 / (2 * pZeroAvg) := by
  rw [timeScale]; exact rpow_one_third_cubed (by positivity)

/-- Strict positivity of `energyScale` for positive physical parameters. -/
theorem energyScale_pos {cDragAvg rho area length pZeroAvg : ℝ}
    (hc : 0 < cDragAvg) (hrho : 0 < rho) (harea : 0 < area)
    (hL : 0 < length) (hp : 0 < pZeroAvg) :
    0 < energyScale cDragAvg rho area length pZeroAvg := by
  rw [energyScale]; positivity

/-- Strict positivity of `inertiaParam` for positive physical parameters. -/
theorem inertiaParam_pos {mAvg length cDragAvg rho area : ℝ}
    (hm : 0 < mAvg) (hL : 0 < length) (hc : 0 < cDragAvg)
    (hrho : 0 < rho) (harea : 0 < area) :
    0 < inertiaParam mAvg length cDragAvg rho area := by
  rw [inertiaParam]; positivity

/-- Exact consistency relation `energyScale = ⟨P̂(0)⟩ * timeScale` for positive physical
parameters. -/
theorem energyScale_eq_pZeroAvg_mul_timeScale {cDragAvg rho area length pZeroAvg : ℝ}
    (hc : 0 < cDragAvg) (hrho : 0 < rho) (harea : 0 < area)
    (hL : 0 < length) (hp : 0 < pZeroAvg) :
    energyScale cDragAvg rho area length pZeroAvg =
      pZeroAvg * timeScale cDragAvg rho area length pZeroAvg := by
  have hE : 0 ≤ energyScale cDragAvg rho area length pZeroAvg :=
    (energyScale_pos hc hrho harea hL hp).le
  have hPT : 0 ≤ pZeroAvg * timeScale cDragAvg rho area length pZeroAvg :=
    mul_nonneg hp.le (timeScale_pos hc hrho harea hL hp).le
  refine (pow_left_inj₀ hE hPT (by norm_num : 3 ≠ 0)).mp ?_
  rw [energyScale, rpow_one_third_cubed (by positivity), mul_pow,
    timeScale_cubed hc.le hrho.le harea.le hL.le hp]
  field_simp [hp.ne']

/-- Exact integral non-dimensionalization: rescaling dimensional power by `⟨P̂(0)⟩` and time by
`timeScale` transforms `dimEnergy` into `energyScale * dimlessEnergy`. -/
theorem dimEnergy_rescaled_eq {cDragAvg rho area length pZeroAvg : ℝ}
    (hc : 0 < cDragAvg) (hrho : 0 < rho) (harea : 0 < area)
    (hL : 0 < length) (hp : 0 < pZeroAvg) (P : ℝ → ℝ) (t : ℝ) :
    dimEnergy (fun tHat ↦ pZeroAvg * P (tHat / timeScale cDragAvg rho area length pZeroAvg))
        (timeScale cDragAvg rho area length pZeroAvg * t) =
      energyScale cDragAvg rho area length pZeroAvg * dimlessEnergy P t := by
  set T₀ := timeScale cDragAvg rho area length pZeroAvg
  have hT₀ : T₀ ≠ 0 := (timeScale_pos hc hrho harea hL hp).ne'
  rw [dimEnergy, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div P hT₀,
    zero_div, mul_div_cancel_left₀ t hT₀, smul_eq_mul, ← mul_assoc,
    ← energyScale_eq_pZeroAvg_mul_timeScale hc hrho harea hL hp, dimlessEnergy]

/-- For positive physical parameters, `paperPrintedEnergyScale` agrees with the consistent
`energyScale` if and only if `⟨P̂(0)⟩ = 1` W. -/
theorem paperPrintedEnergyScale_eq_iff {cDragAvg rho area length pZeroAvg : ℝ}
    (hc : 0 < cDragAvg) (hrho : 0 < rho) (harea : 0 < area)
    (hL : 0 < length) (hp : 0 < pZeroAvg) :
    paperPrintedEnergyScale cDragAvg rho area length pZeroAvg =
        energyScale cDragAvg rho area length pZeroAvg ↔
      pZeroAvg = 1 := by
  have hP_pos : 0 < paperPrintedEnergyScale cDragAvg rho area length pZeroAvg := by
    rw [paperPrintedEnergyScale]; positivity
  have hE_pos : 0 < energyScale cDragAvg rho area length pZeroAvg :=
    energyScale_pos hc hrho harea hL hp
  rw [← pow_left_inj₀ hP_pos.le hE_pos.le (by norm_num : 3 ≠ 0),
    paperPrintedEnergyScale, energyScale,
    rpow_one_third_cubed (by positivity), rpow_one_third_cubed (by positivity)]
  have hK : 0 < cDragAvg * rho * area * length ^ 3 / 2 := by positivity
  constructor
  · intro h
    have hmul : (cDragAvg * rho * area * length ^ 3 / 2) * pZeroAvg =
        (cDragAvg * rho * area * length ^ 3 / 2) * pZeroAvg ^ 2 := by linarith
    have hp_sq : pZeroAvg = pZeroAvg ^ 2 := mul_left_cancel₀ hK.ne' hmul
    nlinarith
  · rintro rfl; ring

/-- Concrete benchmark discrepancy on the paper's physical values (`⟨Ĉ_d⟩ = 1`, `ρ = 1.225`,
`A = 0.4`, `L = 100000`, `⟨P̂(0)⟩ = 150` W) at unit dimensionless power and unit race duration:
the true dimensional energy integral does not equal `paperPrintedEnergyScale * dimlessEnergy`. -/
theorem paperPrintedEnergyScale_benchmark_discrepancy :
    dimEnergy (fun _ ↦ (150 : ℝ)) (timeScale 1 (1225 / 1000) (4 / 10) 100000 150 * 1) ≠
      paperPrintedEnergyScale 1 (1225 / 1000) (4 / 10) 100000 150 *
        dimlessEnergy (fun _ ↦ 1) 1 := by
  have hfun : (fun _ : ℝ ↦ (150 : ℝ)) =
      (fun tHat : ℝ ↦ (150 : ℝ) * (fun _ : ℝ ↦ (1 : ℝ))
        (tHat / timeScale 1 (1225 / 1000) (4 / 10) 100000 150)) := by ext; ring
  rw [hfun, dimEnergy_rescaled_eq (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun _ ↦ 1) 1, dimlessEnergy_const]
  simp only [mul_one]
  intro heq
  have hp1 : (150 : ℝ) = 1 :=
    (paperPrintedEnergyScale_eq_iff (cDragAvg := 1) (rho := 1225 / 1000) (area := 4 / 10)
      (length := 100000) (pZeroAvg := 150) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).mp heq.symm
  norm_num at hp1

/-- Dimensionless flat-terrain trajectory predicate for the peloton head with inertia parameter
`eps`: at each time `t ∈ s`, `0 < v t`, `dx/dt = v`, and `dv/dt = a` satisfies
`eps * a = P(t) v(t)⁻¹ - v(t)^2`. -/
def IsDimlessPelotonTrajectory (eps : ℝ) (P x v : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, 0 < v t ∧ HasDerivAt x (v t) t ∧
    ∃ a, HasDerivAt v a t ∧ eps * a = P t * (v t)⁻¹ - (v t) ^ 2

/-- Definitional equality for `IsDimlessPelotonTrajectory`. -/
theorem isDimlessPelotonTrajectory_def (eps : ℝ) (P x v : ℝ → ℝ) (s : Set ℝ) :
    IsDimlessPelotonTrajectory eps P x v s =
      (∀ t ∈ s, 0 < v t ∧ HasDerivAt x (v t) t ∧
        ∃ a, HasDerivAt v a t ∧ eps * a = P t * (v t)⁻¹ - (v t) ^ 2) := by rfl

/-- Logical unfolding equivalence for `IsDimlessPelotonTrajectory`. -/
theorem isDimlessPelotonTrajectory_iff (eps : ℝ) (P x v : ℝ → ℝ) (s : Set ℝ) :
    IsDimlessPelotonTrajectory eps P x v s ↔
      ∀ t ∈ s, 0 < v t ∧ HasDerivAt x (v t) t ∧
        ∃ a, HasDerivAt v a t ∧ eps * a = P t * (v t)⁻¹ - (v t) ^ 2 := by rfl

/-- Dimensionless flat-terrain trajectory predicate for an individual rider with inertia parameter
`eps`, dimensionless mass `m`, and dimensionless drag `cDrag`: at each time `t ∈ s`, `0 < v t`,
`dx/dt = v`, and `dv/dt = a` satisfies `eps * m * a = P(t) v(t)⁻¹ - cDrag * v(t)^2`. -/
def IsDimlessRiderTrajectory (eps m cDrag : ℝ) (P x v : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, 0 < v t ∧ HasDerivAt x (v t) t ∧
    ∃ a, HasDerivAt v a t ∧ eps * m * a = P t * (v t)⁻¹ - cDrag * (v t) ^ 2

/-- Definitional equality for `IsDimlessRiderTrajectory`. -/
theorem isDimlessRiderTrajectory_def (eps m cDrag : ℝ) (P x v : ℝ → ℝ) (s : Set ℝ) :
    IsDimlessRiderTrajectory eps m cDrag P x v s =
      (∀ t ∈ s, 0 < v t ∧ HasDerivAt x (v t) t ∧
        ∃ a, HasDerivAt v a t ∧ eps * m * a = P t * (v t)⁻¹ - cDrag * (v t) ^ 2) := by rfl

/-- Logical unfolding equivalence for `IsDimlessRiderTrajectory`. -/
theorem isDimlessRiderTrajectory_iff (eps m cDrag : ℝ) (P x v : ℝ → ℝ) (s : Set ℝ) :
    IsDimlessRiderTrajectory eps m cDrag P x v s ↔
      ∀ t ∈ s, 0 < v t ∧ HasDerivAt x (v t) t ∧
        ∃ a, HasDerivAt v a t ∧ eps * m * a = P t * (v t)⁻¹ - cDrag * (v t) ^ 2 := by rfl

/-- At unit dimensionless mass (`m = 1`) and unit dimensionless drag (`cDrag = 1`), the individual
rider trajectory equation specializes directly to the peloton trajectory equation. -/
@[simp]
theorem isDimlessRiderTrajectory_one_one_iff (eps : ℝ) (P x v : ℝ → ℝ) (s : Set ℝ) :
    IsDimlessRiderTrajectory eps 1 1 P x v s ↔ IsDimlessPelotonTrajectory eps P x v s := by
  simp [IsDimlessRiderTrajectory, IsDimlessPelotonTrajectory]

private lemma hasDerivAt_rescale_iff {f : ℝ → ℝ} {c T₀ f' t : ℝ} (hc : c ≠ 0) (hT : T₀ ≠ 0) :
    HasDerivAt (fun u ↦ c * f (u / T₀)) (c * f' / T₀) (T₀ * t) ↔ HasDerivAt f f' t := by
  constructor
  · intro hHat
    have hinner : HasDerivAt (fun τ ↦ T₀ * τ) T₀ t := by
      have h := (hasDerivAt_id' t).const_mul T₀; rwa [mul_one] at h
    have hcomp := (hHat.comp t hinner).const_mul c⁻¹
    have hfun : (fun y ↦ c⁻¹ * ((fun u ↦ c * f (u / T₀)) ∘ fun τ ↦ T₀ * τ) y) = f := by
      ext τ; simp only [Function.comp_apply]
      rw [mul_div_cancel_left₀ τ hT, inv_mul_cancel_left₀ hc]
    have hval : c⁻¹ * (c * f' / T₀ * T₀) = f' := by field_simp [hc, hT]
    rwa [hfun, hval] at hcomp
  · intro hf
    have hinner : HasDerivAt (fun u ↦ u / T₀) T₀⁻¹ (T₀ * t) := by
      have h := (hasDerivAt_id' (T₀ * t)).div_const T₀; rwa [one_div] at h
    have hf' : HasDerivAt f f' ((T₀ * t) / T₀) := by rwa [mul_div_cancel_left₀ t hT]
    have hcomp := (hf'.comp (T₀ * t) hinner).const_mul c
    have hval : c * (f' * T₀⁻¹) = c * f' / T₀ := by ring
    rwa [hval] at hcomp

/-- Exact non-dimensionalization equivalence between `IsDimRiderTrajectory` on the rescaled time
domain `(fun t ↦ T_0 * t) '' s` and `IsDimlessRiderTrajectory` on `s` under
`x̂(t̂) = L x(t̂ / T_0)`, `v̂(t̂) = (L / T_0) v(t̂ / T_0)`, `P̂(t̂) = ⟨P̂(0)⟩ P(t̂ / T_0)`,
`m = m̂ / ⟨m⟩`, and `cDrag = Ĉ_d / ⟨Ĉ_d⟩`. -/
theorem isDimRiderTrajectory_rescaled_iff
    {mAvg cDragAvg rho area length pZeroAvg m cDrag : ℝ}
    (hmAvg : 0 < mAvg) (hcDragAvg : 0 < cDragAvg) (hrho : 0 < rho)
    (harea : 0 < area) (hL : 0 < length) (hp0 : 0 < pZeroAvg)
    (P x v : ℝ → ℝ) (s : Set ℝ) :
    let T₀ := timeScale cDragAvg rho area length pZeroAvg
    IsDimRiderTrajectory (mAvg * m) rho area (cDragAvg * cDrag)
        (fun tHat ↦ pZeroAvg * P (tHat / T₀))
        (fun tHat ↦ length * x (tHat / T₀))
        (fun tHat ↦ (length / T₀) * v (tHat / T₀))
        ((fun t ↦ T₀ * t) '' s) ↔
      IsDimlessRiderTrajectory (inertiaParam mAvg length cDragAvg rho area)
        m cDrag P x v s := by
  intro T₀
  have hT₀_pos : 0 < T₀ := timeScale_pos hcDragAvg hrho harea hL hp0
  have hT₀ : T₀ ≠ 0 := hT₀_pos.ne'
  have hLT₀_pos : 0 < length / T₀ := div_pos hL hT₀_pos
  have hLT₀ : length / T₀ ≠ 0 := hLT₀_pos.ne'
  have hT₀_cube : T₀ ^ 3 = cDragAvg * rho * area * length ^ 3 / (2 * pZeroAvg) :=
    timeScale_cubed hcDragAvg.le hrho.le harea.le hL.le hp0
  have hK_pos : 0 < (1 / 2) * cDragAvg * rho * area * length ^ 2 / T₀ ^ 2 := by positivity
  have hp_coeff : pZeroAvg * T₀ / length =
      (1 / 2) * cDragAvg * rho * area * length ^ 2 / T₀ ^ 2 := by
    have h1 : (pZeroAvg * T₀ / length) * (length * T₀ ^ 2) = pZeroAvg * T₀ ^ 3 := by
      field_simp [hL.ne']
    rw [hT₀_cube] at h1; field_simp [hL.ne', hT₀, hp0.ne'] at h1 ⊢; linarith
  have heps_coeff : mAvg * length / T₀ ^ 2 =
      ((1 / 2) * cDragAvg * rho * area * length ^ 2 / T₀ ^ 2) *
        inertiaParam mAvg length cDragAvg rho area := by
    rw [inertiaParam]; field_simp [hL.ne', hcDragAvg.ne', hrho.ne', harea.ne', hT₀]
  have hode_equiv : ∀ t a,
      (mAvg * m) * ((length / T₀) * a / T₀) =
          (pZeroAvg * P t) * ((length / T₀) * v t)⁻¹ -
            (1 / 2) * (cDragAvg * cDrag) * rho * area * ((length / T₀) * v t) ^ 2 ↔
        inertiaParam mAvg length cDragAvg rho area * m * a =
          P t * (v t)⁻¹ - cDrag * (v t) ^ 2 := by
    intro t a
    have hlhs : (mAvg * m) * ((length / T₀) * a / T₀) =
        ((1 / 2) * cDragAvg * rho * area * length ^ 2 / T₀ ^ 2) *
          (inertiaParam mAvg length cDragAvg rho area * m * a) := by
      calc
        (mAvg * m) * ((length / T₀) * a / T₀) = (mAvg * length / T₀ ^ 2) * (m * a) := by
          field_simp [hT₀]
        _ = ((1 / 2) * cDragAvg * rho * area * length ^ 2 / T₀ ^ 2) *
              (inertiaParam mAvg length cDragAvg rho area * m * a) := by rw [heps_coeff]; ring
    have hrhs : (pZeroAvg * P t) * ((length / T₀) * v t)⁻¹ -
          (1 / 2) * (cDragAvg * cDrag) * rho * area * ((length / T₀) * v t) ^ 2 =
        ((1 / 2) * cDragAvg * rho * area * length ^ 2 / T₀ ^ 2) *
          (P t * (v t)⁻¹ - cDrag * (v t) ^ 2) := by
      have hterm1 : (pZeroAvg * P t) * ((length / T₀) * v t)⁻¹ =
          (pZeroAvg * T₀ / length) * (P t * (v t)⁻¹) := by field_simp [hL.ne', hT₀]
      have hterm2 : (1 / 2) * (cDragAvg * cDrag) * rho * area * ((length / T₀) * v t) ^ 2 =
          ((1 / 2) * cDragAvg * rho * area * length ^ 2 / T₀ ^ 2) * (cDrag * (v t) ^ 2) := by
        field_simp [hT₀]
      rw [hterm1, hterm2, hp_coeff, ← mul_sub]
    rw [hlhs, hrhs]; exact mul_right_inj' hK_pos.ne'
  simp only [IsDimRiderTrajectory, IsDimlessRiderTrajectory, Set.forall_mem_image]
  refine forall₂_congr fun t _ ↦ ?_
  have hv_iff : 0 < (length / T₀) * v ((T₀ * t) / T₀) ↔ 0 < v t := by
    rw [mul_div_cancel_left₀ t hT₀]; exact mul_pos_iff_of_pos_left hLT₀_pos
  have hx_iff : HasDerivAt (fun tHat ↦ length * x (tHat / T₀))
      ((length / T₀) * v ((T₀ * t) / T₀)) (T₀ * t) ↔ HasDerivAt x (v t) t := by
    rw [mul_div_cancel_left₀ t hT₀]
    have hrew : (length / T₀) * v t = length * v t / T₀ := by ring
    rw [hrew]; exact hasDerivAt_rescale_iff hL.ne' hT₀
  refine and_congr hv_iff (and_congr hx_iff ?_)
  constructor
  · rintro ⟨aHat, hvaHat, heqHat⟩
    refine ⟨aHat * T₀ ^ 2 / length, ?_, ?_⟩
    · have hval : (length / T₀) * (aHat * T₀ ^ 2 / length) / T₀ = aHat := by
        field_simp [hL.ne', hT₀]
      have hva' : HasDerivAt (fun tHat ↦ length / T₀ * v (tHat / T₀))
          ((length / T₀) * (aHat * T₀ ^ 2 / length) / T₀) (T₀ * t) := by rwa [hval]
      exact (hasDerivAt_rescale_iff hLT₀ hT₀).mp hva'
    · rw [mul_div_cancel_left₀ t hT₀] at heqHat
      have hval : (length / T₀) * (aHat * T₀ ^ 2 / length) / T₀ = aHat := by
        field_simp [hL.ne', hT₀]
      have heq' : (mAvg * m) * ((length / T₀) * (aHat * T₀ ^ 2 / length) / T₀) =
          (pZeroAvg * P t) * ((length / T₀) * v t)⁻¹ -
            (1 / 2) * (cDragAvg * cDrag) * rho * area * ((length / T₀) * v t) ^ 2 := by
        rwa [hval]
      exact (hode_equiv t (aHat * T₀ ^ 2 / length)).mp heq'
  · rintro ⟨a, hva, heq⟩
    refine ⟨(length / T₀) * a / T₀, (hasDerivAt_rescale_iff hLT₀ hT₀).mpr hva, ?_⟩
    rw [mul_div_cancel_left₀ t hT₀]; exact (hode_equiv t a).mpr heq

/-- In the quasi-steady (`eps = 0`), unit-power (`P = 1`) peloton regime, a positive velocity `v`
satisfies `1 * v⁻¹ - v^2 = 0` if and only if `v = 1`. -/
theorem quasiSteady_unit_peloton_vel_iff {v : ℝ} (hv : 0 < v) :
    1 * v⁻¹ - v ^ 2 = 0 ↔ v = 1 := by
  constructor
  · intro h
    have hcube : v ^ 3 = 1 ^ 3 := by field_simp [hv.ne'] at h; linarith
    exact (pow_left_inj₀ hv.le zero_le_one (by norm_num : 3 ≠ 0)).mp hcube
  · rintro rfl; norm_num

/-- The unit-speed trajectory `x(t) = t`, `v(t) = 1` satisfies the quasi-steady (`eps = 0`)
dimensionless peloton equation under unit power on all of `ℝ`, reaching `x(1) = 1` with unit
dimensionless energy expenditure. -/
theorem isDimlessPelotonTrajectory_quasiSteady_unit :
    IsDimlessPelotonTrajectory 0 (fun _ ↦ 1) id (fun _ ↦ 1) Set.univ ∧
      (id (1 : ℝ) = 1 ∧ dimlessEnergy (fun _ ↦ 1) 1 = 1) := by
  refine ⟨fun t _ ↦ ⟨zero_lt_one, hasDerivAt_id t, 0, hasDerivAt_const t 1, by norm_num⟩, ?_⟩
  simp [dimlessEnergy_const]

/-- Uniqueness of the quasi-steady unit-power peloton trajectory: any solution on `[0, 1]` starting
at `x(0) = 0` has unit velocity `v(t) = 1` and position `x(t) = t` throughout `[0, 1]`, completing
the unit course at `t_p = 1`. -/
theorem quasiSteady_unit_peloton_unique {x v : ℝ → ℝ}
    (htraj : IsDimlessPelotonTrajectory 0 (fun _ ↦ 1) x v (Set.Icc 0 1)) (hx0 : x 0 = 0) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, v t = 1 ∧ x t = t) ∧ x 1 = 1 := by
  have hv1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, v t = 1 := by
    intro t ht; rcases htraj t ht with ⟨hv_pos, _, a, _, heq⟩
    rw [zero_mul] at heq; exact (quasiSteady_unit_peloton_vel_iff hv_pos).mp heq.symm
  have hderiv0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun u ↦ x u - u) 0 t := by
    intro t ht; rcases htraj t ht with ⟨_, hx, _⟩
    rw [hv1 t ht] at hx
    have hsub := HasDerivAt.sub hx (hasDerivAt_id' t); rwa [sub_self] at hsub
  have hxt : ∀ t ∈ Set.Icc (0 : ℝ) 1, x t = t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · exact hx0
    · have hcont : ContinuousOn (fun u ↦ x u - u) (Set.Icc 0 t) := fun u hu ↦
        (hderiv0 u ⟨hu.1, hu.2.trans ht.2⟩).continuousAt.continuousWithinAt
      have hd : ∀ u ∈ Set.Ioo (0 : ℝ) t, HasDerivAt (fun w ↦ x w - w) 0 u := fun u hu ↦
        hderiv0 u ⟨hu.1.le, hu.2.le.trans ht.2⟩
      rcases exists_hasDerivAt_eq_slope (fun u ↦ x u - u) (fun _ ↦ 0) ht_pos hcont hd with
        ⟨_, _, hslope⟩
      field_simp [ht_pos.ne'] at hslope; linarith [hx0]
  exact ⟨fun t ht ↦ ⟨hv1 t ht, hxt t ht⟩, hxt 1 ⟨zero_le_one, le_rfl⟩⟩

/-! ### Crash Propagation, Conditional Crash Probability, and Spatial Integrals -/

/-- General distance-dependent crash-propagation kernel `P(C_j | S_k)`: zero when rider `j` is
strictly ahead of crash initiator `k` (`j < k`), and `f (j - k)` when `j ≥ k`. -/
def generalCrashPropagate (f : ℕ → ℝ) (j k : ℕ) : ℝ :=
  if j < k then 0 else f (j - k)

/-- Definitional unfolding of `generalCrashPropagate`. -/
theorem generalCrashPropagate_def (f : ℕ → ℝ) (j k : ℕ) :
    generalCrashPropagate f j k = if j < k then 0 else f (j - k) := by rfl

/-- Riders strictly ahead of the initiating crash (`j < k`) are unaffected. -/
theorem generalCrashPropagate_of_lt (f : ℕ → ℝ) {j k : ℕ} (h : j < k) :
    generalCrashPropagate f j k = 0 := by rw [generalCrashPropagate]; split_ifs; rfl

/-- Riders at or behind the initiating crash (`k ≤ j`) crash with probability `f (j - k)`. -/
theorem generalCrashPropagate_of_le (f : ℕ → ℝ) {j k : ℕ} (h : k ≤ j) :
    generalCrashPropagate f j k = f (j - k) := by
  rw [generalCrashPropagate]; split_ifs with hlt
  · omega
  · rfl

/-- At the crash-initiating position (`k = j`), `generalCrashPropagate` evaluates to `f 0`. -/
@[simp]
theorem generalCrashPropagate_self (f : ℕ → ℝ) (j : ℕ) : generalCrashPropagate f j j = f 0 := by
  simp [generalCrashPropagate]

/-- Zero-indexed general conditional crash probability `∑_{k=0}^N P(C_j | S_k) s_k` over peloton
indices `k = 0, …, N`. -/
noncomputable def generalCondCrashProbZero (N : ℕ) (f s : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 0 N, generalCrashPropagate f j k * s k

/-- Definitional unfolding of `generalCondCrashProbZero`. -/
theorem generalCondCrashProbZero_def (N : ℕ) (f s : ℕ → ℝ) (j : ℕ) :
    generalCondCrashProbZero N f s j =
      ∑ k ∈ Finset.Icc 0 N, generalCrashPropagate f j k * s k := by rfl

/-- One-indexed general conditional crash probability `∑_{k=1}^N P(C_j | S_k) s_k` over peloton
indices `k = 1, …, N`. -/
noncomputable def generalCondCrashProb (N : ℕ) (f s : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, generalCrashPropagate f j k * s k

/-- Definitional unfolding of `generalCondCrashProb`. -/
theorem generalCondCrashProb_def (N : ℕ) (f s : ℕ → ℝ) (j : ℕ) :
    generalCondCrashProb N f s j =
      ∑ k ∈ Finset.Icc 1 N, generalCrashPropagate f j k * s k := by rfl

/-- Truncation of `generalCondCrashProbZero` to indices `0 ≤ k ≤ j` when `j ≤ N`. -/
theorem generalCondCrashProbZero_eq_sum_le {N j : ℕ} (hj : j ≤ N) (f s : ℕ → ℝ) :
    generalCondCrashProbZero N f s j = ∑ k ∈ Finset.Icc 0 j, f (j - k) * s k := by
  rw [generalCondCrashProbZero, ← Finset.sum_subset (Finset.Icc_subset_Icc_right hj)]
  · exact Finset.sum_congr rfl fun k hk ↦
      by rw [generalCrashPropagate_of_le f (Finset.mem_Icc.mp hk).2]
  · intro k hkN hkj; simp only [Finset.mem_Icc] at hkN hkj
    rw [generalCrashPropagate_of_lt f (by omega), zero_mul]

/-- Truncation of `generalCondCrashProb` to indices `1 ≤ k ≤ j` when `j ≤ N`. -/
theorem generalCondCrashProb_eq_sum_le {N j : ℕ} (hj : j ≤ N) (f s : ℕ → ℝ) :
    generalCondCrashProb N f s j = ∑ k ∈ Finset.Icc 1 j, f (j - k) * s k := by
  rw [generalCondCrashProb, ← Finset.sum_subset (Finset.Icc_subset_Icc_right hj)]
  · exact Finset.sum_congr rfl fun k hk ↦
      by rw [generalCrashPropagate_of_le f (Finset.mem_Icc.mp hk).2]
  · intro k hkN hkj; simp only [Finset.mem_Icc] at hkN hkj
    rw [generalCrashPropagate_of_lt f (by omega), zero_mul]

private lemma generalCrashPropagate_bounds {f : ℕ → ℝ} (hf0 : ∀ d, 0 ≤ f d) (hf1 : ∀ d, f d ≤ 1)
    (j k : ℕ) : 0 ≤ generalCrashPropagate f j k ∧ generalCrashPropagate f j k ≤ 1 := by
  rw [generalCrashPropagate]; split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨hf0 (j - k), hf1 (j - k)⟩

/-- Probability bounds `0 ≤ generalCondCrashProbZero ≤ 1` for any valid propagation kernel
`0 ≤ f d ≤ 1` and probability mass function `s` on `0, …, N`. -/
theorem generalCondCrashProbZero_bounds {N : ℕ} {f s : ℕ → ℝ}
    (hf0 : ∀ d, 0 ≤ f d) (hf1 : ∀ d, f d ≤ 1)
    (hs0 : ∀ k ∈ Finset.Icc 0 N, 0 ≤ s k) (hs1 : ∑ k ∈ Finset.Icc 0 N, s k = 1) (j : ℕ) :
    0 ≤ generalCondCrashProbZero N f s j ∧ generalCondCrashProbZero N f s j ≤ 1 := by
  rw [generalCondCrashProbZero]
  refine ⟨Finset.sum_nonneg fun k hk ↦
    mul_nonneg (generalCrashPropagate_bounds hf0 hf1 j k).1 (hs0 k hk), ?_⟩
  exact (Finset.sum_le_sum fun k hk ↦
    mul_le_mul_of_nonneg_right (generalCrashPropagate_bounds hf0 hf1 j k).2 (hs0 k hk)).trans_eq
      (by simp [hs1])

/-- Probability bounds `0 ≤ generalCondCrashProb ≤ 1` for any valid propagation kernel
`0 ≤ f d ≤ 1` and probability mass function `s` on `1, …, N`. -/
theorem generalCondCrashProb_bounds {N : ℕ} {f s : ℕ → ℝ}
    (hf0 : ∀ d, 0 ≤ f d) (hf1 : ∀ d, f d ≤ 1)
    (hs0 : ∀ k ∈ Finset.Icc 1 N, 0 ≤ s k) (hs1 : ∑ k ∈ Finset.Icc 1 N, s k = 1) (j : ℕ) :
    0 ≤ generalCondCrashProb N f s j ∧ generalCondCrashProb N f s j ≤ 1 := by
  rw [generalCondCrashProb]
  refine ⟨Finset.sum_nonneg fun k hk ↦
    mul_nonneg (generalCrashPropagate_bounds hf0 hf1 j k).1 (hs0 k hk), ?_⟩
  exact (Finset.sum_le_sum fun k hk ↦
    mul_le_mul_of_nonneg_right (generalCrashPropagate_bounds hf0 hf1 j k).2 (hs0 k hk)).trans_eq
      (by simp [hs1])

/-- Self-initiation lower bound `s j ≤ generalCondCrashProbZero N f s j` when `j ≤ N` and
`f 0 = 1`. -/
theorem le_generalCondCrashProbZero {N j : ℕ} (hj : j ≤ N) {f s : ℕ → ℝ}
    (hf_zero : f 0 = 1) (hf0 : ∀ d, 0 ≤ f d) (hs0 : ∀ k ∈ Finset.Icc 0 N, 0 ≤ s k) :
    s j ≤ generalCondCrashProbZero N f s j := by
  rw [generalCondCrashProbZero]
  calc
    s j = generalCrashPropagate f j j * s j := by simp [hf_zero]
    _ ≤ ∑ k ∈ Finset.Icc 0 N, generalCrashPropagate f j k * s k := by
      refine Finset.single_le_sum (fun k hk ↦ mul_nonneg ?_ (hs0 k hk))
        (Finset.mem_Icc.mpr ⟨Nat.zero_le j, hj⟩)
      rw [generalCrashPropagate]; split_ifs <;> [exact le_rfl; exact hf0 (j - _)]

/-- Self-initiation lower bound `s j ≤ generalCondCrashProb N f s j` when `1 ≤ j ≤ N` and
`f 0 = 1`. -/
theorem le_generalCondCrashProb {N j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N) {f s : ℕ → ℝ}
    (hf_zero : f 0 = 1) (hf0 : ∀ d, 0 ≤ f d) (hs0 : ∀ k ∈ Finset.Icc 1 N, 0 ≤ s k) :
    s j ≤ generalCondCrashProb N f s j := by
  rw [generalCondCrashProb]
  calc
    s j = generalCrashPropagate f j j * s j := by simp [hf_zero]
    _ ≤ ∑ k ∈ Finset.Icc 1 N, generalCrashPropagate f j k * s k := by
      refine Finset.single_le_sum (fun k hk ↦ mul_nonneg ?_ (hs0 k hk))
        (Finset.mem_Icc.mpr ⟨hj1, hjN⟩)
      rw [generalCrashPropagate]; split_ifs <;> [exact le_rfl; exact hf0 (j - _)]

/-- Exponential backward crash-propagation kernel `P(C_i | S_k)`: zero for `i < k`, and
`exp(-ω (i - k))` for `i ≥ k`. -/
noncomputable def expCrashPropagate (ω : ℝ) (i k : ℕ) : ℝ :=
  if i < k then 0 else Real.exp (-ω * ((i : ℝ) - (k : ℝ)))

/-- Definitional unfolding of `expCrashPropagate`. -/
theorem expCrashPropagate_def (ω : ℝ) (i k : ℕ) :
    expCrashPropagate ω i k = if i < k then 0 else Real.exp (-ω * ((i : ℝ) - (k : ℝ))) := by rfl

/-- A rider who initiates the crash (`k = i`) crashes with probability `1`. -/
@[simp]
theorem expCrashPropagate_self (ω : ℝ) (i : ℕ) : expCrashPropagate ω i i = 1 := by
  simp [expCrashPropagate]

/-- `expCrashPropagate` specializes `generalCrashPropagate` to `m ↦ exp(-ω m)`. -/
theorem expCrashPropagate_eq_generalCrashPropagate (ω : ℝ) (i k : ℕ) :
    expCrashPropagate ω i k =
      generalCrashPropagate (fun m ↦ Real.exp (-ω * (m : ℝ))) i k := by
  rw [expCrashPropagate, generalCrashPropagate]; split_ifs with hlt
  · rfl
  · rw [Nat.cast_sub (not_lt.mp hlt)]

/-- Closed-form conditional crash probability `H(i; ω) = (1 / N) * (1 - exp(-ω i)) / (1 - exp(-ω))`
that rider `i` is caught in a crash given a uniformly random peloton crash start. -/
noncomputable def condCrashProb (N : ℕ) (ω : ℝ) (i : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ((1 - Real.exp (-ω * (i : ℝ))) / (1 - Real.exp (-ω)))

/-- Definitional unfolding of `condCrashProb`. -/
theorem condCrashProb_def (N : ℕ) (ω : ℝ) (i : ℕ) :
    condCrashProb N ω i =
      (N : ℝ)⁻¹ * ((1 - Real.exp (-ω * (i : ℝ))) / (1 - Real.exp (-ω))) := by rfl

/-- At formal index `i = 0`, `condCrashProb` evaluates to `0`. -/
@[simp]
theorem condCrashProb_zero_rider (N : ℕ) (ω : ℝ) : condCrashProb N ω 0 = 0 := by
  simp [condCrashProb]

private lemma one_sub_exp_neg_ne_zero {ω : ℝ} (hω : ω ≠ 0) : 1 - Real.exp (-ω) ≠ 0 := by
  intro hsub
  have hexp : Real.exp (-ω) = Real.exp 0 := by rw [Real.exp_zero]; linarith
  exact hω (neg_eq_zero.mp (Real.exp_injective hexp))

/-- For the peloton leader (`i = 1`) and any `ω ≠ 0`, `condCrashProb N ω 1 = 1 / N`. -/
theorem condCrashProb_one (N : ℕ) {ω : ℝ} (hω : ω ≠ 0) :
    condCrashProb N ω 1 = (N : ℝ)⁻¹ := by
  rw [condCrashProb]; simp only [Nat.cast_one, mul_one]
  rw [div_self (one_sub_exp_neg_ne_zero hω), mul_one]

/-- Geometric-sum representation `(1 / N) ∑_{m=0}^{i-1} exp(-ω m)` of `condCrashProb N ω i` for
`ω ≠ 0`. -/
theorem condCrashProb_eq_geom_sum (N i : ℕ) {ω : ℝ} (hω : ω ≠ 0) :
    condCrashProb N ω i =
      (N : ℝ)⁻¹ * ∑ m ∈ Finset.range i, Real.exp (-ω * (m : ℝ)) := by
  have hexp_ne : Real.exp (-ω) ≠ 1 := fun h1 ↦ one_sub_exp_neg_ne_zero hω (by linarith)
  have hpow : ∀ m : ℕ, Real.exp (-ω * (m : ℝ)) = (Real.exp (-ω)) ^ m := fun m ↦ by
    rw [← Real.exp_nat_mul]; ring_nf
  simp_rw [hpow]
  rw [geom_sum_eq hexp_ne, condCrashProb, ← Real.exp_nat_mul]
  have hexp_i : (i : ℝ) * -ω = -ω * (i : ℝ) := by ring
  rw [hexp_i]
  have hden : Real.exp (-ω) - 1 ≠ 0 := sub_ne_zero.mpr hexp_ne
  have hdiv : (Real.exp (-ω * (i : ℝ)) - 1) / (Real.exp (-ω) - 1) =
      (1 - Real.exp (-ω * (i : ℝ))) / (1 - Real.exp (-ω)) := by
    field_simp [hden, one_sub_exp_neg_ne_zero hω]; ring
  rw [hdiv]

/-- Exact evaluation of the total-probability sum `(1 / N) ∑_{k=1}^i exp(-ω (i - k))` to
`condCrashProb N ω i` for `ω ≠ 0`. -/
theorem sum_Icc_exp_sub_eq_condCrashProb (N i : ℕ) {ω : ℝ} (hω : ω ≠ 0) :
    (N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 i, Real.exp (-ω * ((i : ℝ) - (k : ℝ))) =
      condCrashProb N ω i := by
  rw [condCrashProb_eq_geom_sum N i hω]
  congr 1
  refine Finset.sum_nbij' (fun k ↦ i - k) (fun m ↦ i - m) ?_ ?_ ?_ ?_ ?_
  · intro k hk; have hmem := Finset.mem_Icc.mp hk; exact Finset.mem_range.mpr (by omega)
  · intro m hm; have hmem := Finset.mem_range.mp hm; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro k hk; have hmem := Finset.mem_Icc.mp hk; omega
  · intro m hm; have hmem := Finset.mem_range.mp hm; omega
  · intro k hk; rw [Nat.cast_sub (Finset.mem_Icc.mp hk).2]

/-- Under uniform crash initiation `s_k = 1 / N` and exponential propagation `f(m) = exp(-ω m)`,
`generalCondCrashProb` reduces to `condCrashProb N ω i` for `i ≤ N` and `ω ≠ 0`. -/
theorem generalCondCrashProb_uniform_exp_eq {N i : ℕ} (hiN : i ≤ N) {ω : ℝ} (hω : ω ≠ 0) :
    generalCondCrashProb N (fun m ↦ Real.exp (-ω * (m : ℝ))) (fun _ ↦ (N : ℝ)⁻¹) i =
      condCrashProb N ω i := by
  rw [generalCondCrashProb_eq_sum_le hiN, ← Finset.sum_mul, mul_comm]
  have hcongr : ∑ k ∈ Finset.Icc 1 i, Real.exp (-ω * ((i - k : ℕ) : ℝ)) =
      ∑ k ∈ Finset.Icc 1 i, Real.exp (-ω * ((i : ℝ) - (k : ℝ))) :=
    Finset.sum_congr rfl fun k hk ↦ by rw [Nat.cast_sub (Finset.mem_Icc.mp hk).2]
  rw [hcongr, sum_Icc_exp_sub_eq_condCrashProb N i hω]

private lemma one_sub_exp_neg_pos {ω : ℝ} (hω : 0 < ω) : 0 < 1 - Real.exp (-ω) := by
  linarith [Real.exp_lt_one_iff.mpr (by linarith : -ω < 0)]

/-- Strict monotonicity of `condCrashProb N ω i` in rider index `i : ℕ` when `1 ≤ N` and `0 < ω`. -/
theorem condCrashProb_strictMono_rider {N : ℕ} (hN : 1 ≤ N) {ω : ℝ} (hω : 0 < ω) :
    StrictMono (condCrashProb N ω) := by
  intro i j hij
  have hN_pos : 0 < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hijR : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  have hexp : Real.exp (-ω * (j : ℝ)) < Real.exp (-ω * (i : ℝ)) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  rw [condCrashProb, condCrashProb]
  exact mul_lt_mul_of_pos_left
    (div_lt_div_of_pos_right (by linarith) (one_sub_exp_neg_pos hω)) hN_pos

/-- Strict positivity of `condCrashProb N ω i` for `1 ≤ N`, `0 < ω`, and `1 ≤ i`. -/
theorem condCrashProb_pos {N : ℕ} (hN : 1 ≤ N) {ω : ℝ} (hω : 0 < ω) {i : ℕ} (hi : 1 ≤ i) :
    0 < condCrashProb N ω i := by
  simpa only [condCrashProb_zero_rider] using
    condCrashProb_strictMono_rider hN hω (by omega : 0 < i)

/-- Upper bound `condCrashProb N ω i ≤ 1` for every rider index `i ≤ N` when `1 ≤ N` and `0 < ω`. -/
theorem condCrashProb_le_one {N : ℕ} (hN : 1 ≤ N) {ω : ℝ} (hω : 0 < ω) {i : ℕ} (hiN : i ≤ N) :
    condCrashProb N ω i ≤ 1 := by
  rw [← generalCondCrashProb_uniform_exp_eq hiN hω.ne']
  refine (generalCondCrashProb_bounds (fun d ↦ (Real.exp_pos _).le) (fun d ↦ ?_)
    (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg N)) ?_ i).2
  · have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_inv_cancel₀ hN0]

/-- For every sheltered rider (`2 ≤ i`), `N * condCrashProb N ω i > 1` when `1 ≤ N` and `0 < ω`. -/
theorem one_lt_mul_condCrashProb_of_two_le {N : ℕ} (hN : 1 ≤ N) {ω : ℝ} (hω : 0 < ω)
    {i : ℕ} (hi : 2 ≤ i) :
    1 < (N : ℝ) * condCrashProb N ω i := by
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  calc
    1 = (N : ℝ) * condCrashProb N ω 1 := by
      rw [condCrashProb_one N hω.ne', mul_inv_cancel₀ hN_pos.ne']
    _ < (N : ℝ) * condCrashProb N ω i :=
      mul_lt_mul_of_pos_left (condCrashProb_strictMono_rider hN hω (by omega : 1 < i)) hN_pos

/-- Strict decrease of `condCrashProb N ω i` with respect to `ω > 0` for any sheltered rider
(`2 ≤ i`) in a nonempty peloton (`1 ≤ N`). -/
theorem condCrashProb_strictAntiOn_omega {N : ℕ} (hN : 1 ≤ N) {i : ℕ} (hi : 2 ≤ i) :
    StrictAntiOn (fun ω ↦ condCrashProb N ω i) (Set.Ioi 0) := by
  intro ω₁ hω₁ ω₂ hω₂ hlt
  rw [Set.mem_Ioi] at hω₁ hω₂; dsimp only
  rw [condCrashProb_eq_geom_sum N i hω₁.ne', condCrashProb_eq_geom_sum N i hω₂.ne']
  have hN_pos : 0 < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum ?_ ?_) hN_pos
  · intro m _; have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    exact Real.exp_le_exp.mpr (by nlinarith)
  · refine ⟨1, Finset.mem_range.mpr (by omega), Real.exp_lt_exp.mpr ?_⟩
    simp only [Nat.cast_one, mul_one]; linarith

/-- Total race crash probability `P = ∫_0^1 H(i(x); ω) P(C(x)) dx` over the unit course `[0, 1]`. -/
noncomputable def raceCrashProb (crashRate : ℝ → ℝ) (posProfile : ℝ → ℕ) (N : ℕ) (ω : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, condCrashProb N ω (posProfile x) * crashRate x

/-- Definitional unfolding of `raceCrashProb`. -/
theorem raceCrashProb_def (crashRate : ℝ → ℝ) (posProfile : ℝ → ℕ) (N : ℕ) (ω : ℝ) :
    raceCrashProb crashRate posProfile N ω =
      ∫ x in (0 : ℝ)..1, condCrashProb N ω (posProfile x) * crashRate x := by rfl

/-- Under a spatially constant crash density `pCrash`, `raceCrashProb` factors as
`pCrash * ∫_0^1 H(i(x); ω) dx`. -/
theorem constRate_raceCrashProb_eq (pCrash : ℝ) (posProfile : ℝ → ℕ) (N : ℕ) (ω : ℝ) :
    raceCrashProb (fun _ ↦ pCrash) posProfile N ω =
      pCrash * ∫ x in (0 : ℝ)..1, condCrashProb N ω (posProfile x) := by
  rw [raceCrashProb]
  have hcomm : (fun x ↦ condCrashProb N ω (posProfile x) * pCrash) =
      (fun x ↦ pCrash * condCrashProb N ω (posProfile x)) := by ext x; ring
  rw [hcomm, intervalIntegral.integral_const_mul]

/-- Rider peloton-position profile along `[0, 1]` for a simple breakaway initiated at `x_a`:
position `i` for `x < x_a` and solo position `1` for `x ≥ x_a`. -/
noncomputable def simpleAttackPosProfile (i : ℕ) (x_a x : ℝ) : ℕ :=
  if x < x_a then i else 1

/-- Definitional unfolding of `simpleAttackPosProfile`. -/
theorem simpleAttackPosProfile_def (i : ℕ) (x_a x : ℝ) :
    simpleAttackPosProfile i x_a x = if x < x_a then i else 1 := by rfl

/-- Closed-form simple-breakaway race crash probability
`(pCrash / N) * (x_a * (1 - exp(-ω i)) / (1 - exp(-ω)) + 1 - x_a)`. -/
noncomputable def simpleAttackCrashProb (pCrash : ℝ) (N : ℕ) (ω : ℝ) (i : ℕ) (x_a : ℝ) : ℝ :=
  (pCrash / (N : ℝ)) *
    (x_a * ((1 - Real.exp (-ω * (i : ℝ))) / (1 - Real.exp (-ω))) + 1 - x_a)

/-- Definitional unfolding of `simpleAttackCrashProb`. -/
theorem simpleAttackCrashProb_def (pCrash : ℝ) (N : ℕ) (ω : ℝ) (i : ℕ) (x_a : ℝ) :
    simpleAttackCrashProb pCrash N ω i x_a =
      (pCrash / (N : ℝ)) *
        (x_a * ((1 - Real.exp (-ω * (i : ℝ))) / (1 - Real.exp (-ω))) + 1 - x_a) := by rfl

/-- Exact evaluation of the spatial crash integral `raceCrashProb` for a simple breakaway at
`x_a ∈ [0, 1]` into `pCrash * (x_a * H(i; ω) + (1 - x_a) * H(1; ω))` and into
`simpleAttackCrashProb` when `ω ≠ 0`. -/
theorem raceCrashProb_simpleAttack_eq (pCrash : ℝ) (N : ℕ) {ω : ℝ} (hω : ω ≠ 0) (i : ℕ)
    {x_a : ℝ} (hx0 : 0 ≤ x_a) (hx1 : x_a ≤ 1) :
    raceCrashProb (fun _ ↦ pCrash) (simpleAttackPosProfile i x_a) N ω =
        pCrash * (x_a * condCrashProb N ω i + (1 - x_a) * condCrashProb N ω 1) ∧
      raceCrashProb (fun _ ↦ pCrash) (simpleAttackPosProfile i x_a) N ω =
        simpleAttackCrashProb pCrash N ω i x_a := by
  let g : ℝ → ℝ := fun x ↦ condCrashProb N ω (simpleAttackPosProfile i x_a x)
  have heq1 : Set.EqOn (fun _ ↦ condCrashProb N ω i) g (Set.uIoo 0 x_a) := by
    rw [Set.uIoo_of_le hx0]; intro x hx; simp only [g, simpleAttackPosProfile]
    split_ifs with hlt
    · rfl
    · linarith [hx.2]
  have heq2 : Set.EqOn (fun _ ↦ condCrashProb N ω 1) g (Set.uIoo x_a 1) := by
    rw [Set.uIoo_of_le hx1]; intro x hx; simp only [g, simpleAttackPosProfile]
    split_ifs with hlt
    · linarith [hx.1]
    · rfl
  have hint1 : IntervalIntegrable g MeasureTheory.volume 0 x_a :=
    intervalIntegrable_const.congr_uIoo heq1
  have hint2 : IntervalIntegrable g MeasureTheory.volume x_a 1 :=
    intervalIntegrable_const.congr_uIoo heq2
  have hval1 : ∫ x in (0 : ℝ)..x_a, g x = x_a * condCrashProb N ω i := by
    have heq_Ioo : Set.EqOn g (fun _ ↦ condCrashProb N ω i) (Set.Ioo 0 x_a) := by
      have hsymm := heq1.symm; rwa [Set.uIoo_of_le hx0] at hsymm
    rw [intervalIntegral.integral_congr_Ioo_of_le hx0 heq_Ioo]; simp
  have hval2 : ∫ x in x_a..1, g x = (1 - x_a) * condCrashProb N ω 1 := by
    have heq_Ioo : Set.EqOn g (fun _ ↦ condCrashProb N ω 1) (Set.Ioo x_a 1) := by
      have hsymm := heq2.symm; rwa [Set.uIoo_of_le hx1] at hsymm
    rw [intervalIntegral.integral_congr_Ioo_of_le hx1 heq_Ioo]; simp
  have hweighted : raceCrashProb (fun _ ↦ pCrash) (simpleAttackPosProfile i x_a) N ω =
      pCrash * (x_a * condCrashProb N ω i + (1 - x_a) * condCrashProb N ω 1) := by
    rw [constRate_raceCrashProb_eq, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
      hval1, hval2]
  refine ⟨hweighted, ?_⟩
  rw [hweighted, condCrashProb_one N hω, condCrashProb, simpleAttackCrashProb]; ring

/-- Derivative of `simpleAttackCrashProb` with respect to the attack position `x_a`. -/
theorem hasDerivAt_simpleAttackCrashProb (pCrash : ℝ) (N : ℕ) (ω : ℝ) (i : ℕ) (x_a : ℝ) :
    HasDerivAt (simpleAttackCrashProb pCrash N ω i)
      ((pCrash / (N : ℝ)) * ((1 - Real.exp (-ω * (i : ℝ))) / (1 - Real.exp (-ω)) - 1)) x_a := by
  let R := (1 - Real.exp (-ω * (i : ℝ))) / (1 - Real.exp (-ω))
  have hlin : simpleAttackCrashProb pCrash N ω i =
      fun x ↦ (pCrash / (N : ℝ)) * ((R - 1) * x + 1) := by
    ext x; simp only [simpleAttackCrashProb, R]; ring
  rw [hlin]
  have hid := ((hasDerivAt_id' x_a).const_mul (R - 1)).add_const 1
  rw [mul_one] at hid
  exact hid.const_mul (pCrash / (N : ℝ))

/-- For `pCrash > 0`, `1 ≤ N`, `0 < ω`, and `2 ≤ i`, the derivative of `simpleAttackCrashProb` with
respect to `x_a` is strictly positive (delaying the breakaway strictly increases crash risk). -/
theorem simpleAttackCrashProb_deriv_pos {pCrash : ℝ} (hp : 0 < pCrash) {N : ℕ} (hN : 1 ≤ N)
    {ω : ℝ} (hω : 0 < ω) {i : ℕ} (hi : 2 ≤ i) :
    0 < (pCrash / (N : ℝ)) * ((1 - Real.exp (-ω * (i : ℝ))) / (1 - Real.exp (-ω)) - 1) := by
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmul := one_lt_mul_condCrashProb_of_two_le hN hω hi
  rw [condCrashProb, ← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul] at hmul
  exact mul_pos (div_pos hp hN_pos) (sub_pos.mpr hmul)

/-! ### Breakaway Objective Function and Time-Ahead Convention -/

/-- Finish-time advantage `Δt = tPeloton - tFinish` of the breakaway rider ahead of the peloton
(positive when the rider finishes strictly before the peloton). -/
def timeAhead (tPeloton tFinish : ℝ) : ℝ :=
  tPeloton - tFinish

/-- Definitional unfolding of `timeAhead`. -/
theorem timeAhead_def (tPeloton tFinish : ℝ) :
    timeAhead tPeloton tFinish = tPeloton - tFinish := by rfl

/-- Finishing at the same time as the peloton yields zero time advantage. -/
@[simp]
theorem timeAhead_self (t : ℝ) : timeAhead t t = 0 := sub_self t

/-- `timeAhead tPeloton tFinish` is strictly positive if and only if `tFinish < tPeloton`. -/
theorem timeAhead_pos_iff {tPeloton tFinish : ℝ} :
    0 < timeAhead tPeloton tFinish ↔ tFinish < tPeloton := sub_pos

/-- Dimensionless finish-time advantage `Δt = 1 - tFinish` for a flat course where `t_p = 1`. -/
def unitTimeAhead (tFinish : ℝ) : ℝ :=
  timeAhead 1 tFinish

/-- Definitional unfolding of `unitTimeAhead`. -/
theorem unitTimeAhead_def (tFinish : ℝ) : unitTimeAhead tFinish = timeAhead 1 tFinish := by rfl

/-- Explicit formula `unitTimeAhead tFinish = 1 - tFinish`. -/
@[simp]
theorem unitTimeAhead_eq (tFinish : ℝ) : unitTimeAhead tFinish = 1 - tFinish := by rfl

/-- Risk-weighted breakaway objective function `M = -β Δt + (1 - β) P`, balancing finish-time
advantage `deltaT` against total race crash probability `crashProb` for risk tolerance `β`. -/
def breakawayObjective (β deltaT crashProb : ℝ) : ℝ :=
  -β * deltaT + (1 - β) * crashProb

/-- Definitional unfolding of `breakawayObjective`. -/
theorem breakawayObjective_def (β deltaT crashProb : ℝ) :
    breakawayObjective β deltaT crashProb = -β * deltaT + (1 - β) * crashProb := by rfl

/-- A completely risk-averse rider (`β = 0`) minimizes crash probability alone. -/
@[simp]
theorem breakawayObjective_zero (deltaT crashProb : ℝ) :
    breakawayObjective 0 deltaT crashProb = crashProb := by simp [breakawayObjective]

/-- A completely risk-tolerant rider (`β = 1`) minimizes `-deltaT`. -/
@[simp]
theorem breakawayObjective_one (deltaT crashProb : ℝ) :
    breakawayObjective 1 deltaT crashProb = -deltaT := by simp [breakawayObjective]

/-- For `0 < β`, `breakawayObjective` is strictly decreasing in finish-time advantage `deltaT`. -/
theorem breakawayObjective_strictAnti_deltaT {β : ℝ} (hβ : 0 < β) (crashProb : ℝ) :
    StrictAnti (fun deltaT ↦ breakawayObjective β deltaT crashProb) := by
  intro d₁ d₂ hd; simp only [breakawayObjective]; nlinarith

/-- For `β < 1`, `breakawayObjective` is strictly increasing in crash probability `crashProb`. -/
theorem breakawayObjective_strictMono_crashProb {β : ℝ} (hβ : β < 1) (deltaT : ℝ) :
    StrictMono (fun crashProb ↦ breakawayObjective β deltaT crashProb) := by
  intro p₁ p₂ hp; simp only [breakawayObjective]; nlinarith

/-- Chain-rule differentiation of `breakawayObjective β (f x) (g x)`. -/
theorem hasDerivAt_breakawayObjective {f g : ℝ → ℝ} {f' g' x : ℝ} (β : ℝ)
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun u ↦ breakawayObjective β (f u) (g u)) (-β * f' + (1 - β) * g') x :=
  (hf.const_mul (-β)).add (hg.const_mul (1 - β))

/-- Sign-reversal discrepancy witness: whenever `tFinish < tPeloton` and `0 < β`,
`timeAhead tPeloton tFinish = tPeloton - tFinish` strictly lowers `breakawayObjective` below
finishing with the peloton (`Δt = 0`), whereas `tFinish - tPeloton` strictly raises it. -/
theorem timeAhead_prose_sign_discrepancy {tPeloton tFinish β : ℝ}
    (ht : tFinish < tPeloton) (hβ : 0 < β) (crashProb : ℝ) :
    breakawayObjective β (timeAhead tPeloton tFinish) crashProb <
        breakawayObjective β 0 crashProb ∧
      breakawayObjective β 0 crashProb <
        breakawayObjective β (tFinish - tPeloton) crashProb :=
  ⟨breakawayObjective_strictAnti_deltaT hβ crashProb (sub_pos.mpr ht),
    breakawayObjective_strictAnti_deltaT hβ crashProb (sub_neg.mpr ht)⟩

/-- Concrete benchmark evaluation of `timeAhead_prose_sign_discrepancy` at `t_p = 1`,
`t_f = 9 / 10`, `β = 1 / 2`, and `P = 1 / 20`. -/
theorem timeAhead_prose_sign_benchmark :
    breakawayObjective (1 / 2) (timeAhead 1 (9 / 10)) (1 / 20) <
        breakawayObjective (1 / 2) 0 (1 / 20) ∧
      breakawayObjective (1 / 2) 0 (1 / 20) <
        breakawayObjective (1 / 2) ((9 / 10 : ℝ) - 1) (1 / 20) :=
  timeAhead_prose_sign_discrepancy (by norm_num) (by norm_num) (1 / 20)

end Papers.arxiv_2507_02992
