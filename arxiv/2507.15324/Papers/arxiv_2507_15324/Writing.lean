module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. M. Heidema, H. J. van Waarde, B.
   Besselink, "Learning in Memristive Neural Networks", arXiv:2507.15324,
   https://arxiv.org/abs/2507.15324v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import Papers.arxiv_2507_15324.PathDynamics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Sampled-Data Memductance Writing Controllers and Lyapunov Convergence

This module formalizes the memductance writing controllers and closed-loop Lyapunov convergence
analysis on the hardware ANN (`arXiv:2507.15324v1`, Section VI and Appendix C) under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2507_15324.realizableMemductanceSet`,
  `Papers.arxiv_2507_15324.existsUnique_flux_of_mem_realizableMemductanceSet`: realizable layer
  memductance matrices and unique flux preimages.
- `Papers.arxiv_2507_15324.IsPaperClassK`, `Papers.arxiv_2507_15324.prop_haddad_13_9`,
  `Papers.arxiv_2507_15324.prop_haddad_13_9_classK`: discrete-time partial asymptotic stability.
- `Papers.arxiv_2507_15324.writingStepMap`, `Papers.arxiv_2507_15324.writingLyapunov`,
  `Papers.arxiv_2507_15324.writingModulus`, `Papers.arxiv_2507_15324.writingRateAux`,
  `Papers.arxiv_2507_15324.writingDecayRate`,
  `Papers.arxiv_2507_15324.writingLyapunov_step_sub_le`,
  `Papers.arxiv_2507_15324.tendsto_writingStepMap_last`: discrete-time writing map and Lyapunov
  convergence.
- `Papers.arxiv_2507_15324.measuredPathMemductance`,
  `Papers.arxiv_2507_15324.writingSingleInput`,
  `Papers.arxiv_2507_15324.writing_memductance_firstLayer`,
  `Papers.arxiv_2507_15324.not_writing_firstLayer_div_activation_input`,
  `Papers.arxiv_2507_15324.not_writing_firstLayer_div_activation_input_arctan`,
  `Papers.arxiv_2507_15324.theorem_writing_algorithm`,
  `Papers.arxiv_2507_15324.theorem_writing_algorithm_while_spec`,
  `Papers.arxiv_2507_15324.corollary_writing_full`: single-memristor and full-network
  controllers.

## Source correspondence

- `Writing/controller.tex` (`\label{eqn: desired memductance matrices set}`,
  lines 1--95): realizable memductance set, Algorithm 3, Theorem 3, Algorithm 4, and Corollary 2.
- `Appendix/Proof_of_controller.tex` (`\label{Proof of algorithm}`, lines 1--137): class `K`
  comparison
  functions, Proposition 1, and Lyapunov proof of Theorem 3.

## Formalization notes

1. **First-layer (`ℓ = 1`) readout in Algorithm 3**: `Memristors/Problem.tex` (lines 13--15) and
   `Writing/controller.tex` (lines 35, 37--38, and 47--48) write the memductance update quotient
   uniformly as `J_bar_γ^ℓ(iT) / σ(J_bar_γ^{ℓ-1}(iT))` via
   `P_γ^{ℓ-1}(iT) = σ(J_bar_γ^{ℓ-1}(iT))`, and `Writing/controller.tex` (line 49) refers to
   `J_bar^ℓ(0)` where `P_γ^{ℓ-1}(0)` / `J_bar_γ^{ℓ-1}(0)` is meant. For hidden/output layers
   (`1 ≤ ℓ.val`), `hardwareVoltage_castSucc_eq_sigma_current` validates
   `P^{ℓ-1}_j = σ(J_bar^{ℓ-1}_j)`; for `ℓ.val = 0` (`ℓ = 1`), `P^0_j(iT)` is the input voltage
   directly (`writing_memductance_firstLayer`), whereas dividing by `σ(P^0_j(iT))` fails whenever
   `σ(x₀) ≠ x₀` (`not_writing_firstLayer_div_activation_input`,
   `not_writing_firstLayer_div_activation_input_arctan`).
2. **Realizability restriction `W_d^ℓ ∈ D^ℓ` vs. Problem 3**: `Memristors/Problem.tex` (lines
   61--67) states Problem 3 for arbitrary positive matrices `W_d^ℓ ∈ ℝ_{>0}^{n_ℓ × n_{ℓ-1}}`,
   whereas `Writing/controller.tex` (line 7) and `corollary_writing_full` restrict to `W_d^ℓ ∈ D^ℓ`
   (`realizableMemductanceSet`); positive targets outside `[W_min - ε, W_max + ε]` are infeasible
   (`ParallelSchedules.not_solvesWritingProblem_outside_realizable`).
-/

public section

namespace Papers.arxiv_2507_15324

open Filter MeasureTheory Set
open scoped Matrix NNReal Topology

/-! ### Section VI: Realizable Memductance Matrices -/

/-- Set of realizable positive memductance matrices `{X | (∀ i j, 0 < X i j) ∧ ∃ φ, X = W(φ)}`. -/
def realizableMemductanceSet (W : ℝ → ℝ) (m k : Type*) : Set (Matrix m k ℝ) :=
  {X | (∀ i j, 0 < X i j) ∧ ∃ φ : Matrix m k ℝ, X = memductanceMatrix W φ}

theorem realizableMemductanceSet_def (W : ℝ → ℝ) (m k : Type*) : realizableMemductanceSet W m k =
    {X | (∀ i j, 0 < X i j) ∧ ∃ φ : Matrix m k ℝ, X = memductanceMatrix W φ} := by rfl

@[simp] theorem mem_realizableMemductanceSet_iff {W : ℝ → ℝ} {m k : Type*} {X : Matrix m k ℝ} :
    X ∈ realizableMemductanceSet W m k ↔
      (∀ i j, 0 < X i j) ∧ ∃ φ : Matrix m k ℝ, X = memductanceMatrix W φ := by rfl

/-- Under strict monotonicity of `W`, every realizable memductance matrix has a unique flux `φ`. -/
theorem existsUnique_flux_of_mem_realizableMemductanceSet {W : ℝ → ℝ} {β W_min W_max : ℝ}
    (hW : IsBoundedMonotoneMemductance W β W_min W_max) {m k : Type*} {X : Matrix m k ℝ}
    (hX : X ∈ realizableMemductanceSet W m k) : ∃! φ : Matrix m k ℝ, X = memductanceMatrix W φ := by
  obtain ⟨_, φ, rfl⟩ := hX; exact ⟨φ, rfl, fun ψ hψ ↦ Matrix.ext fun i j ↦
    hW.strictMono.injective (by simpa using congrArg (fun M ↦ M i j) hψ.symm)⟩

/-! ### Appendix C: Class `K` Functions and Discrete-Time Partial Asymptotic Stability -/

section PartialLyapunov

/-- Comparison function predicate vanishing at `0` and strictly increasing on `[0, ∞)`. -/
def IsPaperClassK (h : ℝ → ℝ) : Prop := h 0 = 0 ∧ StrictMonoOn h (Ici 0)

theorem isPaperClassK_def (h : ℝ → ℝ) : IsPaperClassK h = (h 0 = 0 ∧ StrictMonoOn h (Ici 0)) := by
  rfl
@[simp] theorem isPaperClassK_iff {h : ℝ → ℝ} :
    IsPaperClassK h ↔ h 0 = 0 ∧ StrictMonoOn h (Ici 0) := by rfl

/-- Every continuous class `K` comparison function `ODE.IsClassK h` satisfies `IsPaperClassK h`. -/
theorem isPaperClassK_of_isClassK {h : ℝ → ℝ} (hh : ODE.IsClassK h) : IsPaperClassK h :=
  ⟨hh.map_zero, hh.strictMonoOn⟩

private lemma IsPaperClassK.pos {h : ℝ → ℝ} (hh : IsPaperClassK h) {r : ℝ} (hr : 0 < r) :
    0 < h r := hh.1 ▸ hh.2 (le_rfl : (0 : ℝ) ∈ Ici 0) hr.le hr
private lemma IsPaperClassK.nonneg {h : ℝ → ℝ} (hh : IsPaperClassK h) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ h r := hh.1 ▸ hh.2.monotoneOn (le_rfl : (0 : ℝ) ∈ Ici 0) hr hr
private lemma IsPaperClassK.lt_of_apply_lt {h : ℝ → ℝ} (hh : IsPaperClassK h) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hlt : h r₁ < h r₂) : r₁ < r₂ :=
  by_contra fun hge ↦ not_le_of_gt hlt (hh.2.monotoneOn hr₂ hr₁ (not_lt.mp hge))

variable {d : ℕ} {F : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
  {φ_hat : ℝ} {ξ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {θ γ : ℝ → ℝ}

/-- Discrete-time partial asymptotic stability with respect to `φ_d - φ_hat`: if continuous `ξ`
vanishes whenever `φ_d = φ_hat`, dominates `θ |φ_d - φ_hat|`, and decreases along `F` by at least
`γ |φ_d - φ_hat|`, then `F` is partially Lyapunov stable and `(F^[i] φ₀)_d → φ_hat` globally. -/
theorem prop_haddad_13_9 (hξ_cont : Continuous ξ) (hθ : IsPaperClassK θ) (hγ : IsPaperClassK γ)
    (hξ_zero : ∀ φ, φ.ofLp (Fin.last d) = φ_hat → ξ φ = 0)
    (hξ_lower : ∀ φ, θ |φ.ofLp (Fin.last d) - φ_hat| ≤ ξ φ)
    (hξ_dec : ∀ φ, ξ (F φ) - ξ φ ≤ -γ |φ.ofLp (Fin.last d) - φ_hat|) :
    (∀ φ_base, φ_base.ofLp (Fin.last d) = φ_hat → ∀ ε > 0, ∃ δ > 0,
      ∀ φ₀, dist φ₀ φ_base < δ → ∀ i : ℕ, |(F^[i] φ₀).ofLp (Fin.last d) - φ_hat| < ε) ∧
    (∀ φ₀, Tendsto (fun i : ℕ ↦ (F^[i] φ₀).ofLp (Fin.last d)) atTop (𝓝 φ_hat)) := by
  have hξ_nn : ∀ φ, 0 ≤ ξ φ := fun φ ↦ le_trans (hθ.nonneg (abs_nonneg _)) (hξ_lower φ)
  have hξ_step : ∀ φ, γ |φ.ofLp (Fin.last d) - φ_hat| ≤ ξ φ - ξ (F φ) := fun φ ↦ by
    linarith [hξ_dec φ]
  have hξ_anti : ∀ φ₀, Antitone (fun i : ℕ ↦ ξ (F^[i] φ₀)) := fun φ₀ ↦
    antitone_nat_of_succ_le fun i ↦ by
      rw [Function.iterate_succ_apply']
      linarith [hξ_step (F^[i] φ₀), hγ.nonneg (abs_nonneg ((F^[i] φ₀).ofLp (Fin.last d) - φ_hat))]
  refine ⟨fun φ_base hbase ε hε ↦ ?_, fun φ₀ ↦ ?_⟩
  · obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hξ_cont.continuousAt (θ ε) (hθ.pos hε)
    refine ⟨δ, hδ, fun φ₀ hdist i ↦ ?_⟩
    have hd := hball hdist; rw [hξ_zero φ_base hbase, Real.dist_eq, sub_zero] at hd
    exact hθ.lt_of_apply_lt (abs_nonneg _) hε.le (lt_of_le_of_lt
      (le_trans (hξ_lower _) (hξ_anti φ₀ (Nat.zero_le i))) (lt_of_le_of_lt (le_abs_self _) hd))
  · let v : ℕ → ℝ := fun i ↦ ξ (F^[i] φ₀)
    let e : ℕ → ℝ := fun i ↦ |(F^[i] φ₀).ofLp (Fin.last d) - φ_hat|
    have hv_lim := tendsto_atTop_ciInf (f := v) (hξ_anti φ₀)
      ⟨0, by rintro _ ⟨_, rfl⟩; exact hξ_nn _⟩
    have hdiff_lim : Tendsto (fun i ↦ v i - v (i + 1)) atTop (𝓝 0) := by
      simpa [sub_self] using hv_lim.sub (hv_lim.comp (tendsto_add_atTop_nat 1))
    have hγ_lim : Tendsto (fun i ↦ γ (e i)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff_lim
        (fun _ ↦ hγ.nonneg (abs_nonneg _)) fun i ↦ by
          dsimp only [v, e]; rw [Function.iterate_succ_apply']; exact hξ_step (F^[i] φ₀)
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hγ_lim (γ ε) (hγ.pos hε)
    refine ⟨N, fun i hi ↦ ?_⟩; have hd := hN i hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hγ.nonneg (abs_nonneg _))] at hd
    simpa [Real.dist_eq, e] using hγ.lt_of_apply_lt (abs_nonneg _) hε.le hd

/-- Specialization of `prop_haddad_13_9` to `ODE.IsClassK θ` and `ODE.IsClassK γ`. -/
theorem prop_haddad_13_9_classK (hξ_cont : Continuous ξ) (hθ : ODE.IsClassK θ) (hγ : ODE.IsClassK γ)
    (hξ_zero : ∀ φ, φ.ofLp (Fin.last d) = φ_hat → ξ φ = 0)
    (hξ_lower : ∀ φ, θ |φ.ofLp (Fin.last d) - φ_hat| ≤ ξ φ)
    (hξ_dec : ∀ φ, ξ (F φ) - ξ φ ≤ -γ |φ.ofLp (Fin.last d) - φ_hat|) :
    (∀ φ_base, φ_base.ofLp (Fin.last d) = φ_hat → ∀ ε > 0, ∃ δ > 0,
      ∀ φ₀, dist φ₀ φ_base < δ → ∀ i : ℕ, |(F^[i] φ₀).ofLp (Fin.last d) - φ_hat| < ε) ∧
    (∀ φ₀, Tendsto (fun i : ℕ ↦ (F^[i] φ₀).ofLp (Fin.last d)) atTop (𝓝 φ_hat)) :=
  prop_haddad_13_9 hξ_cont (isPaperClassK_of_isClassK hθ) (isPaperClassK_of_isClassK hγ)
    hξ_zero hξ_lower hξ_dec

end PartialLyapunov

/-! ### Appendix C: Sampled-Data Writing Map and Lyapunov Convergence Proof -/

section WritingLyapunov
variable {σ W : ℝ → ℝ} {η β W_min W_max : ℝ} {d : ℕ}

/-- Time-`T` sampled-data feedback map `F(φ) = Φ(φ, α (W_hat - W(φ_d)))` on the path ODE. -/
noncomputable def writingStepMap (hσ : IsActivationFunction σ η)
    (hW : IsBoundedMonotoneMemductance W β W_min W_max) {d : ℕ} (T α W_hat : ℝ)
    (φ : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin (d + 1)) :=
  pathConstantInputSolution hσ hW (α * (W_hat - W (φ.ofLp (Fin.last d)))) φ T
theorem writingStepMap_def (hσ : IsActivationFunction σ η)
    (hW : IsBoundedMonotoneMemductance W β W_min W_max) (T α W_hat : ℝ)
    (φ : EuclideanSpace ℝ (Fin (d + 1))) : writingStepMap hσ hW T α W_hat φ =
      pathConstantInputSolution hσ hW (α * (W_hat - W (φ.ofLp (Fin.last d)))) φ T := by rfl

private lemma pathConstantInputSolution_zero_input (hσ : IsActivationFunction σ η)
    (hW : IsBoundedMonotoneMemductance W β W_min W_max)
    (φ : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) : pathConstantInputSolution hσ hW 0 φ t = φ := by
  symm; refine eq_pathConstantInputSolution_of_hasDerivAt hσ hW (φ := fun _ ↦ φ) rfl (fun s ↦ ?_) t
  have hz : pathVectorField σ W φ 0 = 0 := by ext; simp [pathFieldComponent_zero_right hσ.map_zero]
  exact hz ▸ hasDerivAt_const s φ

/-- Every state `φ` with final coordinate `φ_hat` is a fixed point of `writingStepMap`. -/
theorem writingStepMap_eq_self (hσ : IsActivationFunction σ η)
    (hW : IsBoundedMonotoneMemductance W β W_min W_max) (T α φ_hat : ℝ)
    {φ : EuclideanSpace ℝ (Fin (d + 1))} (hφ : φ.ofLp (Fin.last d) = φ_hat) :
    writingStepMap hσ hW T α (W φ_hat) φ = φ := by
  rw [writingStepMap_def, hφ, sub_self, mul_zero, pathConstantInputSolution_zero_input]

/-- All forward iterates of `writingStepMap` keep the final coordinate at `φ_hat` once reached. -/
theorem writingStepMap_iterate_last_eq (hσ : IsActivationFunction σ η)
    (hW : IsBoundedMonotoneMemductance W β W_min W_max) (T α φ_hat : ℝ)
    {φ : EuclideanSpace ℝ (Fin (d + 1))} (hφ : φ.ofLp (Fin.last d) = φ_hat) (j : ℕ) :
    ((writingStepMap hσ hW T α (W φ_hat))^[j] φ).ofLp (Fin.last d) = φ_hat := by
  rw [Function.IsFixedPt.iterate (writingStepMap_eq_self hσ hW T α φ_hat hφ) j, hφ]

/-- Candidate partial Lyapunov function `ξ(φ) = (φ_d - φ_hat)^2` on the final path coordinate. -/
def writingLyapunov {d : ℕ} (φ_hat : ℝ) (φ : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  (φ.ofLp (Fin.last d) - φ_hat) ^ 2
theorem writingLyapunov_def (φ_hat : ℝ) (φ : EuclideanSpace ℝ (Fin (d + 1))) :
    writingLyapunov φ_hat φ = (φ.ofLp (Fin.last d) - φ_hat) ^ 2 := by rfl
@[simp] theorem writingLyapunov_apply (φ_hat : ℝ) (φ : EuclideanSpace ℝ (Fin (d + 1))) :
    writingLyapunov φ_hat φ = (φ.ofLp (Fin.last d) - φ_hat) ^ 2 := by rfl

/-- Continuity of the partial Lyapunov function `writingLyapunov φ_hat`. -/
theorem continuous_writingLyapunov (φ_hat : ℝ) : Continuous (writingLyapunov (d := d) φ_hat) :=
  (((EuclideanSpace.proj (𝕜 := ℝ) (Fin.last d)).continuous).sub continuous_const).pow 2

/-- Infimum modulus `ν(r) = inf {α |W(φ_hat) - W(x)| : |φ_hat - x| ≥ r}` for `r ≥ 0`. -/
noncomputable def writingModulus (W : ℝ → ℝ) (α φ_hat r : ℝ) : ℝ :=
  if 0 ≤ r then sInf ((fun x : ℝ ↦ α * |W φ_hat - W x|) '' {x : ℝ | r ≤ |φ_hat - x|}) else 0
theorem writingModulus_def (W : ℝ → ℝ) (α φ_hat r : ℝ) : writingModulus W α φ_hat r =
    if 0 ≤ r then sInf ((fun x : ℝ ↦ α * |W φ_hat - W x|) '' {x : ℝ | r ≤ |φ_hat - x|}) else 0 := by
  rfl

/-- Nonemptiness of the feasible set defining `writingModulus`. -/
theorem writingModulus_set_nonempty (α φ_hat r : ℝ) :
    ((fun x : ℝ ↦ α * |W φ_hat - W x|) '' {x : ℝ | r ≤ |φ_hat - x|}).Nonempty :=
  ⟨_, φ_hat - |r|, by change r ≤ |φ_hat - (φ_hat - |r|)|; simp [le_abs_self r], rfl⟩

/-- Lower-boundedness of the feasible set defining `writingModulus` when `0 ≤ α`. -/
theorem writingModulus_set_bddBelow {α : ℝ} (hα : 0 ≤ α) (φ_hat r : ℝ) :
    BddBelow ((fun x : ℝ ↦ α * |W φ_hat - W x|) '' {x : ℝ | r ≤ |φ_hat - x|}) :=
  ⟨0, by rintro _ ⟨_, _, rfl⟩; exact mul_nonneg hα (abs_nonneg _)⟩

/-- Closed-form minimum representation of `writingModulus` for `0 ≤ r` and `0 < α`. -/
theorem writingModulus_eq_min (hW : IsBoundedMonotoneMemductance W β W_min W_max)
    {α φ_hat r : ℝ} (hα : 0 < α) (hr : 0 ≤ r) :
    writingModulus W α φ_hat r = α * min (W (φ_hat + r) - W φ_hat) (W φ_hat - W (φ_hat - r)) := by
  rw [writingModulus_def, ite_eq_left_iff.mpr fun h ↦ absurd hr h]
  let S_r := (fun x : ℝ ↦ α * |W φ_hat - W x|) '' {x : ℝ | r ≤ |φ_hat - x|}
  have h1 : α * (W (φ_hat + r) - W φ_hat) ∈ S_r := ⟨φ_hat + r,
    by change r ≤ |φ_hat - (φ_hat + r)|; simp [abs_of_nonneg hr],
    by dsimp only; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hW.monotone (by linarith)))]⟩
  have h2 : α * (W φ_hat - W (φ_hat - r)) ∈ S_r := ⟨φ_hat - r,
    by change r ≤ |φ_hat - (φ_hat - r)|; simp [abs_of_nonneg hr],
    by dsimp only; rw [abs_of_nonneg (sub_nonneg.mpr (hW.monotone (by linarith)))]⟩
  have hmem : α * min (W (φ_hat + r) - W φ_hat) (W φ_hat - W (φ_hat - r)) ∈ S_r := by
    by_cases hle : W (φ_hat + r) - W φ_hat ≤ W φ_hat - W (φ_hat - r) <;>
      [simpa [min_eq_left hle] using h1; simpa [min_eq_right (le_of_not_ge hle)] using h2]
  refine le_antisymm (csInf_le (writingModulus_set_bddBelow hα.le φ_hat r) hmem)
    (le_csInf (writingModulus_set_nonempty α φ_hat r) ?_)
  rintro _ ⟨x, hx, rfl⟩; dsimp only; change r ≤ |φ_hat - x| at hx
  rcases le_abs.mp hx with hl | hr'
  · rw [abs_of_nonneg (sub_nonneg.mpr (hW.monotone (by linarith)))]
    exact mul_le_mul_of_nonneg_left
      (le_trans (min_le_right _ _) (sub_le_sub_left (hW.monotone (by linarith)) _)) hα.le
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hW.monotone (by linarith)))]
    exact mul_le_mul_of_nonneg_left
      (le_trans (min_le_left _ _) (sub_le_sub_right (hW.monotone (by linarith)) _)) hα.le

/-- For `0 < α` and bounded strictly monotone `W`, `writingModulus W α φ_hat` is in class `K`. -/
theorem isClassK_writingModulus (hW : IsBoundedMonotoneMemductance W β W_min W_max)
    {α : ℝ} (hα : 0 < α) (φ_hat : ℝ) : ODE.IsClassK (writingModulus W α φ_hat) := by
  have hg_cont : Continuous (fun r ↦ α * min (W (φ_hat + r) - W φ_hat) (W φ_hat - W (φ_hat - r))) :=
    continuous_const.mul (((hW.continuous.comp (continuous_const.add continuous_id)).sub
      continuous_const).min
      (continuous_const.sub (hW.continuous.comp (continuous_const.sub continuous_id))))
  refine ⟨hg_cont.continuousOn.congr fun r hr ↦ writingModulus_eq_min hW hα hr,
    by rw [writingModulus_eq_min hW hα le_rfl]; simp, fun r₁ hr₁ r₂ hr₂ hlt ↦ ?_⟩
  rw [writingModulus_eq_min hW hα hr₁, writingModulus_eq_min hW hα hr₂]
  exact mul_lt_mul_of_pos_left
    (lt_min (lt_of_le_of_lt (min_le_left _ _) (sub_lt_sub_right (hW.strictMono (by linarith)) _))
      (lt_of_le_of_lt (min_le_right _ _) (sub_lt_sub_left (hW.strictMono (by linarith)) _))) hα

/-- Pointwise lower bound `writingModulus W α φ_hat |φ_hat - x| ≤ α * |W φ_hat - W x|`. -/
theorem writingModulus_le_abs_sub {α : ℝ} (hα : 0 ≤ α) (φ_hat x : ℝ) :
    writingModulus W α φ_hat |φ_hat - x| ≤ α * |W φ_hat - W x| := by
  rw [writingModulus_def, ite_eq_left_iff.mpr fun h ↦ absurd (abs_nonneg _) h]
  exact csInf_le (writingModulus_set_bddBelow hα φ_hat |φ_hat - x|)
    ⟨x, (le_rfl : |φ_hat - x| ≤ |φ_hat - x|), rfl⟩

/-- Iterated lower-bound map `r ↦ σ(W_min * σ(… σ(W_min * r)))` across `m` path layers. -/
def writingRateAux (σ : ℝ → ℝ) (W_min : ℝ) : ℕ → ℝ → ℝ
  | 0, r => r
  | m + 1, r => σ (W_min * writingRateAux σ W_min m r)
@[simp] theorem writingRateAux_zero (σ : ℝ → ℝ) (W_min r : ℝ) : writingRateAux σ W_min 0 r = r := by
  rfl
@[simp] theorem writingRateAux_succ (σ : ℝ → ℝ) (W_min : ℝ) (m : ℕ) (r : ℝ) :
    writingRateAux σ W_min (m + 1) r = σ (W_min * writingRateAux σ W_min m r) := by rfl

/-- For any activation function `σ` and `0 < W_min`, `writingRateAux σ W_min m` is in class `K`. -/
theorem isClassK_writingRateAux (hσ : IsActivationFunction σ η) {W_min : ℝ} (hWmin : 0 < W_min) :
    ∀ m : ℕ, ODE.IsClassK (writingRateAux σ W_min m)
  | 0 => ODE.isClassK_id
  | m + 1 =>
    ODE.IsClassK.comp ⟨hσ.continuous.continuousOn, hσ.map_zero, fun _ _ _ _ ↦ (hσ.strictMono ·)⟩
      ((ODE.isClassK_mul_left hWmin).comp (isClassK_writingRateAux hσ hWmin m))

private lemma writingRateAux_monotone (hσ : IsActivationFunction σ η) {W_min : ℝ}
    (hWmin : 0 ≤ W_min) : ∀ m : ℕ, Monotone (writingRateAux σ W_min m)
  | 0 => monotone_id
  | m + 1 => fun _ _ hxy ↦
    hσ.monotone (mul_le_mul_of_nonneg_left (writingRateAux_monotone hσ hWmin m hxy) hWmin)

private lemma writingRateAux_le_abs_pathFieldComponent (hσ : IsActivationFunction σ η)
    (hW : IsBoundedMonotoneMemductance W β W_min W_max)
    (φ : EuclideanSpace ℝ (Fin (d + 1))) (u₀ : ℝ) (m : Fin (d + 1)) :
    writingRateAux σ W_min m.val |u₀| ≤ |pathFieldComponent σ W φ u₀ m| :=
  Fin.induction (by simp) (fun m' ih ↦ by
    rw [Fin.val_succ, writingRateAux_succ]
    exact le_trans (hσ.monotone (mul_le_mul_of_nonneg_left ih hW.wMin_pos.le))
      ((lemma_properties_of_fk hσ hW φ u₀).2.2 m')) m

/-- Squared decrease rate `(T * writingRateAux σ W_min d (writingModulus W α φ_hat r)) ^ 2`. -/
noncomputable def writingDecayRate (σ W : ℝ → ℝ) (W_min T α φ_hat : ℝ) (d : ℕ) (r : ℝ) : ℝ :=
  (T * writingRateAux σ W_min d (writingModulus W α φ_hat r)) ^ 2
theorem writingDecayRate_def (σ W : ℝ → ℝ) (W_min T α φ_hat : ℝ) (d : ℕ) (r : ℝ) :
    writingDecayRate σ W W_min T α φ_hat d r =
      (T * writingRateAux σ W_min d (writingModulus W α φ_hat r)) ^ 2 := by rfl

/-- When `0 < T` and `0 < α`, `writingDecayRate` belongs to `ODE.IsClassK`. -/
theorem isClassK_writingDecayRate (hσ : IsActivationFunction σ η)
    (hW : IsBoundedMonotoneMemductance W β W_min W_max) {T α : ℝ}
    (hT : 0 < T) (hα : 0 < α) (φ_hat : ℝ) (d : ℕ) :
    ODE.IsClassK (writingDecayRate σ W W_min T α φ_hat d) :=
  (ODE.isClassK_pow (by norm_num : (2 : ℕ) ≠ 0)).comp
    (((isClassK_writingRateAux hσ hW.wMin_pos d).comp
      (isClassK_writingModulus hW hα φ_hat)).const_mul hT)

private lemma nonneg_of_sign_nonneg {x : ℝ} (h : 0 ≤ Real.sign x) : 0 ≤ x := by
  by_contra hlt; rw [Real.sign_of_neg (not_le.mp hlt)] at h; norm_num at h
private lemma nonpos_of_sign_nonpos {x : ℝ} (h : Real.sign x ≤ 0) : x ≤ 0 := by
  by_contra hgt; rw [Real.sign_of_pos (not_le.mp hgt)] at h; norm_num at h

/-- One-step quadratic Lyapunov decrease inequality
`ξ(F(φ)) - ξ(φ) ≤ - writingDecayRate … |φ_d - φ_hat|` under `T * α ≤ 1 / (β * (η * W_max) ^ d)`. -/
theorem writingLyapunov_step_sub_le (hσ : IsActivationFunction σ η)
    (hW : IsBoundedMonotoneMemductance W β W_min W_max)
    {T α : ℝ} (hT : 0 < T) (hα : 0 < α) (hTα : T * α ≤ 1 / (β * (η * W_max) ^ d))
    (φ_hat : ℝ) (φ : EuclideanSpace ℝ (Fin (d + 1))) :
    writingLyapunov φ_hat (writingStepMap hσ hW T α (W φ_hat) φ) - writingLyapunov φ_hat φ ≤
      -writingDecayRate σ W W_min T α φ_hat d |φ.ofLp (Fin.last d) - φ_hat| := by
  let φ_d := φ.ofLp (Fin.last d); let u₀ := α * (W φ_hat - W φ_d)
  let ψ := pathConstantInputSolution hσ hW u₀ φ
  let F_d := (writingStepMap hσ hW T α (W φ_hat) φ).ofLp (Fin.last d)
  let g : ℝ → ℝ := fun s ↦ pathFieldComponent σ W (ψ s) u₀ (Fin.last d)
  have hψ_cont : Continuous ψ := continuous_iff_continuousAt.mpr fun s ↦
    (hasDerivAt_pathConstantInputSolution hσ hW u₀ φ s).continuousAt
  have hg_cont : Continuous g := ((EuclideanSpace.proj (𝕜 := ℝ) (Fin.last d)).continuous.comp
    ((lipschitzWith_pathVectorField_const hσ hW d u₀).continuous.comp hψ_cont)).congr
    fun s ↦ pathVectorField_ofLp σ W (ψ s) u₀ (Fin.last d)
  have hdiff_int : F_d - φ_d = ∫ s in (0 : ℝ)..T, g s := by
    have h := pathConstantInputSolution_ofLp_eq_add_integral hσ hW u₀ φ T (Fin.last d)
    dsimp only [F_d, writingStepMap, φ_d, u₀, ψ] at h ⊢; linarith
  have hsign_abs : |F_d - φ_d| = (∫ s in (0 : ℝ)..T, |g s|) ∧
      (F_d - φ_d) * (φ_d - φ_hat) = -|F_d - φ_d| * |φ_d - φ_hat| := by
    rcases le_total φ_d φ_hat with hle | hge
    · have hu₀_nn : 0 ≤ u₀ := mul_nonneg hα.le (sub_nonneg.mpr (hW.monotone hle))
      have hg_nn : ∀ s, 0 ≤ g s := fun s ↦ nonneg_of_sign_nonneg <| by
        rw [(lemma_properties_of_fk hσ hW (ψ s) u₀).1 (Fin.last d)]
        rcases eq_or_lt_of_le hu₀_nn with h0 | hp <;> [simp [← h0]; simp [Real.sign_of_pos hp]]
      have hFd_nn : 0 ≤ F_d - φ_d :=
        hdiff_int ▸ intervalIntegral.integral_nonneg (μ := volume) hT.le fun s _ ↦ hg_nn s
      refine ⟨by rw [abs_of_nonneg hFd_nn, hdiff_int]; exact
        intervalIntegral.integral_congr fun s _ ↦ (abs_of_nonneg (hg_nn s)).symm, ?_⟩
      rw [abs_of_nonneg hFd_nn, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
    · have hu₀_np : u₀ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hα.le (sub_nonpos.mpr (hW.monotone hge))
      have hg_np : ∀ s, g s ≤ 0 := fun s ↦ nonpos_of_sign_nonpos <| by
        rw [(lemma_properties_of_fk hσ hW (ψ s) u₀).1 (Fin.last d)]
        rcases lt_or_eq_of_le hu₀_np with hn | h0 <;> [simp [Real.sign_of_neg hn]; simp [h0]]
      have hFd_np : F_d - φ_d ≤ 0 := by
        have hnn := intervalIntegral.integral_nonneg (μ := volume) hT.le fun s _ ↦
          neg_nonneg.mpr (hg_np s)
        rw [intervalIntegral.integral_neg] at hnn; linarith [hdiff_int]
      refine ⟨by rw [abs_of_nonpos hFd_np, hdiff_int, ← intervalIntegral.integral_neg]; exact
        intervalIntegral.integral_congr fun s _ ↦ (abs_of_nonpos (hg_np s)).symm, ?_⟩
      rw [abs_of_nonpos hFd_np, abs_of_nonneg (sub_nonneg.mpr hge)]; ring
  have hupper : |F_d - φ_d| ≤ |φ_d - φ_hat| := by
    have hint_le := intervalIntegral.integral_mono_on hT.le
      (hg_cont.abs.intervalIntegrable (μ := volume) 0 T) (intervalIntegrable_const (μ := volume))
      fun s _ ↦ by simpa using (lemma_properties_of_fk hσ hW (ψ s) u₀).2.1 (Fin.last d)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← hsign_abs.1] at hint_le
    have hu₀_le : |u₀| ≤ α * (β * |φ_d - φ_hat|) := by
      rw [abs_mul, abs_of_pos hα, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (hW.abs_sub_le φ_d φ_hat) hα.le
    have h1 : (T * α) * (β * (η * W_max) ^ d) ≤ 1 := (le_div_iff₀
      (mul_pos hW.beta_pos (pow_pos (mul_pos hσ.eta_pos hW.wMax_pos) d))).mp
      (by simpa [one_div] using hTα)
    exact le_trans hint_le (le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu₀_le
      (pow_nonneg (mul_nonneg hσ.eta_pos.le hW.wMax_pos.le) d)) hT.le)
      (by nlinarith [mul_le_mul_of_nonneg_right h1 (abs_nonneg (φ_d - φ_hat))]))
  have hlower : writingDecayRate σ W W_min T α φ_hat d |φ_d - φ_hat| ≤ |F_d - φ_d| ^ 2 := by
    have hmod_le : writingModulus W α φ_hat |φ_d - φ_hat| ≤ |u₀| := by
      rw [abs_sub_comm φ_d φ_hat]
      simpa [u₀, abs_mul, abs_of_pos hα] using writingModulus_le_abs_sub (W := W) hα.le φ_hat φ_d
    have hint_ge := intervalIntegral.integral_mono_on hT.le (intervalIntegrable_const (μ := volume))
      (hg_cont.abs.intervalIntegrable (μ := volume) 0 T) fun s _ ↦
        le_trans (writingRateAux_monotone hσ hW.wMin_pos.le d hmod_le)
          (by simpa [g] using writingRateAux_le_abs_pathFieldComponent hσ hW (ψ s) u₀ (Fin.last d))
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← hsign_abs.1] at hint_ge
    rw [writingDecayRate_def]; exact pow_le_pow_left₀ (mul_nonneg hT.le
      ((isClassK_writingRateAux hσ hW.wMin_pos d).nonneg
        ((isClassK_writingModulus hW hα φ_hat).nonneg (abs_nonneg _)))) hint_ge 2
  rw [writingLyapunov_apply, writingLyapunov_apply]
  change (F_d - φ_hat) ^ 2 - (φ_d - φ_hat) ^ 2 ≤
    -writingDecayRate σ W W_min T α φ_hat d |φ_d - φ_hat|
  nlinarith [hsign_abs.2, sq_abs (F_d - φ_d), abs_nonneg (F_d - φ_d), hupper, hlower,
    show (F_d - φ_hat) ^ 2 - (φ_d - φ_hat) ^ 2 =
      (F_d - φ_d) ^ 2 + 2 * ((F_d - φ_d) * (φ_d - φ_hat)) by ring]

/-- Global partial convergence `(F^[i] φ₀)_d → φ_hat` under `T * α ≤ 1 / (β * (η * W_max) ^ d)`. -/
theorem tendsto_writingStepMap_last (hσ : IsActivationFunction σ η)
    (hW : IsBoundedMonotoneMemductance W β W_min W_max)
    {T α : ℝ} (hT : 0 < T) (hα : 0 < α) (hTα : T * α ≤ 1 / (β * (η * W_max) ^ d))
    (φ_hat : ℝ) (φ₀ : EuclideanSpace ℝ (Fin (d + 1))) :
    Tendsto (fun i : ℕ ↦ ((writingStepMap hσ hW T α (W φ_hat))^[i] φ₀).ofLp (Fin.last d))
      atTop (𝓝 φ_hat) :=
  (prop_haddad_13_9_classK (continuous_writingLyapunov φ_hat)
    (ODE.isClassK_pow (by norm_num : (2 : ℕ) ≠ 0)) (isClassK_writingDecayRate hσ hW hT hα φ_hat d)
    (fun _ hφ ↦ by simp [hφ]) (fun _ ↦ by simp [sq_abs])
    (writingLyapunov_step_sub_le hσ hW hT hα hTα φ_hat)).2 φ₀

end WritingLyapunov

/-! ### Section VI: Single-Memristor and Full-Network Controllers (Algorithms 3--4) -/

section Controllers

variable {L : ℕ} {n : Fin (L + 1) → ℕ} {σ W : ℝ → ℝ} {η β W_min W_max : ℝ}

private abbrev NetFlux (L : ℕ) (n : Fin (L + 1) → ℕ) :=
  ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ

/-- Constant external input voltage applying `c` at `γ.inputIndex` and `0` elsewhere. -/
def singlePathConstInput {ℓ : Fin L} {k : Fin (n ℓ.succ)} {j : Fin (n ℓ.castSucc)}
    (γ : MemristorPath n ℓ k j) (c : ℝ) : ℝ → Fin (n 0) → ℝ :=
  fun _ idx ↦ if idx = γ.inputIndex then c else 0

@[simp] theorem singlePathConstInput_apply {ℓ : Fin L} {k : Fin (n ℓ.succ)} {j : Fin (n ℓ.castSucc)}
    (γ : MemristorPath n ℓ k j) (c t : ℝ) (idx : Fin (n 0)) :
    singlePathConstInput γ c t idx = if idx = γ.inputIndex then c else 0 := by rfl

/-- Instantaneous memductance readout `J_bar^ℓ_k(t) / P^{ℓ-1}_j(t)` from circuit signals. -/
noncomputable def measuredPathMemductance (σ W : ℝ → ℝ)
    (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ)
    (S : ∀ κ : Fin L, ℝ → Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ)
    (u : ℝ → Fin (n 0) → ℝ) (ℓ : Fin L) (k : Fin (n ℓ.succ)) (j : Fin (n ℓ.castSucc)) (t : ℝ) : ℝ :=
  hardwareCurrent σ W φ₀ S u ℓ t k / hardwareVoltage σ W φ₀ S u ℓ.castSucc t j

theorem measuredPathMemductance_def (σ W : ℝ → ℝ)
    (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ)
    (S : ∀ κ : Fin L, ℝ → Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ)
    (u : ℝ → Fin (n 0) → ℝ) (ℓ : Fin L) (k : Fin (n ℓ.succ)) (j : Fin (n ℓ.castSucc)) (t : ℝ) :
    measuredPathMemductance σ W φ₀ S u ℓ k j t =
      hardwareCurrent σ W φ₀ S u ℓ t k / hardwareVoltage σ W φ₀ S u ℓ.castSucc t j := by rfl

/-- For `1 ≤ ℓ.val`, `P^{ℓ-1}_j(t)` equals `σ(J_bar^{ℓ-1}_j(t))` on the preceding layer current. -/
theorem hardwareVoltage_castSucc_eq_sigma_current (σ W : ℝ → ℝ)
    (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ)
    (S : ∀ κ : Fin L, ℝ → Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ)
    (u : ℝ → Fin (n 0) → ℝ) {ℓ : Fin L} (hℓ : 1 ≤ ℓ.val) (t : ℝ) (j : Fin (n ℓ.castSucc)) :
    let ℓ_prev : Fin L := ⟨ℓ.val - 1, by omega⟩
    have hcast : n ℓ.castSucc = n ℓ_prev.succ := by congr 1; ext; dsimp [ℓ_prev]; omega
    hardwareVoltage σ W φ₀ S u ℓ.castSucc t j =
      σ (hardwareCurrent σ W φ₀ S u ℓ_prev t (Fin.cast hcast j)) := by
  rcases ℓ with ⟨_ | v, isLt⟩
  · simp at hℓ
  · change hardwareVoltage σ W φ₀ S u (Fin.succ ⟨v, by omega⟩) t j =
      σ (hardwareCurrent σ W φ₀ S u ⟨v, by omega⟩ t j)
    rw [hardwareVoltage_succ, applyActivation_apply]

/-- When `S` follows path `γ` and `u t γ.inputIndex ≠ 0`, the denominator potential is nonzero and
`measuredPathMemductance` equals `W(φ^ℓ_{kj}(t))`. -/
theorem measuredPathMemductance_eq_memductance
    (hσ : IsActivationFunction σ η) (hW : IsBoundedMonotoneMemductance W β W_min W_max)
    {ℓ : Fin L} {k : Fin (n ℓ.succ)} {j : Fin (n ℓ.castSucc)} {γ : MemristorPath n ℓ k j}
    {S : ∀ κ : Fin L, ℝ → Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ}
    (hS : IsPathSwitchSchedule γ S)
    (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ)
    (u : ℝ → Fin (n 0) → ℝ) {t : ℝ} (hu : u t γ.inputIndex ≠ 0) :
    hardwareVoltage σ W φ₀ S u ℓ.castSucc t j ≠ 0 ∧
      measuredPathMemductance σ W φ₀ S u ℓ k j t = W (hardwareFlux σ W φ₀ S u ℓ t k j) := by
  let φ_γ := extractPathFlux γ (fun κ ↦ hardwareFlux σ W φ₀ S u κ t)
  have hv : hardwareVoltage σ W φ₀ S u ℓ.castSucc t j =
      pathFieldComponent σ W φ_γ (u t γ.inputIndex) ⟨ℓ.val, by omega⟩ :=
    (congrArg (hardwareVoltage σ W φ₀ S u ℓ.castSucc t) γ.penultimate_eq.symm).trans
      (hardwareOnPath_eq_pathFieldComponent hS σ W φ₀ u ⟨ℓ.val, by omega⟩ t).1
  have hsign := (lemma_properties_of_fk hσ hW φ_γ (u t γ.inputIndex)).1 ⟨ℓ.val, by omega⟩
  have hne : hardwareVoltage σ W φ₀ S u ℓ.castSucc t j ≠ 0 := fun hz ↦ hu <| by
    rw [hv] at hz; rw [hz, Real.sign_zero, eq_comm, Real.sign_eq_zero_iff] at hsign; exact hsign
  exact ⟨hne, by rw [measuredPathMemductance_def, hardwareCurrent_target_eq hS σ W φ₀ u t, ← hv,
    mul_div_cancel_right₀ _ hne]⟩

/-- Multi-step sampled-data input signal executing `m` sampling periods of length `T` along `γ`:
applies `x₀` on `[0, T]` and `α * (W_hat - measuredPathMemductance … (i * T))` on `(iT, (i+1)T]`. -/
noncomputable def writingSingleInput (σ W : ℝ → ℝ)
    (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ)
    {ℓ : Fin L} {k : Fin (n ℓ.succ)} {j : Fin (n ℓ.castSucc)}
    (γ : MemristorPath n ℓ k j) (α T W_hat x₀ : ℝ) : ℕ → ℝ → Fin (n 0) → ℝ
  | 0 => singlePathConstInput γ 0
  | 1 => singlePathConstInput γ x₀
  | r + 2 =>
    let u_prev := writingSingleInput σ W φ₀ γ α T W_hat x₀ (r + 1)
    concatSignal (((r + 1 : ℕ) : ℝ) * T) u_prev (singlePathConstInput γ (α *
      (W_hat - measuredPathMemductance σ W φ₀ (pathSwitchSchedule γ) u_prev ℓ k j
        (((r + 1 : ℕ) : ℝ) * T))))

@[simp]
theorem writingSingleInput_zero (σ W : ℝ → ℝ)
    (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ)
    {ℓ : Fin L} {k : Fin (n ℓ.succ)} {j : Fin (n ℓ.castSucc)}
    (γ : MemristorPath n ℓ k j) (α T W_hat x₀ : ℝ) :
    writingSingleInput σ W φ₀ γ α T W_hat x₀ 0 = singlePathConstInput γ 0 := by rfl

@[simp]
theorem writingSingleInput_one (σ W : ℝ → ℝ)
    (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ)
    {ℓ : Fin L} {k : Fin (n ℓ.succ)} {j : Fin (n ℓ.castSucc)}
    (γ : MemristorPath n ℓ k j) (α T W_hat x₀ : ℝ) :
    writingSingleInput σ W φ₀ γ α T W_hat x₀ 1 = singlePathConstInput γ x₀ := by rfl

theorem writingSingleInput_succ_succ (σ W : ℝ → ℝ)
    (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ)
    {ℓ : Fin L} {k : Fin (n ℓ.succ)} {j : Fin (n ℓ.castSucc)}
    (γ : MemristorPath n ℓ k j) (α T W_hat x₀ : ℝ) (r : ℕ) :
    writingSingleInput σ W φ₀ γ α T W_hat x₀ (r + 2) =
      concatSignal (((r + 1 : ℕ) : ℝ) * T) (writingSingleInput σ W φ₀ γ α T W_hat x₀ (r + 1))
        (singlePathConstInput γ (α * (W_hat - measuredPathMemductance σ W φ₀
          (pathSwitchSchedule γ) (writingSingleInput σ W φ₀ γ α T W_hat x₀ (r + 1)) ℓ k j
          (((r + 1 : ℕ) : ℝ) * T)))) := by rfl

/-- First-layer (`ℓ.val = 0`) readout identity in Algorithm 3: `J_bar^0_k(t) / u_{γ_0}(t) =
W(φ^0_{kj}(t))` directly without applying `σ` to a nonexistent `0`-th layer current. -/
theorem writing_memductance_firstLayer
    {ℓ : Fin L} (hℓ : ℓ.val = 0) {k : Fin (n ℓ.succ)} {j : Fin (n ℓ.castSucc)}
    (γ : MemristorPath n ℓ k j)
    {S : ∀ κ : Fin L, ℝ → Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ}
    (hS : IsPathSwitchSchedule γ S) (σ W : ℝ → ℝ)
    (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ)
    (u : ℝ → Fin (n 0) → ℝ) {t : ℝ} (hu : u t γ.inputIndex ≠ 0) :
    hardwareCurrent σ W φ₀ S u ℓ t k / u t γ.inputIndex =
      W (hardwareFlux σ W φ₀ S u ℓ t k j) := by
  rcases ℓ with ⟨v, hv⟩
  subst hℓ
  rw [hardwareCurrent_target_eq hS σ W φ₀ u t,
    show (⟨0, by omega⟩ : Fin 1) = 0 from rfl,
    pathFieldComponent_zero, mul_div_cancel_right₀ _ hu]

/-- Counterexample showing that dividing `J_bar^1(T)` by `σ(P^0(T))` in Algorithm 3 (`ℓ = 1`)
fails for `σ(x) = x / 2` (`IsActivationFunction σ (1 / 2)`) and `x₀ = 1` while
`measuredPathMemductance` recovers `W(φ^1_{00}(T))` exactly. -/
theorem not_writing_firstLayer_div_activation_input {W : ℝ → ℝ}
    (φ₀ : ∀ κ : Fin 1, Matrix (Fin ((fun _ : Fin 2 ↦ 1) κ.succ))
      (Fin ((fun _ : Fin 2 ↦ 1) κ.castSucc)) ℝ)
    (hW : W (φ₀ 0 0 0 + 1) ≠ 0) :
    let σ : ℝ → ℝ := fun x ↦ x / 2
    let γ : MemristorPath (fun _ : Fin 2 ↦ 1) 0 0 0 :=
      canonicalMemristorPath (fun _ ↦ Nat.zero_lt_one) 0 0 0
    let S := pathSwitchSchedule γ
    let u := singlePathConstInput γ 1
    IsActivationFunction σ (1 / 2) ∧
    measuredPathMemductance (n := fun _ : Fin 2 ↦ 1) σ W φ₀ S u 0 0 0 1 =
      W (hardwareFlux (n := fun _ : Fin 2 ↦ 1) σ W φ₀ S u 0 1 0 0) ∧
    hardwareCurrent (n := fun _ : Fin 2 ↦ 1) σ W φ₀ S u 0 1 0 /
      σ (hardwareVoltage (n := fun _ : Fin 2 ↦ 1) σ W φ₀ S u 0 1 0) ≠
      W (hardwareFlux (n := fun _ : Fin 2 ↦ 1) σ W φ₀ S u 0 1 0 0) := by
  intro σ γ S u
  have hσ : IsActivationFunction σ (1 / 2) :=
    isActivationFunction_iff.mpr ⟨contDiff_id.div_const 2, fun x ↦ by dsimp [σ]; ring,
      fun x y hxy ↦ by dsimp [σ]; linarith, by norm_num, fun x y ↦ by
        dsimp [σ]
        rw [show x / 2 - y / 2 = (1 / 2 : ℝ) * (x - y) by ring, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]⟩
  have hS := isPathSwitchSchedule_pathSwitchSchedule γ
  have hin : γ.inputIndex = (0 : Fin ((fun _ : Fin 2 ↦ 1) 0)) := Subsingleton.elim _ _
  have hv1_eq : γ.vertex 1 = (0 : Fin 1) := Subsingleton.elim _ _
  have hv0_eq : γ.vertex 0 = (0 : Fin 1) := Subsingleton.elim _ _
  have hfl : hardwareFlux (n := fun _ : Fin 2 ↦ 1) σ W φ₀ S u 0 1 0 0 = φ₀ 0 0 0 + 1 := by
    rw [hardwareFlux_apply]
    have hint : (∫ r in (0 : ℝ)..1, S 0 r 0 0 *
        hardwareVoltage (n := fun _ : Fin 2 ↦ 1) σ W φ₀ S u (0 : Fin 1).castSucc r 0) =
        ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      have h1 : S 0 r 0 0 = 1 := by
        have h := hS.onPath_eq_one le_rfl r
        simpa [S, hv1_eq, hv0_eq] using h
      have h2 : hardwareVoltage (n := fun _ : Fin 2 ↦ 1) σ W φ₀ S u
          (0 : Fin 1).castSucc r 0 = 1 := by
        change hardwareVoltage (n := fun _ : Fin 2 ↦ 1) σ W φ₀ S u 0 r 0 = 1
        rw [hardwareVoltage_zero]
        simp [u, ← hin]
      rw [h1, h2, mul_one]
    rw [hint, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  have hv : hardwareVoltage (n := fun _ : Fin 2 ↦ 1) σ W φ₀ S u 0 1 0 = 1 := by
    rw [hardwareVoltage_zero]; simp [u, ← hin]
  have hu1 : u 1 γ.inputIndex = 1 := by simp [u]
  have hcur : hardwareCurrent (n := fun _ : Fin 2 ↦ 1) σ W φ₀ S u 0 1 0 =
      W (hardwareFlux (n := fun _ : Fin 2 ↦ 1) σ W φ₀ S u 0 1 0 0) := by
    have hfirst := writing_memductance_firstLayer (n := fun _ : Fin 2 ↦ 1) rfl γ hS σ W φ₀ u
      (t := 1) (by rw [hu1]; exact one_ne_zero)
    rwa [hu1, div_one] at hfirst
  refine ⟨hσ, by rw [measuredPathMemductance_def, show (0 : Fin 1).castSucc = 0 from rfl, hcur,
    hv, div_one], fun hdiv ↦ ?_⟩
  rw [hcur, hv, hfl] at hdiv
  have hσ1 : σ 1 = 1 / 2 := rfl
  rw [hσ1, div_eq_iff (by norm_num : (1 / 2 : ℝ) ≠ 0)] at hdiv
  exact hW (by linarith)

/-- Concrete zero-hypothesis witness for `not_writing_firstLayer_div_activation_input` using
`W(φ) = 2 + arctan(φ)` and `φ₀ = 0`. -/
theorem not_writing_firstLayer_div_activation_input_arctan :
    let σ : ℝ → ℝ := fun x ↦ x / 2
    let W : ℝ → ℝ := fun φ ↦ 2 + Real.arctan φ
    let φ₀ : ∀ κ : Fin 1, Matrix (Fin ((fun _ : Fin 2 ↦ 1) κ.succ))
      (Fin ((fun _ : Fin 2 ↦ 1) κ.castSucc)) ℝ := fun _ _ _ ↦ 0
    let γ : MemristorPath (fun _ : Fin 2 ↦ 1) 0 0 0 :=
      canonicalMemristorPath (fun _ ↦ Nat.zero_lt_one) 0 0 0
    let S := pathSwitchSchedule γ
    let u := singlePathConstInput γ 1
    IsActivationFunction σ (1 / 2) ∧
    measuredPathMemductance (n := fun _ : Fin 2 ↦ 1) σ W φ₀ S u 0 0 0 1 =
      W (hardwareFlux (n := fun _ : Fin 2 ↦ 1) σ W φ₀ S u 0 1 0 0) ∧
    hardwareCurrent (n := fun _ : Fin 2 ↦ 1) σ W φ₀ S u 0 1 0 /
      σ (hardwareVoltage (n := fun _ : Fin 2 ↦ 1) σ W φ₀ S u 0 1 0) ≠
      W (hardwareFlux (n := fun _ : Fin 2 ↦ 1) σ W φ₀ S u 0 1 0 0) :=
  not_writing_firstLayer_div_activation_input (W := fun φ ↦ 2 + Real.arctan φ) (fun _ _ _ ↦ 0)
    (by rw [zero_add]; exact ne_of_gt (by linarith [Real.arctan_pos.mpr zero_lt_one]))

theorem isLocallyBoundedMeasurable_writingSingleInput (σ W : ℝ → ℝ)
    (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ)
    {ℓ : Fin L} {k : Fin (n ℓ.succ)} {j : Fin (n ℓ.castSucc)}
    (γ : MemristorPath n ℓ k j) (α T W_hat x₀ : ℝ) : ∀ (m : ℕ) (idx : Fin (n 0)),
      IsLocallyBoundedMeasurable (fun t ↦ writingSingleInput σ W φ₀ γ α T W_hat x₀ m t idx)
  | 0, _ | 1, _ => isLocallyBoundedMeasurable_const _
  | r + 2, idx => isLocallyBoundedMeasurable_concatSignal_proj _ _ _ (fun v : Fin (n 0) → ℝ ↦ v idx)
      (isLocallyBoundedMeasurable_writingSingleInput σ W φ₀ γ α T W_hat x₀ (r + 1) idx)
      (isLocallyBoundedMeasurable_const _)

private lemma concatSignal_pathSwitchSchedule {ℓ : Fin L} {k : Fin (n ℓ.succ)}
    {j : Fin (n ℓ.castSucc)} (γ : MemristorPath n ℓ k j) (T₁ : ℝ) :
    (fun κ ↦ concatSignal T₁ (pathSwitchSchedule γ κ) (pathSwitchSchedule γ κ)) =
      pathSwitchSchedule γ := by
  ext κ t a b; by_cases ht : t ≤ T₁; · rw [concatSignal_of_le ht]
  rw [concatSignal_of_gt (not_le.mp ht)]; by_cases hκ : κ.val ≤ ℓ.val <;>
    [rw [pathSwitchSchedule_apply_of_le γ hκ, pathSwitchSchedule_apply_of_le γ hκ];
     rw [pathSwitchSchedule_of_gt γ (by omega), pathSwitchSchedule_of_gt γ (by omega)]]

private lemma writingSingleInput_tracks_writingStepMap (hσ : IsActivationFunction σ η)
    (hW : IsBoundedMonotoneMemductance W β W_min W_max) (φ₀ : NetFlux L n) {ℓ : Fin L}
    {k : Fin (n ℓ.succ)} {j : Fin (n ℓ.castSucc)} (γ : MemristorPath n ℓ k j) {α T : ℝ}
    (hα : 0 < α) (hT : 0 < T) (W_hat : ℝ) {x₀ : ℝ} (hx₀ : x₀ ≠ 0) :
    let S := pathSwitchSchedule γ
    let φ_init := pathConstantInputSolution hσ hW x₀ (extractPathFlux γ φ₀) T
    let F := writingStepMap hσ hW (d := ℓ.val) T α W_hat
    ∀ r : ℕ, (∀ q < r, W_hat ≠ W ((F^[q] φ_init).ofLp (Fin.last ℓ.val))) →
      let u := writingSingleInput σ W φ₀ γ α T W_hat x₀ (r + 1)
      extractPathFlux γ (fun κ ↦ hardwareFlux σ W φ₀ S u κ (((r + 1 : ℕ) : ℝ) * T)) =
        F^[r] φ_init ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ r + 1 → hardwareVoltage σ W φ₀ S u ℓ.castSucc ((i : ℝ) * T) j ≠ 0 ∧
        measuredPathMemductance σ W φ₀ S u ℓ k j ((i : ℝ) * T) =
          W (hardwareFlux σ W φ₀ S u ℓ ((i : ℝ) * T) k j)) := by
  intro S φ_init F r
  have hS : IsPathSwitchSchedule γ S := isPathSwitchSchedule_pathSwitchSchedule γ
  have hS_meas := isLocallyBoundedMeasurable_pathSwitchSchedule γ
  induction r with
  | zero =>
    intro _; refine ⟨?_, fun i hi1 hi0 ↦ ?_⟩
    · simpa [writingSingleInput] using extractPathFlux_hardwareFlux_eq_pathConstantInputSolution hσ
        hW hS hS_meas φ₀ (u := singlePathConstInput γ x₀)
        (fun _ ↦ isLocallyBoundedMeasurable_const _) (u₀ := x₀) (T := T) (fun _ _ ↦ by simp)
    · obtain rfl : i = 1 := by omega
      simpa [writingSingleInput] using
        measuredPathMemductance_eq_memductance hσ hW hS φ₀ _ (by simpa using hx₀)
  | succ r ih =>
    intro hne_all; obtain ⟨hfl_r, hmeas_all⟩ := ih fun q hq ↦ hne_all q (Nat.lt_succ_of_lt hq)
    let u_prev := writingSingleInput σ W φ₀ γ α T W_hat x₀ (r + 1); let t_s := ((r + 1 : ℕ) : ℝ) * T
    let c := α * (W_hat - measuredPathMemductance σ W φ₀ S u_prev ℓ k j t_s)
    let u_next := singlePathConstInput γ c
    let φ₁ : NetFlux L n := fun κ ↦ hardwareFlux σ W φ₀ S u_prev κ t_s
    have hScat : (fun κ ↦ concatSignal t_s (S κ) (S κ)) = S := concatSignal_pathSwitchSchedule γ t_s
    have hright := hardwareTrajectory_concatSignal_right hσ.continuous hW.continuous φ₀ hS_meas
      hS_meas (isLocallyBoundedMeasurable_writingSingleInput σ W φ₀ γ α T W_hat x₀ (r + 1))
      (u₂ := u_next) (fun _ ↦ isLocallyBoundedMeasurable_const _) (T₁ := t_s)
      (mul_nonneg (Nat.cast_nonneg (r + 1)) hT.le)
    have hc_eq : c = α * (W_hat - W ((F^[r] φ_init).ofLp (Fin.last ℓ.val))) := by
      have h1 := extractPathFlux_last γ φ₁
      rw [(rfl : (⟨ℓ.val, by omega⟩ : Fin (ℓ.val + 1)) = Fin.last ℓ.val), hfl_r] at h1
      exact congrArg (fun x ↦ α * (W_hat - x))
        ((hmeas_all (r + 1) (by omega) le_rfl).2.trans (congrArg W h1.symm))
    have hfl_step : extractPathFlux γ (fun κ ↦ hardwareFlux σ W φ₁ S u_next κ T) =
        F^[r + 1] φ_init := by
      rw [extractPathFlux_hardwareFlux_eq_pathConstantInputSolution hσ hW hS hS_meas φ₁
        (u := u_next) (fun _ ↦ isLocallyBoundedMeasurable_const _) (u₀ := c) (T := T)
        (fun _ _ ↦ by simp [u_next]), hfl_r, hc_eq, Function.iterate_succ_apply']; rfl
    have hmeas_step := measuredPathMemductance_eq_memductance hσ hW hS φ₁ u_next (t := T)
      (by simpa [u_next] using (hc_eq ▸ mul_ne_zero hα.ne'
        (sub_ne_zero.mpr (hne_all r (Nat.lt_succ_self r)))))
    have hu_def : writingSingleInput σ W φ₀ γ α T W_hat x₀ (r + 2) =
        concatSignal t_s u_prev u_next := rfl
    have hv_cat := hright.1 ℓ.castSucc T hT; have hcur_cat := (hright.2 ℓ).2 T hT
    rw [hScat, ← hu_def] at hv_cat hcur_cat
    have hfl_cat : ∀ κ : Fin L, hardwareFlux σ W φ₀ S
        (writingSingleInput σ W φ₀ γ α T W_hat x₀ (r + 2)) κ (t_s + T) =
        hardwareFlux σ W φ₁ S u_next κ T := fun κ ↦ by
      have h := (hright.2 κ).1 T hT.le; rw [hScat, ← hu_def] at h; exact h
    have ht_add : (((r + 1 + 1 : ℕ) : ℝ) * T) = t_s + T := by dsimp only [t_s]; push_cast; ring
    refine ⟨by rw [ht_add]; simpa [funext hfl_cat] using hfl_step, fun i hi1 hir2 ↦ ?_⟩
    rcases lt_or_eq_of_le hir2 with hlt | rfl
    · have hi_le : i ≤ r + 1 := Nat.lt_succ_iff.mp hlt
      have ht_mem : (i : ℝ) * T ∈ Icc 0 t_s := ⟨mul_nonneg (Nat.cast_nonneg i) hT.le,
        mul_le_mul_of_nonneg_right (by exact_mod_cast hi_le) hT.le⟩
      have hleft := hardwareTrajectory_concatSignal_left σ W φ₀ S S u_prev u_next (T₁ := t_s)
      have hv_l := hleft.1 ℓ.castSucc ((i : ℝ) * T) ht_mem
      have hfc_l := hleft.2 ℓ ((i : ℝ) * T) ht_mem; rw [hScat, ← hu_def] at hv_l hfc_l
      rw [measuredPathMemductance_def, congrArg (· j) hv_l, congrArg (· k) hfc_l.2, hfc_l.1,
        ← measuredPathMemductance_def]; exact hmeas_all i hi1 hi_le
    · rw [ht_add, measuredPathMemductance_def, congrArg (· k) hcur_cat, congrArg (· j) hv_cat,
        hfl_cat ℓ, ← measuredPathMemductance_def]; exact ⟨hmeas_step.1, hmeas_step.2⟩

/-- Finite-time convergence, well-defined current-readout division, and off-target memristor
invariance of the single-memristor sampled-data feedback controller on the hardware ANN. -/
theorem theorem_writing_algorithm
    (hσ : IsActivationFunction σ η) (hW : IsBoundedMonotoneMemductance W β W_min W_max)
    {ε : ℝ} (hε : 0 < ε) (ℓ : Fin L) (k : Fin (n ℓ.succ)) (j : Fin (n ℓ.castSucc))
    {W_d_ℓ : Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ}
    (hWd : W_d_ℓ ∈ realizableMemductanceSet W (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)))
    {α T : ℝ} (hα : 0 < α) (hT : 0 < T) (hTα : T * α ≤ 1 / (β * (η * W_max) ^ ℓ.val))
    (γ : MemristorPath n ℓ k j) {x₀ : ℝ} (hx₀ : x₀ ≠ 0)
    (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ) :
    ∃ m : ℕ, 1 ≤ m ∧
      let T_hat : ℝ := (m : ℝ) * T; let u := writingSingleInput σ W φ₀ γ α T (W_d_ℓ k j) x₀ m
      let S := pathSwitchSchedule γ
      0 ≤ T_hat ∧ |W_d_ℓ k j - W (hardwareFlux σ W φ₀ S u ℓ T_hat k j)| ≤ ε ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ m →
          hardwareVoltage σ W φ₀ S u ℓ.castSucc ((i : ℝ) * T) j ≠ 0 ∧
          hardwareCurrent σ W φ₀ S u ℓ ((i : ℝ) * T) k /
              hardwareVoltage σ W φ₀ S u ℓ.castSucc ((i : ℝ) * T) j =
            W (hardwareFlux σ W φ₀ S u ℓ ((i : ℝ) * T) k j)) ∧
        (∀ κ : Fin L, ℓ.val < κ.val → hardwareFlux σ W φ₀ S u κ T_hat = φ₀ κ) ∧
        (∀ (k' : Fin (n ℓ.succ)) (j' : Fin (n ℓ.castSucc)), (k', j') ≠ (k, j) →
          hardwareFlux σ W φ₀ S u ℓ T_hat k' j' = φ₀ ℓ k' j') := by
  classical
  obtain ⟨_, φ_d_ℓ, hφ_d⟩ := hWd; let φ_hat : ℝ := φ_d_ℓ k j
  have hW_hat : W_d_ℓ k j = W φ_hat := by simp [hφ_d, φ_hat]
  let φ_init := pathConstantInputSolution hσ hW x₀ (extractPathFlux γ φ₀) T
  let F := writingStepMap hσ hW (d := ℓ.val) T α (W_d_ℓ k j)
  have hF_lim : Tendsto (fun r : ℕ ↦ W ((F^[r] φ_init).ofLp (Fin.last ℓ.val)))
      atTop (𝓝 (W_d_ℓ k j)) := by
    rw [show F = writingStepMap hσ hW (d := ℓ.val) T α (W φ_hat) by simp [F, hW_hat], hW_hat]
    exact hW.continuous.continuousAt.tendsto.comp
      (tendsto_writingStepMap_last hσ hW hT hα hTα φ_hat φ_init)
  have hEx : ∃ r : ℕ, |W_d_ℓ k j - W ((F^[r] φ_init).ofLp (Fin.last ℓ.val))| ≤ ε := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hF_lim ε hε
    have hd := hN N le_rfl; rw [Real.dist_eq, abs_sub_comm] at hd; exact ⟨N, hd.le⟩
  let r₀ := Nat.find hEx; refine ⟨r₀ + 1, Nat.succ_le_succ (Nat.zero_le r₀), ?_⟩; dsimp only
  let T_hat : ℝ := ((r₀ + 1 : ℕ) : ℝ) * T; let S := pathSwitchSchedule γ
  let u := writingSingleInput σ W φ₀ γ α T (W_d_ℓ k j) x₀ (r₀ + 1)
  have hS : IsPathSwitchSchedule γ S := isPathSwitchSchedule_pathSwitchSchedule γ
  have htrack := writingSingleInput_tracks_writingStepMap hσ hW φ₀ γ hα hT (W_d_ℓ k j) hx₀ r₀
    fun q hq heq ↦ Nat.find_min hEx hq (by rw [heq, sub_self, abs_zero]; exact hε.le)
  have hlast_eq : hardwareFlux σ W φ₀ S u ℓ T_hat k j = (F^[r₀] φ_init).ofLp (Fin.last ℓ.val) := by
    have h1 := extractPathFlux_last γ (fun κ ↦ hardwareFlux σ W φ₀ S u κ T_hat)
    rw [(rfl : (⟨ℓ.val, by omega⟩ : Fin (ℓ.val + 1)) = Fin.last ℓ.val), htrack.1] at h1
    exact h1.symm
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hT.le, hlast_eq ▸ Nat.find_spec hEx, htrack.2,
    fun κ hκ ↦ hardwareFlux_downstream_eq_init hσ.map_zero hS W φ₀ u hκ T_hat, fun k' j' hne ↦
      hardwareFlux_offPath_eq_init hS σ W φ₀ u le_rfl T_hat
        (by rw [γ.last_eq, γ.penultimate_eq]; rintro ⟨rfl, rfl⟩; exact hne rfl)⟩

private lemma hardwareTrajectory_writingSingleInput_prefix (σ W : ℝ → ℝ) (φ₀ : NetFlux L n)
    {ℓ : Fin L} {k : Fin (n ℓ.succ)} {j : Fin (n ℓ.castSucc)} (γ : MemristorPath n ℓ k j)
    (α : ℝ) {T : ℝ} (hT : 0 ≤ T) (W_hat x₀ : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    ∀ d : ℕ, ∀ t ∈ Icc 0 ((i : ℝ) * T),
      let S := pathSwitchSchedule γ
      let u_i := writingSingleInput σ W φ₀ γ α T W_hat x₀ i
      let u_m := writingSingleInput σ W φ₀ γ α T W_hat x₀ (i + d)
      hardwareVoltage σ W φ₀ S u_m ℓ.castSucc t = hardwareVoltage σ W φ₀ S u_i ℓ.castSucc t ∧
      hardwareFlux σ W φ₀ S u_m ℓ t = hardwareFlux σ W φ₀ S u_i ℓ t ∧
      hardwareCurrent σ W φ₀ S u_m ℓ t = hardwareCurrent σ W φ₀ S u_i ℓ t := by
  intro d
  induction d with
  | zero => intro t _; exact ⟨rfl, rfl, rfl⟩
  | succ d ih =>
    intro t ht
    obtain ⟨hv, hf, hc⟩ := ih t ht
    let p := i + d - 1
    have hp1 : p + 1 = i + d := by omega
    have hp2 : p + 2 = i + (d + 1) := by omega
    let S := pathSwitchSchedule γ
    let u_prev := writingSingleInput σ W φ₀ γ α T W_hat x₀ (p + 1)
    let t_s : ℝ := ((p + 1 : ℕ) : ℝ) * T
    let u_next := singlePathConstInput γ (α *
      (W_hat - measuredPathMemductance σ W φ₀ S u_prev ℓ k j t_s))
    have ht_mem : t ∈ Icc 0 t_s := ⟨ht.1, le_trans ht.2
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : i ≤ p + 1)) hT)⟩
    have hleft := hardwareTrajectory_concatSignal_left σ W φ₀ S S u_prev u_next (T₁ := t_s)
    have hScat : (fun κ ↦ concatSignal t_s (S κ) (S κ)) = S := concatSignal_pathSwitchSchedule γ t_s
    have hu_eq : writingSingleInput σ W φ₀ γ α T W_hat x₀ (i + (d + 1)) =
        concatSignal t_s u_prev u_next := by
      rw [← hp2, writingSingleInput_succ_succ]
    have hv_l := hleft.1 ℓ.castSucc t ht_mem
    have hfc_l := hleft.2 ℓ t ht_mem
    rw [hScat, ← hu_eq] at hv_l hfc_l
    dsimp only [u_prev] at hv_l hfc_l
    rw [hp1] at hv_l hfc_l
    exact ⟨hv_l.trans hv, hfc_l.1.trans hf, hfc_l.2.trans hc⟩

/-- Exact `while`-loop termination invariant of Algorithm 3 (`Writing/controller.tex`, lines
36--41): there exists `m ≥ 1` such that every intermediate sample `1 ≤ i < m` strictly exceeds
`ε` (with nonzero denominator potential `P^{ℓ-1}_j(iT)`), the stopping sample `mT` satisfies both
the measured and actual error bounds `≤ ε`, and downstream and off-target fluxes are preserved. -/
theorem theorem_writing_algorithm_while_spec
    (hσ : IsActivationFunction σ η) (hW : IsBoundedMonotoneMemductance W β W_min W_max)
    {ε : ℝ} (hε : 0 < ε) (ℓ : Fin L) (k : Fin (n ℓ.succ)) (j : Fin (n ℓ.castSucc))
    {W_d_ℓ : Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ}
    (hWd : W_d_ℓ ∈ realizableMemductanceSet W (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)))
    {α T : ℝ} (hα : 0 < α) (hT : 0 < T) (hTα : T * α ≤ 1 / (β * (η * W_max) ^ ℓ.val))
    (γ : MemristorPath n ℓ k j) {x₀ : ℝ} (hx₀ : x₀ ≠ 0)
    (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ) :
    ∃ m : ℕ, 1 ≤ m ∧
      let T_hat : ℝ := (m : ℝ) * T
      let u := writingSingleInput σ W φ₀ γ α T (W_d_ℓ k j) x₀ m
      let S := pathSwitchSchedule γ
      0 ≤ T_hat ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ m →
          hardwareVoltage σ W φ₀ S u ℓ.castSucc ((i : ℝ) * T) j ≠ 0 ∧
          measuredPathMemductance σ W φ₀ S u ℓ k j ((i : ℝ) * T) =
            W (hardwareFlux σ W φ₀ S u ℓ ((i : ℝ) * T) k j)) ∧
        (∀ i : ℕ, 1 ≤ i → i < m →
          ε < |W_d_ℓ k j - measuredPathMemductance σ W φ₀ S u ℓ k j ((i : ℝ) * T)|) ∧
        |W_d_ℓ k j - measuredPathMemductance σ W φ₀ S u ℓ k j T_hat| ≤ ε ∧
        |W_d_ℓ k j - W (hardwareFlux σ W φ₀ S u ℓ T_hat k j)| ≤ ε ∧
        (∀ κ : Fin L, ℓ.val < κ.val → hardwareFlux σ W φ₀ S u κ T_hat = φ₀ κ) ∧
        (∀ (k' : Fin (n ℓ.succ)) (j' : Fin (n ℓ.castSucc)), (k', j') ≠ (k, j) →
          hardwareFlux σ W φ₀ S u ℓ T_hat k' j' = φ₀ ℓ k' j') := by
  classical
  obtain ⟨_, φ_d_ℓ, hφ_d⟩ := hWd; let φ_hat : ℝ := φ_d_ℓ k j
  have hW_hat : W_d_ℓ k j = W φ_hat := by simp [hφ_d, φ_hat]
  let φ_init := pathConstantInputSolution hσ hW x₀ (extractPathFlux γ φ₀) T
  let F := writingStepMap hσ hW (d := ℓ.val) T α (W_d_ℓ k j)
  have hF_lim : Tendsto (fun r : ℕ ↦ W ((F^[r] φ_init).ofLp (Fin.last ℓ.val)))
      atTop (𝓝 (W_d_ℓ k j)) := by
    rw [show F = writingStepMap hσ hW (d := ℓ.val) T α (W φ_hat) by simp [F, hW_hat], hW_hat]
    exact hW.continuous.continuousAt.tendsto.comp
      (tendsto_writingStepMap_last hσ hW hT hα hTα φ_hat φ_init)
  have hEx : ∃ r : ℕ, |W_d_ℓ k j - W ((F^[r] φ_init).ofLp (Fin.last ℓ.val))| ≤ ε := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hF_lim ε hε
    have hd := hN N le_rfl; rw [Real.dist_eq, abs_sub_comm] at hd; exact ⟨N, hd.le⟩
  let r₀ := Nat.find hEx
  refine ⟨r₀ + 1, Nat.succ_le_succ (Nat.zero_le r₀), ?_⟩
  dsimp only
  let T_hat : ℝ := ((r₀ + 1 : ℕ) : ℝ) * T
  let S := pathSwitchSchedule γ
  let u := writingSingleInput σ W φ₀ γ α T (W_d_ℓ k j) x₀ (r₀ + 1)
  have hS : IsPathSwitchSchedule γ S := isPathSwitchSchedule_pathSwitchSchedule γ
  have hne_all : ∀ q < r₀, W_d_ℓ k j ≠ W ((F^[q] φ_init).ofLp (Fin.last ℓ.val)) :=
    fun q hq heq ↦ Nat.find_min hEx hq (by rw [heq, sub_self, abs_zero]; exact hε.le)
  have htrack := writingSingleInput_tracks_writingStepMap hσ hW φ₀ γ hα hT (W_d_ℓ k j) hx₀
    r₀ hne_all
  have hlast_eq : hardwareFlux σ W φ₀ S u ℓ T_hat k j = (F^[r₀] φ_init).ofLp (Fin.last ℓ.val) := by
    have h1 := extractPathFlux_last γ (fun κ ↦ hardwareFlux σ W φ₀ S u κ T_hat)
    rw [(rfl : (⟨ℓ.val, by omega⟩ : Fin (ℓ.val + 1)) = Fin.last ℓ.val), htrack.1] at h1
    exact h1.symm
  have hstop_flux : |W_d_ℓ k j - W (hardwareFlux σ W φ₀ S u ℓ T_hat k j)| ≤ ε :=
    hlast_eq ▸ Nat.find_spec hEx
  have hstop_meas : measuredPathMemductance σ W φ₀ S u ℓ k j T_hat =
      W (hardwareFlux σ W φ₀ S u ℓ T_hat k j) :=
    (htrack.2 (r₀ + 1) (Nat.succ_le_succ (Nat.zero_le r₀)) le_rfl).2
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hT.le, htrack.2, ?_, hstop_meas ▸ hstop_flux, hstop_flux,
    fun κ hκ ↦ hardwareFlux_downstream_eq_init hσ.map_zero hS W φ₀ u hκ T_hat, fun k' j' hne ↦
      hardwareFlux_offPath_eq_init hS σ W φ₀ u le_rfl T_hat
        (by rw [γ.last_eq, γ.penultimate_eq]; rintro ⟨rfl, rfl⟩; exact hne rfl)⟩
  intro i hi1 him
  have hi_le : i ≤ r₀ + 1 := him.le
  let q := i - 1
  have hqi : q + 1 = i := Nat.sub_add_cancel hi1
  have hqr : q < r₀ := by omega
  have htrack_i := writingSingleInput_tracks_writingStepMap hσ hW φ₀ γ hα hT (W_d_ℓ k j) hx₀ q
    fun p hp ↦ hne_all p (lt_trans hp hqr)
  have ht_mem : (i : ℝ) * T ∈ Icc 0 ((i : ℝ) * T) :=
    ⟨mul_nonneg (Nat.cast_nonneg i) hT.le, le_rfl⟩
  have hpref := hardwareTrajectory_writingSingleInput_prefix σ W φ₀ γ α hT.le (W_d_ℓ k j) x₀ hi1
    (r₀ + 1 - i) ((i : ℝ) * T) ht_mem
  have him_eq : i + (r₀ + 1 - i) = r₀ + 1 := by omega
  rw [him_eq] at hpref
  have hflux_i : hardwareFlux σ W φ₀ S u ℓ ((i : ℝ) * T) k j =
      (F^[q] φ_init).ofLp (Fin.last ℓ.val) := by
    have hfl_eq := congrArg (fun M ↦ M k j) hpref.2.1
    change hardwareFlux σ W φ₀ S u ℓ ((i : ℝ) * T) k j =
      hardwareFlux σ W φ₀ S (writingSingleInput σ W φ₀ γ α T (W_d_ℓ k j) x₀ i) ℓ
        ((i : ℝ) * T) k j at hfl_eq
    have h1 := extractPathFlux_last γ (fun κ ↦ hardwareFlux σ W φ₀ S
      (writingSingleInput σ W φ₀ γ α T (W_d_ℓ k j) x₀ (q + 1)) κ (((q + 1 : ℕ) : ℝ) * T))
    rw [htrack_i.1] at h1
    rw [hfl_eq, ← hqi, ← h1]
    rfl
  have hmeas_i := (htrack.2 i hi1 hi_le).2
  rw [hmeas_i, hflux_i]
  exact lt_of_not_ge (Nat.find_min hEx hqr)

private lemma exists_layer_writing (hσ : IsActivationFunction σ η)
    (hW : IsBoundedMonotoneMemductance W β W_min W_max) (hn : ∀ κ : Fin (L + 1), 0 < n κ)
    {ε : ℝ} (hε : 0 < ε) (ℓ : Fin L) {W_d_ℓ : Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ}
    (hWd : W_d_ℓ ∈ realizableMemductanceSet W (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)))
    {α_ℓ T_ℓ : ℝ} (hα : 0 < α_ℓ) (hT : 0 < T_ℓ) (hTα : T_ℓ * α_ℓ ≤ 1 / (β * (η * W_max) ^ ℓ.val))
    (s : Finset (Fin (n ℓ.succ) × Fin (n ℓ.castSucc))) (φ₀ : NetFlux L n) :
    ∃ (dur : Fin (n ℓ.succ) × Fin (n ℓ.castSucc) → ℝ) (c : AdmissibleSchedule L n),
      (∀ p, 0 ≤ dur p) ∧ c.T = ∑ p ∈ s, dur p ∧
      (∀ κ : Fin L, ℓ.val < κ.val → hardwareFlux σ W φ₀ c.S c.u κ c.T = φ₀ κ) ∧
      (∀ p ∉ s, hardwareFlux σ W φ₀ c.S c.u ℓ c.T p.1 p.2 = φ₀ ℓ p.1 p.2) ∧
      (∀ p ∈ s, |W_d_ℓ p.1 p.2 - W (hardwareFlux σ W φ₀ c.S c.u ℓ c.T p.1 p.2)| ≤ ε) := by
  classical
  induction s using Finset.induction_on generalizing φ₀ with
  | empty => exact ⟨fun _ ↦ 0, .idle, fun _ ↦ le_rfl, by simp,
      fun κ _ ↦ AdmissibleSchedule.flux_idle σ W φ₀ κ,
      fun _ _ ↦ by rw [AdmissibleSchedule.flux_idle], fun _ hp ↦ by simp at hp⟩
  | @insert p s hp_not_mem ih =>
    let γ := canonicalMemristorPath hn ℓ p.1 p.2
    obtain ⟨m, _, hTx_nn, hTx_err, _, hTx_down, hTx_off⟩ :=
      theorem_writing_algorithm hσ hW hε ℓ p.1 p.2 hWd hα hT hTα γ one_ne_zero φ₀
    let c₁ : AdmissibleSchedule L n := ⟨(m : ℝ) * T_ℓ,
      writingSingleInput σ W φ₀ γ α_ℓ T_ℓ (W_d_ℓ p.1 p.2) 1 m, pathSwitchSchedule γ, hTx_nn,
      isLocallyBoundedMeasurable_writingSingleInput σ W φ₀ γ α_ℓ T_ℓ (W_d_ℓ p.1 p.2) 1 m,
      isLocallyBoundedMeasurable_pathSwitchSchedule γ,
      (isPathSwitchSchedule_pathSwitchSchedule γ).isSwitchMatrix⟩
    obtain ⟨dur_s, c₂, hdur_nn, hc₂T, hdown₂, hoff₂, herr₂⟩ :=
      ih (fun κ ↦ hardwareFlux σ W φ₀ c₁.S c₁.u κ c₁.T)
    let dur := fun q ↦ if q = p then c₁.T else dur_s q
    have hsum : (∑ q ∈ insert p s, dur q) = c₁.T + c₂.T := by
      rw [Finset.sum_insert hp_not_mem, show dur p = c₁.T by simp [dur], hc₂T]
      exact congrArg (c₁.T + ·) (Finset.sum_congr rfl fun q hq ↦
        ite_eq_right_iff.mpr fun hqp ↦ absurd (hqp ▸ hq) hp_not_mem)
    refine ⟨dur, c₁.seq c₂, fun q ↦ ?_, by rw [AdmissibleSchedule.seq_T, hsum], fun κ hκ ↦ ?_,
      fun q hq ↦ ?_, fun q hq ↦ ?_⟩
    · by_cases hqp : q = p <;> [simpa [dur, hqp] using hTx_nn; simpa [dur, hqp] using hdur_nn q]
    · rw [c₁.flux_seq hσ.continuous hW.continuous φ₀ c₂ κ, hdown₂ κ hκ, hTx_down κ hκ]
    · rw [Finset.mem_insert, not_or] at hq
      rw [c₁.flux_seq hσ.continuous hW.continuous φ₀ c₂ ℓ, hoff₂ q hq.2,
        hTx_off q.1 q.2 (fun he ↦ hq.1 (by simpa using he))]
    · cases Finset.mem_insert.mp hq with
      | inl heq =>
        rw [heq, c₁.flux_seq hσ.continuous hW.continuous φ₀ c₂ ℓ, hoff₂ p hp_not_mem]
        exact hTx_err
      | inr hq_s => rw [c₁.flux_seq hσ.continuous hW.continuous φ₀ c₂ ℓ]; exact herr₂ q hq_s

private lemma exists_prefix_writing (hσ : IsActivationFunction σ η)
    (hW : IsBoundedMonotoneMemductance W β W_min W_max) (hn : ∀ κ : Fin (L + 1), 0 < n κ)
    {ε : ℝ} (hε : 0 < ε) {W_d : NetFlux L n} (hWd : ∀ ℓ, W_d ℓ ∈ realizableMemductanceSet W _ _)
    {α T : Fin L → ℝ}
    (hparams : ∀ ℓ : Fin L, 0 < α ℓ ∧ 0 < T ℓ ∧ T ℓ * α ℓ ≤ 1 / (β * (η * W_max) ^ ℓ.val)) :
    ∀ (m : ℕ) (_ : m ≤ L) (φ₀ : NetFlux L n), ∃ (T_hat : NetFlux L n) (c : AdmissibleSchedule L n),
      (∀ ℓ k j, 0 ≤ T_hat ℓ k j) ∧ c.T = (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin L ↦ ℓ.val < m),
        ∑ k : Fin (n ℓ.succ), ∑ j : Fin (n ℓ.castSucc), T_hat ℓ k j) ∧
      (∀ κ : Fin L, m ≤ κ.val → hardwareFlux σ W φ₀ c.S c.u κ c.T = φ₀ κ) ∧
      (∀ ℓ : Fin L, ℓ.val < m → ∀ k j,
        |W_d ℓ k j - W (hardwareFlux σ W φ₀ c.S c.u ℓ c.T k j)| ≤ ε) := by
  classical
  intro m; induction m with
  | zero => exact fun _ _ ↦ ⟨fun _ _ _ ↦ 0, .idle, fun _ _ _ ↦ le_rfl,
      by simp, fun κ _ ↦ AdmissibleSchedule.flux_idle σ W _ κ,
      fun _ hlt ↦ absurd hlt (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro hm φ₀; let ℓ₀ : Fin L := ⟨m, hm⟩
    obtain ⟨dur_m, c₁, hdur_m, hc₁T, hdown₁, _, herr₁⟩ := exists_layer_writing hσ hW hn hε ℓ₀
      (hWd ℓ₀) (hparams ℓ₀).1 (hparams ℓ₀).2.1 (hparams ℓ₀).2.2 Finset.univ φ₀
    obtain ⟨T_r, c₂, hTr_nn, hc₂T, hpres₂, herr₂⟩ :=
      ih (Nat.le_of_succ_le hm) (fun κ ↦ hardwareFlux σ W φ₀ c₁.S c₁.u κ c₁.T)
    let T_m : Matrix (Fin (n ℓ₀.succ)) (Fin (n ℓ₀.castSucc)) ℝ := Matrix.of fun k j ↦ dur_m (k, j)
    let T_hat : NetFlux L n := fun ℓ ↦ if h : ℓ = ℓ₀ then h ▸ T_m else T_r ℓ
    have hfilt : Finset.univ.filter (fun ℓ : Fin L ↦ ℓ.val < m + 1) =
        insert ℓ₀ (Finset.univ.filter (fun ℓ : Fin L ↦ ℓ.val < m)) := by
      ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun h ↦ (Nat.lt_succ_iff_lt_or_eq.mp h).symm.imp_left (Fin.ext ·),
        fun h ↦ h.elim (fun he ↦ he ▸ Nat.lt_succ_self m) Nat.lt_succ_of_lt⟩
    have hnot_mem : ℓ₀ ∉ Finset.univ.filter (fun ℓ : Fin L ↦ ℓ.val < m) := by simp [ℓ₀]
    have hsum : (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin L ↦ ℓ.val < m + 1),
        ∑ k, ∑ j, T_hat ℓ k j) = c₁.T + c₂.T := by
      rw [hfilt, Finset.sum_insert hnot_mem, show T_hat ℓ₀ = T_m by simp [T_hat], hc₁T,
        Fintype.sum_prod_type, hc₂T]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun ℓ hℓ ↦ by
        have hne : ℓ ≠ ℓ₀ := fun h ↦ hnot_mem (h ▸ hℓ); simp [T_hat, hne])
    refine ⟨T_hat, c₁.seq c₂, fun ℓ k j ↦ ?_, by rw [AdmissibleSchedule.seq_T, hsum],
      fun κ hκ ↦ ?_, fun ℓ hℓ k j ↦ ?_⟩
    · by_cases h : ℓ = ℓ₀
      · subst h; simpa [T_hat, T_m] using hdur_m (k, j)
      · simpa [T_hat, h] using hTr_nn ℓ k j
    · rw [c₁.flux_seq hσ.continuous hW.continuous φ₀ c₂ κ, hpres₂ κ (by omega), hdown₁ κ hκ]
    · rw [c₁.flux_seq hσ.continuous hW.continuous φ₀ c₂ ℓ]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hℓ with hlt | heq
      · exact herr₂ ℓ hlt k j
      · have hℓ₀ : ℓ = ℓ₀ := Fin.ext heq; subst hℓ₀
        rw [hpres₂ ℓ₀ le_rfl]; exact herr₁ (k, j) (Finset.mem_univ _)

/-- Layer-by-layer backward concatenation of single-memristor writing stages across all layers and
all crossbar entries solves the full-network Writing Problem within total finite horizon
`∑ ℓ, ∑ k, ∑ j, T_hat ℓ k j`. -/
theorem corollary_writing_full
    (hσ : IsActivationFunction σ η) (hW : IsBoundedMonotoneMemductance W β W_min W_max)
    (hn : ∀ κ : Fin (L + 1), 0 < n κ) {ε : ℝ} (hε : 0 < ε)
    {W_d : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ}
    (hWd : ∀ ℓ : Fin L, W_d ℓ ∈ realizableMemductanceSet W (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)))
    {α T : Fin L → ℝ}
    (hparams : ∀ ℓ : Fin L, 0 < α ℓ ∧ 0 < T ℓ ∧ T ℓ * α ℓ ≤ 1 / (β * (η * W_max) ^ ℓ.val))
    (φ₀ : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ) :
    ∃ (T_hat : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
      (P₀ : ℝ → Fin (n 0) → ℝ)
      (S : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ),
      (∀ (ℓ : Fin L) (k : Fin (n ℓ.succ)) (j : Fin (n ℓ.castSucc)), 0 ≤ T_hat ℓ k j) ∧
      SolvesWritingProblem σ W ε W_d φ₀
        (∑ ℓ : Fin L, ∑ k : Fin (n ℓ.succ), ∑ j : Fin (n ℓ.castSucc), T_hat ℓ k j) P₀ S := by
  obtain ⟨T_hat, c, hT_nn, hcT, _, herr⟩ :=
    exists_prefix_writing hσ hW hn hε hWd hparams L le_rfl φ₀
  rw [Finset.filter_true_of_mem fun ℓ _ ↦ ℓ.isLt] at hcT
  refine ⟨T_hat, c.u, c.S, hT_nn, ?_⟩; rw [solvesWritingProblem_def, ← hcT]
  exact ⟨c.hT, fun ℓ t _ ↦ c.hS_sw ℓ t, fun j ↦ c.u_intervalIntegrable j,
    fun ℓ a b ↦ c.flux_intervalIntegrable hσ.continuous hW.continuous φ₀ ℓ a b,
    fun ℓ k j ↦ herr ℓ ℓ.isLt k j⟩

end Controllers

end Papers.arxiv_2507_15324
