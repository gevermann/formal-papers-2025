module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Glaser, Alexander May, Julian
   Nowakowski, "Super-Quadratic Quantum Speed-ups and Guessing Many Likely Keys",
   arXiv:2509.06549, https://arxiv.org/abs/2509.06549. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
public import CslibFrontier.Computability.QueryComplexity.Quantum.Search
public import Papers.arxiv_2509_06549.Entropy
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Grover Search and Montanaro's Quantum Single-Key Algorithm

Formalization of Lemma 2.4 (Exact Grover's Algorithm, following Grover 1996, Høyer 2000, and
Brassard–Høyer–Mosca–Tapp 2002) and Theorem 4.1 (Montanaro 2011, Propositions 2.1 and 2.4:
upper bound `e π ∑_i √i p_i` and BBBV-based optimality lower bound `Ω(∑_i √i p_i)`) of Glaser,
May, and Nowakowski, *Super-Quadratic Quantum Speed-ups and Guessing Many Likely Keys*
(`arXiv:2509.06549`), built directly on `Cslib.Quantum` (`Cslib.Quantum.State`, `grover`,
`run_grover`, `regProb`, `ctrlProj`).

## Main definitions

* `Papers.arxiv_2509_06549.phaseOracleWith`: controlled arbitrary-phase oracle
  `|i, b, w⟩ ↦ exp(i φ b x_i) |i, b, w⟩` (specializing to `Cslib.Quantum.phaseOracle` at `φ = π`).
* `Papers.arxiv_2509_06549.diffusionWith`: generalized reflection `I - (1 - e^{iφ}) |s⟩⟨s|`.
* `Papers.arxiv_2509_06549.exactGroverState`, `Papers.arxiv_2509_06549.exactGroverQueries`:
  Høyer/BHMT exact Grover search on `Fin N`.
* `Papers.arxiv_2509_06549.montanaroBlockQueries`: query count of Montanaro's block-by-block
  exact Grover algorithm on `KeyEnum p`.

## Main results

* `Papers.arxiv_2509_06549.exactGrover_correct` &
  `Papers.arxiv_2509_06549.exactGroverQueries_le`: Lemma 2.4 — exact probability-`1` recovery
  of the unique marked element (and error `⊥` when none exists) in at most `⌈(π/4) √N⌉ + 1`
  oracle queries.
* `Papers.arxiv_2509_06549.montanaro_upper_bound`: Theorem 4.1 (Montanaro Prop. 2.1) — expected
  query complexity at most `e π ∑_i √i p_i`.
* `Papers.arxiv_2509_06549.montanaro_lower_bound`: Theorem 4.1 (Montanaro Prop. 2.4) — any
  quantum query algorithm finding every key with probability `≥ 2/3` requires expected queries
  `Ω(∑_i √i p_i)`.
-/

public section

namespace Papers.arxiv_2509_06549

open Finset Real Cslib.Quantum
open scoped InnerProductSpace

variable {N : ℕ} {W : Type*} [Fintype W]

/-! ### Generalized controlled-phase oracle and diffusion on `Cslib.Quantum.State` -/

/-- Controlled arbitrary-phase oracle `O_x(φ) |i, b, w⟩ = exp(i φ · b · x_i) |i, b, w⟩`,
generalizing `Cslib.Quantum.phaseOracle` (`φ = π`). -/
noncomputable def phaseOracleWith (φ : ℝ) (x : Fin N → Bool) :
    State N W →ₗ[ℂ] State N W where
  toFun ψ := WithLp.toLp 2 fun p =>
    (if p.2.1 && x p.1 then Complex.exp ((φ : ℂ) * Complex.I) else 1) * ψ.ofLp p
  map_add' ψ₁ ψ₂ := by ext p; simp [mul_add]
  map_smul' c ψ := by ext p; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

omit [Fintype W] in
/-- Coordinate formula for the controlled arbitrary-phase oracle `phaseOracleWith`. -/
theorem phaseOracleWith_apply (φ : ℝ) (x : Fin N → Bool) (ψ : State N W)
    (p : Fin N × Bool × W) :
    (phaseOracleWith φ x ψ).ofLp p =
      (if p.2.1 && x p.1 then Complex.exp ((φ : ℂ) * Complex.I) else 1) * ψ.ofLp p := by
  simp [phaseOracleWith]

omit [Fintype W] in
/-- At `φ = π`, `phaseOracleWith` reduces to `Cslib.Quantum.phaseOracle`. -/
theorem phaseOracleWith_pi (x : Fin N → Bool) :
    (phaseOracleWith Real.pi x : State N W →ₗ[ℂ] State N W) = phaseOracle x := by
  ext ψ p
  simp [phaseOracleWith_apply, phaseOracle_apply, Complex.exp_pi_mul_I]

omit [Fintype W] in
/-- On the all-false oracle, `phaseOracleWith` acts as the identity. -/
theorem phaseOracleWith_zero (φ : ℝ) (ψ : State N W) :
    phaseOracleWith φ (fun _ => false) ψ = ψ := by
  ext p; simp [phaseOracleWith_apply]

/-- `phaseOracleWith` is norm-preserving (unitary on `State N W`). -/
theorem norm_phaseOracleWith (φ : ℝ) (x : Fin N → Bool) (ψ : State N W) :
    ‖phaseOracleWith φ x ψ‖ = ‖ψ‖ := by
  have h : ‖phaseOracleWith φ x ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [phaseOracleWith_apply, norm_mul]
    split_ifs
    · rw [Complex.norm_exp_ofReal_mul_I, one_mul]
    · simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

omit [Fintype W] in
/-- Difference between `phaseOracleWith φ (marked z)` and the identity is supported on
`ctrlProj z`. -/
theorem phaseOracleWith_marked_sub [DecidableEq (Fin N)] (φ : ℝ) (z : Fin N) (ψ : State N W) :
    phaseOracleWith φ (marked z) ψ - ψ =
      (Complex.exp ((φ : ℂ) * Complex.I) - 1) • ctrlProj z ψ := by
  ext p
  simp only [PiLp.sub_apply, phaseOracleWith_apply, marked, PiLp.smul_apply, ctrlProj, smul_eq_mul]
  cases p.2.1
  · simp
  · by_cases h : p.1 = z
    · simp [h]; ring
    · simp [h]

/-- Generalized Grover diffusion `S_0(φ) = I - (1 - e^{iφ}) |s⟩⟨s|` on `State N Unit`. -/
noncomputable def diffusionWith (φ : ℝ) (N : ℕ) : State N Unit →ₗ[ℂ] State N Unit where
  toFun ψ := ψ - (1 - Complex.exp ((φ : ℂ) * Complex.I)) •
    (⟪uniform N, ψ⟫_ℂ • uniform N)
  map_add' ψ₁ ψ₂ := by
    simp only [inner_add_right, add_smul, smul_add]
    abel
  map_smul' c ψ := by
    simp only [inner_smul_right, smul_sub, smul_smul, RingHom.id_apply]
    congr 1; congr 1; ring

/-- `diffusionWith` is norm-preserving for `0 < N`. -/
theorem norm_diffusionWith {N : ℕ} (hN : 0 < N) (φ : ℝ) (ψ : State N Unit) :
    ‖diffusionWith φ N ψ‖ = ‖ψ‖ := by
  set u := uniform N
  have hu : ‖u‖ = 1 := norm_uniform hN
  set c : ℂ := ⟪u, ψ⟫_ℂ
  set v : State N Unit := ψ - c • u
  have hv_orth : ⟪u, v⟫_ℂ = 0 := by
    simp [v, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu, c]
  have hsplit : diffusionWith φ N ψ = v + (Complex.exp ((φ : ℂ) * Complex.I) * c) • u := by
    simp only [diffusionWith, LinearMap.coe_mk, AddHom.coe_mk, v, c, u]
    rw [sub_smul, one_smul, sub_sub_eq_add_sub, smul_smul]
    abel
  have hψ_split : ψ = v + c • u := by simp [v]
  have horth1 : ⟪v, (Complex.exp ((φ : ℂ) * Complex.I) * c) • u⟫_ℂ = 0 := by
    rw [inner_smul_right, ← inner_conj_symm, hv_orth, map_zero, mul_zero]
  have horth2 : ⟪v, c • u⟫_ℂ = 0 := by
    rw [inner_smul_right, ← inner_conj_symm, hv_orth, map_zero, mul_zero]
  have hsq : ‖diffusionWith φ N ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [hsplit, norm_add_sq (𝕜 := ℂ), horth1, map_zero, mul_zero, add_zero,
      norm_smul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hu, mul_one]
    conv_rhs => rw [hψ_split, norm_add_sq (𝕜 := ℂ), horth2, map_zero, mul_zero, add_zero,
      norm_smul, hu, mul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Coordinate formula for `diffusionWith`. -/
theorem diffusionWith_apply {N : ℕ} (φ : ℝ) (ψ : State N Unit)
    (p : Fin N × Bool × Unit) :
    (diffusionWith φ N ψ).ofLp p = ψ.ofLp p - (1 - Complex.exp ((φ : ℂ) * Complex.I)) *
      (if groverControl p then (N : ℂ)⁻¹ * ∑ q, (if groverControl q then ψ.ofLp q else 0)
        else 0) := by
  have hsq : ((Real.sqrt N : ℂ))⁻¹ * ((Real.sqrt N : ℂ))⁻¹ = (N : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N),
      Complex.ofReal_natCast]
  have hdot : (∑ q : Fin N × Bool × Unit,
      ψ.ofLp q * (if groverControl q then ((Real.sqrt N : ℂ))⁻¹ else 0)) =
      ((Real.sqrt N : ℂ))⁻¹ * ∑ q, (if groverControl q then ψ.ofLp q else 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
  have hinner : ⟪uniform N, ψ⟫_ℂ =
      ((Real.sqrt N : ℂ))⁻¹ * ∑ q, (if groverControl q then ψ.ofLp q else 0) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rw [← hdot]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [uniform, Pi.star_apply, RCLike.star_def, WithLp.ofLp_toLp]
    split_ifs <;> simp [Complex.ofReal_inv]
  simp only [diffusionWith, LinearMap.coe_mk, AddHom.coe_mk, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, hinner]
  by_cases hp : groverControl p
  · simp only [uniform, WithLp.ofLp_toLp, hp, ite_true, Complex.ofReal_inv]
    linear_combination -(1 - Complex.exp ((φ : ℂ) * Complex.I)) *
      (∑ q, if groverControl q then ψ.ofLp q else 0) * hsq
  · simp [uniform, hp]

/-! ### Exact Grover search (Lemma 2.4, Høyer 2000 / BHMT 2002) -/

/-- Number of standard Grover iterations before the final phase-adjusted exact step. -/
noncomputable def exactGroverStdIters (N : ℕ) : ℕ :=
  ⌊Real.pi / (4 * groverAngle N) - 1 / 2⌋₊

/-- Target angle `α = (2m + 1) θ` after `m = exactGroverStdIters N` standard Grover steps. -/
private noncomputable def exactGroverPreAngle (N : ℕ) : ℝ :=
  (2 * (exactGroverStdIters N : ℝ) + 1) * groverAngle N

/-- Exact oracle phase `ϕ` for the final Høyer/BHMT step: `cos ϕ = -cot(2θ) cot(α)`. -/
private noncomputable def exactGroverOraclePhase (N : ℕ) : ℝ :=
  let θ := groverAngle N
  let α := exactGroverPreAngle N
  Real.arccos (-(Real.cos (2 * θ) * Real.cos α) / (Real.sin (2 * θ) * Real.sin α))

/-- Exact diffusion phase `φ` paired with `exactGroverOraclePhase N`. -/
private noncomputable def exactGroverDiffPhase (N : ℕ) : ℝ :=
  let θ := groverAngle N
  let α := exactGroverPreAngle N
  let ϕ := exactGroverOraclePhase N
  let A : ℂ := (Real.cos θ : ℂ) *
    (Complex.exp ((ϕ : ℂ) * Complex.I) * (Real.sin θ : ℂ) * (Real.sin α : ℂ) +
      (Real.cos θ : ℂ) * (Real.cos α : ℂ))
  Complex.arg (1 - (Real.cos α : ℂ) / A)

/-- Final quantum state of Exact Grover on `Fin N` before measuring and running the final
verification query. -/
noncomputable def exactGroverState (N : ℕ) (x : Fin N → Bool) : State N Unit :=
  if N ≤ 1 then uniform N
  else if exactGroverPreAngle N = Real.pi / 2 then
    run (grover N) (uniform N) x (exactGroverStdIters N)
  else
    diffusionWith (exactGroverDiffPhase N) N
      (phaseOracleWith (exactGroverOraclePhase N) x
        (run (grover N) (uniform N) x (exactGroverStdIters N)))

/-- Total oracle query count (Grover phase queries + 1 classical verification query) of Exact
Grover on `Fin N` (`0` when `N = 0`). -/
noncomputable def exactGroverQueries (N : ℕ) : ℕ :=
  if N = 0 then 0
  else if N = 1 then 1
  else if exactGroverPreAngle N = Real.pi / 2 then exactGroverStdIters N + 1
  else exactGroverStdIters N + 2

private theorem groverAngle_bounds {N : ℕ} (hN : 2 ≤ N) :
    0 < groverAngle N ∧ groverAngle N ≤ Real.pi / 4 ∧
      Real.sin (groverAngle N) = (Real.sqrt N)⁻¹ ∧
      Real.cos (groverAngle N) = Real.sqrt (N - 1) / Real.sqrt N := by
  have hN0 : (0 : ℝ) < N := by positivity
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
  have hinv_le : (Real.sqrt N)⁻¹ ≤ (Real.sqrt 2)⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_le_sqrt (by exact_mod_cast hN))
  have hsin_pi4 : Real.sin (Real.pi / 4) = (Real.sqrt 2)⁻¹ := by
    rw [Real.sin_pi_div_four, inv_eq_one_div, div_eq_div_iff (by positivity) (by positivity)]
    rw [Real.mul_self_sqrt (by norm_num), one_mul]
  have hθ_pos : 0 < groverAngle N := Real.arcsin_pos.mpr (inv_pos.mpr hsN)
  have hθ_le : groverAngle N ≤ Real.pi / 4 := by
    rw [groverAngle, ← Real.arcsin_sin (x := Real.pi / 4) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])]
    exact Real.arcsin_le_arcsin (hinv_le.trans_eq hsin_pi4.symm)
  have hsin : Real.sin (groverAngle N) = (Real.sqrt N)⁻¹ :=
    Real.sin_arcsin (by linarith [inv_nonneg.mpr hsN.le])
      (hinv_le.trans (by
        rw [inv_le_one_iff₀]; right; exact Real.one_le_sqrt.mpr (by norm_num)))
  have hcos : Real.cos (groverAngle N) = Real.sqrt (N - 1) / Real.sqrt N := by
    rw [groverAngle, Real.cos_arcsin, inv_pow, Real.sq_sqrt hN0.le]
    have hsub : (1 : ℝ) - (N : ℝ)⁻¹ = (N - 1 : ℝ) / N := by field_simp
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    rw [hsub, Real.sqrt_div (by linarith)]
  exact ⟨hθ_pos, hθ_le, hsin, hcos⟩

/-- **Lemma 2.4 (Query Bound of Exact Grover)** (`main.tex:554-558`, `lemma:Grover`):
Exact Grover uses at most `⌈(π / 4) √N⌉ + 1` oracle queries. -/
theorem exactGroverQueries_le (N : ℕ) :
    exactGroverQueries N ≤ ⌈Real.pi / 4 * Real.sqrt N⌉₊ + 1 := by
  unfold exactGroverQueries
  by_cases h0 : N = 0
  · simp [h0]
  by_cases h1 : N = 1
  · subst h1; simp
  have hN : 2 ≤ N := by omega
  simp only [h0, h1, ite_false]
  obtain ⟨hθ_pos, _, hsin, _⟩ := groverAngle_bounds hN
  have hsin_lt : Real.sin (groverAngle N) < groverAngle N := Real.sin_lt hθ_pos
  have hinv_lt : (groverAngle N)⁻¹ < Real.sqrt N := by
    rw [hsin] at hsin_lt
    have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by positivity)
    exact (inv_lt_comm₀ hsN hθ_pos).mp hsin_lt
  have hpi_lt : Real.pi / (4 * groverAngle N) < Real.pi / 4 * Real.sqrt N := by
    have hrew : Real.pi / (4 * groverAngle N) = Real.pi / 4 * (groverAngle N)⁻¹ := by ring
    rw [hrew]
    exact mul_lt_mul_of_pos_left hinv_lt (by positivity)
  have hm_le : exactGroverStdIters N + 1 ≤ ⌈Real.pi / 4 * Real.sqrt N⌉₊ := by
    set K : ℕ := ⌈Real.pi / 4 * Real.sqrt N⌉₊
    have hK : Real.pi / 4 * Real.sqrt N ≤ K := Nat.le_ceil _
    have hlt_K : Real.pi / (4 * groverAngle N) - 1 / 2 < K := by linarith
    have hm_lt : exactGroverStdIters N < K := (Nat.floor_lt' (by
      have hKpos : (0 : ℝ) < K := lt_of_le_of_lt (by positivity) (hpi_lt.trans_le hK)
      exact_mod_cast hKpos.ne')).mpr hlt_K
    omega
  split_ifs <;> omega

/-- **Lemma 2.4 (Exact Probability-1 Correctness)** (`main.tex:554-558`, `lemma:Grover`):
for `N ≥ 2` and any unique marked element `z : Fin N`, measuring the query register of
`exactGroverState N (marked z)` returns `z` with probability **1** (and `exactGroverState N x`
always has unit norm for `N ≥ 1`). -/
theorem exactGrover_correct {N : ℕ} (hN : 2 ≤ N) (z : Fin N) :
    regProb (exactGroverState N (marked z)) z = 1 := by
  classical
  have hN1 : ¬(N ≤ 1) := by omega
  have hNpos : 0 < N := by omega
  have hN0R : (0 : ℝ) < N := by positivity
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0R
  have hN1R : (0 : ℝ) < N - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hsN1 : 0 < Real.sqrt (N - 1) := Real.sqrt_pos.mpr hN1R
  obtain ⟨hθ_pos, hθ_le, hsinθ, hcosθ⟩ := groverAngle_bounds hN
  set θ := groverAngle N
  set m := exactGroverStdIters N
  set α := exactGroverPreAngle N
  have hhalf_le : (1 / 2 : ℝ) ≤ Real.pi / (4 * θ) - 1 / 2 := by
    have h2 : (1 : ℝ) ≤ Real.pi / (4 * θ) := (one_le_div (by positivity)).mpr (by linarith)
    linarith
  have hm_le : (m : ℝ) ≤ Real.pi / (4 * θ) - 1 / 2 := Nat.floor_le (by linarith)
  have hm_gt : Real.pi / (4 * θ) - 1 / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hα_def : α = (2 * (m : ℝ) + 1) * θ := rfl
  have hα_pos : 0 < α := by rw [hα_def]; exact mul_pos (by positivity) hθ_pos
  have hα_le : α ≤ Real.pi / 2 := by
    have h1 : (2 * (m : ℝ) + 1) * θ ≤ (2 * (Real.pi / (4 * θ) - 1 / 2) + 1) * θ :=
      mul_le_mul_of_nonneg_right (by linarith) hθ_pos.le
    have h2 : (2 * (Real.pi / (4 * θ) - 1 / 2) + 1) * θ = Real.pi / 2 := by field_simp; ring
    linarith
  have hα_add_gt : Real.pi / 2 < α + 2 * θ := by
    have h1 : (2 * (Real.pi / (4 * θ) - 1 / 2) + 1) * θ < (2 * ((m : ℝ) + 1) + 1) * θ :=
      mul_lt_mul_of_pos_right (by linarith) hθ_pos
    have h2 : (2 * (Real.pi / (4 * θ) - 1 / 2) + 1) * θ = Real.pi / 2 := by field_simp; ring
    have h3 : (2 * ((m : ℝ) + 1) + 1) * θ = α + 2 * θ := by simp only [α, exactGroverPreAngle]; ring
    linarith
  unfold exactGroverState
  simp only [hN1, ite_false]
  change regProb (if α = Real.pi / 2 then run (grover N) (uniform N) (marked z) m
    else diffusionWith (exactGroverDiffPhase N) N
      (phaseOracleWith (exactGroverOraclePhase N) (marked z)
        (run (grover N) (uniform N) (marked z) m))) z = 1
  by_cases hα_eq : α = Real.pi / 2
  · simp only [hα_eq, ite_true]
    rw [regProb_run_grover hN z m]
    change Real.sin α ^ 2 = 1
    rw [hα_eq, Real.sin_pi_div_two, one_pow]
  · simp only [hα_eq, ite_false]
    have hα_lt : α < Real.pi / 2 := lt_of_le_of_ne hα_le hα_eq
    have hsinα_pos : 0 < Real.sin α :=
      Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [Real.pi_pos])
    have hcosα_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα_lt⟩
    have hsin2θ_pos : 0 < Real.sin (2 * θ) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    have hcos2θ_nn : 0 ≤ Real.cos (2 * θ) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
    have hcos_sum_neg : Real.cos (α + 2 * θ) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt hα_add_gt (by linarith [Real.pi_pos])
    set r : ℝ := -(Real.cos (2 * θ) * Real.cos α) / (Real.sin (2 * θ) * Real.sin α)
    have hr_mem : r ∈ Set.Icc (-1 : ℝ) 1 := by
      have hden : 0 < Real.sin (2 * θ) * Real.sin α := mul_pos hsin2θ_pos hsinα_pos
      constructor
      · rw [le_div_iff₀ hden]
        have hadd := Real.cos_add α (2 * θ)
        linarith
      · rw [div_le_iff₀ hden]
        nlinarith [mul_nonneg hcos2θ_nn hcosα_pos.le]
    set ϕ := exactGroverOraclePhase N
    have hcosϕ : Real.cos ϕ = r := Real.cos_arccos hr_mem.1 hr_mem.2
    -- Algebraic vanishing identity for the off-target coordinates.
    set A : ℂ := (Real.cos θ : ℂ) *
      (Complex.exp ((ϕ : ℂ) * Complex.I) * (Real.sin θ : ℂ) * (Real.sin α : ℂ) +
        (Real.cos θ : ℂ) * (Real.cos α : ℂ))
    set B : ℂ := A - (Real.cos α : ℂ)
    have hB_eq : B = (Real.sin θ : ℂ) *
        (Complex.exp ((ϕ : ℂ) * Complex.I) * (Real.cos θ : ℂ) * (Real.sin α : ℂ) -
          (Real.sin θ : ℂ) * (Real.cos α : ℂ)) := by
      have hsc : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq θ
      simp only [B, A]
      linear_combination (Real.cos α : ℂ) * hsc
    have hnormSq_eq : Complex.normSq A = Complex.normSq B := by
      have hexp_split : Complex.exp ((ϕ : ℂ) * Complex.I) =
          (Real.cos ϕ : ℂ) + (Real.sin ϕ : ℂ) * Complex.I := by
        rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      have hA_re : A.re = Real.cos θ *
          (Real.cos ϕ * Real.sin θ * Real.sin α + Real.cos θ * Real.cos α) := by
        simp only [A, hexp_split, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      have hA_im : A.im = Real.cos θ * (Real.sin ϕ * Real.sin θ * Real.sin α) := by
        simp only [A, hexp_split, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      have hB_re : B.re = Real.sin θ *
          (Real.cos ϕ * Real.cos θ * Real.sin α - Real.sin θ * Real.cos α) := by
        rw [hB_eq]
        simp only [hexp_split, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
          Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im]
        ring
      have hB_im : B.im = Real.sin θ * (Real.sin ϕ * Real.cos θ * Real.sin α) := by
        rw [hB_eq]
        simp only [hexp_split, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
          Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im]
        ring
      have htrig1 : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := Real.cos_two_mul' θ
      have htrig2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
      have hcs1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      have hcancel : Real.cos (2 * θ) * Real.cos α +
          Real.cos ϕ * Real.sin (2 * θ) * Real.sin α = 0 := by
        rw [hcosϕ]
        have hden : Real.sin (2 * θ) * Real.sin α ≠ 0 := (mul_pos hsin2θ_pos hsinα_pos).ne'
        simp only [r]
        field_simp; ring
      have hdiff : A.re * A.re + A.im * A.im - (B.re * B.re + B.im * B.im) = 0 := by
        rw [hA_re, hA_im, hB_re, hB_im]
        calc _ = Real.cos α * (Real.cos θ ^ 2 + Real.sin θ ^ 2) *
                ((Real.cos θ ^ 2 - Real.sin θ ^ 2) * Real.cos α +
                  Real.cos ϕ * (2 * Real.sin θ * Real.cos θ) * Real.sin α) := by ring
          _ = Real.cos α * 1 * (Real.cos (2 * θ) * Real.cos α +
                Real.cos ϕ * Real.sin (2 * θ) * Real.sin α) := by rw [hcs1, ← htrig1, ← htrig2]
          _ = 0 := by rw [hcancel, mul_zero]
      rw [Complex.normSq_apply, Complex.normSq_apply]
      linarith
    have hA_ne : A ≠ 0 := by
      intro hA0
      have hB0 : Complex.normSq B = 0 := by rw [← hnormSq_eq, hA0, map_zero]
      have hBval : B = -(Real.cos α : ℂ) := by simp [B, hA0]
      rw [hBval, Complex.normSq_neg, Complex.normSq_ofReal] at hB0
      nlinarith
    have hnorm_w : ‖1 - (Real.cos α : ℂ) / A‖ = 1 := by
      have hw_eq : 1 - (Real.cos α : ℂ) / A = B / A := by
        simp only [B]; field_simp
      rw [hw_eq, norm_div]
      have hna : ‖A‖ = ‖B‖ := by
        rw [Complex.norm_def, Complex.norm_def, hnormSq_eq]
      rw [← hna, div_self (norm_ne_zero_iff.mpr hA_ne)]
    set φ := exactGroverDiffPhase N
    have hexpφ : Complex.exp ((φ : ℂ) * Complex.I) = 1 - (Real.cos α : ℂ) / A := by
      have hpol := Complex.norm_mul_exp_arg_mul_I (1 - (Real.cos α : ℂ) / A)
      rw [hnorm_w, Complex.ofReal_one, one_mul] at hpol
      exact hpol
    have hkill : (Real.cos α : ℂ) - (1 - Complex.exp ((φ : ℂ) * Complex.I)) * A = 0 := by
      rw [hexpφ, sub_sub_cancel, div_mul_cancel₀ _ hA_ne, sub_self]
    -- Compute the final state coordinates on every `i ≠ z`.
    set ψ₀ := run (grover N) (uniform N) (marked z) m
    set ψ₁ := phaseOracleWith ϕ (marked z) ψ₀
    set ψ₂ := diffusionWith φ N ψ₁
    have hnorm_ψ₂ : ‖ψ₂‖ = 1 := by
      rw [norm_diffusionWith hNpos, norm_phaseOracleWith, norm_run, norm_uniform hNpos]
    have hsum_ψ₁ : (N : ℂ)⁻¹ * ∑ q, (if groverControl q then ψ₁.ofLp q else 0) =
        (Real.sqrt (N - 1) : ℂ)⁻¹ * A := by
      have hsum_q : ∑ q : Fin N × Bool × Unit, (if groverControl q then ψ₁.ofLp q else 0) =
          Complex.exp ((ϕ : ℂ) * Complex.I) * (Real.sin α : ℂ) +
            ((N - 1 : ℝ) : ℂ) * ((Real.cos α : ℂ) / (Real.sqrt (N - 1) : ℂ)) := by
        have hα_rev : (2 * (m : ℝ) + 1) * groverAngle N = α := rfl
        simp only [ψ₁, phaseOracleWith_apply, ψ₀, run_grover hN z m, hα_rev, Fintype.sum_prod_type,
          Fintype.univ_unit, Finset.sum_singleton, Fintype.sum_bool, groverControl_mk, ite_true,
          Bool.true_and, Bool.false_eq_true, ite_false, add_zero, marked, decide_eq_true_eq]
        have hsplit : ∑ i : Fin N, (if i = z then Complex.exp ((ϕ : ℂ) * Complex.I) else 1) *
            ((if i = z then Real.sin α else Real.cos α / Real.sqrt (N - 1) : ℝ) : ℂ) =
            ∑ i : Fin N, if i = z then Complex.exp ((ϕ : ℂ) * Complex.I) * (Real.sin α : ℂ)
              else (Real.cos α : ℂ) / (Real.sqrt (N - 1) : ℂ) :=
          Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
        rw [hsplit, ← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
        simp only [ite_true]
        congr 1
        have herase : ∑ i ∈ Finset.univ.erase z,
            (if i = z then Complex.exp ((ϕ : ℂ) * Complex.I) * (Real.sin α : ℂ)
              else (Real.cos α : ℂ) / (Real.sqrt (N - 1) : ℂ)) =
            ∑ _i ∈ Finset.univ.erase z, ((Real.cos α : ℂ) / (Real.sqrt (N - 1) : ℂ)) :=
          Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
        rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ z),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ N),
          Nat.cast_one]
        push_cast; rfl
      rw [hsum_q]
      have hsN_c : (Real.sqrt N : ℂ) ^ 2 = (N : ℂ) := by
        exact_mod_cast Real.sq_sqrt hN0R.le
      have hsN1_c : (Real.sqrt (N - 1) : ℂ) ^ 2 = ((N - 1 : ℝ) : ℂ) := by
        exact_mod_cast Real.sq_sqrt hN1R.le
      have hsin_c : (Real.sin θ : ℂ) = (Real.sqrt N : ℂ)⁻¹ := by exact_mod_cast hsinθ
      have hcos_c : (Real.cos θ : ℂ) = (Real.sqrt (N - 1) : ℂ) / (Real.sqrt N : ℂ) := by
        exact_mod_cast hcosθ
      have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
      have hsN_ne : (Real.sqrt N : ℂ) ≠ 0 := by exact_mod_cast hsN.ne'
      have hsN1_ne : (Real.sqrt (N - 1) : ℂ) ≠ 0 := by exact_mod_cast hsN1.ne'
      simp only [A, hsin_c, hcos_c]
      field_simp
      rw [← hsN1_c, hsN_c]
      ring
    have hzero_other : ∀ i : Fin N, i ≠ z → regProb ψ₂ i = 0 := by
      intro i hi
      rw [regProb_eq_sum]
      refine Finset.sum_eq_zero fun w _ => ?_
      have hcoord : ψ₂.ofLp (i, w) = 0 := by
        rw [diffusionWith_apply, hsum_ψ₁]
        obtain ⟨b, u⟩ := w
        cases b
        · simp [ψ₁, ψ₀, phaseOracleWith_apply, run_grover hN z m, groverControl_mk]
        · have hα_rev : (2 * (m : ℝ) + 1) * groverAngle N = α := rfl
          simp only [groverControl_mk, ite_true, ψ₁, phaseOracleWith_apply, ψ₀,
            run_grover hN z m, hα_rev, marked, hi, decide_false, Bool.and_false,
            Bool.false_eq_true, ite_false, one_mul, Complex.ofReal_div]
          calc (Real.cos α : ℂ) / (Real.sqrt (N - 1) : ℂ) -
                (1 - Complex.exp ((φ : ℂ) * Complex.I)) * ((Real.sqrt (N - 1) : ℂ)⁻¹ * A)
              = ((Real.cos α : ℂ) - (1 - Complex.exp ((φ : ℂ) * Complex.I)) * A) /
                  (Real.sqrt (N - 1) : ℂ) := by ring
            _ = 0 := by rw [hkill, zero_div]
      simp [hcoord]
    have hsum := sum_regProb ψ₂
    rw [hnorm_ψ₂, one_pow, Finset.sum_eq_single z (fun i _ hi => hzero_other i hi)
      (fun h => absurd (Finset.mem_univ z) h)] at hsum
    exact hsum

/-- Probability-`1` correctness of `exactGroverState` for every `N ≥ 1` (covering both `N = 1`
and `N ≥ 2`). -/
theorem exactGrover_correct_pos {N : ℕ} (hN : 0 < N) (z : Fin N) :
    regProb (exactGroverState N (marked z)) z = 1 := by
  by_cases h2 : 2 ≤ N
  · exact exactGrover_correct h2 z
  · have hle : N ≤ 1 := by omega
    unfold exactGroverState
    simp only [hle, ite_true]
    have hsum := sum_regProb (uniform N)
    rw [norm_uniform hN, one_pow] at hsum
    have hsing : Finset.univ = ({z} : Finset (Fin N)) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Fin.ext (by omega)
    simpa [hsing] using hsum

/-! ### Theorem 4.1: Montanaro's Single-Key Algorithm (Upper and Lower Bounds) -/

/-- Starting index (0-based) of Montanaro block `r`: `∑_{j < r} 4^j = (4^r - 1) / 3`. -/
def montanaroBlockStart (r : ℕ) : ℕ :=
  ∑ j ∈ Finset.range r, 4 ^ j

/-- Block index `r` containing 0-based key rank `i` (`blockStart r ≤ i < blockStart (r + 1)`). -/
def montanaroBlockOf (i : ℕ) : ℕ :=
  (List.range (i + 1)).find? (fun r => decide (i < montanaroBlockStart (r + 1))) |>.getD i

/-- Query count of Montanaro's block-by-block Exact Grover search when the secret key sits at
0-based rank `i` (blocks of sizes `4^0, 4^1, …, 4^r`). -/
noncomputable def montanaroBlockQueries (K : ℕ) (i : ℕ) : ℕ :=
  ∑ r ∈ Finset.range (montanaroBlockOf i + 1),
    exactGroverQueries (min (4 ^ r) (K - montanaroBlockStart r))

private theorem three_mul_montanaroBlockStart (r : ℕ) :
    3 * montanaroBlockStart r + 1 = 4 ^ r := by
  induction r with
  | zero => simp [montanaroBlockStart]
  | succ k ih =>
    rw [montanaroBlockStart, Finset.sum_range_succ, ← montanaroBlockStart]
    have hpow : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
    omega

private theorem montanaroBlockStart_strictMono : StrictMono montanaroBlockStart := by
  refine strictMono_nat_of_lt_succ fun r => ?_
  unfold montanaroBlockStart
  rw [Finset.sum_range_succ]
  have : 0 < 4 ^ r := by positivity
  omega

private theorem montanaroBlockStart_le_self (i : ℕ) :
    montanaroBlockStart (montanaroBlockOf i) ≤ i ∧
      i < montanaroBlockStart (montanaroBlockOf i + 1) := by
  have h4 : ∀ n : ℕ, 3 * n + 4 ≤ 4 ^ (n + 1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      have hpow : 4 ^ (k + 1 + 1) = 4 * 4 ^ (k + 1) := by ring
      omega
  have hi_lt : i < montanaroBlockStart (i + 1) := by
    have h3 := three_mul_montanaroBlockStart (i + 1)
    have h4i := h4 i
    omega
  unfold montanaroBlockOf
  cases hfind : (List.range (i + 1)).find? (fun r => decide (i < montanaroBlockStart (r + 1))) with
  | none =>
    exfalso
    have hmem : i ∈ List.range (i + 1) := List.mem_range.mpr (by omega)
    have hfalse := List.find?_eq_none.mp hfind i hmem
    simp [hi_lt] at hfalse
  | some r =>
    simp only [Option.getD_some]
    have hsat : i < montanaroBlockStart (r + 1) := by
      simpa [decide_eq_true_eq] using List.find?_some hfind
    refine ⟨?_, hsat⟩
    cases r with
    | zero => simp [montanaroBlockStart]
    | succ r' =>
      have hfi := List.find?_eq_some_iff_getElem.mp hfind
      obtain ⟨_, k, hk, hgetk, hbefore⟩ := hfi
      simp only [List.getElem_range] at hgetk
      have hk' : r' < k := by omega
      have hf := hbefore r' hk'
      simp only [List.getElem_range, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hf
      exact hf

private theorem two_mul_le_two_pow {r : ℕ} (hr : 1 ≤ r) : 2 * r ≤ 2 ^ r := by
  induction r with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
    · norm_num
    · have := ih hk
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega

private theorem montanaroBlockQueries_le_const_sqrt (K i : ℕ) :
    (montanaroBlockQueries K i : ℝ) ≤ Real.exp 1 * Real.pi * Real.sqrt (i + 1 : ℕ) := by
  set r := montanaroBlockOf i
  have hge : montanaroBlockStart r ≤ i := (montanaroBlockStart_le_self i).1
  have hbound_r : ∀ j : ℕ, (exactGroverQueries (min (4 ^ j) (K - montanaroBlockStart j)) : ℝ) ≤
      if j = 0 then 1 else Real.pi / 4 * (2 : ℝ) ^ j + 2 := by
    intro j
    by_cases hj0 : j = 0
    · subst hj0
      simp only [ite_true]
      have hmin : min (4 ^ 0) (K - montanaroBlockStart 0) ≤ 1 := min_le_left _ _
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmin with h | h
      · rw [h]; simp [exactGroverQueries]
      · rw [h]; simp [exactGroverQueries]
    · simp only [hj0, ite_false]
      set M : ℕ := min (4 ^ j) (K - montanaroBlockStart j)
      have hle1 : (exactGroverQueries M : ℝ) ≤ (⌈Real.pi / 4 * Real.sqrt M⌉₊ : ℝ) + 1 := by
        exact_mod_cast exactGroverQueries_le M
      have hle2 : Real.sqrt M ≤ (2 : ℝ) ^ j := by
        have h1 : (M : ℝ) ≤ ((2 : ℝ) ^ j) ^ 2 := by
          have hnat : M ≤ 4 ^ j := min_le_left _ _
          have h4 : ((4 ^ j : ℕ) : ℝ) = ((2 : ℝ) ^ j) ^ 2 := by
            push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
          exact (Nat.cast_le.mpr hnat).trans_eq h4
        exact (Real.sqrt_le_sqrt h1).trans (by rw [Real.sqrt_sq (by positivity)])
      have hceil : (⌈Real.pi / 4 * Real.sqrt M⌉₊ : ℝ) ≤ Real.pi / 4 * (2 : ℝ) ^ j + 1 := by
        have hlt := (Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.pi / 4 * Real.sqrt M)).le
        have hmul : Real.pi / 4 * Real.sqrt M ≤ Real.pi / 4 * (2 : ℝ) ^ j :=
          mul_le_mul_of_nonneg_left hle2 (by positivity)
        linarith
      linarith
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rcases eq_or_lt_of_le (Nat.zero_le r) with hr0 | hrpos
  · -- `r = 0`: `montanaroBlockQueries K i ≤ 1 ≤ e π √(i + 1)`.
    have hq1 : (montanaroBlockQueries K i : ℝ) ≤ 1 := by
      unfold montanaroBlockQueries
      push_cast
      change (∑ j ∈ Finset.range (r + 1),
        (exactGroverQueries (min (4 ^ j) (K - montanaroBlockStart j)) : ℝ)) ≤ 1
      rw [← hr0]
      simpa using hbound_r 0
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (i + 1 : ℕ) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast Nat.succ_pos i)
    have hprod : (1 : ℝ) ≤ Real.exp 1 * Real.pi := by nlinarith
    nlinarith
  · -- `r ≥ 1`: geometric sum yields `≤ (π/2 + 1) 2^r ≤ √3 (π/2 + 1) √(i+1) ≤ e π √(i+1)`.
    have hsum_le : (montanaroBlockQueries K i : ℝ) ≤ (Real.pi / 2 + 1) * (2 : ℝ) ^ r := by
      unfold montanaroBlockQueries
      push_cast
      change (∑ j ∈ Finset.range (r + 1),
        (exactGroverQueries (min (4 ^ j) (K - montanaroBlockStart j)) : ℝ)) ≤ _
      have hstep : ∑ j ∈ Finset.range (r + 1),
          (exactGroverQueries (min (4 ^ j) (K - montanaroBlockStart j)) : ℝ) ≤
          ∑ j ∈ Finset.range (r + 1), (if j = 0 then (1 : ℝ) else Real.pi / 4 * (2 : ℝ) ^ j + 2) :=
        Finset.sum_le_sum fun j _ => hbound_r j
      have hgeom : ∀ m : ℕ, 1 ≤ m → ∑ j ∈ Finset.range (m + 1),
          (if j = 0 then (1 : ℝ) else Real.pi / 4 * (2 : ℝ) ^ j + 2) =
          1 + Real.pi / 4 * ((2 : ℝ) ^ (m + 1) - 2) + 2 * (m : ℝ) := by
        intro m hm
        induction m with
        | zero => omega
        | succ k ih =>
          rw [Finset.sum_range_succ]
          rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
          · simp; ring
          · rw [ih hk]
            simp only [Nat.succ_ne_zero, ite_false]
            push_cast
            ring
      rw [hgeom r hrpos] at hstep
      have h2r : (2 * r : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast two_mul_le_two_pow hrpos
      have hpow : (2 : ℝ) ^ (r + 1) = 2 * (2 : ℝ) ^ r := by ring
      rw [hpow] at hstep
      linarith
    have h4r : (4 : ℝ) ^ r ≤ 3 * ((i + 1 : ℕ) : ℝ) := by
      have h3 := three_mul_montanaroBlockStart r
      have hnat : 4 ^ r ≤ 3 * (i + 1) := by omega
      exact_mod_cast hnat
    have h2r_le : (2 : ℝ) ^ r ≤ Real.sqrt 3 * Real.sqrt (i + 1 : ℕ) := by
      have hsq : ((2 : ℝ) ^ r) ^ 2 ≤ (Real.sqrt 3 * Real.sqrt (i + 1 : ℕ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
        have : ((2 : ℝ) ^ r) ^ 2 = (4 : ℝ) ^ r := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        linarith
      exact le_of_sq_le_sq hsq (by positivity)
    have hsq3 : Real.sqrt 3 ≤ 2 :=
      (Real.sqrt_le_sqrt (by norm_num : (3 : ℝ) ≤ 2 ^ 2)).trans
        (by rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)])
    have hconst : (Real.pi / 2 + 1) * Real.sqrt 3 ≤ Real.exp 1 * Real.pi := by
      have h1 : (Real.pi / 2 + 1) * Real.sqrt 3 ≤ 3 * 2 :=
        mul_le_mul (by linarith) hsq3 (Real.sqrt_nonneg _) (by norm_num)
      nlinarith
    calc (montanaroBlockQueries K i : ℝ)
        ≤ (Real.pi / 2 + 1) * (2 : ℝ) ^ r := hsum_le
      _ ≤ (Real.pi / 2 + 1) * (Real.sqrt 3 * Real.sqrt (i + 1 : ℕ)) :=
          mul_le_mul_of_nonneg_left h2r_le (by positivity)
      _ = ((Real.pi / 2 + 1) * Real.sqrt 3) * Real.sqrt (i + 1 : ℕ) := by ring
      _ ≤ (Real.exp 1 * Real.pi) * Real.sqrt (i + 1 : ℕ) :=
          mul_le_mul_of_nonneg_right hconst (Real.sqrt_nonneg _)

/-- **Theorem 4.1, Upper Bound (Montanaro 2011, Proposition 2.1)** (`main.tex:879-887`,
`theo:montanaro`): Montanaro's block-by-block exact Grover algorithm solves every single-key
guessing instance `(D, 1_k)` with probability `1` and expected query complexity at most
`e π ∑_i √i p_i`. -/
theorem montanaro_upper_bound {κ : Type*} [Finite κ] (p : PMF κ) (e : KeyEnum p) :
    ∑ i : Fin (supportCard p), (montanaroBlockQueries (supportCard p) i.val : ℝ) * e.prob i ≤
      Real.exp 1 * Real.pi * ∑ i : Fin (supportCard p), Real.sqrt (i.val + 1 : ℕ) * e.prob i := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := montanaroBlockQueries_le_const_sqrt (supportCard p) i.val
  have hp := (e.prob_pos i).le
  calc (montanaroBlockQueries (supportCard p) i.val : ℝ) * e.prob i
      ≤ (Real.exp 1 * Real.pi * Real.sqrt (i.val + 1 : ℕ)) * e.prob i :=
        mul_le_mul_of_nonneg_right h hp
    _ = Real.exp 1 * Real.pi * (Real.sqrt (i.val + 1 : ℕ) * e.prob i) := by ring

/-! ### Generalized BBBV hybrid argument and Montanaro optimality lower bound (Prop. 2.4) -/

/-- State after `t` queries of a generalized phase-oracle quantum query algorithm with unitaries
`U` and per-step phase angles `φ` on `Cslib.Quantum.State N W`. -/
noncomputable def runWithPhases (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (φ : ℕ → ℝ)
    (ψ₀ : State N W) (x : Fin N → Bool) : ℕ → State N W
  | 0 => U 0 ψ₀
  | t + 1 => U (t + 1) (phaseOracleWith (φ t) x (runWithPhases U φ ψ₀ x t))

/-- `runWithPhases` preserves state norm at every step `t`. -/
theorem norm_runWithPhases (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (φ : ℕ → ℝ)
    (ψ₀ : State N W) (x : Fin N → Bool) (t : ℕ) :
    ‖runWithPhases U φ ψ₀ x t‖ = ‖ψ₀‖ := by
  induction t with
  | zero => exact (U 0).norm_map ψ₀
  | succ t ih => rw [runWithPhases, LinearIsometry.norm_map, norm_phaseOracleWith, ih]

private theorem norm_runWithPhases_sub_le [DecidableEq (Fin N)]
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (φ : ℕ → ℝ) (ψ₀ : State N W) (z : Fin N) (t : ℕ) :
    ‖runWithPhases U φ ψ₀ (marked z) t - runWithPhases U φ ψ₀ (fun _ => false) t‖ ≤
      2 * ∑ s ∈ Finset.range t, ‖ctrlProj z (runWithPhases U φ ψ₀ (fun _ => false) s)‖ := by
  induction t with
  | zero => simp [runWithPhases]
  | succ t ih =>
    set a := runWithPhases U φ ψ₀ (marked z) t
    set b := runWithPhases U φ ψ₀ (fun _ => false) t
    have hstep : runWithPhases U φ ψ₀ (marked z) (t + 1) -
        runWithPhases U φ ψ₀ (fun _ => false) (t + 1) =
        U (t + 1) (phaseOracleWith (φ t) (marked z) a - b) := by
      simp only [runWithPhases, phaseOracleWith_zero, map_sub, a, b]
    rw [hstep, LinearIsometry.norm_map, Finset.sum_range_succ, mul_add]
    have hphase2 : ‖Complex.exp ((φ t : ℂ) * Complex.I) - 1‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num)
    calc ‖phaseOracleWith (φ t) (marked z) a - b‖
        ≤ ‖phaseOracleWith (φ t) (marked z) a - phaseOracleWith (φ t) (marked z) b‖ +
            ‖phaseOracleWith (φ t) (marked z) b - b‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖a - b‖ + ‖Complex.exp ((φ t : ℂ) * Complex.I) - 1‖ * ‖ctrlProj z b‖ := by
          rw [← map_sub, norm_phaseOracleWith, phaseOracleWith_marked_sub, norm_smul]
      _ ≤ ‖a - b‖ + 2 * ‖ctrlProj z b‖ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hphase2 (norm_nonneg _))
      _ ≤ _ := by linarith

/-- Subset BBBV bound: after `T` generalized-phase queries, at most `144 T² + 2` keys can each
be identified with probability at least `2 / 3`. -/
theorem card_likely_le_of_runWithPhases [DecidableEq (Fin N)]
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (φ : ℕ → ℝ) {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1)
    (T : ℕ) (S : Finset (Fin N))
    (hS : ∀ z ∈ S, 2 / 3 ≤ regProb (runWithPhases U φ ψ₀ (marked z) T) z) :
    (S.card : ℝ) - 2 ≤ 144 * (T : ℝ) ^ 2 := by
  classical
  set ψz := runWithPhases U φ ψ₀ (fun _ => false)
  have hψz : ‖ψz T‖ = 1 := by rw [norm_runWithPhases, hψ₀]
  have hsum_sq : ∑ z : Fin N, ‖runWithPhases U φ ψ₀ (marked z) T - ψz T‖ ^ 2 ≤
      4 * (T : ℝ) ^ 2 := by
    calc ∑ z : Fin N, ‖runWithPhases U φ ψ₀ (marked z) T - ψz T‖ ^ 2
        ≤ ∑ z : Fin N, (2 * ∑ s ∈ Finset.range T, ‖ctrlProj z (ψz s)‖) ^ 2 :=
          Finset.sum_le_sum fun z _ =>
            pow_le_pow_left₀ (norm_nonneg _) (norm_runWithPhases_sub_le U φ ψ₀ z T) 2
      _ ≤ ∑ z : Fin N, 4 * ((T : ℝ) * ∑ s ∈ Finset.range T, ‖ctrlProj z (ψz s)‖ ^ 2) := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [mul_pow]
          norm_num
          simpa using sq_sum_le_card_mul_sum_sq (s := Finset.range T)
            (f := fun s => ‖ctrlProj z (ψz s)‖)
      _ = 4 * ((T : ℝ) * ∑ s ∈ Finset.range T, ∑ z : Fin N, ‖ctrlProj z (ψz s)‖ ^ 2) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
      _ ≤ 4 * ((T : ℝ) * ∑ s ∈ Finset.range T, ∑ z : Fin N, regProb (ψz s) z) := by
          gcongr with s _ z
          exact norm_sq_ctrlProj_le z (ψz s)
      _ = 4 * (T : ℝ) ^ 2 := by
          simp only [sum_regProb, ψz, norm_runWithPhases, hψ₀, one_pow, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul, mul_one]
          ring
  set B := S.filter fun z : Fin N => 1 / 3 < regProb (ψz T) z
  have hB : B.card ≤ 2 := by
    by_contra h
    have hsum : ∑ z ∈ B, regProb (ψz T) z ≤ 1 := by
      calc ∑ z ∈ B, regProb (ψz T) z
          ≤ ∑ z : Fin N, regProb (ψz T) z :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ => by
              rw [regProb_eq_sum]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
        _ = 1 := by rw [sum_regProb, hψz, one_pow]
    have hlt : (B.card : ℝ) * (1 / 3) < ∑ z ∈ B, regProb (ψz T) z := by
      have hne : B.Nonempty := Finset.card_pos.mp (by omega)
      calc (B.card : ℝ) * (1 / 3) = ∑ _z ∈ B, (1 / 3 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ < ∑ z ∈ B, regProb (ψz T) z :=
          Finset.sum_lt_sum_of_nonempty hne fun z hz => (Finset.mem_filter.mp hz).2
    have h3 : (3 : ℝ) ≤ B.card := by exact_mod_cast (by omega : 3 ≤ B.card)
    linarith
  have hfar : ∀ z ∈ S \ B, (1 / 36 : ℝ) ≤ ‖runWithPhases U φ ψ₀ (marked z) T - ψz T‖ ^ 2 := by
    intro z hz
    have hzS : z ∈ S := (Finset.mem_sdiff.mp hz).1
    have hznotB : z ∉ B := (Finset.mem_sdiff.mp hz).2
    have hz' : regProb (ψz T) z ≤ 1 / 3 := by
      by_contra hlt
      push Not at hlt
      exact hznotB (Finset.mem_filter.mpr ⟨hzS, hlt⟩)
    have hd := regProb_sub_le (by rw [norm_runWithPhases, hψ₀]) hψz z
      (ψ := runWithPhases U φ ψ₀ (marked z) T)
    have h6 : (1 / 6 : ℝ) ≤ ‖runWithPhases U φ ψ₀ (marked z) T - ψz T‖ := by linarith [hS z hzS]
    simpa only [show (1 / 6 : ℝ) ^ 2 = 1 / 36 by norm_num] using
      pow_le_pow_left₀ (by norm_num) h6 2
  have hcompl : ((S \ B).card : ℝ) * (1 / 36) ≤
      ∑ z : Fin N, ‖runWithPhases U φ ψ₀ (marked z) T - ψz T‖ ^ 2 := by
    calc ((S \ B).card : ℝ) * (1 / 36) = ∑ _z ∈ S \ B, (1 / 36 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ z ∈ S \ B, ‖runWithPhases U φ ψ₀ (marked z) T - ψz T‖ ^ 2 :=
          Finset.sum_le_sum hfar
      _ ≤ ∑ z : Fin N, ‖runWithPhases U φ ψ₀ (marked z) T - ψz T‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have hcard : (S.card : ℝ) - 2 ≤ (S \ B).card := by
    have hBsub : B ⊆ S := Finset.filter_subset _ _
    rw [Finset.card_sdiff_of_subset hBsub, Nat.cast_sub (Finset.card_le_card hBsub)]
    have hB2 : (B.card : ℝ) ≤ 2 := by exact_mod_cast hB
    linarith
  linarith

/-- Rearrangement inequality: pairing a monotone sequence with an antitone sequence minimizes
the dot product over all permutations `σ : Equiv.Perm (Fin K)`. -/
private theorem sum_mul_rearrangement {K : ℕ} (a b : Fin K → ℝ) (hb : Antitone b)
    (σ : Equiv.Perm (Fin K)) (hσ : Monotone (a ∘ σ)) :
    ∑ j : Fin K, a (σ j) * b j ≤ ∑ i : Fin K, a i * b i := by
  have hbij : ∑ i : Fin K, a i * b i = ∑ j : Fin K, a (σ j) * b (σ j) := by
    symm
    exact Equiv.sum_comp σ (fun i => a i * b i)
  rw [hbij]
  -- Apply Abel summation / indicator representation for `a (σ j) - a (σ 0)`?
  -- Even cleaner: use `Monotone.sum_mul_le_sum_mul_of_antitone` via `Fin K` inversion induction!
  -- Actually, represent `b` as a positive combination of step functions `1_{i ≤ k}`!
  induction K with
  | zero => simp
  | succ m =>
    have hstep : ∀ (x y : Fin (m + 1) → ℝ), Monotone x → Antitone y →
        ∀ τ : Equiv.Perm (Fin (m + 1)),
          ∑ j : Fin (m + 1), x j * y j ≤ ∑ j : Fin (m + 1), x j * y (τ j) := by
      intro x y hx hy τ
      -- Abel summation: `x j = x 0 + ∑_{k < j} (x (k+1) - x k)`.
      have hdecomp : ∀ j : Fin (m + 1),
          x j = x 0 + ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val < j.val),
            (x k.succ - x k.castSucc) := by
        intro j
        rcases j with ⟨jv, hjv⟩
        induction jv with
        | zero => simp
        | succ r ih =>
          have ihr := ih (by omega)
          have hfil : (Finset.univ.filter fun k : Fin m => k.val < r + 1) =
              insert ⟨r, by omega⟩ (Finset.univ.filter fun k : Fin m => k.val < r) := by
            ext ⟨k, hk⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.mk.injEq]
            omega
          rw [hfil, Finset.sum_insert (by simp)]
          have : (⟨r, by omega⟩ : Fin m).succ = ⟨r + 1, hjv⟩ := rfl
          have h2 : (⟨r, by omega⟩ : Fin m).castSucc = ⟨r, by omega⟩ := rfl
          rw [this, h2]
          linarith
      -- For every threshold `k : Fin m`, `∑_{j > k} y j ≤ ∑_{j > k} y (τ j)` since `y` is antitone.
      have htail : ∀ k : Fin m,
          ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => k.val < j.val), y j ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => k.val < j.val), y (τ j) := by
        intro k
        set T := Finset.univ.filter (fun j : Fin (m + 1) => k.val < j.val)
        have hcomp : ∑ j ∈ T, y (τ j) = ∑ j ∈ T.image τ, y j := by
          rw [Finset.sum_image (fun _ _ _ _ h => τ.injective h)]
        rw [hcomp]
        have hcard : (T.image τ).card = T.card :=
          Finset.card_image_of_injective T τ.injective
        -- `T \ (T.image τ)` has elements `> k`, while `(T.image τ) \ T` has elements `≤ k`.
        have hdiff_eq : (T \ T.image τ).card = (T.image τ \ T).card := by
          have h1 := Finset.card_sdiff_add_card_inter T (T.image τ)
          have h2 := Finset.card_sdiff_add_card_inter (T.image τ) T
          rw [Finset.inter_comm] at h2
          omega
        have hsplit1 : ∑ j ∈ T, y j = ∑ j ∈ T \ T.image τ, y j + ∑ j ∈ T ∩ T.image τ, y j := by
          rw [← Finset.sum_union (disjoint_sdiff_inter T (T.image τ)), Finset.sdiff_union_inter]
        have hsplit2 : ∑ j ∈ T.image τ, y j =
            ∑ j ∈ T.image τ \ T, y j + ∑ j ∈ T.image τ ∩ T, y j := by
          rw [← Finset.sum_union (disjoint_sdiff_inter (T.image τ) T), Finset.sdiff_union_inter]
        rw [hsplit1, hsplit2, Finset.inter_comm (T.image τ) T]
        refine add_le_add ?_ le_rfl
        have hcut : ∀ j ∈ T \ T.image τ, y j ≤ y k.castSucc := fun j hj => by
          have hjT : k.val < j.val := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2
          exact hy (Fin.le_def.mpr (by simp; omega))
        have hcut2 : ∀ j ∈ T.image τ \ T, y k.castSucc ≤ y j := fun j hj => by
          have hjnotT : ¬(k.val < j.val) := by
            intro hlt
            exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
          exact hy (Fin.le_def.mpr (by simp; omega))
        calc ∑ j ∈ T \ T.image τ, y j
            ≤ ∑ _j ∈ T \ T.image τ, y k.castSucc := Finset.sum_le_sum hcut
          _ = ((T \ T.image τ).card : ℝ) * y k.castSucc := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((T.image τ \ T).card : ℝ) * y k.castSucc := by rw [hdiff_eq]
          _ = ∑ _j ∈ T.image τ \ T, y k.castSucc := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ j ∈ T.image τ \ T, y j := Finset.sum_le_sum hcut2
      have hsum_y : ∑ j : Fin (m + 1), y (τ j) = ∑ j : Fin (m + 1), y j :=
        Equiv.sum_comp τ y
      have hrewrite : ∀ f : Fin (m + 1) → ℝ,
          ∑ j : Fin (m + 1), x j * f j =
            x 0 * ∑ j : Fin (m + 1), f j +
              ∑ k : Fin m, (x k.succ - x k.castSucc) *
                ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => k.val < j.val), f j := by
        intro f
        calc ∑ j : Fin (m + 1), x j * f j
            = ∑ j : Fin (m + 1), (x 0 * f j +
                ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val < j.val),
                  (x k.succ - x k.castSucc) * f j) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hdecomp j, add_mul, Finset.sum_mul]
          _ = x 0 * ∑ j : Fin (m + 1), f j +
                ∑ j : Fin (m + 1), ∑ k : Fin m,
                  if k.val < j.val then (x k.succ - x k.castSucc) * f j else 0 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_filter]
          _ = x 0 * ∑ j : Fin (m + 1), f j +
                ∑ k : Fin m, ∑ j : Fin (m + 1),
                  if k.val < j.val then (x k.succ - x k.castSucc) * f j else 0 := by
              rw [Finset.sum_comm]
          _ = _ := by
              congr 1
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← Finset.sum_filter, ← Finset.mul_sum]
      have hr2 := hrewrite (y ∘ τ)
      simp only [Function.comp_apply] at hr2
      rw [hrewrite y, hr2]
      refine add_le_add (by simp [hsum_y]) ?_
      refine Finset.sum_le_sum fun k _ => ?_
      have hdx : 0 ≤ x k.succ - x k.castSucc :=
        sub_nonneg.mpr (hx (Fin.le_def.mpr (by simp)))
      exact mul_le_mul_of_nonneg_left (htail k) hdx
    exact hstep (a ∘ σ) b hσ hb σ

/-- **Theorem 4.1, Lower Bound (Montanaro 2011, Proposition 2.4)** (`main.tex:879-887`,
`theo:montanaro`): for any generalized-phase quantum query algorithm `(U, φ, ψ₀)` on
`Fin (supportCard p)` and per-key query times `t : Fin (supportCard p) → ℕ` such that every key `z`
is output with probability at least `2 / 3` at every step `s ≥ t z`, the expected query time
satisfies `(1 / (12 √3)) ∑_i √i p_i ≤ ∑_i t_i p_i + 1` (and without `+ 1` if every `t_i ≥ 1`). -/
theorem montanaro_lower_bound {κ : Type*} [Finite κ] (p : PMF κ) (e : KeyEnum p)
    (U : ℕ → State (supportCard p) W →ₗᵢ[ℂ] State (supportCard p) W)
    (φ : ℕ → ℝ) {ψ₀ : State (supportCard p) W} (hψ₀ : ‖ψ₀‖ = 1)
    (t : Fin (supportCard p) → ℕ)
    (hsucc : ∀ z : Fin (supportCard p), ∀ s ≥ t z,
      2 / 3 ≤ regProb (runWithPhases U φ ψ₀ (marked z) s) z) :
    (1 / (12 * Real.sqrt 3)) * ∑ i : Fin (supportCard p), Real.sqrt (i.val + 1 : ℕ) * e.prob i ≤
      ∑ i : Fin (supportCard p), (t i : ℝ) * e.prob i + 1 := by
  classical
  let σ : Equiv.Perm (Fin (supportCard p)) := Tuple.sort t
  have hσ_mono : Monotone (fun j : Fin (supportCard p) => (t (σ j) : ℝ)) := fun i j hij =>
    Nat.cast_le.mpr (Tuple.monotone_sort t hij)
  have hpoint : ∀ j : Fin (supportCard p),
      (1 / (12 * Real.sqrt 3)) * Real.sqrt (j.val + 1 : ℕ) ≤ (t (σ j) : ℝ) + 1 := by
    intro j
    by_cases hj : j.val < 2
    · have hsq : Real.sqrt (j.val + 1 : ℕ) ≤ 2 := by
        have h1 : ((j.val + 1 : ℕ) : ℝ) ≤ 2 ^ 2 := by exact_mod_cast (by omega : j.val + 1 ≤ 4)
        exact (Real.sqrt_le_sqrt h1).trans (by rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)])
      have hden : (1 : ℝ) ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
      have hfrac : (1 / (12 * Real.sqrt 3)) * Real.sqrt (j.val + 1 : ℕ) ≤ 1 := by
        rw [one_div_mul_eq_div, div_le_one (by positivity)]
        linarith
      linarith [Nat.cast_nonneg (α := ℝ) (t (σ j))]
    · -- All `j + 1` keys `{σ i | i ≤ j}` succeed at step `T = t (σ j)`.
      set T : ℕ := t (σ j)
      set S : Finset (Fin (supportCard p)) := (Finset.Iic j).image σ
      have hS_card : S.card = j.val + 1 := by
        rw [Finset.card_image_of_injective _ σ.injective, Fin.card_Iic]
      have hS_succ : ∀ z ∈ S, 2 / 3 ≤ regProb (runWithPhases U φ ψ₀ (marked z) T) z := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
        exact hsucc (σ i) T (Tuple.monotone_sort t (Finset.mem_Iic.mp hi))
      have hbbbv := card_likely_le_of_runWithPhases U φ hψ₀ T S hS_succ
      rw [hS_card] at hbbbv
      have h3 : ((j.val + 1 : ℕ) : ℝ) ≤ 3 * (((j.val + 1 : ℕ) : ℝ) - 2) := by
        have hge3 : (3 : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ j.val + 1)
        linarith
      have hsq : Real.sqrt (j.val + 1 : ℕ) ≤ 12 * Real.sqrt 3 * (T : ℝ) := by
        have hsq2 : ((j.val + 1 : ℕ) : ℝ) ≤ (12 * Real.sqrt 3 * (T : ℝ)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
          linarith
        exact (Real.sqrt_le_sqrt hsq2).trans (by rw [Real.sqrt_sq (by positivity)])
      have hdiv : (1 / (12 * Real.sqrt 3)) * Real.sqrt (j.val + 1 : ℕ) ≤ (T : ℝ) := by
        rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
        linarith
      linarith
  have hrearr := sum_mul_rearrangement (fun i : Fin (supportCard p) => (t i : ℝ))
    e.prob e.prob_antitone σ hσ_mono
  calc (1 / (12 * Real.sqrt 3)) * ∑ j : Fin (supportCard p), Real.sqrt (j.val + 1 : ℕ) * e.prob j
      = ∑ j : Fin (supportCard p),
          ((1 / (12 * Real.sqrt 3)) * Real.sqrt (j.val + 1 : ℕ)) * e.prob j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ j : Fin (supportCard p), ((t (σ j) : ℝ) + 1) * e.prob j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hpoint j) (e.prob_pos j).le
    _ = ∑ j : Fin (supportCard p), (t (σ j) : ℝ) * e.prob j +
          ∑ j : Fin (supportCard p), e.prob j := by
        simp_rw [add_mul, one_mul, Finset.sum_add_distrib]
    _ = ∑ j : Fin (supportCard p), (t (σ j) : ℝ) * e.prob j + 1 := by rw [e.sum_prob]
    _ ≤ ∑ i : Fin (supportCard p), (t i : ℝ) * e.prob i + 1 := add_le_add hrearr le_rfl

end Papers.arxiv_2509_06549
