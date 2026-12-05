module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artavazd Maranjyan, Peter Richtárik,
   "Ringleader ASGD: The First Asynchronous SGD with Optimal Time Complexity under Data
   Heterogeneity", arXiv:2509.22860, https://arxiv.org/abs/2509.22860. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_22860.DescentLemma
public import Papers.arxiv_2509_22860.ResidualEstimation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Telescoping Gradient Norm Bound and Iteration Complexity

Combines the one-step descent lemma (Lemma 5.1) and bounded-delay residual estimation
(Lemma 5.2) to establish the ergodic squared-gradient bound and nonconvex iteration complexity
guarantee (Theorem 5.3) for Ringleader ASGD under standard Lean axioms.

## Main declarations

- **Ergodic gradient norm bound and stepsize (Theorem 5.3)**:
  `Papers.arxiv_2509_22860.ringleader_avg_grad_sq_le`,
  `Papers.arxiv_2509_22860.ringleaderStepsize`,
  `Papers.arxiv_2509_22860.ringleaderStepsize_def`,
  `Papers.arxiv_2509_22860.ringleaderStepsize_of_sigma_eq_zero`,
  `Papers.arxiv_2509_22860.ringleaderStepsize_of_sigma_ne_zero`,
  `Papers.arxiv_2509_22860.ringleaderStepsize_pos`,
  `Papers.arxiv_2509_22860.ringleaderStepsize_le_inv_eight`.
- **Iteration complexity**:
  `Papers.arxiv_2509_22860.ringleader_iteration_complexity_of_le`,
  `Papers.arxiv_2509_22860.ringleader_iteration_complexity`,
  `Papers.arxiv_2509_22860.exists_epsStationary_ringleaderIter`.

## Source correspondence

- `paper.tex` (`arXiv:2509.22860`), Section 5.1 (`sec:convergence`), Theorem
  `theorem:convergence` ("Iteration Complexity").

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_22860

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

section IterationHelpers

private theorem memLp_finset_sum {Ω ι E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {p : ℝ≥0∞} (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ a ∈ s, MemLp (f a) p P) :
    MemLp (fun ω ↦ ∑ a ∈ s, f a ω) p P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun ω ↦ ∑ b ∈ insert a s, f b ω) = fun ω ↦ f a ω + ∑ b ∈ s, f b ω from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private theorem integrable_sq_of_memLp {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {f : Ω → E} (hf : MemLp f 2 P) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) P :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf

private theorem sum_range_sum_Ico_sub_le {K D : ℕ} {δ : ℕ → ℕ} (hδ : ∀ k < K, δ k ≤ D)
    {M : ℕ → ℝ} (hM : ∀ k < K, 0 ≤ M k) :
    ∑ k ∈ Finset.range K, ∑ ℓ ∈ Finset.Ico (k - δ k) k, M ℓ ≤
      (D : ℝ) * ∑ ℓ ∈ Finset.range K, M ℓ := by
  have hinner : ∀ k ∈ Finset.range K,
      ∑ ℓ ∈ Finset.Ico (k - δ k) k, M ℓ =
        ∑ ℓ ∈ Finset.range K, if ℓ ∈ Finset.Ico (k - δ k) k then M ℓ else 0 := by
    intro k hk
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext ℓ
    simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
    have hkK := Finset.mem_range.1 hk
    omega
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hM ℓ (Finset.mem_range.1 hℓ))
  have hsub : (Finset.range K).filter (fun k ↦ ℓ ∈ Finset.Ico (k - δ k) k) ⊆
      Finset.Ico (ℓ + 1) (ℓ + 1 + D) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hk ⊢
    have hdk := hδ k hk.1
    omega
  have hcard : ((Finset.range K).filter (fun k ↦ ℓ ∈ Finset.Ico (k - δ k) k)).card ≤ D := by
    refine (Finset.card_le_card hsub).trans ?_
    simp
  exact_mod_cast hcard

private theorem sum_range_sum_Ico_roundStart_le {n K : ℕ} (hn : 0 < n)
    {M : ℕ → ℝ} (hM : ∀ k < K, 0 ≤ M k) :
    ∑ k ∈ Finset.range K, ∑ ℓ ∈ Finset.Ico (k - k % n) k, M ℓ ≤
      (n : ℝ) * ∑ ℓ ∈ Finset.range K, M ℓ :=
  sum_range_sum_Ico_sub_le (δ := fun k ↦ k % n) (fun k _ ↦ (Nat.mod_lt k hn).le) hM

end IterationHelpers

/-! ### Telescoping Gradient Norm Bound and Iteration Complexity (Theorem 5.3) -/

section IterationComplexity

/-- Ergodic expected squared-gradient bound over `K > 0` Ringleader ASGD iterations for any
stepsize `0 < γ ≤ 1 / (8 * n * L)` and batch lower bound `0 < B_lb ≤ infHarmonicBatch`. -/
theorem ringleader_avg_grad_sq_le {n d K : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (hn : 0 < n) {loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {μ : Fin n → Measure Ξ} [∀ i, IsProbabilityMeasure (μ i)] {σ L fStar B_lb γ sMin : ℝ}
    (hvar : BoundedStochasticVariance loss μ σ)
    (hsmooth : HasJointSmoothness L (localObj loss μ))
    (hlow : HasLowerBound fStar (globalObj loss μ))
    {arrival : ℕ → Fin n} (hfair : IsFairArrival arrival)
    (hB_pos : 0 < B_lb) (hB : B_lb ≤ infHarmonicBatch arrival sMin)
    (hγ_pos : 0 < γ) (hγ : γ ≤ 1 / (8 * (n : ℝ) * L)) (hK : 0 < K)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        (∫ ω, ‖gradient (globalObj loss μ)
            (ringleaderIter loss arrival γ sMin x₀ k ω)‖ ^ 2
          ∂(sampleMeasure arrival μ)) ≤
      2 * suboptimalityGap (globalObj loss μ) fStar x₀ / (γ * (K : ℝ)) +
        5 * γ * L * σ ^ 2 / B_lb := by
  rcases hasJointSmoothness_iff.1 hsmooth with ⟨hL_pos, hjs⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hγ_4nL : γ ≤ 1 / (4 * (n : ℝ) * L) :=
    hγ.trans (one_div_le_one_div_of_le (by positivity) (by linarith [mul_pos hn_pos hL_pos]))
  have hγ_4L : γ ≤ 1 / (4 * L) :=
    hγ_4nL.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith))
  set P := sampleMeasure arrival μ
  let F : ℕ → ℝ := fun k ↦ ∫ ω, globalObj loss μ (ringleaderIter loss arrival γ sMin x₀ k ω) ∂P
  let G : ℕ → ℝ := fun k ↦
    ∫ ω, ‖gradient (globalObj loss μ) (ringleaderIter loss arrival γ sMin x₀ k ω)‖ ^ 2 ∂P
  let M : ℕ → ℝ := fun k ↦
    ∫ ω, ‖(n : ℝ)⁻¹ • ∑ i : Fin n,
        gradient (localObj loss μ i)
          (ringleaderIter loss arrival γ sMin x₀ (k - iterDelay arrival sMin k i) ω)‖ ^ 2 ∂P
  let R : ℕ → ℝ := fun k ↦
    (n : ℝ)⁻¹ * ∑ i : Fin n,
      (∫ ω, ‖ringleaderIter loss arrival γ sMin x₀ k ω -
          ringleaderIter loss arrival γ sMin x₀ (k - iterDelay arrival sMin k i) ω‖ ^ 2 ∂P)
  have hint_M : ∀ k < K, Integrable (fun ω ↦
      ‖(n : ℝ)⁻¹ • ∑ j : Fin n,
        gradient (localObj loss μ j)
          (ringleaderIter loss arrival γ sMin x₀ (k - iterDelay arrival sMin k j) ω)‖ ^ 2) P := by
    intro k _
    simp_rw [sub_iterDelay_eq_evalIterAt hn hfair sMin]
    exact integrable_sq_of_memLp ((memLp_finset_sum Finset.univ fun j _ ↦
      memLp_grad_localObj_ringleaderIter hn hvar hjs hfair γ sMin x₀
        (evalIterAt arrival sMin k j) j).const_smul (n : ℝ)⁻¹)
  have hM_nn : ∀ k < K, 0 ≤ M k := fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hdesc : ∀ k ∈ Finset.range K,
      (γ / 2) * G k + (γ / 4) * M k ≤
        (F k - F (k + 1)) + (γ * L ^ 2 / 2) * R k + 3 * γ ^ 2 * L * σ ^ 2 / (2 * B_lb) +
          γ ^ 2 * L * ∑ ℓ ∈ Finset.Ico (k - k % n) k, M ℓ := by
    intro k _
    have hd := ringleader_descent_step_of_le hn hvar hsmooth hfair hB_pos hB hγ_pos.le hγ_4L x₀ k
    have hR_eq : (γ * L ^ 2 / (2 * (n : ℝ))) * ∑ i : Fin n,
          (∫ ω, ‖ringleaderIter loss arrival γ sMin x₀ k ω -
              ringleaderIter loss arrival γ sMin x₀
                (k - iterDelay arrival sMin k i) ω‖ ^ 2 ∂P) =
        (γ * L ^ 2 / 2) * R k := by
      dsimp only [R]; ring
    linarith
  have hsum_desc := Finset.sum_le_sum hdesc
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum_desc
  have htel : ∑ k ∈ Finset.range K, (F k - F (k + 1)) ≤
      suboptimalityGap (globalObj loss μ) fStar x₀ := by
    have hsum_eq : ∑ k ∈ Finset.range K, (F k - F (k + 1)) = F 0 - F K :=
      Finset.sum_range_sub' F K
    have hF0 : F 0 = globalObj loss μ x₀ := by
      dsimp only [F]
      simp_rw [ringleaderIter_zero]
      simp
    have hFK : fStar ≤ F K := by
      have hconst : (∫ _ω, fStar ∂P) = fStar := by simp
      rw [← hconst]
      exact integral_mono (integrable_const fStar)
        (integrable_globalObj_ringleaderIter hn hvar hjs hfair γ sMin x₀ K)
        fun ω ↦ hasLowerBound_iff.1 hlow _
    rw [hsum_eq, hF0, suboptimalityGap_apply]
    linarith
  have hres := (ringleader_residual_bound_of_integrable hn hvar hfair hL_pos hB_pos hB
    hγ_pos.le hγ_4nL hK hint_M).2
  have hwin := sum_range_sum_Ico_roundStart_le hn hM_nn
  have hscale := mul_le_mul_of_nonneg_left hsum_desc
    (by positivity : 0 ≤ 2 / (γ * (K : ℝ)))
  have hlhs : (2 / (γ * (K : ℝ))) *
        ((γ / 2) * ∑ k ∈ Finset.range K, G k + (γ / 4) * ∑ k ∈ Finset.range K, M k) =
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, G k +
        (1 / 2) * ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, M k) := by
    field_simp [hγ_pos.ne', hK_pos.ne']
    ring
  have hrhs : (2 / (γ * (K : ℝ))) *
        (∑ k ∈ Finset.range K, (F k - F (k + 1)) +
          (γ * L ^ 2 / 2) * ∑ k ∈ Finset.range K, R k +
          (K : ℝ) * (3 * γ ^ 2 * L * σ ^ 2 / (2 * B_lb)) +
          γ ^ 2 * L * ∑ k ∈ Finset.range K, ∑ ℓ ∈ Finset.Ico (k - k % n) k, M ℓ) =
      (2 / (γ * (K : ℝ))) * ∑ k ∈ Finset.range K, (F k - F (k + 1)) +
        L ^ 2 * ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, R k) +
        3 * γ * L * σ ^ 2 / B_lb +
        (2 * γ * L / (K : ℝ)) * ∑ k ∈ Finset.range K, ∑ ℓ ∈ Finset.Ico (k - k % n) k, M ℓ := by
    field_simp [hγ_pos.ne', hK_pos.ne', hB_pos.ne']
  rw [hlhs, hrhs] at hscale
  have hF_term : (2 / (γ * (K : ℝ))) * ∑ k ∈ Finset.range K, (F k - F (k + 1)) ≤
      2 * suboptimalityGap (globalObj loss μ) fStar x₀ / (γ * (K : ℝ)) := by
    exact (mul_le_mul_of_nonneg_left htel (by positivity)).trans_eq (by ring)
  have hR_term : L ^ 2 * ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, R k) ≤
      2 * γ * (n : ℝ) * L * ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, M k) +
        2 * γ * L * σ ^ 2 / B_lb := by
    have hmul := mul_le_mul_of_nonneg_left hres (sq_nonneg L)
    have hrhs_eq : L ^ 2 * ((2 * γ * (n : ℝ) / (L * (K : ℝ))) * ∑ k ∈ Finset.range K, M k +
          2 * γ * σ ^ 2 / (L * B_lb)) =
        2 * γ * (n : ℝ) * L * ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, M k) +
          2 * γ * L * σ ^ 2 / B_lb := by
      field_simp [hL_pos.ne', hK_pos.ne', hB_pos.ne']
    exact hmul.trans_eq hrhs_eq
  have hW_term : (2 * γ * L / (K : ℝ)) *
        ∑ k ∈ Finset.range K, ∑ ℓ ∈ Finset.Ico (k - k % n) k, M ℓ ≤
      2 * γ * (n : ℝ) * L * ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, M k) := by
    refine (mul_le_mul_of_nonneg_left hwin (by positivity)).trans_eq ?_
    field_simp [hK_pos.ne']
  have hM_sum_nn : 0 ≤ (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, M k :=
    mul_nonneg (inv_nonneg.2 hK_pos.le)
      (Finset.sum_nonneg fun k hk ↦ hM_nn k (Finset.mem_range.1 hk))
  have h8nLγ : 8 * (n : ℝ) * L * γ ≤ 1 := by
    have hpos : 0 < 8 * (n : ℝ) * L := by positivity
    exact (mul_le_mul_of_nonneg_left hγ hpos.le).trans_eq (mul_one_div_cancel hpos.ne')
  have hM_cancel : 4 * γ * (n : ℝ) * L * ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, M k) ≤
      (1 / 2) * ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, M k) := by
    have hcoeff : 4 * γ * (n : ℝ) * L ≤ 1 / 2 := by linarith
    exact mul_le_mul_of_nonneg_right hcoeff hM_sum_nn
  have hMW : 2 * γ * (n : ℝ) * L * ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, M k) +
        2 * γ * (n : ℝ) * L * ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, M k) =
      4 * γ * (n : ℝ) * L * ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, M k) := by ring
  have hnoise : 3 * γ * L * σ ^ 2 / B_lb + 2 * γ * L * σ ^ 2 / B_lb =
      5 * γ * L * σ ^ 2 / B_lb := by ring
  dsimp only [G] at hscale
  linarith

/-- Theoretical stepsize `γ = min(1 / (8 * n * L), ε * B / (10 * L * σ^2))` for Ringleader ASGD
in Theorem 5.3, guarded at `σ = 0` to evaluate to `1 / (8 * n * L)`. -/
def ringleaderStepsize (n : ℕ) (L ε B σ : ℝ) : ℝ :=
  if σ = 0 then 1 / (8 * (n : ℝ) * L)
  else min (1 / (8 * (n : ℝ) * L)) (ε * B / (10 * L * σ ^ 2))

/-- Defining equation for `ringleaderStepsize`. -/
theorem ringleaderStepsize_def (n : ℕ) (L ε B σ : ℝ) :
    ringleaderStepsize n L ε B σ =
      if σ = 0 then 1 / (8 * (n : ℝ) * L)
      else min (1 / (8 * (n : ℝ) * L)) (ε * B / (10 * L * σ ^ 2)) := by
  simp only [ringleaderStepsize]

/-- At zero variance `σ = 0`, `ringleaderStepsize` equals `1 / (8 * n * L)`. -/
@[simp]
theorem ringleaderStepsize_of_sigma_eq_zero (n : ℕ) (L ε B : ℝ) :
    ringleaderStepsize n L ε B 0 = 1 / (8 * (n : ℝ) * L) := by
  simp [ringleaderStepsize_def]

/-- For nonzero `σ`, `ringleaderStepsize` equals
`min (1 / (8 * n * L)) (ε * B / (10 * L * σ^2))`. -/
theorem ringleaderStepsize_of_sigma_ne_zero (n : ℕ) (L ε B : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    ringleaderStepsize n L ε B σ =
      min (1 / (8 * (n : ℝ) * L)) (ε * B / (10 * L * σ ^ 2)) := by
  simp [ringleaderStepsize_def, hσ]

/-- Positivity of `ringleaderStepsize` whenever `0 < n`, `0 < L`, `0 < ε`, and `0 < B`. -/
theorem ringleaderStepsize_pos {n : ℕ} (hn : 0 < n) {L ε B : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hB : 0 < B) (σ : ℝ) :
    0 < ringleaderStepsize n L ε B σ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [ringleaderStepsize_def]
  split_ifs with hσ
  · positivity
  · have hσ_sq : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
    exact lt_min (by positivity) (by positivity)

/-- `ringleaderStepsize n L ε B σ` never exceeds `1 / (8 * n * L)`. -/
theorem ringleaderStepsize_le_inv_eight (n : ℕ) (L ε B σ : ℝ) :
    ringleaderStepsize n L ε B σ ≤ 1 / (8 * (n : ℝ) * L) := by
  rw [ringleaderStepsize_def]
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- Iteration complexity guarantee for Ringleader ASGD parameterized by any positive batch lower
bound `0 < B_lb ≤ infHarmonicBatch arrival sMin` (Theorem 5.3 with `B_lb`). -/
theorem ringleader_iteration_complexity_of_le {n d K : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (hn : 0 < n) {loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {μ : Fin n → Measure Ξ} [∀ i, IsProbabilityMeasure (μ i)]
    {σ L fStar B_lb ε sMin : ℝ}
    (hvar : BoundedStochasticVariance loss μ σ)
    (hsmooth : HasJointSmoothness L (localObj loss μ))
    (hlow : HasLowerBound fStar (globalObj loss μ))
    {arrival : ℕ → Fin n} (hfair : IsFairArrival arrival)
    (hB_pos : 0 < B_lb) (hB : B_lb ≤ infHarmonicBatch arrival sMin)
    (hε : 0 < ε) {x₀ : EuclideanSpace ℝ (Fin d)} (hK_pos : 0 < K)
    (hK : 32 * (n : ℝ) * L * suboptimalityGap (globalObj loss μ) fStar x₀ / ε +
        40 * L * suboptimalityGap (globalObj loss μ) fStar x₀ * σ ^ 2 /
          (B_lb * ε ^ 2) ≤ (K : ℝ)) :
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        (∫ ω, ‖gradient (globalObj loss μ)
            (ringleaderIter loss arrival
              (ringleaderStepsize n L ε B_lb σ) sMin x₀ k ω)‖ ^ 2
          ∂(sampleMeasure arrival μ)) ≤ ε := by
  have hL_pos : 0 < L := (hasJointSmoothness_iff.1 hsmooth).1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hK_real : (0 : ℝ) < K := Nat.cast_pos.2 hK_pos
  set γ := ringleaderStepsize n L ε B_lb σ with hγ_def
  have hγ_pos : 0 < γ := ringleaderStepsize_pos hn hL_pos hε hB_pos σ
  have hγ_le8 : γ ≤ 1 / (8 * (n : ℝ) * L) := ringleaderStepsize_le_inv_eight n L ε B_lb σ
  refine (ringleader_avg_grad_sq_le hn hvar hsmooth hlow hfair hB_pos hB
    hγ_pos hγ_le8 hK_pos x₀).trans ?_
  set Δ := suboptimalityGap (globalObj loss μ) fStar x₀
  have hΔ_nn : 0 ≤ Δ := by
    dsimp only [Δ]; rw [suboptimalityGap_apply]
    linarith [hasLowerBound_iff.1 hlow x₀]
  by_cases hσ : σ = 0
  · subst hσ
    have hγ_eq : γ = 1 / (8 * (n : ℝ) * L) := by
      rw [hγ_def, ringleaderStepsize_of_sigma_eq_zero]
    have hK1 : 32 * (n : ℝ) * L * Δ / ε ≤ (K : ℝ) := by
      simpa [Δ] using hK
    have hγK : 4 * Δ / ε ≤ γ * (K : ℝ) := by
      calc
        4 * Δ / ε = (1 / (8 * (n : ℝ) * L)) * (32 * (n : ℝ) * L * Δ / ε) := by
          field_simp [hn_pos.ne', hL_pos.ne', hε.ne']; ring
        _ ≤ γ * (K : ℝ) := by
          rw [← hγ_eq]; exact mul_le_mul_of_nonneg_left hK1 hγ_pos.le
    have hterm1 : 2 * Δ / (γ * (K : ℝ)) ≤ ε / 2 := by
      rw [div_le_div_iff₀ (mul_pos hγ_pos hK_real) zero_lt_two]
      have hmul := (div_le_iff₀ hε).1 hγK
      linarith
    have hterm2 : 5 * γ * L * (0 : ℝ) ^ 2 / B_lb = 0 := by ring
    linarith
  · have hσ_sq : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
    have hγ_eq : γ = min (1 / (8 * (n : ℝ) * L)) (ε * B_lb / (10 * L * σ ^ 2)) := by
      rw [hγ_def, ringleaderStepsize_of_sigma_ne_zero _ _ _ _ hσ]
    have hγ_le_noise : γ ≤ ε * B_lb / (10 * L * σ ^ 2) := by
      rw [hγ_eq]; exact min_le_right _ _
    have hterm2 : 5 * γ * L * σ ^ 2 / B_lb ≤ ε / 2 := by
      calc
        5 * γ * L * σ ^ 2 / B_lb
          ≤ 5 * (ε * B_lb / (10 * L * σ ^ 2)) * L * σ ^ 2 / B_lb := by
            gcongr
        _ = ε / 2 := by
            field_simp [hL_pos.ne', hσ_sq.ne', hB_pos.ne']; ring
    have hK1_nn : 0 ≤ 32 * (n : ℝ) * L * Δ / ε := by positivity
    have hK2_nn : 0 ≤ 40 * L * Δ * σ ^ 2 / (B_lb * ε ^ 2) := by positivity
    have hγK : 4 * Δ / ε ≤ γ * (K : ℝ) := by
      rw [hγ_eq]
      rcases min_cases (1 / (8 * (n : ℝ) * L)) (ε * B_lb / (10 * L * σ ^ 2)) with
        ⟨hmin, _⟩ | ⟨hmin, _⟩
      · rw [hmin]
        have hK1 : 32 * (n : ℝ) * L * Δ / ε ≤ (K : ℝ) := by linarith
        calc
          4 * Δ / ε = (1 / (8 * (n : ℝ) * L)) * (32 * (n : ℝ) * L * Δ / ε) := by
            field_simp [hn_pos.ne', hL_pos.ne', hε.ne']; ring
          _ ≤ (1 / (8 * (n : ℝ) * L)) * (K : ℝ) :=
            mul_le_mul_of_nonneg_left hK1 (by positivity)
      · rw [hmin]
        have hK2 : 40 * L * Δ * σ ^ 2 / (B_lb * ε ^ 2) ≤ (K : ℝ) := by linarith
        calc
          4 * Δ / ε = (ε * B_lb / (10 * L * σ ^ 2)) *
              (40 * L * Δ * σ ^ 2 / (B_lb * ε ^ 2)) := by
            field_simp [hL_pos.ne', hσ_sq.ne', hB_pos.ne', hε.ne']; ring
          _ ≤ (ε * B_lb / (10 * L * σ ^ 2)) * (K : ℝ) :=
            mul_le_mul_of_nonneg_left hK2 (by positivity)
    have hterm1 : 2 * Δ / (γ * (K : ℝ)) ≤ ε / 2 := by
      rw [div_le_div_iff₀ (mul_pos hγ_pos hK_real) zero_lt_two]
      have hmul := (div_le_iff₀ hε).1 hγK
      linarith
    linarith

/-- Iteration complexity of Ringleader ASGD in terms of `infHarmonicBatch arrival sMin`
(Theorem 5.3 of `paper.tex`). -/
theorem ringleader_iteration_complexity {n d K : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (hn : 0 < n) {loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {μ : Fin n → Measure Ξ} [∀ i, IsProbabilityMeasure (μ i)]
    {σ L fStar ε sMin : ℝ}
    (hvar : BoundedStochasticVariance loss μ σ)
    (hsmooth : HasJointSmoothness L (localObj loss μ))
    (hlow : HasLowerBound fStar (globalObj loss μ))
    {arrival : ℕ → Fin n} (hfair : IsFairArrival arrival)
    (hε : 0 < ε) {x₀ : EuclideanSpace ℝ (Fin d)} (hK_pos : 0 < K)
    (hK : 32 * (n : ℝ) * L * suboptimalityGap (globalObj loss μ) fStar x₀ / ε +
        40 * L * suboptimalityGap (globalObj loss μ) fStar x₀ * σ ^ 2 /
          (infHarmonicBatch arrival sMin * ε ^ 2) ≤ (K : ℝ)) :
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        (∫ ω, ‖gradient (globalObj loss μ)
            (ringleaderIter loss arrival
              (ringleaderStepsize n L ε (infHarmonicBatch arrival sMin) σ) sMin x₀ k ω)‖ ^ 2
          ∂(sampleMeasure arrival μ)) ≤ ε :=
  ringleader_iteration_complexity_of_le hn hvar hsmooth hlow hfair
    (lt_of_lt_of_le zero_lt_one (one_le_infHarmonicBatch hn hfair sMin))
    le_rfl hε hK_pos hK

/-- Existence of an `ε`-stationary iterate `x^k` (`k < K`) achieved by Ringleader ASGD within the
iteration budget of Theorem 5.3. -/
theorem exists_epsStationary_ringleaderIter {n d K : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (hn : 0 < n) {loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {μ : Fin n → Measure Ξ} [∀ i, IsProbabilityMeasure (μ i)]
    {σ L fStar B_lb ε sMin : ℝ}
    (hvar : BoundedStochasticVariance loss μ σ)
    (hsmooth : HasJointSmoothness L (localObj loss μ))
    (hlow : HasLowerBound fStar (globalObj loss μ))
    {arrival : ℕ → Fin n} (hfair : IsFairArrival arrival)
    (hB_pos : 0 < B_lb) (hB : B_lb ≤ infHarmonicBatch arrival sMin)
    (hε : 0 < ε) {x₀ : EuclideanSpace ℝ (Fin d)} (hK_pos : 0 < K)
    (hK : 32 * (n : ℝ) * L * suboptimalityGap (globalObj loss μ) fStar x₀ / ε +
        40 * L * suboptimalityGap (globalObj loss μ) fStar x₀ * σ ^ 2 /
          (B_lb * ε ^ 2) ≤ (K : ℝ)) :
    ∃ k < K, IsEpsStationary (sampleMeasure arrival μ) (globalObj loss μ) ε
      (ringleaderIter loss arrival (ringleaderStepsize n L ε B_lb σ) sMin x₀ k) := by
  have havg := ringleader_iteration_complexity_of_le hn hvar hsmooth hlow hfair
    hB_pos hB hε hK_pos hK
  set γ := ringleaderStepsize n L ε B_lb σ
  have hjs : IsJointSmooth L (localObj loss μ) := (hasJointSmoothness_iff.1 hsmooth).2
  by_contra hnone
  push Not at hnone
  have hgt : ∀ k ∈ Finset.range K,
      ε < ∫ ω, ‖gradient (globalObj loss μ) (ringleaderIter loss arrival γ sMin x₀ k ω)‖ ^ 2
          ∂(sampleMeasure arrival μ) := by
    intro k hk
    have hnot := hnone k (Finset.mem_range.1 hk)
    rw [isEpsStationary_iff] at hnot
    push Not at hnot
    exact hnot (integrable_norm_grad_globalObj_sq hn hvar hjs hfair γ sMin x₀ k)
  have hne : (Finset.range K).Nonempty := ⟨0, Finset.mem_range.2 hK_pos⟩
  have hsum_gt : (K : ℝ) * ε < ∑ k ∈ Finset.range K,
      (∫ ω, ‖gradient (globalObj loss μ) (ringleaderIter loss arrival γ sMin x₀ k ω)‖ ^ 2
        ∂(sampleMeasure arrival μ)) := by
    have h := Finset.sum_lt_sum_of_nonempty hne hgt
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h
  have hK_real : (0 : ℝ) < K := Nat.cast_pos.2 hK_pos
  have havg_gt := (mul_lt_mul_of_pos_left hsum_gt (inv_pos.2 hK_real))
  rw [inv_mul_cancel_left₀ hK_real.ne'] at havg_gt
  linarith

end IterationComplexity

end Papers.arxiv_2509_22860

end
