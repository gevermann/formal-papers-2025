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

public import Papers.arxiv_2509_22860.VarianceBound

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.L2Space

/-!
# One-Step Expected Smoothness Descent Lemma

Establishes the one-step expected smoothness descent inequality with table-delay control
(Lemma 5.1 and Appendix C.2) for Ringleader ASGD under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_22860.ringleader_descent_step_of_le`,
  `Papers.arxiv_2509_22860.ringleader_descent_step`.

## Source correspondence

- `paper.tex` (`arXiv:2509.22860`), Section 5.1 (`sec:convergence`), Lemma `lemma:descent`, and
  Appendix C.2 (`proof:descent`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_22860

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

section DescentHelpers

private theorem norm_add_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h1 : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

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

private theorem variance_le_of_le {n d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (hn : 0 < n) {loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {μ : Fin n → Measure Ξ} [∀ i, IsProbabilityMeasure (μ i)] {σ B_lb sMin : ℝ}
    (hvar : BoundedStochasticVariance loss μ σ)
    {arrival : ℕ → Fin n} (hfair : IsFairArrival arrival)
    (hB_pos : 0 < B_lb) (hB : B_lb ≤ infHarmonicBatch arrival sMin)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    (∫ ω, ‖ringleaderGradEst loss arrival γ sMin x₀ m ω -
        (n : ℝ)⁻¹ • ∑ i : Fin n,
          gradient (localObj loss μ i)
            (ringleaderIter loss arrival γ sMin x₀ (evalIterAt arrival sMin m i) ω)‖ ^ 2
      ∂(sampleMeasure arrival μ)) ≤
      σ ^ 2 / (B_lb * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine (ringleaderGradEst_variance_le_inf hn hvar hfair γ sMin x₀ m).trans ?_
  exact div_le_div_of_nonneg_left (sq_nonneg σ) (mul_pos hB_pos hn_pos)
    (mul_le_mul_of_nonneg_right hB hn_pos.le)

end DescentHelpers

/-! ### One-Step Descent Lemma with Table-Delay Control (Lemma 5.1) -/

section DescentLemma

/-- One-step expected smoothness descent bound for Ringleader ASGD with any positive lower bound
`0 < B_lb ≤ infHarmonicBatch arrival sMin` (Lemma 5.1, parameterized by `B_lb`). -/
theorem ringleader_descent_step_of_le {n d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (hn : 0 < n) {loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {μ : Fin n → Measure Ξ} [∀ i, IsProbabilityMeasure (μ i)] {σ L B_lb γ sMin : ℝ}
    (hvar : BoundedStochasticVariance loss μ σ)
    (hsmooth : HasJointSmoothness L (localObj loss μ))
    {arrival : ℕ → Fin n} (hfair : IsFairArrival arrival)
    (hB_pos : 0 < B_lb) (hB : B_lb ≤ infHarmonicBatch arrival sMin)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / (4 * L))
    (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    (∫ ω, globalObj loss μ (ringleaderIter loss arrival γ sMin x₀ (k + 1) ω)
        ∂(sampleMeasure arrival μ)) ≤
      (∫ ω, globalObj loss μ (ringleaderIter loss arrival γ sMin x₀ k ω)
          ∂(sampleMeasure arrival μ)) -
        (γ / 2) * (∫ ω, ‖gradient (globalObj loss μ)
            (ringleaderIter loss arrival γ sMin x₀ k ω)‖ ^ 2
          ∂(sampleMeasure arrival μ)) -
        (γ / 4) * (∫ ω, ‖(n : ℝ)⁻¹ • ∑ i : Fin n,
            gradient (localObj loss μ i)
              (ringleaderIter loss arrival γ sMin x₀
                (k - iterDelay arrival sMin k i) ω)‖ ^ 2
          ∂(sampleMeasure arrival μ)) +
        (γ * L ^ 2 / (2 * (n : ℝ))) * ∑ i : Fin n,
          (∫ ω, ‖ringleaderIter loss arrival γ sMin x₀ k ω -
              ringleaderIter loss arrival γ sMin x₀
                (k - iterDelay arrival sMin k i) ω‖ ^ 2
            ∂(sampleMeasure arrival μ)) +
        3 * γ ^ 2 * L * σ ^ 2 / (2 * B_lb) +
        γ ^ 2 * L * ∑ ℓ ∈ Finset.Ico (k - k % n) k,
          (∫ ω, ‖(n : ℝ)⁻¹ • ∑ i : Fin n,
              gradient (localObj loss μ i)
                (ringleaderIter loss arrival γ sMin x₀
                  (ℓ - iterDelay arrival sMin ℓ i) ω)‖ ^ 2
            ∂(sampleMeasure arrival μ)) := by
  rcases hasJointSmoothness_iff.1 hsmooth with ⟨hL_pos, hjs⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hLip : TauCeti.HasLipschitzGrad L (globalObj loss μ) (gradient (globalObj loss μ)) := by
    rw [globalObj_def]; exact hasLipschitzGrad_of_isJointSmooth hn hjs
  set P := sampleMeasure arrival μ
  let X : ℕ → (ℕ → Ξ) → EuclideanSpace ℝ (Fin d) :=
    fun m ↦ ringleaderIter loss arrival γ sMin x₀ m
  let gBar : ℕ → (ℕ → Ξ) → EuclideanSpace ℝ (Fin d) :=
    fun m ↦ ringleaderGradEst loss arrival γ sMin x₀ m
  let mGrad : ℕ → (ℕ → Ξ) → EuclideanSpace ℝ (Fin d) := fun m ω ↦
    (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (localObj loss μ i) (X (evalIterAt arrival sMin m i) ω)
  let err : ℕ → (ℕ → Ξ) → EuclideanSpace ℝ (Fin d) := fun m ω ↦ gBar m ω - mGrad m ω
  let gradF : ℕ → (ℕ → Ξ) → EuclideanSpace ℝ (Fin d) :=
    fun m ω ↦ gradient (globalObj loss μ) (X m ω)
  set k₀ := k - k % n
  simp_rw [sub_iterDelay_eq_evalIterAt hn hfair sMin]
  have hf_int : ∀ m, Integrable (fun ω ↦ globalObj loss μ (X m ω)) P :=
    fun m ↦ integrable_globalObj_ringleaderIter hn hvar hjs hfair γ sMin x₀ m
  have hX_lp : ∀ m, MemLp (X m) 2 P :=
    fun m ↦ memLp_ringleaderIter hn hvar hjs hfair γ sMin x₀ m
  have hgradF_lp : ∀ m, MemLp (gradF m) 2 P :=
    fun m ↦ memLp_grad_globalObj_ringleaderIter hn hvar hjs hfair γ sMin x₀ m
  have hgBar_lp : ∀ m, MemLp (gBar m) 2 P :=
    fun m ↦ memLp_ringleaderGradEst hn hvar hjs hfair γ sMin x₀ m
  have hmGrad_lp : ∀ m, MemLp (mGrad m) 2 P := fun m ↦
    (memLp_finset_sum Finset.univ fun i _ ↦
      memLp_grad_localObj_ringleaderIter hn hvar hjs hfair γ sMin x₀
        (evalIterAt arrival sMin m i) i).const_smul (n : ℝ)⁻¹
  have herr_lp : ∀ m, MemLp (err m) 2 P :=
    fun m ↦ memLp_centered_gradEst hn hvar hfair γ sMin x₀ m
  have hstep_f : (∫ ω, globalObj loss μ (X (k + 1) ω) ∂P) ≤
      (∫ ω, globalObj loss μ (X k ω) ∂P) - γ * (∫ ω, ⟪gradF k ω, gBar k ω⟫ ∂P) +
        (γ ^ 2 * L / 2) * (∫ ω, ‖gBar k ω‖ ^ 2 ∂P) := by
    have hin_int : Integrable (fun ω ↦ ⟪gradF k ω, gBar k ω⟫) P :=
      (hgradF_lp k).integrable_inner (hgBar_lp k)
    have hg_sq_int : Integrable (fun ω ↦ ‖gBar k ω‖ ^ 2) P :=
      integrable_sq_of_memLp (hgBar_lp k)
    have hrhs_int : Integrable (fun ω ↦ globalObj loss μ (X k ω) -
        γ * ⟪gradF k ω, gBar k ω⟫ + (γ ^ 2 * L / 2) * ‖gBar k ω‖ ^ 2) P :=
      ((hf_int k).sub (hin_int.const_mul γ)).add (hg_sq_int.const_mul (γ ^ 2 * L / 2))
    have hmono : (∫ ω, globalObj loss μ (X (k + 1) ω) ∂P) ≤
        ∫ ω, (globalObj loss μ (X k ω) - γ * ⟪gradF k ω, gBar k ω⟫ +
          (γ ^ 2 * L / 2) * ‖gBar k ω‖ ^ 2) ∂P := by
      refine integral_mono (hf_int (k + 1)) hrhs_int fun ω ↦ ?_
      have hquad := hLip.apply_le_add_inner_add_div_norm_sq (X k ω) (X (k + 1) ω)
      have hsub : X (k + 1) ω - X k ω = -(γ • gBar k ω) := by
        dsimp only [X, gBar]
        rw [ringleaderIter_succ hn loss hfair γ sMin x₀ k ω]
        abel
      rw [hsub, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
        Real.norm_of_nonneg hγ0, mul_pow] at hquad
      linarith
    have hsub_int : Integrable
        (fun ω ↦ globalObj loss μ (X k ω) - γ * ⟪gradF k ω, gBar k ω⟫) P :=
      (hf_int k).sub (hin_int.const_mul γ)
    have hint_eq : (∫ ω, (globalObj loss μ (X k ω) - γ * ⟪gradF k ω, gBar k ω⟫ +
          (γ ^ 2 * L / 2) * ‖gBar k ω‖ ^ 2) ∂P) =
        (∫ ω, globalObj loss μ (X k ω) ∂P) - γ * (∫ ω, ⟪gradF k ω, gBar k ω⟫ ∂P) +
          (γ ^ 2 * L / 2) * (∫ ω, ‖gBar k ω‖ ^ 2 ∂P) := by
      rw [integral_add hsub_int (hg_sq_int.const_mul (γ ^ 2 * L / 2)),
        integral_sub (hf_int k) (hin_int.const_mul γ),
        integral_const_mul, integral_const_mul]
    exact hmono.trans_eq hint_eq
  have hinner_decomp : (∫ ω, ⟪gradF k ω, gBar k ω⟫ ∂P) =
      (∫ ω, ⟪gradF k ω, mGrad k ω⟫ ∂P) + (∫ ω, ⟪gradF k ω - gradF k₀ ω, err k ω⟫ ∂P) := by
    have hi1 : Integrable (fun ω ↦ ⟪gradF k ω, mGrad k ω⟫) P :=
      (hgradF_lp k).integrable_inner (hmGrad_lp k)
    have hi2 : Integrable (fun ω ↦ ⟪gradF k ω - gradF k₀ ω, err k ω⟫) P :=
      ((hgradF_lp k).sub (hgradF_lp k₀)).integrable_inner (herr_lp k)
    have hi3 : Integrable (fun ω ↦ ⟪gradF k₀ ω, err k ω⟫) P :=
      (hgradF_lp k₀).integrable_inner (herr_lp k)
    have hi12 : Integrable (fun ω ↦ ⟪gradF k ω, mGrad k ω⟫ +
        ⟪gradF k ω - gradF k₀ ω, err k ω⟫) P := hi1.add hi2
    have hpt : (fun ω ↦ ⟪gradF k ω, gBar k ω⟫) = fun ω ↦
        (⟪gradF k ω, mGrad k ω⟫ + ⟪gradF k ω - gradF k₀ ω, err k ω⟫) +
          ⟪gradF k₀ ω, err k ω⟫ := by
      ext ω
      have hg_eq : gBar k ω = mGrad k ω + err k ω := (add_sub_cancel _ _).symm
      have hf_eq : gradF k ω = (gradF k ω - gradF k₀ ω) + gradF k₀ ω := (sub_add_cancel _ _).symm
      rw [hg_eq, inner_add_right]
      conv_lhs => enter [2]; rw [hf_eq]
      rw [inner_add_left, add_assoc]
    have hzero : (∫ ω, ⟪gradF k₀ ω, err k ω⟫ ∂P) = 0 :=
      integral_inner_grad_roundStart_gradEst_sub_eq_zero hn hvar hjs hfair γ sMin x₀ k
    rw [hpt, integral_add hi12 hi3, integral_add hi1 hi2, hzero, add_zero]
  have hT1 : -γ * (∫ ω, ⟪gradF k ω, mGrad k ω⟫ ∂P) ≤
      -(γ / 2) * (∫ ω, ‖gradF k ω‖ ^ 2 ∂P) - (γ / 2) * (∫ ω, ‖mGrad k ω‖ ^ 2 ∂P) +
        (γ * L ^ 2 / (2 * (n : ℝ))) * ∑ i : Fin n,
          (∫ ω, ‖X k ω - X (evalIterAt arrival sMin k i) ω‖ ^ 2 ∂P) := by
    have hin_int : Integrable (fun ω ↦ ⟪gradF k ω, mGrad k ω⟫) P :=
      (hgradF_lp k).integrable_inner (hmGrad_lp k)
    have hgF_sq : Integrable (fun ω ↦ ‖gradF k ω‖ ^ 2) P :=
      integrable_sq_of_memLp (hgradF_lp k)
    have hm_sq : Integrable (fun ω ↦ ‖mGrad k ω‖ ^ 2) P :=
      integrable_sq_of_memLp (hmGrad_lp k)
    have hdiff_sq : ∀ i : Fin n,
        Integrable (fun ω ↦ ‖X k ω - X (evalIterAt arrival sMin k i) ω‖ ^ 2) P :=
      fun i ↦ integrable_sq_of_memLp ((hX_lp k).sub (hX_lp (evalIterAt arrival sMin k i)))
    have hsum_sq : Integrable
        (fun ω ↦ ∑ i : Fin n, ‖X k ω - X (evalIterAt arrival sMin k i) ω‖ ^ 2) P :=
      integrable_finsetSum Finset.univ fun i _ ↦ hdiff_sq i
    have hsub_sq : Integrable (fun ω ↦ -‖gradF k ω‖ ^ 2 - ‖mGrad k ω‖ ^ 2) P :=
      (hgF_sq.neg).sub hm_sq
    have hmono : (∫ ω, (-2 * ⟪gradF k ω, mGrad k ω⟫) ∂P) ≤
        ∫ ω, (-‖gradF k ω‖ ^ 2 - ‖mGrad k ω‖ ^ 2 +
          L ^ 2 / (n : ℝ) * ∑ i : Fin n, ‖X k ω - X (evalIterAt arrival sMin k i) ω‖ ^ 2) ∂P := by
      refine integral_mono (hin_int.const_mul (-2))
        (hsub_sq.add (hsum_sq.const_mul (L ^ 2 / (n : ℝ)))) fun ω ↦ ?_
      have hpol := norm_sub_sq_real (gradF k ω) (mGrad k ω)
      have hjs_pt : ‖gradF k ω - mGrad k ω‖ ^ 2 ≤
          L ^ 2 / (n : ℝ) * ∑ i : Fin n, ‖X k ω - X (evalIterAt arrival sMin k i) ω‖ ^ 2 := by
        dsimp only [gradF, mGrad]
        rw [globalObj_def]
        exact (isJointSmooth_iff.1 hjs).2.2 (X k ω) (fun i ↦ X (evalIterAt arrival sMin k i) ω)
      linarith
    have hint_rhs : (∫ ω, (-‖gradF k ω‖ ^ 2 - ‖mGrad k ω‖ ^ 2 +
          L ^ 2 / (n : ℝ) * ∑ i : Fin n, ‖X k ω - X (evalIterAt arrival sMin k i) ω‖ ^ 2) ∂P) =
        -(∫ ω, ‖gradF k ω‖ ^ 2 ∂P) - (∫ ω, ‖mGrad k ω‖ ^ 2 ∂P) +
          L ^ 2 / (n : ℝ) * ∑ i : Fin n,
            (∫ ω, ‖X k ω - X (evalIterAt arrival sMin k i) ω‖ ^ 2 ∂P) := by
      rw [integral_add hsub_sq (hsum_sq.const_mul (L ^ 2 / (n : ℝ))),
        integral_sub (f := fun ω ↦ -‖gradF k ω‖ ^ 2) (g := fun ω ↦ ‖mGrad k ω‖ ^ 2)
          hgF_sq.neg hm_sq,
        integral_neg, integral_const_mul,
        integral_finsetSum Finset.univ fun i _ ↦ hdiff_sq i]
    rw [integral_const_mul, hint_rhs] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono (div_nonneg hγ0 zero_le_two)
    have heq1 : (γ / 2) * (-2 * ∫ ω, ⟪gradF k ω, mGrad k ω⟫ ∂P) =
        -γ * ∫ ω, ⟪gradF k ω, mGrad k ω⟫ ∂P := by ring
    have heq2 : (γ / 2) * (-(∫ ω, ‖gradF k ω‖ ^ 2 ∂P) - (∫ ω, ‖mGrad k ω‖ ^ 2 ∂P) +
          L ^ 2 / (n : ℝ) * ∑ i : Fin n,
            (∫ ω, ‖X k ω - X (evalIterAt arrival sMin k i) ω‖ ^ 2 ∂P)) =
        -(γ / 2) * (∫ ω, ‖gradF k ω‖ ^ 2 ∂P) - (γ / 2) * (∫ ω, ‖mGrad k ω‖ ^ 2 ∂P) +
          (γ * L ^ 2 / (2 * (n : ℝ))) * ∑ i : Fin n,
            (∫ ω, ‖X k ω - X (evalIterAt arrival sMin k i) ω‖ ^ 2 ∂P) := by ring
    linarith
  have hT2 : -γ * (∫ ω, ⟪gradF k ω - gradF k₀ ω, err k ω⟫ ∂P) ≤
      (γ ^ 2 * L / 2) * ∑ ℓ ∈ Finset.Ico k₀ k,
        ((∫ ω, ‖gBar ℓ ω‖ ^ 2 ∂P) + (∫ ω, ‖err k ω‖ ^ 2 ∂P)) := by
    have hin_int : Integrable (fun ω ↦ ⟪gradF k ω - gradF k₀ ω, err k ω⟫) P :=
      ((hgradF_lp k).sub (hgradF_lp k₀)).integrable_inner (herr_lp k)
    have hterm_int : ∀ ℓ ∈ Finset.Ico k₀ k,
        Integrable (fun ω ↦ ‖gBar ℓ ω‖ ^ 2 + ‖err k ω‖ ^ 2) P :=
      fun ℓ _ ↦ (integrable_sq_of_memLp (hgBar_lp ℓ)).add (integrable_sq_of_memLp (herr_lp k))
    have hmono : (∫ ω, (-⟪gradF k ω - gradF k₀ ω, err k ω⟫) ∂P) ≤
        ∫ ω, ((L * γ / 2) * ∑ ℓ ∈ Finset.Ico k₀ k, (‖gBar ℓ ω‖ ^ 2 + ‖err k ω‖ ^ 2)) ∂P := by
      refine integral_mono hin_int.neg
        ((integrable_finsetSum (Finset.Ico k₀ k) hterm_int).const_mul (L * γ / 2)) fun ω ↦ ?_
      have hcs : -⟪gradF k ω - gradF k₀ ω, err k ω⟫ ≤
          ‖gradF k ω - gradF k₀ ω‖ * ‖err k ω‖ := by
        have h := real_inner_le_norm (-(gradF k ω - gradF k₀ ω)) (err k ω)
        rwa [inner_neg_left, norm_neg] at h
      have hlip_pt : ‖gradF k ω - gradF k₀ ω‖ ≤ L * ‖X k ω - X k₀ ω‖ :=
        hLip.lipschitz (X k ω) (X k₀ ω)
      have htel : ‖X k ω - X k₀ ω‖ ≤ γ * ∑ ℓ ∈ Finset.Ico k₀ k, ‖gBar ℓ ω‖ := by
        dsimp only [X, gBar]
        rw [ringleaderIter_sub_eq hn loss hfair γ sMin x₀ (Nat.sub_le k (k % n)) ω,
          norm_neg, norm_smul, Real.norm_of_nonneg hγ0]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) hγ0
      have hprod : ‖gradF k ω - gradF k₀ ω‖ * ‖err k ω‖ ≤
          L * (γ * ∑ ℓ ∈ Finset.Ico k₀ k, ‖gBar ℓ ω‖) * ‖err k ω‖ :=
        mul_le_mul_of_nonneg_right
          (hlip_pt.trans (mul_le_mul_of_nonneg_left htel hL_pos.le)) (norm_nonneg _)
      have hyoung : ∑ ℓ ∈ Finset.Ico k₀ k, ‖gBar ℓ ω‖ * ‖err k ω‖ ≤
          (1 / 2 : ℝ) * ∑ ℓ ∈ Finset.Ico k₀ k, (‖gBar ℓ ω‖ ^ 2 + ‖err k ω‖ ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ℓ _ ↦ ?_
        nlinarith [sq_nonneg (‖gBar ℓ ω‖ - ‖err k ω‖)]
      have hrew : L * (γ * ∑ ℓ ∈ Finset.Ico k₀ k, ‖gBar ℓ ω‖) * ‖err k ω‖ =
          L * γ * ∑ ℓ ∈ Finset.Ico k₀ k, ‖gBar ℓ ω‖ * ‖err k ω‖ := by
        calc
          L * (γ * ∑ ℓ ∈ Finset.Ico k₀ k, ‖gBar ℓ ω‖) * ‖err k ω‖
            = L * γ * ((∑ ℓ ∈ Finset.Ico k₀ k, ‖gBar ℓ ω‖) * ‖err k ω‖) := by ring
          _ = L * γ * ∑ ℓ ∈ Finset.Ico k₀ k, ‖gBar ℓ ω‖ * ‖err k ω‖ := by
            rw [Finset.sum_mul]
      calc
        -⟪gradF k ω - gradF k₀ ω, err k ω⟫
          ≤ L * γ * ∑ ℓ ∈ Finset.Ico k₀ k, ‖gBar ℓ ω‖ * ‖err k ω‖ :=
            (hcs.trans hprod).trans_eq hrew
        _ ≤ L * γ * ((1 / 2 : ℝ) * ∑ ℓ ∈ Finset.Ico k₀ k, (‖gBar ℓ ω‖ ^ 2 + ‖err k ω‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hyoung (mul_nonneg hL_pos.le hγ0)
        _ = (L * γ / 2) * ∑ ℓ ∈ Finset.Ico k₀ k, (‖gBar ℓ ω‖ ^ 2 + ‖err k ω‖ ^ 2) := by ring
    rw [integral_neg, integral_const_mul,
      integral_finsetSum (Finset.Ico k₀ k) hterm_int] at hmono
    have hsum_eq : ∑ ℓ ∈ Finset.Ico k₀ k, (∫ ω, (‖gBar ℓ ω‖ ^ 2 + ‖err k ω‖ ^ 2) ∂P) =
        ∑ ℓ ∈ Finset.Ico k₀ k, ((∫ ω, ‖gBar ℓ ω‖ ^ 2 ∂P) + (∫ ω, ‖err k ω‖ ^ 2 ∂P)) :=
      Finset.sum_congr rfl fun ℓ _ ↦
        integral_add (integrable_sq_of_memLp (hgBar_lp ℓ)) (integrable_sq_of_memLp (herr_lp k))
    rw [hsum_eq] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono hγ0
    linarith
  have herr_var : ∀ m, (∫ ω, ‖err m ω‖ ^ 2 ∂P) ≤ σ ^ 2 / (B_lb * (n : ℝ)) :=
    fun m ↦ variance_le_of_le hn hvar hfair hB_pos hB γ x₀ m
  have hgBar_var : ∀ m, (∫ ω, ‖gBar m ω‖ ^ 2 ∂P) ≤
      2 * (∫ ω, ‖mGrad m ω‖ ^ 2 ∂P) + 2 * (σ ^ 2 / (B_lb * (n : ℝ))) := fun m ↦ by
    have hm_sq := integrable_sq_of_memLp (hmGrad_lp m)
    have he_sq := integrable_sq_of_memLp (herr_lp m)
    have hmono : (∫ ω, ‖gBar m ω‖ ^ 2 ∂P) ≤
        ∫ ω, (2 * ‖mGrad m ω‖ ^ 2 + 2 * ‖err m ω‖ ^ 2) ∂P := by
      refine integral_mono (integrable_sq_of_memLp (hgBar_lp m))
        ((hm_sq.const_mul 2).add (he_sq.const_mul 2)) fun ω ↦ ?_
      have heq : gBar m ω = mGrad m ω + err m ω := (add_sub_cancel _ _).symm
      rw [heq]
      exact norm_add_sq_le_two_mul _ _
    rw [integral_add (hm_sq.const_mul 2) (he_sq.const_mul 2),
      integral_const_mul, integral_const_mul] at hmono
    linarith [herr_var m]
  have hsum_Ico : (γ ^ 2 * L / 2) * ∑ ℓ ∈ Finset.Ico k₀ k,
        ((∫ ω, ‖gBar ℓ ω‖ ^ 2 ∂P) + (∫ ω, ‖err k ω‖ ^ 2 ∂P)) ≤
      γ ^ 2 * L * ∑ ℓ ∈ Finset.Ico k₀ k, (∫ ω, ‖mGrad ℓ ω‖ ^ 2 ∂P) +
        (3 * ((k % n : ℕ) : ℝ) / 2) * (γ ^ 2 * L * (σ ^ 2 / (B_lb * (n : ℝ)))) := by
    have hle : ∑ ℓ ∈ Finset.Ico k₀ k, ((∫ ω, ‖gBar ℓ ω‖ ^ 2 ∂P) + (∫ ω, ‖err k ω‖ ^ 2 ∂P)) ≤
        ∑ ℓ ∈ Finset.Ico k₀ k,
          (2 * (∫ ω, ‖mGrad ℓ ω‖ ^ 2 ∂P) + 3 * (σ ^ 2 / (B_lb * (n : ℝ)))) :=
      Finset.sum_le_sum fun ℓ _ ↦ by linarith [hgBar_var ℓ, herr_var k]
    have hcard : (Finset.Ico k₀ k).card = k % n := by
      have hmod_le : k % n ≤ k := Nat.mod_le k n
      rw [Nat.card_Ico]; dsimp only [k₀]; omega
    have hsplit : ∑ ℓ ∈ Finset.Ico k₀ k,
          (2 * (∫ ω, ‖mGrad ℓ ω‖ ^ 2 ∂P) + 3 * (σ ^ 2 / (B_lb * (n : ℝ)))) =
        2 * ∑ ℓ ∈ Finset.Ico k₀ k, (∫ ω, ‖mGrad ℓ ω‖ ^ 2 ∂P) +
          ((k % n : ℕ) : ℝ) * (3 * (σ ^ 2 / (B_lb * (n : ℝ)))) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hcard, nsmul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_left (hle.trans_eq hsplit) (by positivity : 0 ≤ γ ^ 2 * L / 2)
    have hrew : (γ ^ 2 * L / 2) * (2 * ∑ ℓ ∈ Finset.Ico k₀ k, (∫ ω, ‖mGrad ℓ ω‖ ^ 2 ∂P) +
          ((k % n : ℕ) : ℝ) * (3 * (σ ^ 2 / (B_lb * (n : ℝ))))) =
        γ ^ 2 * L * ∑ ℓ ∈ Finset.Ico k₀ k, (∫ ω, ‖mGrad ℓ ω‖ ^ 2 ∂P) +
          (3 * ((k % n : ℕ) : ℝ) / 2) * (γ ^ 2 * L * (σ ^ 2 / (B_lb * (n : ℝ)))) := by
      ring
    exact hmul.trans_eq hrew
  have hsigma_bound : (3 * ((k % n : ℕ) : ℝ) / 2) * (γ ^ 2 * L * (σ ^ 2 / (B_lb * (n : ℝ)))) +
        γ ^ 2 * L * (σ ^ 2 / (B_lb * (n : ℝ))) ≤
      3 * γ ^ 2 * L * σ ^ 2 / (2 * B_lb) := by
    have hmod_lt : ((k % n : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.mod_lt k hn)
    have hfrac : (3 * ((k % n : ℕ) : ℝ) + 2) / (2 * (n : ℝ)) ≤ 3 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hnonneg : 0 ≤ γ ^ 2 * L * σ ^ 2 / B_lb := by positivity
    have heq1 : (3 * ((k % n : ℕ) : ℝ) / 2) * (γ ^ 2 * L * (σ ^ 2 / (B_lb * (n : ℝ)))) +
          γ ^ 2 * L * (σ ^ 2 / (B_lb * (n : ℝ))) =
        ((3 * ((k % n : ℕ) : ℝ) + 2) / (2 * (n : ℝ))) * (γ ^ 2 * L * σ ^ 2 / B_lb) := by
      field_simp [hn_pos.ne', hB_pos.ne']
    have heq2 : (3 / 2 : ℝ) * (γ ^ 2 * L * σ ^ 2 / B_lb) =
        3 * γ ^ 2 * L * σ ^ 2 / (2 * B_lb) := by ring
    rw [heq1, ← heq2]
    exact mul_le_mul_of_nonneg_right hfrac hnonneg
  have hm_coeff : -(γ / 2) * (∫ ω, ‖mGrad k ω‖ ^ 2 ∂P) +
        γ ^ 2 * L * (∫ ω, ‖mGrad k ω‖ ^ 2 ∂P) ≤
      -(γ / 4) * (∫ ω, ‖mGrad k ω‖ ^ 2 ∂P) := by
    have hm_nn : 0 ≤ ∫ ω, ‖mGrad k ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hγL : γ * L ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_right hγ hL_pos.le).trans_eq (by field_simp [hL_pos.ne'])
    have hγ2L : γ ^ 2 * L ≤ γ / 4 := by nlinarith
    nlinarith
  have hgBar_k_scaled : (γ ^ 2 * L / 2) * (∫ ω, ‖gBar k ω‖ ^ 2 ∂P) ≤
      γ ^ 2 * L * (∫ ω, ‖mGrad k ω‖ ^ 2 ∂P) +
        γ ^ 2 * L * (σ ^ 2 / (B_lb * (n : ℝ))) := by
    have hmul := mul_le_mul_of_nonneg_left (hgBar_var k) (by positivity : 0 ≤ γ ^ 2 * L / 2)
    linarith
  have hstep_f_exp : (∫ ω, globalObj loss μ (X (k + 1) ω) ∂P) ≤
      (∫ ω, globalObj loss μ (X k ω) ∂P) +
        (-γ * (∫ ω, ⟪gradF k ω, mGrad k ω⟫ ∂P)) +
        (-γ * (∫ ω, ⟪gradF k ω - gradF k₀ ω, err k ω⟫ ∂P)) +
        (γ ^ 2 * L / 2) * (∫ ω, ‖gBar k ω‖ ^ 2 ∂P) := by
    have heq : (∫ ω, globalObj loss μ (X k ω) ∂P) - γ * (∫ ω, ⟪gradF k ω, gBar k ω⟫ ∂P) +
          (γ ^ 2 * L / 2) * (∫ ω, ‖gBar k ω‖ ^ 2 ∂P) =
        (∫ ω, globalObj loss μ (X k ω) ∂P) +
          (-γ * (∫ ω, ⟪gradF k ω, mGrad k ω⟫ ∂P)) +
          (-γ * (∫ ω, ⟪gradF k ω - gradF k₀ ω, err k ω⟫ ∂P)) +
          (γ ^ 2 * L / 2) * (∫ ω, ‖gBar k ω‖ ^ 2 ∂P) := by
      rw [hinner_decomp]; ring
    linarith [hstep_f]
  dsimp only [X, gradF, mGrad] at hstep_f_exp hT1 hT2 hsum_Ico hm_coeff hgBar_k_scaled
  linarith [hstep_f_exp, hT1, hT2, hsum_Ico, hgBar_k_scaled, hsigma_bound, hm_coeff]

/-- One-step expected smoothness descent bound for Ringleader ASGD (Lemma 5.1 of `paper.tex`). -/
theorem ringleader_descent_step {n d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (hn : 0 < n) {loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {μ : Fin n → Measure Ξ} [∀ i, IsProbabilityMeasure (μ i)] {σ L γ : ℝ}
    (hvar : BoundedStochasticVariance loss μ σ)
    (hsmooth : HasJointSmoothness L (localObj loss μ))
    {arrival : ℕ → Fin n} (hfair : IsFairArrival arrival)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / (4 * L))
    (sMin : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    (∫ ω, globalObj loss μ (ringleaderIter loss arrival γ sMin x₀ (k + 1) ω)
        ∂(sampleMeasure arrival μ)) ≤
      (∫ ω, globalObj loss μ (ringleaderIter loss arrival γ sMin x₀ k ω)
          ∂(sampleMeasure arrival μ)) -
        (γ / 2) * (∫ ω, ‖gradient (globalObj loss μ)
            (ringleaderIter loss arrival γ sMin x₀ k ω)‖ ^ 2
          ∂(sampleMeasure arrival μ)) -
        (γ / 4) * (∫ ω, ‖(n : ℝ)⁻¹ • ∑ i : Fin n,
            gradient (localObj loss μ i)
              (ringleaderIter loss arrival γ sMin x₀
                (k - iterDelay arrival sMin k i) ω)‖ ^ 2
          ∂(sampleMeasure arrival μ)) +
        (γ * L ^ 2 / (2 * (n : ℝ))) * ∑ i : Fin n,
          (∫ ω, ‖ringleaderIter loss arrival γ sMin x₀ k ω -
              ringleaderIter loss arrival γ sMin x₀
                (k - iterDelay arrival sMin k i) ω‖ ^ 2
            ∂(sampleMeasure arrival μ)) +
        3 * γ ^ 2 * L * σ ^ 2 / (2 * infHarmonicBatch arrival sMin) +
        γ ^ 2 * L * ∑ ℓ ∈ Finset.Ico (k - k % n) k,
          (∫ ω, ‖(n : ℝ)⁻¹ • ∑ i : Fin n,
              gradient (localObj loss μ i)
                (ringleaderIter loss arrival γ sMin x₀
                  (ℓ - iterDelay arrival sMin ℓ i) ω)‖ ^ 2
            ∂(sampleMeasure arrival μ)) :=
  ringleader_descent_step_of_le hn hvar hsmooth hfair
    (lt_of_lt_of_le zero_lt_one (one_le_infHarmonicBatch hn hfair sMin))
    le_rfl hγ0 hγ x₀ k

end DescentLemma

end Papers.arxiv_2509_22860

end
