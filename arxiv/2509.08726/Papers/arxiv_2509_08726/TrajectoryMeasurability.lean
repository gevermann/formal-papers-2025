module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luo Luo, Xue Cui, Tingkai Jia, and Cheng Chen, "Decentralized Stochastic Nonconvex Optimization
under the $(L_0,L_1)$-Smoothness", arXiv:2509.08726, https://arxiv.org/abs/2509.08726,
DOI: 10.1145/3770855.3817843. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Papers.arxiv_2509_08726.StochasticDescent

/-!
# Trajectory Measurability, Causal Independence, and Integrability

Formalization of the prefix-indexed trajectory factorization, causal independence of future
mini-batch samples from past iterates, and `L¹`/`L²` trajectory integrability for DNSGD
(`Algorithm 2`) from Luo Luo, Xue Cui, Tingkai Jia, and Cheng Chen, *Decentralized Stochastic
Nonconvex Optimization under the $(L_0,L_1)$-Smoothness* (`arXiv:2509.08726`,
`sample-sigconf.tex`):

- **Causal prefix factorization**: `Papers.arxiv_2509_08726.trajOfPrefix`,
  `Papers.arxiv_2509_08726.dnsgdTrajectory_eq_trajOfPrefix`,
  `Papers.arxiv_2509_08726.stateOfPrev`,
  `Papers.arxiv_2509_08726.dnsgdTrajectory_fst_eq_stateOfPrev`,
  `Papers.arxiv_2509_08726.indepFun_prevSamples_currSample`, and
  `Papers.arxiv_2509_08726.integral_comp_indep_le`.
- **Trajectory integrability**: `Papers.arxiv_2509_08726.dnsgdTrajectory_integrable_terms`.

## Main declarations

- `Papers.arxiv_2509_08726.trajOfPrefix`
- `Papers.arxiv_2509_08726.dnsgdTrajectory_eq_trajOfPrefix`
- `Papers.arxiv_2509_08726.stateOfPrev`
- `Papers.arxiv_2509_08726.dnsgdTrajectory_fst_eq_stateOfPrev`
- `Papers.arxiv_2509_08726.measurable_trajOfPrefix_pi`
- `Papers.arxiv_2509_08726.measurable_stateOfPrev_pi`
- `Papers.arxiv_2509_08726.indepFun_prevSamples_currSample`
- `Papers.arxiv_2509_08726.integral_comp_indep_le`
- `Papers.arxiv_2509_08726.dnsgdTrajectory_integrable_terms`

## Source correspondence

`sample-sigconf.tex`:
- Section 3, Algorithm 2 (`\label{alg:DNSGD}`, lines 269--308) and Appendix E (`\label{sub-G}`,
  lines 1161--1189).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Gradient InnerProductSpace ENNReal

namespace Papers.arxiv_2509_08726

section TrajectoryExpectations

variable {Ω ι E Ξ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
variable [MeasurableSpace Ξ]

/-- Prefix-indexed trajectory evaluation depending only on samples `0, ..., t`. -/
noncomputable def trajOfPrefix (W : Matrix ι ι ℝ) (hW : W.IsHermitian)
    (gradF : ι → E → Ξ → E) (x₀ : E) (η : ℝ) (K_hat K b : ℕ) :
    (t : ℕ) → (Fin (t + 1) → ι → Fin b → Ξ) →
      (PiLp 2 fun _ : ι ↦ E) × (PiLp 2 fun _ : ι ↦ E) × (PiLp 2 fun _ : ι ↦ E)
  | 0 => fun ξ₀ ↦
    let X₀ : PiLp 2 fun _ : ι ↦ E := WithLp.toLp 2 fun _ ↦ x₀
    let G₀ := dnsgdInitGrad gradF x₀ b (ξ₀ 0)
    (X₀, Matrix.accGossip W hW G₀ K_hat, G₀)
  | t + 1 => fun ξ_hist ↦
    let s := trajOfPrefix W hW gradF x₀ η K_hat K b t (fun r ↦ ξ_hist r.castSucc)
    let X₁ := dnsgdNextState W hW η K s.1 s.2.1
    let G₁ := dnsgdBatchGrad gradF X₁ b (ξ_hist (Fin.last (t + 1)))
    (X₁, dnsgdNextGradTracker W hW K s.2.1 s.2.2 G₁, G₁)

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace Ξ] in
/-- `dnsgdTrajectory` at step `t` equals `trajOfPrefix t` evaluated on the first `t + 1`
sample slices. -/
theorem dnsgdTrajectory_eq_trajOfPrefix (W : Matrix ι ι ℝ) (hW : W.IsHermitian)
    (gradF : ι → E → Ξ → E) (x₀ : E) (η : ℝ) (K_hat K b : ℕ)
    (ξ : ℕ → ι → Fin b → Ξ) (t : ℕ) :
    dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ t =
      trajOfPrefix W hW gradF x₀ η K_hat K b t (fun r ↦ ξ r.1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [dnsgdTrajectory_succ, trajOfPrefix]
    dsimp only
    rw [ih]
    rfl

/-- State iterate `X^t` as a deterministic function of samples `0, ..., t - 1`. -/
noncomputable def stateOfPrev (W : Matrix ι ι ℝ) (hW : W.IsHermitian)
    (gradF : ι → E → Ξ → E) (x₀ : E) (η : ℝ) (K_hat K b : ℕ) :
    (t : ℕ) → (Fin t → ι → Fin b → Ξ) → PiLp 2 fun _ : ι ↦ E
  | 0 => fun _ ↦ WithLp.toLp 2 fun _ ↦ x₀
  | t + 1 => fun ξ_hist ↦
    let s := trajOfPrefix W hW gradF x₀ η K_hat K b t ξ_hist
    dnsgdNextState W hW η K s.1 s.2.1

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace Ξ] in
/-- Definitional unfolding of `stateOfPrev` at step `t + 1`. -/
theorem stateOfPrev_succ (W : Matrix ι ι ℝ) (hW : W.IsHermitian)
    (gradF : ι → E → Ξ → E) (x₀ : E) (η : ℝ) (K_hat K b t : ℕ)
    (ξ_hist : Fin (t + 1) → ι → Fin b → Ξ) :
    stateOfPrev W hW gradF x₀ η K_hat K b (t + 1) ξ_hist =
      let s := trajOfPrefix W hW gradF x₀ η K_hat K b t ξ_hist
      dnsgdNextState W hW η K s.1 s.2.1 := rfl

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace Ξ] in
theorem dnsgdTrajectory_fst_eq_stateOfPrev (W : Matrix ι ι ℝ) (hW : W.IsHermitian)
    (gradF : ι → E → Ξ → E) (x₀ : E) (η : ℝ) (K_hat K b : ℕ)
    (ξ : ℕ → ι → Fin b → Ξ) (t : ℕ) :
    (dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ t).1 =
      stateOfPrev W hW gradF x₀ η K_hat K b t (fun r ↦ ξ r.1) := by
  cases t with
  | zero => rfl
  | succ t =>
    rw [dnsgdTrajectory_succ, stateOfPrev]
    dsimp only
    rw [dnsgdTrajectory_eq_trajOfPrefix]

private theorem measurable_normalizedVec : Measurable (normalizedVec : E → E) := by
  classical
  have h_eq : (normalizedVec : E → E) = fun v ↦ if v = 0 then 0 else ‖v‖⁻¹ • v := by
    ext v
    simp [normalizedVec]
  rw [h_eq]
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  exact (continuous_norm.measurable.inv).smul measurable_id

omit [CompleteSpace E] in
/-- Measurability of `K`-round Chebyshev-accelerated gossip in coordinate space `ι → E`. -/
theorem measurable_accGossip_pi (W : Matrix ι ι ℝ) (hW : W.IsHermitian) (K : ℕ) :
    Measurable (fun Y : ι → E ↦ (Matrix.accGossip W hW (WithLp.toLp 2 Y) K).ofLp) := by
  let ηg : ℝ := Matrix.chebyshevGossipParam (Matrix.secondLargestEigenvalue hW)
  have haux : ∀ k : ℕ,
      Measurable (fun Y : ι → E ↦ (Matrix.accGossipState W ηg (WithLp.toLp 2 Y) k).1.ofLp) ∧
      Measurable (fun Y : ι → E ↦ (Matrix.accGossipState W ηg (WithLp.toLp 2 Y) k).2.ofLp) := by
    intro k
    induction k with
    | zero => exact ⟨measurable_id, measurable_id⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      simp only [Matrix.accGossipState_succ]
      have hmul : Measurable (fun Y : ι → E ↦ fun i : ι ↦ ∑ j : ι, W i j •
          (Matrix.accGossipState W ηg (WithLp.toLp 2 Y) k).2.ofLp j) := by
        refine Measurable.of_eval fun i ↦ Finset.measurable_sum _ fun j _ ↦ ?_
        exact measurable_const.smul ((measurable_pi_apply j).comp ih.2)
      have heq : (fun Y : ι → E ↦
          ((1 + ηg) • Matrix.kronIdMap W
              (Matrix.accGossipState W ηg (WithLp.toLp 2 Y) k).2 -
            ηg • (Matrix.accGossipState W ηg (WithLp.toLp 2 Y) k).1).ofLp) =
          fun Y ↦ (1 + ηg) •
              (fun i : ι ↦ ∑ j : ι, W i j •
                (Matrix.accGossipState W ηg (WithLp.toLp 2 Y) k).2.ofLp j) -
            ηg • (Matrix.accGossipState W ηg (WithLp.toLp 2 Y) k).1.ofLp := by
        ext Y i
        simp [Matrix.kronIdMap_apply]
      rw [heq]
      exact (hmul.const_smul (1 + ηg)).sub (ih.1.const_smul ηg)
  exact (haux K).2

private theorem measurable_dnsgdNextState_pi (W : Matrix ι ι ℝ) (hW : W.IsHermitian)
    (η : ℝ) (K : ℕ) :
    Measurable (fun p : (ι → E) × (ι → E) ↦
      (dnsgdNextState W hW η K (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2)).ofLp) := by
  have hU : Measurable (fun V : ι → E ↦ fun i : ι ↦ normalizedVec (V i)) :=
    Measurable.of_eval fun i ↦ measurable_normalizedVec.comp (measurable_pi_apply i)
  have hsub : Measurable (fun p : (ι → E) × (ι → E) ↦
      p.1 - η • fun i : ι ↦ normalizedVec (p.2 i)) :=
    measurable_fst.sub ((hU.comp measurable_snd).const_smul η)
  have heq : (fun p : (ι → E) × (ι → E) ↦
      (dnsgdNextState W hW η K (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2)).ofLp) =
      fun p ↦ (Matrix.accGossip W hW
        (WithLp.toLp 2 (p.1 - η • fun i : ι ↦ normalizedVec (p.2 i))) K).ofLp := by
    ext p i; rfl
  rw [heq]
  exact (measurable_accGossip_pi W hW K).comp hsub

omit [Fintype ι] [DecidableEq ι] [CompleteSpace E] in
theorem measurable_dnsgdBatchGrad_pi
    {gradF : ι → E → Ξ → E} (hgrad : ∀ i, Measurable (Function.uncurry (gradF i))) (b : ℕ) :
    Measurable (fun p : (ι → E) × (ι → Fin b → Ξ) ↦
      (dnsgdBatchGrad gradF (WithLp.toLp 2 p.1) b p.2).ofLp) := by
  refine Measurable.of_eval fun i ↦ ?_
  change Measurable (fun p : (ι → E) × (ι → Fin b → Ξ) ↦
    TauCeti.finiteMean ℝ fun k : Fin b ↦ gradF i (p.1 i) (p.2 i k))
  simp_rw [TauCeti.finiteMean_eq_inv_smul_sum]
  refine measurable_const.smul (Finset.measurable_sum _ fun k _ ↦ ?_)
  have hpair : Measurable (fun p : (ι → E) × (ι → Fin b → Ξ) ↦ (p.1 i, p.2 i k)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_snd))
  exact (hgrad i).comp hpair

theorem measurable_trajOfPrefix_pi (W : Matrix ι ι ℝ) (hW : W.IsHermitian)
    {gradF : ι → E → Ξ → E} (hgrad : ∀ i, Measurable (Function.uncurry (gradF i)))
    (x₀ : E) (η : ℝ) (K_hat K b : ℕ) (t : ℕ) :
    Measurable (fun ξ_hist : Fin (t + 1) → ι → Fin b → Ξ ↦
      let s := trajOfPrefix W hW gradF x₀ η K_hat K b t ξ_hist
      (s.1.ofLp, s.2.1.ofLp, s.2.2.ofLp)) := by
  induction t with
  | zero =>
    have hG₀ : Measurable (fun ξ₀ : Fin 1 → ι → Fin b → Ξ ↦
        (dnsgdInitGrad gradF x₀ b (ξ₀ 0)).ofLp) :=
      (measurable_dnsgdBatchGrad_pi hgrad b).comp
        (measurable_const.prodMk (measurable_pi_apply 0))
    have hV₀ : Measurable (fun ξ₀ : Fin 1 → ι → Fin b → Ξ ↦
        (Matrix.accGossip W hW (dnsgdInitGrad gradF x₀ b (ξ₀ 0)) K_hat).ofLp) :=
      (measurable_accGossip_pi W hW K_hat).comp hG₀
    exact measurable_const.prodMk (hV₀.prodMk hG₀)
  | succ t ih =>
    have hcast : Measurable (fun ξ_hist : Fin (t + 2) → ι → Fin b → Ξ ↦
        fun r : Fin (t + 1) ↦ ξ_hist r.castSucc) :=
      Measurable.of_eval fun r : Fin (t + 1) ↦ measurable_pi_apply r.castSucc
    have hs : Measurable (fun ξ_hist : Fin (t + 2) → ι → Fin b → Ξ ↦
        let s := trajOfPrefix W hW gradF x₀ η K_hat K b t (fun r ↦ ξ_hist r.castSucc)
        (s.1.ofLp, s.2.1.ofLp, s.2.2.ofLp)) :=
      ih.comp hcast
    have hX₁ : Measurable (fun ξ_hist : Fin (t + 2) → ι → Fin b → Ξ ↦
        (dnsgdNextState W hW η K
          (trajOfPrefix W hW gradF x₀ η K_hat K b t (fun r ↦ ξ_hist r.castSucc)).1
          (trajOfPrefix W hW gradF x₀ η K_hat K b t (fun r ↦ ξ_hist r.castSucc)).2.1).ofLp) :=
      (measurable_dnsgdNextState_pi W hW η K).comp
        ((measurable_fst.comp hs).prodMk (measurable_fst.comp (measurable_snd.comp hs)))
    have hG₁ : Measurable (fun ξ_hist : Fin (t + 2) → ι → Fin b → Ξ ↦
        (dnsgdBatchGrad gradF
          (dnsgdNextState W hW η K
            (trajOfPrefix W hW gradF x₀ η K_hat K b t (fun r ↦ ξ_hist r.castSucc)).1
            (trajOfPrefix W hW gradF x₀ η K_hat K b t (fun r ↦ ξ_hist r.castSucc)).2.1)
          b (ξ_hist (Fin.last (t + 1)))).ofLp) :=
      (measurable_dnsgdBatchGrad_pi hgrad b).comp
        (hX₁.prodMk (measurable_pi_apply (Fin.last (t + 1))))
    have hV₁ : Measurable (fun ξ_hist : Fin (t + 2) → ι → Fin b → Ξ ↦
        (dnsgdNextGradTracker W hW K
          (trajOfPrefix W hW gradF x₀ η K_hat K b t (fun r ↦ ξ_hist r.castSucc)).2.1
          (trajOfPrefix W hW gradF x₀ η K_hat K b t (fun r ↦ ξ_hist r.castSucc)).2.2
          (dnsgdBatchGrad gradF
            (dnsgdNextState W hW η K
              (trajOfPrefix W hW gradF x₀ η K_hat K b t (fun r ↦ ξ_hist r.castSucc)).1
              (trajOfPrefix W hW gradF x₀ η K_hat K b t (fun r ↦ ξ_hist r.castSucc)).2.1)
            b (ξ_hist (Fin.last (t + 1))))).ofLp) := by
      have hsum : Measurable (fun ξ_hist : Fin (t + 2) → ι → Fin b → Ξ ↦
          (trajOfPrefix W hW gradF x₀ η K_hat K b t (fun r ↦ ξ_hist r.castSucc)).2.1.ofLp +
          (dnsgdBatchGrad gradF
            (dnsgdNextState W hW η K
              (trajOfPrefix W hW gradF x₀ η K_hat K b t (fun r ↦ ξ_hist r.castSucc)).1
              (trajOfPrefix W hW gradF x₀ η K_hat K b t (fun r ↦ ξ_hist r.castSucc)).2.1)
            b (ξ_hist (Fin.last (t + 1)))).ofLp -
          (trajOfPrefix W hW gradF x₀ η K_hat K b t (fun r ↦ ξ_hist r.castSucc)).2.2.ofLp) :=
        ((measurable_fst.comp (measurable_snd.comp hs)).add hG₁).sub
          (measurable_snd.comp (measurable_snd.comp hs))
      exact (measurable_accGossip_pi W hW K).comp hsum
    exact hX₁.prodMk (hV₁.prodMk hG₁)

theorem measurable_stateOfPrev_pi (W : Matrix ι ι ℝ) (hW : W.IsHermitian)
    {gradF : ι → E → Ξ → E} (hgrad : ∀ i, Measurable (Function.uncurry (gradF i)))
    (x₀ : E) (η : ℝ) (K_hat K b : ℕ) (t : ℕ) :
    Measurable (fun ξ_hist : Fin t → ι → Fin b → Ξ ↦
      (stateOfPrev W hW gradF x₀ η K_hat K b t ξ_hist).ofLp) := by
  cases t with
  | zero => exact measurable_const
  | succ t =>
    have hs := measurable_trajOfPrefix_pi W hW hgrad x₀ η K_hat K b t
    exact (measurable_dnsgdNextState_pi W hW η K).comp
      ((measurable_fst.comp hs).prodMk (measurable_fst.comp (measurable_snd.comp hs)))

omit [Fintype ι] [DecidableEq ι] in
/-- Independence of the prefix sample tuple `(ξ 0, ..., ξ (t - 1))` from the step-`t` sample
slice `ξ t`. -/
theorem indepFun_prevSamples_currSample [Finite ι] {D : ι → Measure Ξ} {b : ℕ}
    {ξ : ℕ → ι → Fin b → Ω → Ξ} (hproc : IsIIDSampleProcess P D b ξ) (t : ℕ) :
    IndepFun (fun ω (r : Fin t) (i : ι) (k : Fin b) ↦ ξ r.1 i k ω)
      (fun ω (i : ι) (k : Fin b) ↦ ξ t i k ω) P := by
  cases nonempty_fintype ι
  let S : Finset (ℕ × ι × Fin b) := Finset.range t ×ˢ (Finset.univ ×ˢ Finset.univ)
  let T : Finset (ℕ × ι × Fin b) := {t} ×ˢ (Finset.univ ×ˢ Finset.univ)
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro p hpS hpT
    simp only [S, T, Finset.mem_product, Finset.mem_range, Finset.mem_singleton] at hpS hpT
    omega
  have hind := hproc.indep.indepFun_finset S T hdisj (fun p ↦ hproc.meas p.1 p.2.1 p.2.2)
  let projS : (S → Ξ) → (Fin t → ι → Fin b → Ξ) := fun f r i k ↦
    f ⟨(r.1, i, k), Finset.mem_product.2
      ⟨Finset.mem_range.2 r.2, Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩⟩
  let projT : (T → Ξ) → (ι → Fin b → Ξ) := fun f i k ↦
    f ⟨(t, i, k), Finset.mem_product.2
      ⟨Finset.mem_singleton.2 rfl, Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩⟩
  have hmS : Measurable projS :=
    Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦
      Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hmT : Measurable projT :=
    Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ measurable_pi_apply _
  exact hind.comp hmS hmT

/-- Fubini expectation bound for two independent measurable random variables `X` and `Y`. -/
theorem integral_comp_indep_le [IsProbabilityMeasure P]
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {X : Ω → α} {Y : Ω → β} (hXY : IndepFun X Y P)
    (hX : Measurable X) (hY : Measurable Y)
    {Φ : α → β → ℝ} (hΦ : Measurable (Function.uncurry Φ))
    (hint_Φ : Integrable (fun ω ↦ Φ (X ω) (Y ω)) P)
    {Ψ : α → ℝ} (hΨ : Measurable Ψ) (hint_Ψ : Integrable (fun ω ↦ Ψ (X ω)) P)
    (hcond : ∀ x : α, (∫ ω', Φ x (Y ω') ∂P) ≤ Ψ x) :
    (∫ ω, Φ (X ω) (Y ω) ∂P) ≤ ∫ ω, Ψ (X ω) ∂P := by
  have hmap : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod (P.map Y) :=
    hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  have hint_prod : Integrable (Function.uncurry Φ) ((P.map X).prod (P.map Y)) := by
    rw [← hmap]
    exact (integrable_map_measure hΦ.aestronglyMeasurable
      (hX.prodMk hY).aemeasurable).2 hint_Φ
  have hint_Ψ_map : Integrable Ψ (P.map X) :=
    (integrable_map_measure hΨ.aestronglyMeasurable hX.aemeasurable).2 hint_Ψ
  change (∫ ω, Function.uncurry Φ (X ω, Y ω) ∂P) ≤ ∫ ω, Ψ (X ω) ∂P
  rw [← integral_map (μ := P) (hX.prodMk hY).aemeasurable hΦ.aestronglyMeasurable,
    hmap, integral_prod _ hint_prod]
  have hinner_le : ∀ x : α, (∫ y, Φ x y ∂(P.map Y)) ≤ Ψ x := by
    intro x
    have hm_x : Measurable (Φ x) := hΦ.comp (measurable_const.prodMk measurable_id)
    rw [integral_map (μ := P) hY.aemeasurable hm_x.aestronglyMeasurable]
    exact hcond x
  calc (∫ x, (∫ y, Φ x y ∂(P.map Y)) ∂(P.map X))
      ≤ ∫ x, Ψ x ∂(P.map X) :=
        integral_mono hint_prod.integral_prod_left hint_Ψ_map hinner_le
    _ = ∫ ω, Ψ (X ω) ∂P :=
        integral_map (μ := P) hX.aemeasurable hint_Ψ_map.aestronglyMeasurable

omit [SecondCountableTopology E] in
theorem measurable_gradient_local (f : E → ℝ) : Measurable (gradient f) := by
  have h_eq : gradient f = fun x ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x) := rfl
  rw [h_eq]
  exact ((InnerProductSpace.toDual ℝ E).symm.continuous.measurable).comp (measurable_fderiv ℝ f)

omit [DecidableEq ι] [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem measurable_norm_toLp_pi :
    Measurable (fun x : ι → E ↦ ‖WithLp.toLp 2 x‖) :=
  ((continuous_norm.comp (PiLp.continuous_toLp 2 (fun _ : ι ↦ E))).measurable)

/-- **Trajectory integrability (`dnsgdTrajectory_integrable_terms`):** under local
`(L₀, L₁)`-smoothness, bounded gradient dissimilarity `ζ`, SFO oracle `horacle`, i.i.d.
samples `hproc`, `0 ≤ η`, `2 * L₁ * η ≤ 1`, and `ρ < 1`, all trajectory quantities at every
round `t : ℕ` (`f(\bar{x}^t)`, `‖∇ f(\bar{x}^t)‖`, `‖X^t - 1 \bar{x}^t‖`,
`‖V^t - 1 \bar{v}^t‖`, `‖G^t - gradVec f X^t‖`, and `‖G^t - gradVec f X^t‖²`) are
`P`-integrable. -/
theorem dnsgdTrajectory_integrable_terms [IsProbabilityMeasure P]
    {D : ι → Measure Ξ}
    (G : SimpleGraph ι) {W : Matrix ι ι ℝ} [IsNetworkMixingMatrix G W] (hW : W.IsHermitian)
    {L₀ L₁ ζ σ : ℝ} {f : ι → E → ℝ} {gradF : ι → E → Ξ → E}
    (hf : ∀ i, Optimization.IsLocalL0L1Smooth L₀ L₁ (f i))
    [HasBoundedGradDissimilarity f ζ]
    (horacle : IsStochasticGradOracle D f gradF σ)
    {η : ℝ} (hη : 0 ≤ η) (h2L₁η : 2 * L₁ * η ≤ 1)
    (K_hat K : ℕ) {b : ℕ} (hb : 0 < b)
    (hρ : gossipContractionFactor (Matrix.hermitianSpectralGap hW) K < 1)
    (hρ_le : gossipContractionFactor (Matrix.hermitianSpectralGap hW) K ≤
      1 / (1 + (Fintype.card ι : ℝ) * η * L₁))
    (x₀ : E) {ξ : ℕ → ι → Fin b → Ω → Ξ} (hproc : IsIIDSampleProcess P D b ξ) (t : ℕ) :
    let traj := fun ω ↦ dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun s i k ↦ ξ s i k ω) t
    let xbar := fun ω ↦ TauCeti.finiteMean ℝ (traj ω).1
    let vbar := fun ω ↦ TauCeti.finiteMean ℝ (traj ω).2.1
    Integrable (fun ω ↦ globalObj f (xbar ω)) P ∧
      Integrable (fun ω ↦ ‖gradient (globalObj f) (xbar ω)‖) P ∧
      Integrable (fun ω ↦ ‖(traj ω).1 - WithLp.toLp 2 (fun _ ↦ xbar ω)‖) P ∧
      Integrable (fun ω ↦ ‖(traj ω).2.1 - WithLp.toLp 2 (fun _ ↦ vbar ω)‖) P ∧
      Integrable (fun ω ↦ ‖(traj ω).2.2 - gradVec f (traj ω).1‖ ^ 2) P ∧
      Integrable (fun ω ↦ ‖(traj ω).2.2 - gradVec f (traj ω).1‖) P := by
  have : Nonempty ι := IsNetworkMixingMatrix.nonempty (G := G) (W := W)
  have hglob := prop_global_l0l1 hf (ζ := ζ)
  have hL₁_nn : 0 ≤ L₁ := hglob.nonneg_right
  have hLf_nn : 0 ≤ L₀ + L₁ * ζ := hglob.nonneg_left
  have hL₁η : L₁ * η ≤ 1 := by nlinarith
  have hm_traj_pi : ∀ s : ℕ, Measurable (fun ω ↦
      let tr := dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) s
      (tr.1.ofLp, tr.2.1.ofLp, tr.2.2.ofLp)) := fun s ↦ by
    have heq : (fun ω ↦
        let tr := dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) s
        (tr.1.ofLp, tr.2.1.ofLp, tr.2.2.ofLp)) =
        fun ω ↦
          let tr := trajOfPrefix W hW gradF x₀ η K_hat K b s (fun r i k ↦ ξ r.1 i k ω)
          (tr.1.ofLp, tr.2.1.ofLp, tr.2.2.ofLp) := by
      funext ω
      dsimp only
      rw [dnsgdTrajectory_eq_trajOfPrefix W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) s]
    rw [heq]
    exact (measurable_trajOfPrefix_pi W hW horacle.meas_gradF x₀ η K_hat K b s).comp
      (Measurable.of_eval fun r : Fin (s + 1) ↦ Measurable.of_eval fun i ↦
        Measurable.of_eval fun k ↦ hproc.meas r.1 i k)
  have hm_mean : ∀ (Y : Ω → ι → E), Measurable Y →
      Measurable (fun ω ↦ TauCeti.finiteMean ℝ (Y ω)) := fun Y hY ↦ by
    have heq : (fun ω ↦ TauCeti.finiteMean ℝ (Y ω)) =
        fun ω ↦ (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, Y ω i := by
      ext ω; exact TauCeti.finiteMean_eq_inv_smul_sum _
    rw [heq]
    exact measurable_const.smul
      (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp hY)
  have hm_gradVec_pi : Measurable (fun x : ι → E ↦ (gradVec f (WithLp.toLp 2 x)).ofLp) :=
    Measurable.of_eval fun i : ι ↦ (measurable_gradient_local (f i)).comp (measurable_pi_apply i)
  have hG_noise_int : ∀ s : ℕ,
      Integrable (fun ω ↦ ‖(dnsgdTrajectory W hW gradF x₀ η K_hat K b
        (fun r i k ↦ ξ r i k ω) s).2.2 -
        gradVec f (dnsgdTrajectory W hW gradF x₀ η K_hat K b
        (fun r i k ↦ ξ r i k ω) s).1‖ ^ 2) P ∧
      Integrable (fun ω ↦ ‖(dnsgdTrajectory W hW gradF x₀ η K_hat K b
        (fun r i k ↦ ξ r i k ω) s).2.2 -
        gradVec f (dnsgdTrajectory W hW gradF x₀ η K_hat K b
        (fun r i k ↦ ξ r i k ω) s).1‖) P := by
    intro s
    have hX_s_eq : (fun ω ↦ (dnsgdTrajectory W hW gradF x₀ η K_hat K b
        (fun r i k ↦ ξ r i k ω) s).1) =
        fun ω ↦ stateOfPrev W hW gradF x₀ η K_hat K b s (fun r i k ↦ ξ r.1 i k ω) := by
      funext ω
      exact dnsgdTrajectory_fst_eq_stateOfPrev W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) s
    have hG_s_eq : ∀ ω, (dnsgdTrajectory W hW gradF x₀ η K_hat K b
        (fun r i k ↦ ξ r i k ω) s).2.2 =
        dnsgdBatchGrad gradF (stateOfPrev W hW gradF x₀ η K_hat K b s
          (fun r i k ↦ ξ r.1 i k ω)) b (fun i k ↦ ξ s i k ω) := by
      intro ω
      cases s with
      | zero => rfl
      | succ s =>
        rw [dnsgdTrajectory_succ, stateOfPrev]
        dsimp only
        rw [dnsgdTrajectory_eq_trajOfPrefix]
    let X_fn : Ω → (Fin s → ι → Fin b → Ξ) := fun ω r i k ↦ ξ r.1 i k ω
    let Y_fn : Ω → (ι → Fin b → Ξ) := fun ω i k ↦ ξ s i k ω
    have hXY : IndepFun X_fn Y_fn P := indepFun_prevSamples_currSample hproc s
    have hmX : Measurable X_fn :=
      Measurable.of_eval fun r : Fin s ↦ Measurable.of_eval fun i ↦
        Measurable.of_eval fun k ↦ hproc.meas r.1 i k
    have hmY : Measurable Y_fn :=
      Measurable.of_eval fun i ↦ Measurable.of_eval fun k ↦ hproc.meas s i k
    have hm_st_pi : Measurable (fun hist : Fin s → ι → Fin b → Ξ ↦
        (stateOfPrev W hW gradF x₀ η K_hat K b s hist).ofLp) :=
      measurable_stateOfPrev_pi W hW horacle.meas_gradF x₀ η K_hat K b s
    have hm_diff_pi : Measurable (fun p : (Fin s → ι → Fin b → Ξ) × (ι → Fin b → Ξ) ↦
        (dnsgdBatchGrad gradF (stateOfPrev W hW gradF x₀ η K_hat K b s p.1) b p.2).ofLp -
          (gradVec f (stateOfPrev W hW gradF x₀ η K_hat K b s p.1)).ofLp) :=
      ((measurable_dnsgdBatchGrad_pi horacle.meas_gradF b).comp
        ((hm_st_pi.comp measurable_fst).prodMk measurable_snd)).sub
        (hm_gradVec_pi.comp (hm_st_pi.comp measurable_fst))
    have hm_norm_diff : Measurable (fun p : (Fin s → ι → Fin b → Ξ) × (ι → Fin b → Ξ) ↦
        ‖dnsgdBatchGrad gradF (stateOfPrev W hW gradF x₀ η K_hat K b s p.1) b p.2 -
          gradVec f (stateOfPrev W hW gradF x₀ η K_hat K b s p.1)‖) :=
      measurable_norm_toLp_pi.comp hm_diff_pi
    let Φ_enorm : (Fin s → ι → Fin b → Ξ) × (ι → Fin b → Ξ) → ℝ≥0∞ := fun p ↦
      ENNReal.ofReal (‖dnsgdBatchGrad gradF (stateOfPrev W hW gradF x₀ η K_hat K b s p.1) b p.2 -
        gradVec f (stateOfPrev W hW gradF x₀ η K_hat K b s p.1)‖ ^ 2)
    have hm_Φ_enorm : Measurable Φ_enorm :=
      ENNReal.measurable_ofReal.comp (hm_norm_diff.pow_const 2)
    have hmap : P.map (fun ω ↦ (X_fn ω, Y_fn ω)) = (P.map X_fn).prod (P.map Y_fn) :=
      hXY.map_prod_eq_prod_map_map hmX.aemeasurable hmY.aemeasurable
    have hint_sq : Integrable (fun ω ↦ ‖(dnsgdTrajectory W hW gradF x₀ η K_hat K b
        (fun r i k ↦ ξ r i k ω) s).2.2 -
        gradVec f (dnsgdTrajectory W hW gradF x₀ η K_hat K b
        (fun r i k ↦ ξ r i k ω) s).1‖ ^ 2) P := by
      have hrew : (fun ω ↦ ‖(dnsgdTrajectory W hW gradF x₀ η K_hat K b
          (fun r i k ↦ ξ r i k ω) s).2.2 -
          gradVec f (dnsgdTrajectory W hW gradF x₀ η K_hat K b
          (fun r i k ↦ ξ r i k ω) s).1‖ ^ 2) =
          fun ω ↦ ‖dnsgdBatchGrad gradF (stateOfPrev W hW gradF x₀ η K_hat K b s (X_fn ω)) b
            (Y_fn ω) - gradVec f (stateOfPrev W hW gradF x₀ η K_hat K b s (X_fn ω))‖ ^ 2 := by
        ext ω; rw [hG_s_eq ω, congrFun hX_s_eq ω]
      rw [hrew]
      refine ⟨((hm_norm_diff.comp (hmX.prodMk hmY)).pow_const 2).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
      change (∫⁻ ω, Φ_enorm (X_fn ω, Y_fn ω) ∂P) < ⊤
      rw [← lintegral_map hm_Φ_enorm (hmX.prodMk hmY), hmap,
        lintegral_prod _ hm_Φ_enorm.aemeasurable]
      have hinner_bd : ∀ hist : Fin s → ι → Fin b → Ξ,
          (∫⁻ nxt, Φ_enorm (hist, nxt) ∂(P.map Y_fn)) ≤
            ENNReal.ofReal ((Fintype.card ι : ℝ) * σ ^ 2 / (b : ℝ)) := by
        intro hist
        have hm_hist : Measurable (fun nxt ↦ Φ_enorm (hist, nxt)) :=
          hm_Φ_enorm.comp (measurable_const.prodMk measurable_id)
        rw [lintegral_map hm_hist hmY]
        have hind_s : iIndepFun (fun p : ι × Fin b ↦ ξ s p.1 p.2) P :=
          hproc.indep.precomp (g := fun p : ι × Fin b ↦ (s, p.1, p.2))
            (fun p₁ p₂ h ↦ by
              have h1 := Prod.mk.inj h
              have h2 := Prod.mk.inj h1.2
              exact Prod.ext h2.1 h2.2)
        obtain ⟨hsq_i, hsq_le⟩ := integrable_and_integral_norm_batchGrad_sub_gradVec_sq_le
          horacle hb (fun i k ↦ hproc.meas s i k) (fun i k ↦ hproc.law s i k) hind_s
          (stateOfPrev W hW gradF x₀ η K_hat K b s hist)
        rw [← ofReal_integral_eq_lintegral_ofReal hsq_i
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal hsq_le
      calc (∫⁻ hist, (∫⁻ nxt, Φ_enorm (hist, nxt) ∂(P.map Y_fn)) ∂(P.map X_fn))
          ≤ ∫⁻ _hist, ENNReal.ofReal ((Fintype.card ι : ℝ) * σ ^ 2 / (b : ℝ)) ∂(P.map X_fn) :=
            lintegral_mono hinner_bd
        _ = ENNReal.ofReal ((Fintype.card ι : ℝ) * σ ^ 2 / (b : ℝ)) *
              (P.map X_fn) Set.univ := lintegral_const _
        _ ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * σ ^ 2 / (b : ℝ)) * 1 := by
            gcongr
            rw [Measure.map_apply hmX MeasurableSet.univ, Set.preimage_univ]
            exact prob_le_one
        _ < ⊤ := by simp
    have hint_l1 : Integrable (fun ω ↦ ‖(dnsgdTrajectory W hW gradF x₀ η K_hat K b
        (fun r i k ↦ ξ r i k ω) s).2.2 -
        gradVec f (dnsgdTrajectory W hW gradF x₀ η K_hat K b
        (fun r i k ↦ ξ r i k ω) s).1‖) P := by
      have hm_l1 : AEStronglyMeasurable (fun ω ↦ ‖(dnsgdTrajectory W hW gradF x₀ η K_hat K b
          (fun r i k ↦ ξ r i k ω) s).2.2 -
          gradVec f (dnsgdTrajectory W hW gradF x₀ η K_hat K b
          (fun r i k ↦ ξ r i k ω) s).1‖) P :=
        (measurable_norm_toLp_pi.comp
          ((measurable_snd.comp (measurable_snd.comp (hm_traj_pi s))).sub
            (hm_gradVec_pi.comp (measurable_fst.comp (hm_traj_pi s))))).aestronglyMeasurable
      refine (hint_sq.add (integrable_const (1 : ℝ))).mono' hm_l1 ?_
      filter_upwards with ω
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      simp only [Pi.add_apply]
      nlinarith [norm_nonneg ((dnsgdTrajectory W hW gradF x₀ η K_hat K b
        (fun r i k ↦ ξ r i k ω) s).2.2 -
        gradVec f (dnsgdTrajectory W hW gradF x₀ η K_hat K b
        (fun r i k ↦ ξ r i k ω) s).1),
        sq_nonneg (‖(dnsgdTrajectory W hW gradF x₀ η K_hat K b
        (fun r i k ↦ ξ r i k ω) s).2.2 -
        gradVec f (dnsgdTrajectory W hW gradF x₀ η K_hat K b
        (fun r i k ↦ ξ r i k ω) s).1‖ - 1)]
    exact ⟨hint_sq, hint_l1⟩
  have hind : ∀ s : ℕ,
      let traj := fun ω ↦ dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) s
      let xbar := fun ω ↦ TauCeti.finiteMean ℝ (traj ω).1
      let vbar := fun ω ↦ TauCeti.finiteMean ℝ (traj ω).2.1
      Integrable (fun ω ↦ globalObj f (xbar ω)) P ∧
        Integrable (fun ω ↦ ‖gradient (globalObj f) (xbar ω)‖) P ∧
        Integrable (fun ω ↦ ‖(traj ω).1 - WithLp.toLp 2 (fun _ ↦ xbar ω)‖) P ∧
        Integrable (fun ω ↦ ‖(traj ω).2.1 - WithLp.toLp 2 (fun _ ↦ vbar ω)‖) P := by
    intro s
    induction s with
    | zero =>
      have hm_v0 : AEStronglyMeasurable (fun ω ↦
          ‖(dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) 0).2.1 -
            WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ
              (dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) 0).2.1)‖) P := by
        have hV := measurable_fst.comp (measurable_snd.comp (hm_traj_pi 0))
        have hvbar := hm_mean _ hV
        exact (measurable_norm_toLp_pi.comp
          (hV.sub (Measurable.of_eval fun _ ↦ hvbar))).aestronglyMeasurable
      have hV0_int : Integrable (fun ω ↦
          ‖(dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) 0).2.1 -
            WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ
              (dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) 0).2.1)‖) P := by
        let ρhat := gossipContractionFactor (Matrix.hermitianSpectralGap hW) K_hat
        have hρhat_nn : 0 ≤ ρhat := gossipContractionFactor_nonneg
          (spectralGap_pos_of_networkMixing G hW).le
          (spectralGap_le_one_of_networkMixing G hW) K_hat
        have hdom : Integrable (fun ω ↦ ρhat *
            (‖(dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) 0).2.2 -
              gradVec f (dnsgdTrajectory W hW gradF x₀ η K_hat K b
                (fun r i k ↦ ξ r i k ω) 0).1‖ +
              ‖gradVec f (WithLp.toLp 2 fun _ : ι ↦ x₀)‖)) P :=
          ((hG_noise_int 0).2.add (integrable_const _)).const_mul ρhat
        refine hdom.mono' hm_v0 ?_
        filter_upwards with ω
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        let G₀ := (dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) 0).2.2
        have hcontract := norm_accGossip_sub_mean_le_of_networkMixing G hW G₀ K_hat
        have hmeanV0 : TauCeti.finiteMean ℝ (Matrix.accGossip W hW G₀ K_hat) =
            TauCeti.finiteMean ℝ G₀ := finiteMean_accGossip_of_networkMixing G hW G₀ K_hat
        have hcenter := norm_sub_finiteMean_le G₀
        have htri : ‖G₀‖ ≤
            ‖G₀ - gradVec f (WithLp.toLp 2 fun _ : ι ↦ x₀)‖ +
              ‖gradVec f (WithLp.toLp 2 fun _ : ι ↦ x₀)‖ := by
          simpa [sub_add_cancel] using
            norm_add_le (G₀ - gradVec f (WithLp.toLp 2 fun _ : ι ↦ x₀))
              (gradVec f (WithLp.toLp 2 fun _ : ι ↦ x₀))
        change ‖Matrix.accGossip W hW G₀ K_hat -
            WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ (Matrix.accGossip W hW G₀ K_hat))‖ ≤ _
        rw [hmeanV0]
        calc ‖Matrix.accGossip W hW G₀ K_hat - WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ G₀)‖
            ≤ ρhat * ‖G₀ - WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ G₀)‖ := hcontract
          _ ≤ ρhat * ‖G₀‖ := mul_le_mul_of_nonneg_left hcenter hρhat_nn
          _ ≤ ρhat * (‖G₀ - gradVec f (WithLp.toLp 2 fun _ : ι ↦ x₀)‖ +
                ‖gradVec f (WithLp.toLp 2 fun _ : ι ↦ x₀)‖) :=
              mul_le_mul_of_nonneg_left htri hρhat_nn
      have hX0_int : Integrable (fun ω ↦
          ‖(dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) 0).1 -
            WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ
              (dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) 0).1)‖) P := by
        change Integrable (fun _ : Ω ↦
            ‖(WithLp.toLp 2 fun _ : ι ↦ x₀) -
              WithLp.toLp 2 (fun _ : ι ↦
                TauCeti.finiteMean ℝ (WithLp.toLp 2 fun _ : ι ↦ x₀))‖) P
        exact integrable_const _
      have hf0_int : Integrable (fun ω ↦
          globalObj f (TauCeti.finiteMean ℝ
            (dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) 0).1)) P := by
        change Integrable (fun _ : Ω ↦
            globalObj f (TauCeti.finiteMean ℝ (WithLp.toLp 2 fun _ : ι ↦ x₀))) P
        exact integrable_const _
      have hg0_int : Integrable (fun ω ↦
          ‖gradient (globalObj f) (TauCeti.finiteMean ℝ
            (dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) 0).1)‖) P := by
        change Integrable (fun _ : Ω ↦
            ‖gradient (globalObj f)
              (TauCeti.finiteMean ℝ (WithLp.toLp 2 fun _ : ι ↦ x₀))‖) P
        exact integrable_const _
      exact ⟨hf0_int, hg0_int, hX0_int, hV0_int⟩
    | succ s ih =>
      obtain ⟨hf_ih, hg_ih, hX_ih, hV_ih⟩ := ih
      let ρ := gossipContractionFactor (Matrix.hermitianSpectralGap hW) K
      let Lf := L₀ + L₁ * ζ
      let M₂ := 3 * (ρ + 1) * Lf + 3 * ρ * Lf * L₁ * η
      let M₃ := 3 * ρ * L₁ * (L₁ * η + 1) + 3 * L₁
      have hρ_nn : 0 ≤ ρ := gossipContractionFactor_nonneg
        (spectralGap_pos_of_networkMixing G hW).le (spectralGap_le_one_of_networkMixing G hW) K
      have h1ρ : 0 < 1 - ρ := sub_pos.2 hρ
      have hm_X1 : AEStronglyMeasurable (fun ω ↦
          ‖(dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) (s + 1)).1 -
            WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ
              (dnsgdTrajectory W hW gradF x₀ η K_hat K b
                (fun r i k ↦ ξ r i k ω) (s + 1)).1)‖) P := by
        have hX := measurable_fst.comp (hm_traj_pi (s + 1))
        have hxbar := hm_mean _ hX
        exact (measurable_norm_toLp_pi.comp
          (hX.sub (Measurable.of_eval fun _ ↦ hxbar))).aestronglyMeasurable
      have hX1_int : Integrable (fun ω ↦
          ‖(dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) (s + 1)).1 -
            WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ
              (dnsgdTrajectory W hW gradF x₀ η K_hat K b
                (fun r i k ↦ ξ r i k ω) (s + 1)).1)‖) P := by
        refine (integrable_const (ρ * (Fintype.card ι : ℝ) * η / (1 - ρ))).mono' hm_X1 ?_
        filter_upwards with ω
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact norm_dnsgdTrajectory_x_consensus_le G hW gradF x₀ hη K_hat K b hρ _ (s + 1)
      have hm_g1 : AEStronglyMeasurable (fun ω ↦
          ‖gradient (globalObj f) (TauCeti.finiteMean ℝ
            (dnsgdTrajectory W hW gradF x₀ η K_hat K b
              (fun r i k ↦ ξ r i k ω) (s + 1)).1)‖) P := by
        have hxbar := hm_mean _ (measurable_fst.comp (hm_traj_pi (s + 1)))
        exact (((measurable_gradient_local (globalObj f)).comp hxbar).norm).aestronglyMeasurable
      have hg1_int : Integrable (fun ω ↦
          ‖gradient (globalObj f) (TauCeti.finiteMean ℝ
            (dnsgdTrajectory W hW gradF x₀ η K_hat K b
              (fun r i k ↦ ξ r i k ω) (s + 1)).1)‖) P := by
        have hdom : Integrable (fun ω ↦ Lf * η + (1 + L₁ * η) *
            ‖gradient (globalObj f) (TauCeti.finiteMean ℝ
              (dnsgdTrajectory W hW gradF x₀ η K_hat K b
                (fun r i k ↦ ξ r i k ω) s).1)‖) P :=
          (integrable_const _).add (hg_ih.const_mul _)
        refine hdom.mono' hm_g1 ?_
        filter_upwards with ω
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact norm_gradient_dnsgdTrajectory_mean_x_succ_le G hW hf (ζ := ζ)
          gradF x₀ hη hL₁η K_hat K b _ s
      have hm_f1 : AEStronglyMeasurable (fun ω ↦
          globalObj f (TauCeti.finiteMean ℝ
            (dnsgdTrajectory W hW gradF x₀ η K_hat K b
              (fun r i k ↦ ξ r i k ω) (s + 1)).1)) P := by
        have hcont : Continuous (globalObj f) := by
          rw [globalObj_def]
          simp_rw [TauCeti.finiteMean_eq_inv_smul_sum]
          have hsum : Continuous (fun x : E ↦ ∑ i : ι, f i x) := by
            induction (Finset.univ : Finset ι) using Finset.induction_on with
            | empty => simp [continuous_const]
            | insert a s ha ih =>
              simp_rw [Finset.sum_insert ha]
              exact (hf a).differentiable.continuous.add ih
          exact hsum.const_smul (Fintype.card ι : ℝ)⁻¹
        have hxbar := hm_mean _ (measurable_fst.comp (hm_traj_pi (s + 1)))
        exact (hcont.measurable.comp hxbar).aestronglyMeasurable
      have hf1_int : Integrable (fun ω ↦
          globalObj f (TauCeti.finiteMean ℝ
            (dnsgdTrajectory W hW gradF x₀ η K_hat K b
              (fun r i k ↦ ξ r i k ω) (s + 1)).1)) P := by
        have hdiff_int : Integrable (fun ω ↦
            globalObj f (TauCeti.finiteMean ℝ
              (dnsgdTrajectory W hW gradF x₀ η K_hat K b
                (fun r i k ↦ ξ r i k ω) (s + 1)).1) -
            globalObj f (TauCeti.finiteMean ℝ
              (dnsgdTrajectory W hW gradF x₀ η K_hat K b
                (fun r i k ↦ ξ r i k ω) s).1)) P := by
          have hdom : Integrable (fun ω ↦
              (η + (1 + L₁ * η) * η + η ^ 2 * L₁ / 2 +
                (η ^ 2 * L₁ / 2) * (1 + L₁ * η)) *
                ‖gradient (globalObj f) (TauCeti.finiteMean ℝ
                  (dnsgdTrajectory W hW gradF x₀ η K_hat K b
                    (fun r i k ↦ ξ r i k ω) s).1)‖ +
              (Lf * η ^ 2 + η ^ 2 * Lf / 2 + (η ^ 2 * L₁ / 2) * (Lf * η))) P :=
            (hg_ih.const_mul _).add (integrable_const _)
          refine hdom.mono' (hm_f1.sub hf_ih.aestronglyMeasurable) ?_
          filter_upwards with ω
          rw [Real.norm_eq_abs, abs_le]
          set xb₀ := TauCeti.finiteMean ℝ (dnsgdTrajectory W hW gradF x₀ η K_hat K b
            (fun r i k ↦ ξ r i k ω) s).1
          set xb₁ := TauCeti.finiteMean ℝ (dnsgdTrajectory W hW gradF x₀ η K_hat K b
            (fun r i k ↦ ξ r i k ω) (s + 1)).1
          have hdisp := norm_dnsgdTrajectory_mean_x_sub_le G hW gradF x₀ hη K_hat K b
            (fun r i k ↦ ξ r i k ω) s
          have hdisp_sq := norm_dnsgdTrajectory_mean_x_sub_sq_le G hW gradF x₀ hη K_hat K b
            (fun r i k ↦ ξ r i k ω) s
          have hrad : L₁ * ‖xb₁ - xb₀‖ ≤ 1 := by
            calc L₁ * ‖xb₁ - xb₀‖ ≤ L₁ * η := mul_le_mul_of_nonneg_left hdisp hL₁_nn
              _ ≤ 2 * L₁ * η := by nlinarith
              _ ≤ 1 := h2L₁η
          have hrad_rev : L₁ * ‖xb₀ - xb₁‖ ≤ 1 := by rwa [norm_sub_rev]
          have hquad1 := lem_sym_smooth hf (ζ := ζ) hrad
          have hquad0 := lem_sym_smooth hf (ζ := ζ) hrad_rev
          have hg1_le := norm_gradient_dnsgdTrajectory_mean_x_succ_le G hW hf (ζ := ζ)
            gradF x₀ hη hL₁η K_hat K b (fun r i k ↦ ξ r i k ω) s
          have hcs1 : ⟪gradient (globalObj f) xb₀, xb₁ - xb₀⟫_ℝ ≤
              ‖gradient (globalObj f) xb₀‖ * η :=
            (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hdisp (norm_nonneg _))
          have hcs0 : ⟪gradient (globalObj f) xb₁, xb₀ - xb₁⟫_ℝ ≤
              ‖gradient (globalObj f) xb₁‖ * η :=
            (real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left (by rwa [norm_sub_rev]) (norm_nonneg _))
          have hq1_bd : ((Lf + L₁ * ‖gradient (globalObj f) xb₀‖) / 2) * ‖xb₁ - xb₀‖ ^ 2 ≤
              η ^ 2 * Lf / 2 + (η ^ 2 * L₁ / 2) * ‖gradient (globalObj f) xb₀‖ := by
            have hc : 0 ≤ (Lf + L₁ * ‖gradient (globalObj f) xb₀‖) / 2 := by positivity
            calc ((Lf + L₁ * ‖gradient (globalObj f) xb₀‖) / 2) * ‖xb₁ - xb₀‖ ^ 2
                ≤ ((Lf + L₁ * ‖gradient (globalObj f) xb₀‖) / 2) * η ^ 2 :=
                  mul_le_mul_of_nonneg_left hdisp_sq hc
              _ = η ^ 2 * Lf / 2 + (η ^ 2 * L₁ / 2) * ‖gradient (globalObj f) xb₀‖ := by ring
          have hq0_bd : ((Lf + L₁ * ‖gradient (globalObj f) xb₁‖) / 2) * ‖xb₀ - xb₁‖ ^ 2 ≤
              η ^ 2 * Lf / 2 + (η ^ 2 * L₁ / 2) * ‖gradient (globalObj f) xb₁‖ := by
            have hc : 0 ≤ (Lf + L₁ * ‖gradient (globalObj f) xb₁‖) / 2 := by positivity
            have hsq0 : ‖xb₀ - xb₁‖ ^ 2 ≤ η ^ 2 := by rwa [norm_sub_rev]
            calc ((Lf + L₁ * ‖gradient (globalObj f) xb₁‖) / 2) * ‖xb₀ - xb₁‖ ^ 2
                ≤ ((Lf + L₁ * ‖gradient (globalObj f) xb₁‖) / 2) * η ^ 2 :=
                  mul_le_mul_of_nonneg_left hsq0 hc
              _ = η ^ 2 * Lf / 2 + (η ^ 2 * L₁ / 2) * ‖gradient (globalObj f) xb₁‖ := by ring
          have hg1_mul : ‖gradient (globalObj f) xb₁‖ * η ≤
              (Lf * η + (1 + L₁ * η) * ‖gradient (globalObj f) xb₀‖) * η :=
            mul_le_mul_of_nonneg_right hg1_le hη
          have hg1_q : (η ^ 2 * L₁ / 2) * ‖gradient (globalObj f) xb₁‖ ≤
              (η ^ 2 * L₁ / 2) * (Lf * η + (1 + L₁ * η) * ‖gradient (globalObj f) xb₀‖) :=
            mul_le_mul_of_nonneg_left hg1_le (by positivity)
          have hnonneg_extra : 0 ≤ ((1 + L₁ * η) * η + (η ^ 2 * L₁ / 2) * (1 + L₁ * η)) *
              ‖gradient (globalObj f) xb₀‖ + (Lf * η ^ 2 + (η ^ 2 * L₁ / 2) * (Lf * η)) := by
            positivity
          have hnonneg_extra2 : 0 ≤ η * ‖gradient (globalObj f) xb₀‖ +
              (η ^ 2 * L₁ / 2) * ‖gradient (globalObj f) xb₀‖ := by
            positivity
          constructor <;> linarith [hquad1, hquad0]
        have heq : (fun ω ↦ globalObj f (TauCeti.finiteMean ℝ
            (dnsgdTrajectory W hW gradF x₀ η K_hat K b
              (fun r i k ↦ ξ r i k ω) (s + 1)).1)) =
            fun ω ↦ (globalObj f (TauCeti.finiteMean ℝ
              (dnsgdTrajectory W hW gradF x₀ η K_hat K b
                (fun r i k ↦ ξ r i k ω) (s + 1)).1) -
              globalObj f (TauCeti.finiteMean ℝ
                (dnsgdTrajectory W hW gradF x₀ η K_hat K b
                  (fun r i k ↦ ξ r i k ω) s).1)) +
              globalObj f (TauCeti.finiteMean ℝ
                (dnsgdTrajectory W hW gradF x₀ η K_hat K b
                  (fun r i k ↦ ξ r i k ω) s).1) := by
          ext ω; abel
        rw [heq]
        exact hdiff_int.add hf_ih
      have hm_V1 : AEStronglyMeasurable (fun ω ↦
          ‖(dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) (s + 1)).2.1 -
            WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ
              (dnsgdTrajectory W hW gradF x₀ η K_hat K b
                (fun r i k ↦ ξ r i k ω) (s + 1)).2.1)‖) P := by
        have hV := measurable_fst.comp (measurable_snd.comp (hm_traj_pi (s + 1)))
        have hvbar := hm_mean _ hV
        exact (measurable_norm_toLp_pi.comp
          (hV.sub (Measurable.of_eval fun _ ↦ hvbar))).aestronglyMeasurable
      have hV1_int : Integrable (fun ω ↦
          ‖(dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) (s + 1)).2.1 -
            WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ
              (dnsgdTrajectory W hW gradF x₀ η K_hat K b
                (fun r i k ↦ ξ r i k ω) (s + 1)).2.1)‖) P := by
        let C_x : ℝ := ρ * (Fintype.card ι : ℝ) * η / (1 - ρ) + (Fintype.card ι : ℝ) * η
        have hCx_nn : 0 ≤ C_x := by positivity
        have hdom : Integrable (fun ω ↦ ρ *
            (‖(dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) s).2.1 -
              WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ
                (dnsgdTrajectory W hW gradF x₀ η K_hat K b
                  (fun r i k ↦ ξ r i k ω) s).2.1)‖ +
              (M₂ * C_x + (M₃ * C_x) *
                ‖gradient (globalObj f) (TauCeti.finiteMean ℝ
                  (dnsgdTrajectory W hW gradF x₀ η K_hat K b
                    (fun r i k ↦ ξ r i k ω) s).1)‖) +
              ‖(dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) (s + 1)).2.2 -
                gradVec f (dnsgdTrajectory W hW gradF x₀ η K_hat K b
                  (fun r i k ↦ ξ r i k ω) (s + 1)).1‖ +
              ‖(dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) s).2.2 -
                gradVec f (dnsgdTrajectory W hW gradF x₀ η K_hat K b
                  (fun r i k ↦ ξ r i k ω) s).1‖)) P :=
          (((hV_ih.add ((integrable_const _).add (hg_ih.const_mul _))).add
            (hG_noise_int (s + 1)).2).add (hG_noise_int s).2).const_mul ρ
        refine hdom.mono' hm_V1 ?_
        filter_upwards with ω
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        have hstep := norm_dnsgdTrajectory_v_consensus_succ_le G hW hf (ζ := ζ) gradF x₀
          hη hL₁η K_hat K b hρ_le (fun r i k ↦ ξ r i k ω) s
        have hcons_s := norm_dnsgdTrajectory_x_consensus_le G hW gradF x₀ hη K_hat K b hρ
          (fun r i k ↦ ξ r i k ω) s
        have hM_nn : 0 ≤ M₂ + M₃ * ‖gradient (globalObj f) (TauCeti.finiteMean ℝ
            (dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) s).1)‖ := by
          have : 0 ≤ M₂ := by positivity
          have : 0 ≤ M₃ := by positivity
          positivity
        have hprod_le : (M₂ + M₃ * ‖gradient (globalObj f) (TauCeti.finiteMean ℝ
            (dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) s).1)‖) *
            (‖(dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) s).1 -
              WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ
                (dnsgdTrajectory W hW gradF x₀ η K_hat K b
                  (fun r i k ↦ ξ r i k ω) s).1)‖ + (Fintype.card ι : ℝ) * η) ≤
            M₂ * C_x + (M₃ * C_x) *
              ‖gradient (globalObj f) (TauCeti.finiteMean ℝ
                (dnsgdTrajectory W hW gradF x₀ η K_hat K b
                  (fun r i k ↦ ξ r i k ω) s).1)‖ := by
          calc (M₂ + M₃ * ‖gradient (globalObj f) (TauCeti.finiteMean ℝ
                  (dnsgdTrajectory W hW gradF x₀ η K_hat K b
                    (fun r i k ↦ ξ r i k ω) s).1)‖) *
                (‖(dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) s).1 -
                  WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ
                    (dnsgdTrajectory W hW gradF x₀ η K_hat K b
                      (fun r i k ↦ ξ r i k ω) s).1)‖ + (Fintype.card ι : ℝ) * η)
              ≤ (M₂ + M₃ * ‖gradient (globalObj f) (TauCeti.finiteMean ℝ
                  (dnsgdTrajectory W hW gradF x₀ η K_hat K b
                    (fun r i k ↦ ξ r i k ω) s).1)‖) * C_x :=
                mul_le_mul_of_nonneg_left (add_le_add_left hcons_s _) hM_nn
            _ = M₂ * C_x + (M₃ * C_x) *
                  ‖gradient (globalObj f) (TauCeti.finiteMean ℝ
                    (dnsgdTrajectory W hW gradF x₀ η K_hat K b
                      (fun r i k ↦ ξ r i k ω) s).1)‖ := by ring
        calc ‖(dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) (s + 1)).2.1 -
              WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ
                (dnsgdTrajectory W hW gradF x₀ η K_hat K b
                  (fun r i k ↦ ξ r i k ω) (s + 1)).2.1)‖
            ≤ ρ * (‖(dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) s).2.1 -
                  WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ
                    (dnsgdTrajectory W hW gradF x₀ η K_hat K b
                      (fun r i k ↦ ξ r i k ω) s).2.1)‖ +
                (M₂ + M₃ * ‖gradient (globalObj f) (TauCeti.finiteMean ℝ
                  (dnsgdTrajectory W hW gradF x₀ η K_hat K b
                    (fun r i k ↦ ξ r i k ω) s).1)‖) *
                  (‖(dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) s).1 -
                    WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ
                      (dnsgdTrajectory W hW gradF x₀ η K_hat K b
                        (fun r i k ↦ ξ r i k ω) s).1)‖ + (Fintype.card ι : ℝ) * η) +
                ‖(dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) (s + 1)).2.2 -
                  gradVec f (dnsgdTrajectory W hW gradF x₀ η K_hat K b
                    (fun r i k ↦ ξ r i k ω) (s + 1)).1‖ +
                ‖(dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) s).2.2 -
                  gradVec f (dnsgdTrajectory W hW gradF x₀ η K_hat K b
                    (fun r i k ↦ ξ r i k ω) s).1‖) := hstep
          _ ≤ ρ * (‖(dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) s).2.1 -
                  WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ
                    (dnsgdTrajectory W hW gradF x₀ η K_hat K b
                      (fun r i k ↦ ξ r i k ω) s).2.1)‖ +
                (M₂ * C_x + (M₃ * C_x) *
                  ‖gradient (globalObj f) (TauCeti.finiteMean ℝ
                    (dnsgdTrajectory W hW gradF x₀ η K_hat K b
                      (fun r i k ↦ ξ r i k ω) s).1)‖) +
                ‖(dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) (s + 1)).2.2 -
                  gradVec f (dnsgdTrajectory W hW gradF x₀ η K_hat K b
                    (fun r i k ↦ ξ r i k ω) (s + 1)).1‖ +
                ‖(dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) s).2.2 -
                  gradVec f (dnsgdTrajectory W hW gradF x₀ η K_hat K b
                    (fun r i k ↦ ξ r i k ω) s).1‖) := by
              gcongr
      exact ⟨hf1_int, hg1_int, hX1_int, hV1_int⟩
  obtain ⟨hf_t, hg_t, hX_t, hV_t⟩ := hind t
  obtain ⟨hGsq_t, hGl1_t⟩ := hG_noise_int t
  exact ⟨hf_t, hg_t, hX_t, hV_t, hGsq_t, hGl1_t⟩


end TrajectoryExpectations

end Papers.arxiv_2509_08726
