module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Javani, Zhiying Wang, "Balancing
   Client Participation in Federated Learning Using AoI", arXiv:2505.05099 (v1),
   https://arxiv.org/abs/2505.05099. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/


public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2505_05099.Convergence

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint Non-Vacuity Witness for Federated Convergence Analysis

Concrete non-degenerate two-client, two-round AoI Markov witness on `EuclideanSpace ℝ (Fin 2)`
jointly satisfying every hypothesis of `th1_convergence_bound` with `2 ≤ T`, `0 < μ < L`, `0 < Γ`,
`0 < σ`, `0 < Σ_0 < Σ_1 ≤ Σ`, `0 < ρ_min < ρ_max`, and genuine dependence between round-1 weights
`w 1` and the round-1 global iterate `θ^1`, proved under standard Lean axioms for
arXiv:2505.05099v1 (*Balancing Client Participation in Federated Learning Using AoI*, Alireza Javani
and Zhiying Wang).

## Main declarations

- `Papers.arxiv_2505_05099.exists_th1_nontrivial_witness`: existence of a non-degenerate
  two-client quadratic model on `EuclideanSpace ℝ (Fin 2)` over `T = 2` rounds with age-dependent
  Markov client selection (`P(S_0 = {0}) = 3/4`, `P(S_1 = {0} | S_0 = {0}) = 1/4`,
  `P(S_1 = {0} | S_0 = {1}) = 3/4`), nonzero mini-batch variance (`σ = 1/4`), positive
  heterogeneity (`Γ = 1/2`), strictly increasing weight variance (`Σ_0 = 3/8 < 15/32 = Σ_1 = Σ`),
  strict skew separation (`ρ_min = 1/2 < 1 = ρ_max`), and proven dependence
  `¬ ((fun ω ↦ w 1 ω) ⟂ᵢ[P] fedAvgGlobal ... 1)` verifying all hypotheses and the conclusion of
  `th1_convergence_bound`.

## Source correspondence

Compiled `main.tex` (`arXiv:2505.05099v1`):
- Joint non-vacuity of the standing assumptions and Theorem 1 (`\label{th1}`, `main.tex:668-676`)
  including temporally-dependent AoI Markov selection.
-/

public section

namespace Papers.arxiv_2505_05099

open MeasureTheory ProbabilityTheory Finset TauCeti Filter Topology
open scoped BigOperators ENNReal RealInnerProductSpace

section NonVacuityWitness
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma bool_measure_prob (p q_r : ℝ) (hp : 0 ≤ p) (hqr : 0 ≤ q_r) (hpq : p + q_r = 1) :
    IsProbabilityMeasure
      (ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal q_r • Measure.dirac false) :=
  ⟨by simp [← ENNReal.ofReal_add hp hqr, hpq]⟩

private lemma bool_measure_integral {α : Type} [NormedAddCommGroup α] [NormedSpace ℝ α]
    [CompleteSpace α] {p q_r : ℝ} (hp : 0 ≤ p) (hqr : 0 ≤ q_r) (g : Bool → α) :
    ∫ b, g b ∂(ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal q_r • Measure.dirac false) =
      p • g true + q_r • g false := by
  have : IsFiniteMeasure (ENNReal.ofReal p • Measure.dirac true) := ⟨by simp⟩
  have : IsFiniteMeasure (ENNReal.ofReal q_r • Measure.dirac false) := ⟨by simp⟩
  rw [integral_add_measure Integrable.of_finite Integrable.of_finite, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal hp,
    ENNReal.toReal_ofReal hqr]

/-- Non-degenerate two-client, two-round AoI Markov joint non-vacuity witness on
`EuclideanSpace ℝ (Fin 2)` satisfying all hypotheses of `th1_convergence_bound` with `2 ≤ T`,
`0 < μ < L`, `0 < Γ`, `0 < σ`, `0 < Σ_0 < Σ_1 ≤ Sigma`, `0 < ρ_min < ρ_max`, and genuine
statistical dependence between round-1 weights `w 1` and the round-1 iterate `θ^1`. -/
theorem exists_th1_nontrivial_witness :
    ∃ (Ω Ξ : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (_ : MeasurableSpace Ξ) (μ_batch : Measure Ξ) (_ : IsProbabilityMeasure μ_batch)
      (n m K T : ℕ) (L μ G σ Sigma rhoMin rhoMax : ℝ)
      (F : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradF : Fin n → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (q : Fin n → ℝ) (θStar : EuclideanSpace ℝ (Fin 2))
      (θLocalStar : Fin n → EuclideanSpace ℝ (Fin 2)) (θ₀ : EuclideanSpace ℝ (Fin 2))
      (gradStoch : Fin n → EuclideanSpace ℝ (Fin 2) → Ξ → EuclideanSpace ℝ (Fin 2))
      (S : ℕ → Ω → Finset (Fin n)) (w : ℕ → Ω → Fin n → ℝ) (ξ : ℕ → Fin K → Ω → Ξ),
      0 < m ∧ 1 < K ∧ 2 ≤ T ∧ 0 < μ ∧ μ < L ∧ 0 < σ ∧ 0 ≤ Sigma ∧ 0 < rhoMin ∧
      rhoMin < rhoMax ∧ 0 < localGlobalGap F q θStar θLocalStar ∧
      0 < totalWeightVariance P (fun i ω ↦ w 0 ω i) ∧
      totalWeightVariance P (fun i ω ↦ w 0 ω i) < totalWeightVariance P (fun i ω ↦ w 1 ω i) ∧
      ¬ ((fun ω ↦ w 1 ω) ⟂ᵢ[P] fedAvgGlobal μ L gradStoch S w ξ θ₀ 1) ∧
      IsProbDist q ∧
      (∀ i : Fin n, HasLipschitzGrad L (F i) (gradF i)) ∧
      (∀ i : Fin n, StrongConvexOn Set.univ μ (F i)) ∧
      IsMinOn (globalLoss F q) Set.univ θStar ∧
      (∀ i : Fin n, IsMinOn (F i) Set.univ (θLocalStar i)) ∧
      (∀ i : Fin n, Measurable (Function.uncurry (gradStoch i))) ∧
      (∀ (i : Fin n) (θ : EuclideanSpace ℝ (Fin 2)), MemLp (gradStoch i θ) 2 μ_batch) ∧
      (∀ (i : Fin n) (θ : EuclideanSpace ℝ (Fin 2)),
        ∫ b, gradStoch i θ b ∂μ_batch = gradF i θ) ∧
      (∀ (i : Fin n) (θ : EuclideanSpace ℝ (Fin 2)),
        ∫ b, ‖gradStoch i θ b - gradF i θ‖ ^ 2 ∂μ_batch ≤ σ ^ 2) ∧
      (∀ t < T, ∀ᵐ ω ∂P, (S t ω).card = m) ∧
      (∀ t < T, ∀ᵐ ω ∂P, ∀ i : Fin n, 0 ≤ w t ω i) ∧
      (∀ t < T, ∀ᵐ ω ∂P, ∀ i ∉ S t ω, w t ω i = 0) ∧
      (∀ t < T, ∀ᵐ ω ∂P, ∑ i ∈ S t ω, w t ω i = 1) ∧
      (∀ t < T, ∀ i : Fin n, MemLp (fun ω ↦ w t ω i) 2 P) ∧
      (∀ t < T, totalWeightVariance P (fun i ω ↦ w t ω i) ≤ Sigma) ∧
      (∀ t < T, ∀ k : Fin K, HasLaw (ξ t k) μ_batch P) ∧
      (∀ t < T, ∀ k : Fin K, (fun ω ↦ (w t ω, fun i : Fin n ↦
        fedAvgLocal gradStoch (fedAvgGlobal μ L gradStoch S w ξ θ₀ t ω)
          (decayStepsize μ L K t) (fun r ↦ ξ t r ω) i k.val)) ⟂ᵢ[P] ξ t k) ∧
      (∀ t < T, ∀ (k : Fin K) (i : Fin n), ∀ᵐ ω ∂P, ∫ b, ‖gradStoch i
        (fedAvgLocal gradStoch (fedAvgGlobal μ L gradStoch S w ξ θ₀ t ω)
          (decayStepsize μ L K t) (fun r ↦ ξ t r ω) i k.val) b‖ ^ 2 ∂μ_batch ≤ G ^ 2) ∧
      (∀ t < T, ∀ θ' : EuclideanSpace ℝ (Fin 2),
        rhoMin ≤ selectionSkew F q θLocalStar P (S t) (w t) θ') ∧
      (∀ t < T, rhoMin ≤ trajectorySelectionSkew F q θLocalStar P (S t) (w t)
        (fedAvgGlobal μ L gradStoch S w ξ θ₀ t)) ∧
      (∀ t < T, selectionSkew F q θLocalStar P (S t) (w t) θStar ≤ rhoMax) ∧
      ∫ ω, globalLoss F q (fedAvgGlobal μ L gradStoch S w ξ θ₀ T ω) ∂P -
        globalLoss F q θStar ≤
        convergeBound L μ K m T G σ (localGlobalGap F q θStar θLocalStar)
          Sigma rhoMin rhoMax (‖θ₀ - θStar‖ ^ 2) := by
  classical
  let e₀ : E2 := EuclideanSpace.single 0 1; let e₁ : E2 := EuclideanSpace.single 1 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have hc0 : ∀ x : E2, x 0 = ⟪e₀, x⟫ := fun x ↦ by simp [e₀, EuclideanSpace.inner_single_left]
  have hc1 : ∀ x : E2, x 1 = ⟪e₁, x⟫ := fun x ↦ by simp [e₁, EuclideanSpace.inner_single_left]
  have hnsq : ∀ x : E2, ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := fun x ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hin : ∀ u v : E2, ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := fun u v ↦ by
    have hu : u = u 0 • e₀ + u 1 • e₁ := by ext i; fin_cases i <;> simp [e₀, e₁]
    nth_rw 1 [hu]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, ← hc0, ← hc1]
  let F : Fin 2 → E2 → ℝ := fun i x ↦ (1 / 2 : ℝ) * (x 0 + if i = 0 then -1 else 1) ^ 2 + x 1 ^ 2
  let gradF : Fin 2 → E2 → E2 := fun i x ↦ (x 0 + if i = 0 then -1 else 1) • e₀ + (2 * x 1) • e₁
  have hSmooth : ∀ i : Fin 2, HasLipschitzGrad 2 (F i) (gradF i) := fun i ↦ ⟨by norm_num, fun x ↦ by
      have hd0 : HasFDerivAt (fun z : E2 ↦ z 0) (innerSL ℝ e₀) x := by
        simpa [hc0] using (innerSL ℝ e₀).hasFDerivAt
      have hd1 : HasFDerivAt (fun z : E2 ↦ z 1) (innerSL ℝ e₁) x := by
        simpa [hc1] using (innerSL ℝ e₁).hasFDerivAt
      convert (((hd0.add_const (if i = 0 then (-1 : ℝ) else 1)).pow 2).const_mul (1 / 2 : ℝ)).add
        (hd1.pow 2) using 1; ext v; fin_cases i <;> simp [gradF, hin, e₀, e₁] <;> ring,
    fun x y ↦ by
      have hsq : ‖gradF i x - gradF i y‖ ^ 2 ≤ (2 * ‖x - y‖) ^ 2 := by
        rw [hnsq, mul_pow, hnsq]; simp only [PiLp.sub_apply, gradF, e₀, e₁]
        simp; nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
      nlinarith [norm_nonneg (gradF i x - gradF i y), norm_nonneg (x - y)]⟩
  have hConv : ∀ i : Fin 2, StrongConvexOn Set.univ 1 (F i) := fun i ↦ ⟨convex_univ,
    fun x _ y _ a b ha hb hab ↦ by
      have hb_eq : b = 1 - a := by linarith
      subst hb_eq; simp only [smul_eq_mul, F, hnsq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]
      nlinarith [sq_nonneg (x 0 - y 0), mul_nonneg ha hb, sq_nonneg (x 1 - y 1)]⟩
  let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]; let θLocalStar : Fin 2 → E2 := ![e₀, -e₀]
  have hq : IsProbDist q :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [q], by simp [Fin.sum_univ_two, q]; norm_num⟩
  have hGlobalMin : IsMinOn (globalLoss F q) Set.univ (0 : E2) := fun x _ ↦ by
    simp [globalLoss_def, Fin.sum_univ_two, F, q]; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hLocalMin : ∀ i : Fin 2, IsMinOn (F i) Set.univ (θLocalStar i) := fun i x _ ↦ by
    have h0 : F i (θLocalStar i) = 0 := by fin_cases i <;> simp [F, θLocalStar, e₀]
    exact h0.symm ▸ add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)
  have hΓ_val : localGlobalGap F q 0 θLocalStar = 1 / 2 := by
    rw [localGlobalGap_def, globalLoss_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [F, q, θLocalStar, e₀]; norm_num
  let μ_batch : Measure Bool :=
    ENNReal.ofReal (1 / 2) • Measure.dirac true + ENNReal.ofReal (1 / 2) • Measure.dirac false
  let μ_sel : Measure Bool :=
    ENNReal.ofReal (3 / 4) • Measure.dirac true + ENNReal.ofReal (1 / 4) • Measure.dirac false
  have hμb := bool_measure_prob (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hμs := bool_measure_prob (3 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
  let gradStoch : Fin 2 → E2 → Bool → E2 :=
    fun i θ b ↦ gradF i θ + (if b then (1 / 4 : ℝ) else -(1 / 4 : ℝ)) • e₁
  have hSM : ∀ i : Fin 2, Measurable (Function.uncurry (gradStoch i)) := fun i ↦
    ((hSmooth i).continuous_grad.measurable.comp measurable_fst).add ((Measurable.ite
      (measurableSet_eq_fun measurable_snd measurable_const) measurable_const
      measurable_const).smul_const e₁)
  have hUnbiased : ∀ (i : Fin 2) (θ : E2), ∫ b, gradStoch i θ b ∂μ_batch = gradF i θ := fun i θ ↦ by
    rw [bool_measure_integral (by norm_num) (by norm_num)]
    ext j; fin_cases j <;> simp [gradStoch, e₁] <;> ring
  have hVar : ∀ (i : Fin 2) (θ : E2),
      ∫ b, ‖gradStoch i θ b - gradF i θ‖ ^ 2 ∂μ_batch ≤ (1 / 4 : ℝ) ^ 2 := fun i θ ↦ by
    rw [bool_measure_integral (by norm_num) (by norm_num)]
    simp [gradStoch, norm_smul, he₁]; norm_num
  let Idx := Fin 2 ⊕ (Fin 2 × Fin 2); let Ω := Idx → Bool
  let μ_coord : Idx → Measure Bool := Sum.elim (fun _ ↦ μ_sel) (fun _ ↦ μ_batch)
  have hμc : ∀ idx : Idx, IsProbabilityMeasure (μ_coord idx) := by rintro (_ | _) <;> assumption
  let P : Measure Ω := Measure.pi μ_coord
  have hP : IsProbabilityMeasure P := Measure.pi.instIsProbabilityMeasure μ_coord
  let toF (t : ℕ) : Fin 2 := if t = 0 then 0 else 1
  -- Age-dependent Markov selection: S 0 picks {0} w.p. 3/4; S 1 picks {0} w.p. 1/4 if S 0 = {0}
  -- (age 0 vs 1) and w.p. 3/4 if S 0 = {1} (age 1 vs 0), implemented via xor of Sum.inl 0 and 1.
  let selBit : ℕ → Ω → Bool := fun t ω ↦
    if t = 0 then ω (Sum.inl 0) else (ω (Sum.inl 0) != ω (Sum.inl 1))
  let S : ℕ → Ω → Finset (Fin 2) := fun t ω ↦ if selBit t ω then {0} else {1}
  let w : ℕ → Ω → Fin 2 → ℝ := fun t ω i ↦ if i ∈ S t ω then 1 else 0
  let ξ : ℕ → Fin 2 → Ω → Bool := fun t k ω ↦ ω (Sum.inr (toF t, k))
  have hint_eval : ∀ (idx : Idx) (g : Bool → ℝ), ∫ ω, g (ω idx) ∂P = ∫ b, g b ∂(μ_coord idx) :=
    fun idx g ↦ by rw [← integral_map (measurable_pi_apply idx).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable, (measurePreserving_eval μ_coord idx).map_eq]
  have hpi := iIndepFun_pi (μ := μ_coord) (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hindc : ∀ {α : Type} [MeasurableSpace α] (s : Finset Idx) (idx₀ : Idx) (_ : idx₀ ∉ s)
      (f : Ω → α) (_ : ∀ ω₁ ω₂ : Ω, (∀ idx ∈ s, ω₁ idx = ω₂ idx) → f ω₁ = f ω₂),
      f ⟂ᵢ[P] (fun ω ↦ ω idx₀) := fun s idx₀ hn f hd ↦
    ((hpi.indepFun_finset s {idx₀} (disjoint_singleton_right.mpr hn)
      (fun idx ↦ measurable_pi_apply idx)).comp
        (Measurable.of_discrete : Measurable fun u : s → Bool ↦
          f fun idx ↦ if h : idx ∈ s then u ⟨idx, h⟩ else true)
        (Measurable.of_discrete : Measurable fun u : ({idx₀} : Finset Idx) → Bool ↦
          u ⟨idx₀, mem_singleton_self idx₀⟩)).congr
      (ae_of_all P fun ω ↦ hd _ _ fun idx hidx ↦ by simp [hidx]) (ae_of_all P fun _ ↦ rfl)
  have hind_sel : (fun ω : Ω ↦ ω (Sum.inl 0)) ⟂ᵢ[P] (fun ω : Ω ↦ ω (Sum.inl 1)) :=
    hindc {Sum.inl 0} (Sum.inl 1) (by decide) _ fun _ _ ha ↦ ha _ (mem_singleton_self _)
  have hint_b0 : ∫ ω, (if ω (Sum.inl 0) then (1 : ℝ) else 0) ∂P = 3 / 4 := by
    rw [hint_eval (Sum.inl 0) (fun b : Bool ↦ if b then (1 : ℝ) else 0)]
    dsimp only [μ_coord, Sum.elim_inl, μ_sel]
    rw [bool_measure_integral (by norm_num) (by norm_num)]; simp
  have hint_nb0 : ∫ ω, (if ω (Sum.inl 0) then (0 : ℝ) else 1) ∂P = 1 / 4 := by
    rw [hint_eval (Sum.inl 0) (fun b : Bool ↦ if b then (0 : ℝ) else 1)]
    dsimp only [μ_coord, Sum.elim_inl, μ_sel]
    rw [bool_measure_integral (by norm_num) (by norm_num)]; simp
  have hint_b1 : ∫ ω, (if ω (Sum.inl 1) then (1 : ℝ) else 0) ∂P = 3 / 4 := by
    rw [hint_eval (Sum.inl 1) (fun b : Bool ↦ if b then (1 : ℝ) else 0)]
    dsimp only [μ_coord, Sum.elim_inl, μ_sel]
    rw [bool_measure_integral (by norm_num) (by norm_num)]; simp
  have hint_nb1 : ∫ ω, (if ω (Sum.inl 1) then (0 : ℝ) else 1) ∂P = 1 / 4 := by
    rw [hint_eval (Sum.inl 1) (fun b : Bool ↦ if b then (0 : ℝ) else 1)]
    dsimp only [μ_coord, Sum.elim_inl, μ_sel]
    rw [bool_measure_integral (by norm_num) (by norm_num)]; simp
  have hint_sel1 : ∫ ω, (if selBit 1 ω then (1 : ℝ) else 0) ∂P = 3 / 8 := by
    have hsplit : (fun ω : Ω ↦ if selBit 1 ω then (1 : ℝ) else 0) =
        fun ω ↦ (if ω (Sum.inl 0) then (1 : ℝ) else 0) * (if ω (Sum.inl 1) then (0 : ℝ) else 1) +
          (if ω (Sum.inl 0) then (0 : ℝ) else 1) * (if ω (Sum.inl 1) then (1 : ℝ) else 0) := by
      ext ω; cases h0 : ω (Sum.inl 0) <;> cases h1 : ω (Sum.inl 1) <;> simp [selBit, h0, h1]
    have hm1 := (hind_sel.comp
      (Measurable.of_discrete : Measurable fun b : Bool ↦ if b then (1 : ℝ) else 0)
      (Measurable.of_discrete : Measurable fun b : Bool ↦ if b then (0 : ℝ) else 1)
      ).integral_fun_mul_eq_mul_integral Measurable.of_discrete.aestronglyMeasurable
      Measurable.of_discrete.aestronglyMeasurable
    have hm2 := (hind_sel.comp
      (Measurable.of_discrete : Measurable fun b : Bool ↦ if b then (0 : ℝ) else 1)
      (Measurable.of_discrete : Measurable fun b : Bool ↦ if b then (1 : ℝ) else 0)
      ).integral_fun_mul_eq_mul_integral Measurable.of_discrete.aestronglyMeasurable
      Measurable.of_discrete.aestronglyMeasurable
    dsimp only [Function.comp_apply] at hm1 hm2
    rw [hsplit, integral_add Integrable.of_finite Integrable.of_finite, hm1, hm2,
      hint_b0, hint_nb1, hint_nb0, hint_b1]
    norm_num
  have hvar_bool : ∀ (b : Ω → Bool) (p : ℝ), (∫ ω, (if b ω then (1 : ℝ) else 0) ∂P = p) →
      variance (fun ω ↦ if b ω then (1 : ℝ) else 0) P = p - p ^ 2 ∧
      variance (fun ω ↦ if b ω then (0 : ℝ) else 1) P = (1 - p) - (1 - p) ^ 2 := fun b p hp ↦ by
    have h1 : (fun ω ↦ (if b ω then (1 : ℝ) else 0) ^ 2) = fun ω ↦ if b ω then 1 else 0 := by
      ext ω; cases b ω <;> simp
    have h2 : (fun ω ↦ if b ω then (0 : ℝ) else 1) = fun ω ↦ 1 - if b ω then (1 : ℝ) else 0 := by
      ext ω; cases b ω <;> simp
    have h2s : (fun ω ↦ (if b ω then (0 : ℝ) else 1) ^ 2) = fun ω ↦ if b ω then 0 else 1 := by
      ext ω; cases b ω <;> simp
    have hq_int : ∫ ω, (if b ω then (0 : ℝ) else 1) ∂P = 1 - p := by
      rw [h2, integral_sub (integrable_const _) Integrable.of_finite, integral_const,
        probReal_univ, one_smul, hp]
    constructor
    · rw [ProbabilityTheory.variance_eq_sub MemLp.of_discrete]; simp only [Pi.pow_apply]
      rw [h1, hp]
    · rw [ProbabilityTheory.variance_eq_sub MemLp.of_discrete]; simp only [Pi.pow_apply]
      rw [h2s, hq_int]
  have hVw0 : totalWeightVariance P (fun i ω ↦ w 0 ω i) = 3 / 8 := by
    have hv := hvar_bool (selBit 0) (3 / 4) (by simpa [selBit] using hint_b0)
    have hw0 : (fun ω ↦ w 0 ω 0) = fun ω ↦ if selBit 0 ω then (1 : ℝ) else 0 := by
      ext ω; cases h : selBit 0 ω <;> simp [w, S, h]
    have hw1 : (fun ω ↦ w 0 ω 1) = fun ω ↦ if selBit 0 ω then (0 : ℝ) else 1 := by
      ext ω; cases h : selBit 0 ω <;> simp [w, S, h]
    rw [totalWeightVariance_def, Fin.sum_univ_two, hw0, hw1, hv.1, hv.2]; norm_num
  have hVw1 : totalWeightVariance P (fun i ω ↦ w 1 ω i) = 15 / 32 := by
    have hv := hvar_bool (selBit 1) (3 / 8) hint_sel1
    have hw0 : (fun ω ↦ w 1 ω 0) = fun ω ↦ if selBit 1 ω then (1 : ℝ) else 0 := by
      ext ω; cases h : selBit 1 ω <;> simp [w, S, h]
    have hw1 : (fun ω ↦ w 1 ω 1) = fun ω ↦ if selBit 1 ω then (0 : ℝ) else 1 := by
      ext ω; cases h : selBit 1 ω <;> simp [w, S, h]
    rw [totalWeightVariance_def, Fin.sum_univ_two, hw0, hw1, hv.1, hv.2]; norm_num
  have hSigma_le : ∀ t < 2, totalWeightVariance P (fun i ω ↦ w t ω i) ≤ 15 / 32 := fun t ht ↦ by
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · rw [hVw0]; norm_num
    · rw [hVw1]
  let θg := fedAvgGlobal 1 2 gradStoch S w ξ 0; let ηd := decayStepsize 1 2 2
  let yw := fun t ω i k ↦ fedAvgLocal gradStoch (θg t ω) (ηd t) (fun r ↦ ξ t r ω) i k
  have hθ_dep : ∀ t < 2, ∀ idx₀ : Idx,
      (t = 1 → idx₀ ≠ Sum.inl 0 ∧ ∀ r : Fin 2, idx₀ ≠ Sum.inr (0, r)) →
      ∀ ω₁ ω₂ : Ω, (∀ idx ∈ univ.erase idx₀, ω₁ idx = ω₂ idx) → θg t ω₁ = θg t ω₂ :=
    fun t ht idx₀ hne ω₁ ω₂ ha ↦ by
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
      · simp [θg]
      · obtain ⟨hs, hξ⟩ := hne rfl
        have hS0 : S 0 ω₁ = S 0 ω₂ := by
          simp [S, selBit, ha (Sum.inl 0) (mem_erase.mpr ⟨hs.symm, mem_univ _⟩)]
        have hw0 : w 0 ω₁ = w 0 ω₂ := funext fun i ↦ by simp [w, hS0]
        have hξ0 : (fun r ↦ ξ 0 r ω₁) = fun r ↦ ξ 0 r ω₂ :=
          funext fun r ↦ ha _ (mem_erase.mpr ⟨(hξ r).symm, mem_univ _⟩)
        dsimp only [θg]; rw [fedAvgGlobal_succ, fedAvgGlobal_succ]
        change globalAggregate (S 0 ω₁) (w 0 ω₁) (fun i ↦ yw 0 ω₁ i 2) =
          globalAggregate (S 0 ω₂) (w 0 ω₂) (fun i ↦ yw 0 ω₂ i 2)
        dsimp only [yw, θg]; simp only [fedAvgGlobal_zero, hS0, hw0, hξ0]
  have hgb : ∀ (i : Fin 2) (θ : E2) (b : Bool), ‖gradStoch i θ b‖ ≤ 3 * ‖θ‖ + 2 := fun i θ b ↦ by
    have h0 : |θ 0| ≤ ‖θ‖ := hc0 θ ▸ (abs_real_inner_le_norm e₀ θ).trans_eq (by simp [he₀])
    have h1 : |θ 1| ≤ ‖θ‖ := hc1 θ ▸ (abs_real_inner_le_norm e₁ θ).trans_eq (by simp [he₁])
    have hgf : ‖gradF i θ‖ ≤ 3 * ‖θ‖ + 1 := (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he₀, he₁, mul_one, mul_one]
      have h2 : |2 * θ 1| = 2 * |θ 1| := by rw [abs_mul, abs_of_pos (by norm_num)]
      have hc : |if i = 0 then (-1 : ℝ) else 1| ≤ 1 := by split_ifs <;> norm_num
      linarith [(abs_add_le (θ 0) (if i = 0 then (-1 : ℝ) else 1)).trans (add_le_add le_rfl hc)])
    refine (norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_eq_abs, he₁, mul_one]
    have hc : |if b then (1 / 4 : ℝ) else -(1 / 4 : ℝ)| ≤ 1 := by split_ifs <;> norm_num
    linarith
  have hηb : ∀ t : ℕ, 0 < ηd t ∧ ηd t ≤ 1 / 48 := fun t ↦ by
    dsimp only [ηd]; rw [decayStepsize_def, gammaConst_def]
    have hd : (48 : ℝ) ≤ 1 * ((t : ℝ) + 4 * 2 * (2 + 1) * 2 / 1) := by linarith
    exact ⟨by positivity, (one_div_le_one_div_of_le (by norm_num) hd).trans_eq (by norm_num)⟩
  have hy_bound : ∀ (t k : ℕ) (i : Fin 2) (ω : Ω), k ≤ 2 → ‖θg t ω‖ ≤ 2 * (t : ℝ) →
      (t : ℝ) ≤ 1 → ‖yw t ω i k‖ ≤ 2 * (t : ℝ) + (k : ℝ) := fun t k i ω hk hθ ht1 ↦ by
    induction k with | zero => simpa [yw] using hθ | succ k ih =>
      have hkl := Nat.lt_of_succ_le hk; have hp := ih hkl.le
      dsimp only [yw] at hp ⊢; rw [fedAvgLocal_succ_of_lt _ _ _ _ _ hkl]
      refine (norm_sub_le _ _).trans ?_; rw [norm_smul, Real.norm_of_nonneg (hηb t).1.le]
      have hg := hgb i (yw t ω i k) (ξ t ⟨k, hkl⟩ ω)
      have hk1 : (k : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hkl
      have : ηd t * ‖gradStoch i (yw t ω i k) (ξ t ⟨k, hkl⟩ ω)‖ ≤ 1 := by
        nlinarith [(hηb t).1, (hηb t).2, hg, hp, ht1, hk1]
      push_cast; linarith
  have hθ_bound : ∀ t ≤ 2, ∀ ω : Ω, ‖θg t ω‖ ≤ 2 * (t : ℝ) := fun t ht ω ↦ by
    induction t with | zero => simp [θg] | succ t ih =>
      have htl := Nat.lt_of_succ_le ht; have hp := ih htl.le
      have ht1 : (t : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp htl
      dsimp only [θg]; rw [fedAvgGlobal_succ, globalAggregate_def]
      cases hω : selBit t ω with
      | false =>
        have hS : S t ω = {1} := by simp [S, hω]
        rw [hS, sum_singleton, show w t ω 1 = 1 by simp [w, hS], one_smul]
        simpa [yw, Nat.cast_add, mul_add] using hy_bound t 2 1 ω le_rfl hp ht1
      | true =>
        have hS : S t ω = {0} := by simp [S, hω]
        rw [hS, sum_singleton, show w t ω 0 = 1 by simp [w, hS], one_smul]
        simpa [yw, Nat.cast_add, mul_add] using hy_bound t 2 0 ω le_rfl hp ht1
  have hξi : ∀ t < 2, ∀ k : Fin 2,
      (fun ω ↦ (w t ω, fun i : Fin 2 ↦ yw t ω i k.val)) ⟂ᵢ[P] ξ t k := fun t ht k ↦
    hindc (univ.erase (Sum.inr (toF t, k))) (Sum.inr (toF t, k)) (notMem_erase _ _) _
      fun ω₁ ω₂ ha ↦ by
        have hS : S t ω₁ = S t ω₂ := by
          have hb0 := ha (Sum.inl 0) (mem_erase.mpr ⟨by simp, mem_univ _⟩)
          have hb1 := ha (Sum.inl 1) (mem_erase.mpr ⟨by simp, mem_univ _⟩)
          simp [S, selBit, hb0, hb1]
        have hθ := hθ_dep t ht _ (fun ht1 ↦ ⟨by simp, fun r h ↦ by
          simp only [ht1, toF, one_ne_zero, ↓reduceIte] at h
          injection h with h'
          exact (show (1 : Fin 2) ≠ 0 by decide) (congrArg Prod.fst h')⟩) ω₁ ω₂ ha
        refine Prod.ext (funext fun i ↦ by simp [w, hS]) (funext fun i ↦ ?_)
        rcases (show k.val = 0 ∨ k.val = 1 by omega) with hk0 | hk1
        · simp [yw, hk0, hθ]
        · have hkF : k = 1 := Fin.ext hk1; subst hkF
          have hξ0 : ξ t 0 ω₁ = ξ t 0 ω₂ :=
            ha _ (mem_erase.mpr ⟨fun h ↦ by
              injection h with h'
              exact (show (0 : Fin 2) ≠ 1 by decide) (congrArg Prod.snd h'), mem_univ _⟩)
          dsimp only [yw]; simp only [hk1, fedAvgLocal_succ_of_lt _ _ _ _ _ (by omega : 0 < 2),
            fedAvgLocal_zero, hθ, show (⟨0, by omega⟩ : Fin 2) = 0 from rfl, hξ0]
  have hGb : ∀ t < 2, ∀ (k i : Fin 2), ∀ᵐ ω ∂P,
      ∫ b, ‖gradStoch i (yw t ω i k.val) b‖ ^ 2 ∂μ_batch ≤ (11 : ℝ) ^ 2 := fun t ht k i ↦
    ae_of_all P fun ω ↦ (integral_mono Integrable.of_finite (integrable_const ((11 : ℝ) ^ 2))
      fun b ↦ by
        have ht1 : (t : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp ht
        have hk1 : (k.val : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
        have hy := hy_bound t k.val i ω k.isLt.le (hθ_bound t ht.le ω) ht1
        exact pow_le_pow_left₀ (norm_nonneg _) (by linarith [hgb i (yw t ω i k.val) b]) 2).trans_eq
      (by rw [bool_measure_integral (by norm_num) (by norm_num)]; norm_num)
  have hSN : ∀ t < 2, ∀ θ' : E2, ∫ ω, ∑ k ∈ S t ω, w t ω k * (F k θ' - F k (θLocalStar k)) ∂P =
      if t = 0 then (3 / 4 : ℝ) * F 0 θ' + (1 / 4 : ℝ) * F 1 θ'
      else (3 / 8 : ℝ) * F 0 θ' + (5 / 8 : ℝ) * F 1 θ' := fun t ht θ' ↦ by
    have hpt : (fun ω ↦ ∑ k ∈ S t ω, w t ω k * (F k θ' - F k (θLocalStar k))) = fun ω ↦
        (if selBit t ω then (1 : ℝ) else 0) * F 0 θ' +
          (1 - if selBit t ω then (1 : ℝ) else 0) * F 1 θ' := by
      ext ω; cases hb : selBit t ω <;> simp [S, w, hb, F, θLocalStar, e₀]
    rw [hpt, integral_add Integrable.of_finite Integrable.of_finite, integral_mul_const,
      integral_mul_const, integral_sub (integrable_const _) Integrable.of_finite, integral_const,
      probReal_univ, one_smul]
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [↓reduceIte, selBit, hint_b0]; ring
    · simp only [one_ne_zero, ↓reduceIte, hint_sel1]; ring
  have hSMin : ∀ t < 2, ∀ θ' : E2, (1 / 2 : ℝ) ≤ selectionSkew F q θLocalStar P (S t) (w t) θ' :=
    fun t ht θ' ↦ by
      rw [selectionSkew_def, hSN t ht θ',
        le_div_iff₀ (selectionSkew_denom_pos hGlobalMin (by rw [hΓ_val]; norm_num) θ'),
        globalLoss_def, Fin.sum_univ_two, Fin.sum_univ_two]
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;>
        (simp [q, F, θLocalStar, e₀]
         nlinarith [sq_nonneg (θ' 0 - 1), sq_nonneg (θ' 0 + 1), sq_nonneg (θ' 1)])
  have hSMax : ∀ t < 2, selectionSkew F q θLocalStar P (S t) (w t) 0 ≤ 1 := fun t ht ↦ by
    rw [selectionSkew_def, hSN t ht 0,
      div_le_iff₀ (selectionSkew_denom_pos hGlobalMin (by rw [hΓ_val]; norm_num) 0),
      globalLoss_def, Fin.sum_univ_two, Fin.sum_univ_two]
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;>
      simp [F, q, θLocalStar, e₀] <;> norm_num
  have hSMin_traj : ∀ t < 2,
      (1 / 2 : ℝ) ≤ trajectorySelectionSkew F q θLocalStar P (S t) (w t) (θg t) := fun t ht ↦ by
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · have h0 : θg 0 = fun _ ↦ (0 : E2) := funext fun ω ↦ fedAvgGlobal_zero _ _ _ _ _ _ _ ω
      rw [h0, trajectorySelectionSkew_const]; exact hSMin 0 (by omega) 0
    · have hden_pos : 0 < ∫ ω, (globalLoss F q (θg 1 ω) -
          ∑ k : Fin 2, q k * F k (θLocalStar k)) ∂P :=
        (show (0 : ℝ) < 1 / 2 by norm_num).trans_le ((show (1 / 2 : ℝ) = ∫ _, (1 / 2 : ℝ) ∂P by
          simp).trans_le (integral_mono (integrable_const _) Integrable.of_finite fun ω ↦
            hΓ_val ▸ localGlobalGap_le_sub hGlobalMin (θg 1 ω)))
      rw [trajectorySelectionSkew_def, le_div_iff₀ hden_pos]
      let g_same : Ω → ℝ := fun ω ↦ if ω (Sum.inl 0) then F 1 (θg 1 ω) else F 0 (θg 1 ω)
      let g_diff : Ω → ℝ := fun ω ↦ if ω (Sum.inl 0) then F 0 (θg 1 ω) else F 1 (θg 1 ω)
      have hsplit : (fun ω ↦ ∑ k ∈ S 1 ω, w 1 ω k * (F k (θg 1 ω) - F k (θLocalStar k))) =
          fun ω ↦ g_same ω * (if ω (Sum.inl 1) then (1 : ℝ) else 0) +
            g_diff ω * (if ω (Sum.inl 1) then (0 : ℝ) else 1) := by
        ext ω; cases h0 : ω (Sum.inl 0) <;> cases h1 : ω (Sum.inl 1) <;>
          simp [S, w, selBit, g_same, g_diff, h0, h1, F, θLocalStar, e₀]
      have hdep_g : ∀ (g : Ω → ℝ),
          (∀ ω₁ ω₂, (∀ idx ∈ univ.erase (Sum.inl 1), ω₁ idx = ω₂ idx) → g ω₁ = g ω₂) →
          g ⟂ᵢ[P] (fun ω ↦ ω (Sum.inl 1)) := fun g hg ↦
        hindc (univ.erase (Sum.inl 1)) (Sum.inl 1) (notMem_erase _ _) g hg
      have hθ1_eq : ∀ ω₁ ω₂, (∀ idx ∈ univ.erase (Sum.inl 1), ω₁ idx = ω₂ idx) →
          θg 1 ω₁ = θg 1 ω₂ :=
        hθ_dep 1 (by omega) (Sum.inl 1) (fun _ ↦ ⟨by decide, fun _ ↦ by simp⟩)
      have hgs_ind := hdep_g g_same fun ω₁ ω₂ ha ↦ by
        simp [g_same, ha (Sum.inl 0) (mem_erase.mpr ⟨by decide, mem_univ _⟩), hθ1_eq ω₁ ω₂ ha]
      have hgd_ind := hdep_g g_diff fun ω₁ ω₂ ha ↦ by
        simp [g_diff, ha (Sum.inl 0) (mem_erase.mpr ⟨by decide, mem_univ _⟩), hθ1_eq ω₁ ω₂ ha]
      have hm1 := (hgs_ind.comp measurable_id (Measurable.of_discrete : Measurable fun b : Bool ↦
        if b then (1 : ℝ) else 0)).integral_fun_mul_eq_mul_integral
        Measurable.of_discrete.aestronglyMeasurable Measurable.of_discrete.aestronglyMeasurable
      have hm2 := (hgd_ind.comp measurable_id (Measurable.of_discrete : Measurable fun b : Bool ↦
        if b then (0 : ℝ) else 1)).integral_fun_mul_eq_mul_integral
        Measurable.of_discrete.aestronglyMeasurable Measurable.of_discrete.aestronglyMeasurable
      dsimp only [Function.comp_apply, id_eq] at hm1 hm2
      rw [hsplit, integral_add Integrable.of_finite Integrable.of_finite, hm1, hm2,
        hint_b1, hint_nb1]
      have hgs_nn : 0 ≤ ∫ ω, g_same ω ∂P := integral_nonneg fun ω ↦ by
        dsimp only [g_same, F]; split_ifs <;> positivity
      have hsum_eq : ∫ ω, g_same ω ∂P + ∫ ω, g_diff ω ∂P =
          2 * ∫ ω, (globalLoss F q (θg 1 ω) - ∑ k : Fin 2, q k * F k (θLocalStar k)) ∂P := by
        have hF0s : F 0 (θLocalStar 0) = 0 := by simp [F, θLocalStar, e₀]
        have hF1s : F 1 (θLocalStar 1) = 0 := by simp [F, θLocalStar, e₀]
        rw [← integral_add Integrable.of_finite Integrable.of_finite, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
        dsimp only [Pi.add_apply]; rw [globalLoss_def, Fin.sum_univ_two, Fin.sum_univ_two,
          hF0s, hF1s]
        cases h0 : ω (Sum.inl 0) <;> simp [g_same, g_diff, h0, q] <;> ring
      linarith
  have hDep : ¬ ((fun ω ↦ w 1 ω) ⟂ᵢ[P] θg 1) := by
    intro hind
    have hη0 : ηd 0 = 1 / 48 := by
      dsimp only [ηd]; rw [decayStepsize_def, gammaConst_def]; norm_num
    have hθ1_coord : ∀ ω, 0 < (θg 1 ω) 0 ↔ ω (Sum.inl 0) = true := fun ω ↦ by
      have hstep : ∀ i : Fin 2, (yw 0 ω i 2) 0 =
          if i = 0 then (1 / 48 : ℝ) * (2 - 1 / 48)
          else -((1 / 48 : ℝ) * (2 - 1 / 48)) := fun i ↦ by
        dsimp only [yw]
        rw [fedAvgLocal_succ_of_lt _ _ _ _ _ (by omega : 1 < 2),
          fedAvgLocal_succ_of_lt _ _ _ _ _ (by omega : 0 < 2), fedAvgLocal_zero]
        simp only [θg, fedAvgGlobal_zero, hη0, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
          gradStoch, gradF, e₀, e₁, smul_eq_mul]
        fin_cases i <;> simp <;> ring
      dsimp only [θg]; rw [fedAvgGlobal_succ, globalAggregate_def]
      cases hb : ω (Sum.inl 0)
      · have hS0 : S 0 ω = {1} := by simp [S, selBit, hb]
        rw [hS0, sum_singleton, show w 0 ω 1 = 1 by simp [w, hS0], one_smul]
        change 0 < (yw 0 ω 1 2) 0 ↔ false = true
        rw [hstep 1]; norm_num
      · have hS0 : S 0 ω = {0} := by simp [S, selBit, hb]
        rw [hS0, sum_singleton, show w 0 ω 0 = 1 by simp [w, hS0], one_smul]
        change 0 < (yw 0 ω 0 2) 0 ↔ true = true
        rw [hstep 0]; norm_num
    have hmeas_ind : Measurable (fun x : E2 ↦ if 0 < ⟪e₀, x⟫ then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_lt (measurable_const (a := (0 : ℝ)))
        (innerSL ℝ e₀).continuous.measurable) measurable_const measurable_const
    have h_ind_real := hind.comp (measurable_pi_apply (0 : Fin 2)) hmeas_ind
    have hmul := h_ind_real.integral_fun_mul_eq_mul_integral
      Measurable.of_discrete.aestronglyMeasurable Measurable.of_discrete.aestronglyMeasurable
    have hind_ind : ∀ ω, (if 0 < ⟪e₀, θg 1 ω⟫ then (1 : ℝ) else 0) =
        if ω (Sum.inl 0) then 1 else 0 := fun ω ↦ by
      simp only [← hc0 (θg 1 ω), hθ1_coord ω]
    have hlhs : ∫ ω, w 1 ω 0 * (if 0 < ⟪e₀, θg 1 ω⟫ then (1 : ℝ) else 0) ∂P = 3 / 16 := by
      have heq : (fun ω ↦ w 1 ω 0 * (if 0 < ⟪e₀, θg 1 ω⟫ then (1 : ℝ) else 0)) =
          fun ω ↦ (if ω (Sum.inl 0) then (1 : ℝ) else 0) * (if ω (Sum.inl 1) then 0 else 1) := by
        ext ω; rw [hind_ind ω]
        cases h0 : ω (Sum.inl 0) <;> cases h1 : ω (Sum.inl 1) <;> simp [w, S, selBit, h0, h1]
      have hm := (hind_sel.comp
        (Measurable.of_discrete : Measurable fun b : Bool ↦ if b then (1 : ℝ) else 0)
        (Measurable.of_discrete : Measurable fun b : Bool ↦ if b then (0 : ℝ) else 1)
        ).integral_fun_mul_eq_mul_integral
        Measurable.of_discrete.aestronglyMeasurable Measurable.of_discrete.aestronglyMeasurable
      dsimp only [Function.comp_apply] at hm
      rw [heq, hm, hint_b0, hint_nb1]; norm_num
    have hrhs :
        (∫ ω, w 1 ω 0 ∂P) * (∫ ω, (if 0 < ⟪e₀, θg 1 ω⟫ then (1 : ℝ) else 0) ∂P) = 9 / 32 := by
      have hw10 : (fun ω ↦ w 1 ω 0) = fun ω ↦ if selBit 1 ω then (1 : ℝ) else 0 := by
        ext ω; cases h : selBit 1 ω <;> simp [w, S, h]
      rw [hw10, hint_sel1, integral_congr_ae (ae_of_all P hind_ind), hint_b0]; norm_num
    change ∫ ω, w 1 ω 0 * (if 0 < ⟪e₀, θg 1 ω⟫ then (1 : ℝ) else 0) ∂P =
      (∫ ω, w 1 ω 0 ∂P) * (∫ ω, (if 0 < ⟪e₀, θg 1 ω⟫ then (1 : ℝ) else 0) ∂P) at hmul
    rw [hlhs, hrhs] at hmul; norm_num at hmul
  have hSc : ∀ t < 2, ∀ᵐ ω ∂P, (S t ω).card = 1 :=
    fun _ _ ↦ ae_of_all P fun _ ↦ by dsimp only [S]; split_ifs <;> simp
  have hw_nn : ∀ t < 2, ∀ᵐ ω ∂P, ∀ i : Fin 2, 0 ≤ w t ω i :=
    fun _ _ ↦ ae_of_all P fun _ _ ↦ by dsimp only [w]; split_ifs <;> norm_num
  have hw_z : ∀ t < 2, ∀ᵐ ω ∂P, ∀ i ∉ S t ω, w t ω i = 0 :=
    fun _ _ ↦ ae_of_all P fun _ _ h ↦ by simp [w, h]
  have hw_s : ∀ t < 2, ∀ᵐ ω ∂P, ∑ i ∈ S t ω, w t ω i = 1 :=
    fun t _ ↦ ae_of_all P fun ω ↦ by cases hω : selBit t ω <;> simp [S, w, hω]
  have hLaw : ∀ t < 2, ∀ k : Fin 2, HasLaw (ξ t k) μ_batch P :=
    fun t _ k ↦ (measurePreserving_eval μ_coord (Sum.inr (toF t, k))).hasLaw
  have hBd := th1_convergence_bound 2 Nat.zero_lt_one Nat.one_lt_two zero_lt_one one_le_two
    (by norm_num : (0 : ℝ) ≤ 15 / 32) (by norm_num) (by norm_num) 0 hq hSmooth hConv hGlobalMin
    hLocalMin (by rw [hΓ_val]; norm_num) hSM (fun _ _ ↦ MemLp.of_discrete) hUnbiased hVar hSc
    hw_nn hw_z hw_s (fun _ _ _ ↦ MemLp.of_discrete) hSigma_le hLaw hξi hGb hSMin hSMin_traj hSMax
  exact ⟨Ω, Bool, inferInstance, P, hP, inferInstance, μ_batch, hμb, 2, 1, 2, 2, 2, 1, 11, 1 / 4,
    15 / 32, 1 / 2, 1, F, gradF, q, 0, θLocalStar, 0, gradStoch, S, w, ξ, Nat.zero_lt_one,
    Nat.one_lt_two, le_rfl, zero_lt_one, one_lt_two, by norm_num, by norm_num, by norm_num,
    by norm_num, by rw [hΓ_val]; norm_num, by rw [hVw0]; norm_num, by rw [hVw0, hVw1]; norm_num,
    hDep, hq, hSmooth, hConv, hGlobalMin, hLocalMin, hSM, fun _ _ ↦ MemLp.of_discrete, hUnbiased,
    hVar, hSc, hw_nn, hw_z, hw_s, (fun _ _ _ ↦ MemLp.of_discrete), hSigma_le, hLaw, hξi, hGb,
    hSMin, hSMin_traj, hSMax, hBd⟩
end NonVacuityWitness

end Papers.arxiv_2505_05099
