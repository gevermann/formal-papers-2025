module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Weber, John Paul Strachan, Christian
   Ebenbauer, "A Poisson Jump-driven SDE Approach to Distributed Gradient Descent with Sparse
   Communication", arXiv:2511.06379 (v1), https://arxiv.org/abs/2511.06379v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06379.StabilityAnalysis

import PaperLib.Probability.StochasticDifferentialEquation.PoissonJumpIncrements
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Compiled Errata Counterexamples (Notes 1–3 and 5)

Concrete counterexamples for compiled discrepancies in Weber, Strachan, and Ebenbauer
(`arXiv:2511.06379v1`), all proved under the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- `Papers.arxiv_2511_06379.erratum1_R2_def_counterexample` (`thm.pes-ms.proof.tex:271`,
  `eqn:R2_def`, Note 1): literal off-diagonal block `paperROffMatrix` / `paperRMatrix`.
- `Papers.arxiv_2511_06379.erratum2_M21VarMatrix_opNorm_counterexample`
  (`thm.pes-ms.proof.tex:345`, Note 2): coupling operator norm exceeding $a_{\max}$ for
  $|\iota| = 3$.
- `Papers.arxiv_2511_06379.erratum3_lyapunov_unit_weights_counterexample` and
  `Papers.arxiv_2511_06379.erratum3_alpha_one_flow_counterexample`
  (`thm.pes-ms.proof.tex:48,366-368`, Note 3): failure of unit Lyapunov weights and overshoot
  $\alpha = 1$.
- `Papers.arxiv_2511_06379.erratum5_jensen_first_moment_counterexample`
  (`03-main-results.tex:199`, Note 5): missing $\sqrt{\alpha}$ factor in the first-moment bound.

See `Papers/arxiv_2511_06379/SimulationWitnesses.lean` for the Section IV simulation witnesses
(`simQ`, `simq`, `posDef_simQ`, `simulation_zero_drift_witness`,
`simulation_unstable_drift_witness`), `Papers/arxiv_2511_06379/Erratum4Counterexample.lean` for
`erratum4_lyapunov_ultimate_bound_counterexample` (Note 4), and
`Papers/arxiv_2511_06379/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Finset
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2511_06379

private lemma distGDEquilibrium_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) : distGDEquilibrium Q 0 = 0 := by
  refine distGDState_ext (fun i ↦ ?_) (fun e ↦ ?_) <;>
    (simp only [primalPart_distGDEquilibrium, primalPart_zero, copyPart_distGDEquilibrium,
      copyPart_zero, quadraticMinimizer_def, Matrix.mulVec_zero, neg_zero]; ext k; simp)

private lemma commEdge_fin2_univ :
    (univ : Finset (CommEdge (Fin 2))) = {⟨(0, 1), by decide⟩, ⟨(1, 0), by decide⟩} := by
  ext ⟨⟨a, b⟩, hab⟩; fin_cases a <;> fin_cases b <;> (try exact absurd rfl hab) <;> simp

private lemma lt_coe_of_toNNReal_add_one_le {r : ℝ} {x : ℝ≥0} (h : Real.toNNReal r + 1 ≤ x) :
    r < (x : ℝ) := by
  have : (Real.toNNReal r : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast h
  linarith [Real.le_coe_toNNReal r]

private lemma integrable_sq_sub_of_memLp {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] {f : Ω → E} (hf : MemLp f 2 P) (c : E) :
    Integrable (fun ω ↦ ‖f ω - c‖ ^ 2) P :=
  (memLp_two_iff_integrable_sq_norm (hf.aestronglyMeasurable.sub
    aestronglyMeasurable_const)).mp (hf.sub (memLp_const _))

private lemma const_mul_prob_le_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Set Ω} {f : Ω → ℝ} (hint : Integrable f P)
    (hnonneg : ∀ ω, 0 ≤ f ω) (c : ℝ) (hle : ∀ᵐ ω ∂P.restrict A, c ≤ f ω) :
    c * P.real A ≤ ∫ ω, f ω ∂P := by
  have h1 := setIntegral_mono_ae_restrict (integrableOn_const (by simp)) hint.integrableOn hle
  rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
  exact h1.trans (setIntegral_le_integral hint (ae_of_all P hnonneg))

private lemma sq_zero_of_mul_le (c : ℝ) {x : ℝ} (hc : 0 < c) (h : c * x ^ 2 ≤ 0) : x = 0 :=
  sq_eq_zero_iff.mp ((mul_eq_zero.mp (le_antisymm h (by positivity))).resolve_left hc.ne')

/-! ### Compiled Errata Counterexamples (`arXiv:2511.06379v1`) -/

section Errata1And2

/-- Literal off-diagonal coupling block from `thm.pes-ms.proof.tex:271` (`eqn:R2_def`). -/
def paperROffMatrix {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) : Matrix (CopyCoord ι d) (CopyCoord ι d) ℝ :=
  Matrix.of fun c₁ c₂ ↦ if c₁.1.1.2 = c₂.1.1.2 ∧ c₁.1.1.1 ≠ c₂.1.1.1 then
    -2 * Q ⟨c₁.1.1.1, c₁.2⟩ ⟨c₂.1.1.1, c₂.2⟩ else 0

/-- Literal block `R(t)` obtained from `paperROffMatrix` (`thm.pes-ms.proof.tex:271`). -/
def paperRMatrix {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (ρ : ι → ℝ)
    (a : CommEdge ι → ℝ → ℝ) (t : ℝ) : Matrix (CopyCoord ι d) (CopyCoord ι d) ℝ :=
  Matrix.diagonal (fun c : CopyCoord ι d ↦ -2 * a c.1 t - ρ c.1.1.1 * (a c.1 t) ^ 2) +
    paperROffMatrix Q

/-- **Erratum 1 (`thm.pes-ms.proof.tex:271`, `eqn:R2_def`)**: with `Q = [[2, 1], [1, 2]]`,
`q = a = lam = 0`, `ρ = 1`, `s = (0, 1)`, the bound using `paperRMatrix` is `0 < 4`. -/
theorem erratum1_R2_def_counterexample :
    let d : Fin 2 → ℕ := fun _ ↦ 1
    let Q : Matrix (AgentCoord (Fin 2) d) (AgentCoord (Fin 2) d) ℝ :=
      Matrix.of fun p₁ p₂ ↦ if p₁.1 = p₂.1 then 2 else 1
    let s : DistGDState (Fin 2) d := mkDistGDState (fun _ _ ↦ 0) (fun _ _ ↦ 1)
    Q.PosDef ∧
      -(s.ofLp ⬝ᵥ blockMatrix ((2 : ℝ) • Q) (M21Matrix Q 0 0)ᵀ
        (paperRMatrix Q (fun _ ↦ 1) 0 0) 0 *ᵥ s.ofLp) + gammaPrime Q 0 (fun _ ↦ 1) <
        multiPoissonJumpGenerator (lyapunovDrift Q 0 0)
          (fun e ↦ lyapunovJump e) 0 (fun x ↦ ‖x‖ ^ 2) 0 s := by
  intro d Q s
  have hQ : Q.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext p₁ p₂; simp [Q, eq_comm], fun x hx ↦ ?_⟩
    rw [show star x ⬝ᵥ Q *ᵥ x = (x ⟨0, 0⟩ + x ⟨1, 0⟩) ^ 2 + (x ⟨0, 0⟩) ^ 2 + (x ⟨1, 0⟩) ^ 2 by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sigma, Fin.sum_univ_two,
        Fin.isValue, Q, Matrix.of_apply]; norm_num; ring]
    refine lt_of_le_of_ne (by positivity) fun hz ↦ hx (funext fun ⟨i, k⟩ ↦ ?_)
    have hz' := hz.symm; have := sq_nonneg (x ⟨0, 0⟩ + x ⟨1, 0⟩)
    have h0 : x ⟨0, 0⟩ = 0 := sq_zero_of_mul_le 1 one_pos (by linarith [sq_nonneg (x ⟨1, 0⟩)])
    have h1 : x ⟨1, 0⟩ = 0 := sq_zero_of_mul_le 1 one_pos (by linarith [sq_nonneg (x ⟨0, 0⟩)])
    fin_cases i <;> fin_cases k <;> assumption
  have hpaper0 : paperRMatrix Q (fun _ ↦ 1) 0 0 = 0 := by
    ext ⟨e₁, _⟩ ⟨e₂, _⟩; have h₁ := mem_univ e₁; have h₂ := mem_univ e₂
    rw [commEdge_fin2_univ] at h₁ h₂; simp only [mem_insert, mem_singleton] at h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp [paperRMatrix, paperROffMatrix]
  have hsp (i : Fin 2) : primalPart s i = 0 := primalPart_mkDistGDState _ _ i
  have hs_eq : s.ofLp = Sum.elim (0 : AgentCoord (Fin 2) d → ℝ) (fun _ ↦ 1) := by
    ext (⟨i, k⟩ | ⟨e, k⟩) <;> [rw [← primalPart_apply s i k, hsp i];
      rw [← copyPart_apply s e k, copyPart_mkDistGDState]] <;> rfl
  have hlhs : -(s.ofLp ⬝ᵥ blockMatrix ((2 : ℝ) • Q) (M21Matrix Q 0 0)ᵀ
      (paperRMatrix Q (fun _ ↦ 1) 0 0) 0 *ᵥ s.ofLp) + gammaPrime Q 0 (fun _ ↦ 1) = 0 := by
    rw [hs_eq, blockMatrix_def, Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim, hpaper0,
      gammaPrime_const_eq, quadraticMinimizer_def, Matrix.mulVec_zero, neg_zero]; simp
  have hrhs : multiPoissonJumpGenerator (lyapunovDrift Q 0 0)
      (fun e ↦ lyapunovJump e) 0 (fun x ↦ ‖x‖ ^ 2) 0 s = 4 := by
    rw [multiPoissonJumpGenerator_lyapunov_norm_sq_eq hQ.isHermitian, W1Term_def, W2Term_def,
      W3Term_def, W4Term_def, W5Term_def, W6Term_def, W7Term_def]
    simp only [commEdge_fin2_univ, sum_pair (by decide :
      (⟨(0, 1), by decide⟩ : CommEdge (Fin 2)) ≠ ⟨(1, 0), by decide⟩), s, copyPart_mkDistGDState,
      dotProduct, Matrix.mulVec, QBlock_apply, Q, Matrix.of_apply, hsp]; norm_num
  exact ⟨hQ, by linarith⟩

/-- **Erratum 2 (`thm.pes-ms.proof.tex:345`)**: for `ι := Fin 3`, `d := fun _ ↦ 1`, and
`a := fun _ _ ↦ 1` (`a_max = 1`), `1 < ‖M21VarMatrix a 0‖` (equaling `√2`). -/
theorem erratum2_M21VarMatrix_opNorm_counterexample :
    (1 : ℝ) < ‖M21VarMatrix (d := fun _ : Fin 3 ↦ 1) (fun _ _ ↦ 1) 0‖ := by
  let d : Fin 3 → ℕ := fun _ ↦ 1
  let v : EuclideanSpace ℝ (AgentCoord (Fin 3) d) :=
    WithLp.toLp 2 (fun p ↦ if p.1 = 0 then (1 : ℝ) else 0)
  have hv_norm : ‖v‖ = 1 := by
    have : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma, Fin.sum_univ_three]; simp [v, d]
    nlinarith [norm_nonneg v]
  let w : EuclideanSpace ℝ (CopyCoord (Fin 3) d) := (EuclideanSpace.equiv _ ℝ).symm
    (M21VarMatrix (d := d) (fun _ _ ↦ 1) 0 *ᵥ v.ofLp)
  have hw_entry (c : CopyCoord (Fin 3) d) : w.ofLp c = if c.1.1.1 = 0 then (1 : ℝ) else 0 := by
    change (M21VarMatrix (d := d) (fun _ _ ↦ 1) 0 *ᵥ v.ofLp) c = _
    simp only [Matrix.mulVec, dotProduct, M21VarMatrix_apply]
    rw [sum_eq_single (⟨c.1.1.1, c.2⟩ : AgentCoord (Fin 3) d)
      (fun p _ hne ↦ by simp [hne.symm]) (fun hp ↦ absurd (mem_univ _) hp)]; simp [v]
  have hw_sq : ‖w‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]; simp_rw [hw_entry, d, Fin.sum_univ_one]
    have hflt : univ.filter (fun e : CommEdge (Fin 3) ↦ e.1.1 = 0) =
        {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩} := by
      ext ⟨⟨a, b⟩, hab⟩; fin_cases a <;> fin_cases b <;> (try exact absurd rfl hab) <;> simp
    rw [show (∑ e : CommEdge (Fin 3), ‖if e.1.1 = 0 then (1 : ℝ) else 0‖ ^ 2) =
        ∑ e ∈ univ.filter (fun e : CommEdge (Fin 3) ↦ e.1.1 = 0), (1 : ℝ) by
      rw [sum_filter]; refine sum_congr rfl fun e _ ↦ ?_; split_ifs <;> norm_num,
      hflt, sum_pair (by decide)]; norm_num
  have hle := Matrix.l2_opNorm_mulVec (M21VarMatrix (d := d) (fun _ _ ↦ 1) 0) v
  rw [hv_norm, mul_one] at hle; exact (sq_lt_sq₀ (by norm_num) (norm_nonneg _)).mp
    (by linarith [(sq_le_sq₀ (norm_nonneg w) (norm_nonneg _)).mpr hle])

end Errata1And2

/-! ### Erratum 3: Unit Weights and Overshoot `α = 1` in `(x̃, z̃)` Coordinates -/

section Erratum3

/-- **Erratum 3, Part 1 (`thm.pes-ms.proof.tex:48`)**:
$V(s) = \|\mathtt{errorToLyapunovEquiv}(s)\|^2$ violates $1 \|s\|^2 \le V(s) \le 1 \|s\|^2$. -/
theorem erratum3_lyapunov_unit_weights_counterexample :
    ∃ s₁ s₂ : DistGDState (Fin 2) (fun _ ↦ 1),
      1 * ‖s₁‖ ^ 2 < ‖errorToLyapunovEquiv s₁‖ ^ 2 ∧
        ‖errorToLyapunovEquiv s₂‖ ^ 2 < 1 * ‖s₂‖ ^ 2 := by
  let d : Fin 2 → ℕ := fun _ ↦ 1
  let s₁ : DistGDState (Fin 2) d := mkDistGDState (fun _ _ ↦ 1) (fun _ _ ↦ 0)
  let s₂ : DistGDState (Fin 2) d := mkDistGDState (fun _ _ ↦ 1) (fun _ _ ↦ 1)
  have hnorm (a b : ℝ) : ‖mkDistGDState (ι := Fin 2) (d := d)
      (fun _ _ ↦ a) (fun _ _ ↦ b)‖ ^ 2 = 2 * a ^ 2 + 2 * b ^ 2 := by
    rw [norm_sq_distGDState, commEdge_fin2_univ]
    simp only [primalPart_mkDistGDState, copyPart_mkDistGDState, Fin.sum_univ_two,
      sum_pair (by decide : (⟨(0, 1), by decide⟩ : CommEdge (Fin 2)) ≠ ⟨(1, 0), by decide⟩),
      d, Fin.sum_univ_one]; ring
  have hsw (a b : ℝ) : errorToLyapunovEquiv (mkDistGDState (ι := Fin 2) (d := d)
      (fun _ _ ↦ a) (fun _ _ ↦ b)) = mkDistGDState (fun _ _ ↦ a) (fun _ _ ↦ a - b) :=
    distGDState_ext (fun _ ↦ by simp only [primalPart_errorToLyapunovEquiv,
      primalPart_mkDistGDState]) (fun _ ↦ by simp only [copyPart_errorToLyapunovEquiv,
      primalPart_mkDistGDState, copyPart_mkDistGDState]; ext; rfl)
  refine ⟨s₁, s₂, ?_, ?_⟩ <;>
    [rw [show errorToLyapunovEquiv s₁ = s₂ by simpa [s₁, s₂] using hsw 1 0];
     rw [show errorToLyapunovEquiv s₂ = s₁ by simpa [s₁, s₂] using hsw 1 1]] <;>
    (dsimp [s₁, s₂]; rw [hnorm, hnorm]; norm_num)

private lemma timeDepODEFlow_distGDDrift_one_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℕ} (τ₀ : ℝ) (s : DistGDState ι d) (u : ℝ) :
    timeDepODEFlow (distGDDrift (1 : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) 0 0) τ₀ s u =
      mkDistGDState (fun i ↦ Real.exp (-(u - τ₀)) • primalPart s i) (copyPart s) := by
  let Q1 : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ := 1
  obtain ⟨L, hL⟩ := lipschitz_distGDDrift Q1 0 (aBound := fun _ ↦ 0)
    (fun _ _ ↦ by simp : ∀ (_ : CommEdge ι) (_ : ℝ), |(0 : ℝ)| ≤ 0)
  obtain ⟨B, hB⟩ := norm_distGDDrift_zero_le Q1 0 0
  let sp := mkDistGDState (primalPart s) (fun _ ↦ 0)
  let sc := mkDistGDState (fun _ ↦ 0) (copyPart s)
  let γ : ℝ → DistGDState ι d := fun v ↦ Real.exp (-(v - τ₀)) • sp + sc
  have hγ (v : ℝ) : γ v =
      mkDistGDState (fun i ↦ Real.exp (-(v - τ₀)) • primalPart s i) (copyPart s) :=
    distGDState_ext (fun _ ↦ by simp [γ, sp, sc]) (fun _ ↦ by simp [γ, sp, sc])
  have hinit : γ τ₀ = s := by
    rw [hγ, sub_self, neg_zero, Real.exp_zero]; simp_rw [one_smul]
    exact mkDistGDState_primalPart_copyPart s
  have hderiv (v : ℝ) : HasDerivAt γ (distGDDrift Q1 0 0 v (γ v)) v := by
    have hd1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x - τ₀))) (-Real.exp (-(v - τ₀))) v := by
      simpa using (((hasDerivAt_id v).sub_const τ₀).neg).exp
    refine ((hd1.smul_const sp).add_const sc).congr_deriv
      (distGDState_ext (fun i ↦ ?_) (fun _ ↦ by simp [sp])).symm
    simp only [primalPart_distGDDrift, hγ, primalPart_mkDistGDState, copyPart_mkDistGDState,
      primalPart_smul, sp]
    rw [show QBlock Q1 i i = 1 by ext; simp [Q1, Matrix.one_apply], Matrix.one_mulVec,
      sum_eq_zero (fun j _ ↦ by split_ifs with hj <;>
        [rfl; rw [show QBlock Q1 i j = 0 by ext; simp [Q1, Ne.symm hj], Matrix.zero_mulVec]]),
      add_zero]; ext; simp
  exact (congrFun (timeDepODEFlow_unique (continuous_distGDDrift Q1 0 fun _ ↦ continuous_const)
    hL hB hinit hderiv) u).symm.trans (hγ u)

private lemma erratum3_path_lower_bound
    (N : CommEdge (Fin 2) → ℝ≥0 → ((CommEdge (Fin 2) × ℕ) → ℝ≥0) → ℕ)
    {ω : (CommEdge (Fin 2) × ℕ) → ℝ≥0} (hpath : IsSimpleDisjointCounting (fun k s ↦ N k s ω))
    (hge : ∀ e : CommEdge (Fin 2), 1 ≤ N e (1 / 100) ω) :
    let d : Fin 2 → ℕ := fun _ ↦ 1
    let Q : Matrix (AgentCoord (Fin 2) d) (AgentCoord (Fin 2) d) ℝ := 1
    let s₀ : DistGDState (Fin 2) d := mkDistGDState (fun _ _ ↦ 1) (fun _ _ ↦ 0)
    4 * Real.exp (-(1 / 50 : ℝ)) ≤
      ‖distGDFlow Q 0 0 N 0 s₀ (1 / 100) ω - distGDEquilibrium Q 0‖ ^ 2 := by
  intro d Q s₀; obtain ⟨h0_path, hm_path, _, _, _⟩ := (isSimpleDisjointCounting_iff _).mp hpath
  let t : ℝ≥0 := 1 / 100; let M : ℝ≥0 → ℕ := fun s ↦ ∑ e : CommEdge (Fin 2), N e s ω
  let m : ℕ := M t - M 0; let τ : ℕ → ℝ≥0 := jumpTimeSeq M 0 t
  have ht₀t : (0 : ℝ≥0) ≤ t := zero_le
  let fl : ℝ≥0 → DistGDState (Fin 2) d := fun s ↦ distGDFlow Q 0 0 N 0 s₀ s ω
  have hrec : ∀ j ≤ m, (∑ e, N e (τ j) ω = ∑ e, N e 0 ω + j) ∧
      (∀ i, primalPart (fl (τ j)) i 0 = Real.exp (-((τ j : ℝ)))) ∧
      (∀ e, 1 ≤ N e (τ j) ω → Real.exp (-(t : ℝ)) ≤ copyPart (fl (τ j)) e 0) := by
    intro j hj; induction j with
    | zero => dsimp only [fl, τ]; rw [jumpTimeSeq_zero M ht₀t, distGDFlow_self]; refine ⟨by simp,
        fun _ ↦ by dsimp [s₀]; rw [primalPart_mkDistGDState]; simp,
        fun e _ ↦ by have := h0_path e; omega⟩
    | succ j ih =>
      obtain ⟨ih_sum, ih_primal, ih_copy⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨⟨k, hk_jump, _⟩, hk_all⟩ := multiPoissonJumpSDEFlow_jump_reset
        (distGDDrift Q 0 0) (fun e ↦ distGDJump e) N hpath ht₀t s₀ (by omega : j < m)
      obtain ⟨hflow_eq, hk_inc, hk_other⟩ := hk_all k hk_jump
      simp only [← distGDFlow_def] at hflow_eq
      have hsum_succ : ∑ e, N e (τ (j + 1)) ω = ∑ e, N e 0 ω + (j + 1) := by
        change N k (τ (j + 1)) ω = N k (τ j) ω + 1 at hk_inc
        have h1 := add_sum_erase univ (fun e ↦ N e (τ (j + 1)) ω) (mem_univ k)
        have h2 := add_sum_erase univ (fun e ↦ N e (τ j) ω) (mem_univ k)
        have h3 : ∑ e ∈ univ.erase k, N e (τ (j + 1)) ω = ∑ e ∈ univ.erase k, N e (τ j) ω :=
          sum_congr rfl fun e he ↦ hk_other e (ne_of_mem_erase he)
        omega
      let xMinus := timeDepODEFlow (distGDDrift Q 0 0) (τ j : ℝ) (fl (τ j)) (τ (j + 1) : ℝ)
      have hxMinus_eq : xMinus = mkDistGDState (fun i ↦ Real.exp (-((τ (j + 1) : ℝ) -
          (τ j : ℝ))) • primalPart (fl (τ j)) i) (copyPart (fl (τ j))) :=
        timeDepODEFlow_distGDDrift_one_zero (τ j : ℝ) _ (τ (j + 1) : ℝ)
      have hx_p (i : Fin 2) : primalPart xMinus i 0 = Real.exp (-(τ (j + 1) : ℝ)) := by
        rw [hxMinus_eq, primalPart_mkDistGDState, Pi.smul_apply, smul_eq_mul, ih_primal i,
          ← Real.exp_add]
        congr 1; ring
      refine ⟨hsum_succ, fun i ↦ by dsimp only [fl]; rw [hflow_eq, primalPart_add,
        primalPart_distGDJump, Pi.add_apply, Pi.zero_apply, add_zero]; exact hx_p i,
        fun e he ↦ ?_⟩
      dsimp only [fl] at *; rw [hflow_eq, copyPart_add, copyPart_distGDJump]; by_cases hek : e = k
      · subst hek; simp only [↓reduceDIte, Pi.add_apply, Pi.sub_apply]
        rw [show copyPart xMinus e 0 + (primalPart xMinus e.1.1 0 - copyPart xMinus e 0) =
          Real.exp (-(τ (j + 1) : ℝ)) by rw [← hx_p e.1.1]; ring]
        exact Real.exp_le_exp.mpr
          (neg_le_neg (NNReal.coe_le_coe.mpr (jumpTimeSeq_mem_Icc M ht₀t (j + 1)).2))
      · rw [dite_eq_right hek, Pi.add_apply, Pi.zero_apply, add_zero]
        change Real.exp (-(t : ℝ)) ≤ copyPart xMinus e 0
        rw [hxMinus_eq, copyPart_mkDistGDState]; exact ih_copy e (hk_other e hek ▸ he)
  obtain ⟨hm_sum, hm_primal, hm_copy⟩ := hrec m le_rfl
  have hτm_le : τ m ≤ t := (jumpTimeSeq_mem_Icc M ht₀t m).2
  have hm_eq (e : CommEdge (Fin 2)) : N e (τ m) ω = N e t ω := by
    have hM0_le : M 0 ≤ M t := sum_le_sum fun k _ ↦ hm_path k ht₀t
    have hsum_eq : ∑ e' : CommEdge (Fin 2), (N e' t ω - N e' (τ m) ω) = 0 := by
      rw [sum_tsub_distrib univ fun e' _ ↦ hm_path e' hτm_le]
      change M t - M (τ m) = 0; change M (τ m) = M 0 + m at hm_sum; omega
    have h0 := (sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).mp hsum_eq e (mem_univ e)
    have hle : N e (τ m) ω ≤ N e t ω := hm_path e hτm_le; omega
  have htail : fl t = timeDepODEFlow (distGDDrift Q 0 0) (τ m : ℝ) (fl (τ m)) (t : ℝ) := by
    dsimp only [fl]; rw [distGDFlow_def, multiPoissonJumpSDEFlow_eq_timeDepODEFlow_of_mem_Ico
      (distGDDrift Q 0 0) (fun e ↦ distGDJump e) N hpath ht₀t s₀ le_rfl hτm_le le_rfl
      fun hlt ↦ absurd hlt (by omega), ← distGDFlow_def]
  change 4 * Real.exp (-(1 / 50 : ℝ)) ≤ ‖fl t - distGDEquilibrium Q 0‖ ^ 2
  rw [htail, timeDepODEFlow_distGDDrift_one_zero, distGDEquilibrium_zero Q, sub_zero,
    norm_sq_distGDState]
  simp only [primalPart_mkDistGDState, copyPart_mkDistGDState, Pi.smul_apply, smul_eq_mul,
    Fin.sum_univ_two, d, Fin.sum_univ_one, commEdge_fin2_univ,
    sum_pair (by decide : (⟨(0, 1), by decide⟩ : CommEdge (Fin 2)) ≠ ⟨(1, 0), by decide⟩)]
  have hp (i : Fin 2) : Real.exp (-(1 / 50 : ℝ)) ≤
      (Real.exp (-((t : ℝ) - (τ m : ℝ))) * primalPart (fl (τ m)) i 0) ^ 2 := by
    rw [hm_primal i, ← Real.exp_add, sq, ← Real.exp_add, show -((t : ℝ) - (τ m : ℝ)) +
      -(τ m : ℝ) = -(1 / 100 : ℝ) by simp only [t]; norm_num; ring]; norm_num
  have hc (e : CommEdge (Fin 2)) : Real.exp (-(1 / 50 : ℝ)) ≤ (copyPart (fl (τ m)) e 0) ^ 2 := by
    have hge_e := hm_copy e ((hm_eq e).symm ▸ hge e)
    have hsq := (sq_le_sq₀ (Real.exp_pos _).le (le_trans (Real.exp_pos _).le hge_e)).mpr hge_e
    rwa [sq, ← Real.exp_add, show -(t : ℝ) + -(t : ℝ) = -(1 / 50 : ℝ) by
      simp only [t]; norm_num] at hsq
  linarith only [hp 0, hp 1, hc ⟨(0, 1), by decide⟩, hc ⟨(1, 0), by decide⟩]

/-- **Erratum 3, Part 2 (`thm.pes-ms.proof.tex:366-368`)**: for `ι := Fin 2`, `d := fun _ ↦ 1`,
`Q = 1`, `q = a = 0`, `λ ≡ 1000`, overshoot `α = 1` fails at `t₀ = 0, t = 1 / 100`. -/
theorem erratum3_alpha_one_flow_counterexample :
    let d : Fin 2 → ℕ := fun _ ↦ 1
    let Q : Matrix (AgentCoord (Fin 2) d) (AgentCoord (Fin 2) d) ℝ := 1
    let q : AgentCoord (Fin 2) d → ℝ := 0
    let lam : CommEdge (Fin 2) → ℝ≥0 := fun _ ↦ 1000
    let P := piUnitExpSeqLaw (CommEdge (Fin 2))
    let N := piPoissonCountingProcess lam
    let t₀ : ℝ≥0 := 0
    let t : ℝ≥0 := 1 / 100
    let s₀ : DistGDState (Fin 2) d := mkDistGDState (fun _ _ ↦ 1) (fun _ _ ↦ 0)
    Q.PosDef ∧ IsFilteredIndepPoisson (piPoissonFiltration lam) P N lam ∧
      ∀ β : ℝ, 0 < β →
        1 * ‖s₀ - distGDEquilibrium Q q‖ ^ 2 * Real.exp (-β * ((t : ℝ) - (t₀ : ℝ))) + 1 / 10 <
          ∫ ω, ‖distGDFlow Q q 0 N t₀ s₀ t ω - distGDEquilibrium Q q‖ ^ 2 ∂P := by
  intro d Q q lam P N t₀ t s₀; dsimp only [q]
  let _ : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  have hQ : Q.PosDef := Matrix.PosDef.one
  have hN := isFilteredIndepPoisson_piPoissonCountingProcess lam
  refine ⟨hQ, hN, fun β hβ ↦ ?_⟩
  have hs₀_sq : ‖s₀ - distGDEquilibrium Q 0‖ ^ 2 = 2 := by
    rw [distGDEquilibrium_zero Q, sub_zero, norm_sq_distGDState]; dsimp only [s₀]
    simp only [primalPart_mkDistGDState, copyPart_mkDistGDState, Fin.sum_univ_two, d,
      Fin.sum_univ_one]; norm_num
  have ht0t : (0 : ℝ≥0) ≤ t := zero_le
  have hlhs_le : 1 * ‖s₀ - distGDEquilibrium Q 0‖ ^ 2 * Real.exp (-β * ((t : ℝ) - (t₀ : ℝ))) +
      1 / 10 ≤ 21 / 10 := by
    rw [hs₀_sq]; linarith [Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hβ.le) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht0t)))]
  let A : Set ((CommEdge (Fin 2) × ℕ) → ℝ≥0) := {ω | ∀ e : CommEdge (Fin 2), 1 ≤ N e t ω}
  have hA_eq : A = ⋂ e : CommEdge (Fin 2), (fun ω ↦ N e t ω - N e 0 ω) ⁻¹' Set.Ici 1 := by
    ext ω; simp only [A, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Ici]
    refine forall_congr' fun e ↦ ?_; have h0 : N e 0 ω = 0 := by
      dsimp only [N]; rw [piPoissonCountingProcess_apply, poissonCountingProcess_zero_time]
    omega
  have hm_e (e : CommEdge (Fin 2)) : Measurable (fun ω ↦ N e t ω - N e 0 ω) :=
    (((hN.coord e).adapted t).mono ((piPoissonFiltration lam).le t) le_rfl).sub
      (((hN.coord e).adapted 0).mono ((piPoissonFiltration lam).le 0) le_rfl)
  have hA_meas : MeasurableSet A := hA_eq ▸ MeasurableSet.iInter fun e ↦ hm_e e measurableSet_Ici
  have hP_A : P.real A = (1 - Real.exp (-10)) ^ 2 := by
    have hpi := (hN.iIndepFun_sub ht0t).meas_iInter
      (s := fun e : CommEdge (Fin 2) ↦ (fun ω ↦ N e t ω - N e 0 ω) ⁻¹' Set.Ici 1)
      fun e ↦ ⟨Set.Ici 1, measurableSet_Ici, rfl⟩
    have hfac (e : CommEdge (Fin 2)) :
        (P ((fun ω ↦ N e t ω - N e 0 ω) ⁻¹' Set.Ici 1)).toReal = 1 - Real.exp (-10) := by
      have hc : (fun ω ↦ N e t ω - N e 0 ω) ⁻¹' Set.Ici 1 =
          ((fun ω ↦ N e t ω - N e 0 ω) ⁻¹' {0})ᶜ := by ext ω; simp; omega
      have hzero :
          P.real ((fun ω ↦ N e t ω - N e 0 ω) ⁻¹' {0}) = Real.exp (-10) := by
        have hmz := measureReal_sum_sub_eq_zero (hN.coord e).isFilteredIndepPoisson ht0t
        simp_rw [Fintype.sum_unique] at hmz
        dsimp only [P, N]
        rw [show (fun ω ↦ piPoissonCountingProcess lam e t ω -
              piPoissonCountingProcess lam e 0 ω) ⁻¹' {0} =
            {ω | piPoissonCountingProcess lam e t ω -
              piPoissonCountingProcess lam e 0 ω = 0} by rfl, hmz]
        congr 1; dsimp [lam, t]; norm_num
      rw [← Measure.real_def, hc, measureReal_compl (hm_e e (measurableSet_singleton 0)),
        probReal_univ, hzero]
    rw [Measure.real, hA_eq, hpi, ENNReal.toReal_prod]; dsimp only [P, N] at hfac ⊢
    rw [prod_congr rfl fun e _ ↦ hfac e, prod_const, commEdge_fin2_univ, card_pair (by decide)]
  have hexp_10 : Real.exp (-10) ≤ 1 / 1024 := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
      (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1) 10
    rw [← Real.exp_nat_mul] at hpow; norm_num at hpow
    rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by simpa using hpow)
  have hexp_50 : 49 / 50 ≤ Real.exp (-(1 / 50 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 50 : ℝ))]
  have hint :
      Integrable (fun ω ↦ ‖distGDFlow Q 0 0 N t₀ s₀ t ω - distGDEquilibrium Q 0‖ ^ 2) P := by
    obtain ⟨Ld, hLd⟩ := lipschitz_distGDDrift Q 0
      (fun _ _ ↦ by simp : ∀ (_ : CommEdge (Fin 2)) (_ : ℝ), |(0 : ℝ)| ≤ (0 : ℝ))
    obtain ⟨Bd, hBd⟩ := norm_distGDDrift_zero_le Q 0 0
    obtain ⟨Lg, hLg⟩ := lipschitz_distGDJump (ι := Fin 2) (d := d)
    obtain ⟨Bg, hBg⟩ := norm_distGDJump_zero_le (ι := Fin 2) (d := d); simp_rw [distGDFlow_def]
    exact integrable_sq_sub_of_memLp (memLp_two_multiPoissonJumpSDEFlow (continuous_distGDDrift
      Q 0 fun _ ↦ continuous_const) hLd hBd continuous_distGDJump hLg hBg hN t₀ s₀ t) _
  have hfull := const_mul_prob_le_integral hint (fun _ ↦ sq_nonneg _) (98 / 25 : ℝ) (by
    filter_upwards [ae_restrict_of_ae (ae_isSimpleDisjointCounting hN),
      ae_restrict_mem hA_meas] with ω hpath hωA
    have hlb := erratum3_path_lower_bound N hpath hωA; dsimp only [t₀, t] at hlb ⊢; linarith)
  have : (1023 / 1024 : ℝ) ^ 2 ≤ (1 - Real.exp (-10)) ^ 2 := by nlinarith
  rw [hP_A] at hfull; nlinarith

end Erratum3

/-! ### Erratum 5: Missing `√α` Factor in First-Moment Jensen Bound (`03-main-results.tex:199`) -/

section Erratum5

/-- **Erratum 5 (`03-main-results.tex:199`)**: with `Q = 1`, `q = a = 0`, `β = 1 / 4`,
`IsGPUESMSWith` holds with `α = 36`, yet `√c₃ = 1/2` instead of `√α = 6` fails at `t = 0`. -/
theorem erratum5_jensen_first_moment_counterexample :
    let d : Fin 2 → ℕ := fun _ ↦ 1
    let Q : Matrix (AgentCoord (Fin 2) d) (AgentCoord (Fin 2) d) ℝ := 1
    let P := piUnitExpSeqLaw (CommEdge (Fin 2))
    let s₀ : DistGDState (Fin 2) d :=
      mkDistGDState (fun i _ ↦ if i = 0 then 1 else 0) (fun _ _ ↦ 0)
    ∃ (lam : CommEdge (Fin 2) → ℝ≥0) (hQ : Q.PosDef),
      let _ : Nonempty (AgentCoord (Fin 2) d) := ⟨⟨0, 0⟩⟩
      let N := piPoissonCountingProcess lam
      (1 / 4 : ℝ) < 2 * hQ.isHermitian.minEigenvalue ∧
      IsFilteredIndepPoisson (piPoissonFiltration lam) P N lam ∧
      IsGPUESMSWith P (distGDFlow Q 0 0 N) (distGDEquilibrium Q 0) ((2 * 2 + 2) ^ 2) (1 / 4) 0 ∧
      Real.sqrt (1 / 4 : ℝ) * (∫ _ω, ‖s₀ - distGDEquilibrium Q 0‖ ∂P) *
          Real.exp (-(1 / 2) * (1 / 4) * ((0 : ℝ) - 0)) + Real.sqrt 0 <
        ∫ ω, ‖distGDFlow Q 0 0 N 0 s₀ 0 ω - distGDEquilibrium Q 0‖ ∂P := by
  intro d Q P s₀; have _hne : Nonempty (AgentCoord (Fin 2) d) := ⟨⟨0, 0⟩⟩
  let _ : StarOrderedRing ℝ := RCLike.toStarOrderedRing; have hQ : Q.PosDef := Matrix.PosDef.one
  have hmin_eq : hQ.isHermitian.minEigenvalue = 1 := by
    obtain ⟨i, hi⟩ := hQ.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1
    have h1 := hQ.isHermitian.mulVec_eigenvectorBasis i
    simp only [Q, Matrix.one_mulVec, hi] at h1
    have hne0 : (hQ.isHermitian.eigenvectorBasis i).ofLp ≠ 0 := fun h0 ↦ by
      have : ‖hQ.isHermitian.eigenvectorBasis i‖ = 0 := by rw [EuclideanSpace.norm_eq, h0]; simp
      linarith [hQ.isHermitian.eigenvectorBasis.norm_eq_one i]
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hne0
    have hp_eq := congrFun h1 p; simp only [Pi.smul_apply, smul_eq_mul] at hp_eq
    exact mul_left_cancel₀ hp (by linarith)
  have hβ_lt : (1 / 4 : ℝ) < 2 * hQ.isHermitian.minEigenvalue := by rw [hmin_eq]; norm_num
  obtain ⟨_, _, _, hpart_b⟩ := mean_square_exponential_stability_zero_drift.{0, 0, 0} hQ 0
  obtain ⟨lamD, _, hstab⟩ := hpart_b (by norm_num : (0 : ℝ) < 1 / 4) hβ_lt
  let lam : CommEdge (Fin 2) → ℝ≥0 := fun _ ↦ Real.toNNReal lamD + 1
  have hN := isFilteredIndepPoisson_piPoissonCountingProcess lam
  have hgpues : IsGPUESMSWith P (distGDFlow Q 0 0 (piPoissonCountingProcess lam))
      (distGDEquilibrium Q 0) ((2 * 2 + 2) ^ 2) (1 / 4) 0 := by
    have h0 : (fun (_ : CommEdge (Fin 2)) (_ : ℝ) ↦ (0 : ℝ)) = 0 := rfl
    dsimp only [P]; simpa [h0] using hstab hN fun _ ↦ lt_coe_of_toNNReal_add_one_le le_rfl
  have hs₀ : ‖s₀ - distGDEquilibrium Q 0‖ = 1 := by
    rw [distGDEquilibrium_zero Q, sub_zero]; have hsq : ‖s₀‖ ^ 2 = 1 := by
      rw [norm_sq_distGDState]; dsimp only [s₀]
      simp only [primalPart_mkDistGDState, copyPart_mkDistGDState, Fin.sum_univ_two, d,
        Fin.sum_univ_one]; norm_num
    nlinarith [norm_nonneg s₀]
  have hint : ∫ _ω, ‖s₀ - distGDEquilibrium Q 0‖ ∂P = 1 := by
    rw [hs₀, integral_const, probReal_univ, smul_eq_mul, mul_one]
  refine ⟨lam, hQ, hβ_lt, hN, hgpues, ?_⟩
  simp_rw [distGDFlow_self]
  rw [hint, Real.sqrt_zero, show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]; norm_num

end Erratum5

end Papers.arxiv_2511_06379
