module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinchao Feng, Charles Kulick, Sui Tang,
   "Data-driven Learning of Interaction Laws in Multispecies Particle Systems with Gaussian
   Processes: Convergence Theory and Applications", arXiv:2511.02053 (v1),
   https://arxiv.org/abs/2511.02053. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02053.Witnesses
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic

/-!
# Constructive Source-Errata Disproofs (`README.md#formalization-notes`)

All disproofs in this module use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) on the genuine 1D constant-kernel RKHS pullback `ConstUnitRKHS` (`K(r, r') = 1`):

* `representerElement_hetero_literal_ne_krrEstimator`: `\eqref{solution1}`
  (`main_file.tex:1497, 1540`) fails for heterogeneous $\lambda^{pq}$.
* `gpPosteriorVar_fourBlock_target_ne`: `\eqref{kr}` (`main_file.tex:850–857`) fails with the
  four-block target vector in place of the single $(p, q)$-block target.
* `noisy_sample_bound_one_div_d_false` & `convergence_one_div_d_false`: the `1/d` noise factor in
  Theorems 5/B.4 and 6 (`main_file.tex:886, 897–898, 1713, 1762, 1785–1792`) fails as $d \to \infty$
  with $\sigma = d$.
* `inv_sqrtM_lam_pow_ge_one`: the literal schedule $\lambda = M^{-1/(2\gamma+1)}$ fails the
  claimed $(\sqrt{M}\lambda_{\min})^{-1} \lesssim M^{-\gamma/(2\gamma+1)}$ decay for all
  $\gamma \in (0, 1/2]$ and $M \ge 2$.
-/

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Matrix

public section

namespace Papers.arxiv_2511_02053

/-! ### Part 3: Constructive Errata Disproofs (`README.md#formalization-notes`) -/

section ErrataDisproofs

/-- Constant-unit-kernel 1D RKHS on $[0, R]$ built via pullback of the 1D Matérn-3/2 RKHS to
$0 \in \mathbb{R}^1$ (`K(r, r') = 1` identically on $[0, R]$). -/
abbrev ConstUnitRKHS (R : ℝ) : Type _ :=
  MaternPullbackRKHS (fun _ : Set.Icc (0 : ℝ) R ↦ (0 : EuclideanSpace ℝ (Fin 1)))

private lemma constUnit_rkhsKer_apply {R : ℝ} (pq : SpeciesPair) (x y : Set.Icc (0 : ℝ) R) :
    rkhsKer (fun _ : SpeciesPair ↦ ConstUnitRKHS R) pq x y = 1 := by
  rw [rkhsKer_def, RKHS.scalarKer_apply, RKHS.kernel_pullbackSpace, Real.kernel_maternRKHS_one,
    sub_self, Real.maternCorrelation_zero]

private lemma constUnit_ker_eq {R : ℝ} (pq : SpeciesPair) (x y : Set.Icc (0 : ℝ) R) :
    rkhsKer (fun _ : SpeciesPair ↦ ConstUnitRKHS R) pq x =
      rkhsKer (fun _ : SpeciesPair ↦ ConstUnitRKHS R) pq y := by
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq,
    inner_sub_left, inner_sub_right, inner_sub_right, inner_rkhsKer_left, inner_rkhsKer_left,
    inner_rkhsKer_left, inner_rkhsKer_left, constUnit_rkhsKer_apply, constUnit_rkhsKer_apply,
    constUnit_rkhsKer_apply, constUnit_rkhsKer_apply]
  norm_num

private lemma constUnit_kernelExtendZero {R : ℝ} (pq : SpeciesPair) {r r' : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) R) (hr' : r' ∈ Set.Icc (0 : ℝ) R) :
    rkhsKernelExtendZero (fun _ : SpeciesPair ↦ ConstUnitRKHS R) pq r r' = 1 := by
  rw [rkhsKernelExtendZero_of_mem _ pq hr hr', rkhsKernel_def, inner_rkhsKer_left,
    constUnit_rkhsKer_apply]

private lemma matrix_posDef_inv_mulVec_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) {v Z : n → ℝ} (hAv : A *ᵥ v = Z) :
    A⁻¹ *ᵥ Z = v := by
  rw [← hAv, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (IsUnit.mk0 _ hA.det_pos.ne'), Matrix.one_mulVec]

/-- Literal `\eqref{solution1}` coefficient formula from `main_file.tex:1497, 1540`
applied to heterogeneous regularization weights $\lambda^{pq} > 0$, substituting
$\lambda^{pq} N M L I$ into `datasetForceCov` rather than `heteroRegForceCov`. -/
noncomputable def heteroRepresenterLiteralCoeff {d N₁ N₂ M L : ℕ} {R : ℝ}
    (H : SpeciesPair → Type*) [∀ pq, NormedAddCommGroup (H pq)]
    [∀ pq, InnerProductSpace ℝ (H pq)] [∀ pq, CompleteSpace (H pq)]
    [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ]
    (lam : SpeciesPair → ℝ) (Xdata : Fin M → Fin L → StateVec d N₁ N₂)
    (Zdata : ObsIdx d N₁ N₂ M L → ℝ) (pq : SpeciesPair) (idx : PairIdx N₁ N₂ M L) : ℝ :=
  let v := (datasetForceCov (rkhsKernelExtendZero H) Xdata +
      (lam pq * (totalAgents N₁ N₂ : ℝ) * (M : ℝ) * (L : ℝ)) • 1)⁻¹ *ᵥ Zdata
  if agentSpecies idx.2.1 = pq.1 ∧ agentSpecies idx.2.2 = pq.2 then
    ((totalAgents N₁ N₂ : ℝ)⁻¹) *
      ∑ α : Fin d, dispVec (Xdata idx.1.1 idx.1.2) idx.2.1 idx.2.2 α * v ⟨idx.1, ⟨idx.2.1, α⟩⟩
  else 0

/-- Unfolding equation for `heteroRepresenterLiteralCoeff`. -/
theorem heteroRepresenterLiteralCoeff_def {d N₁ N₂ M L : ℕ} {R : ℝ}
    (H : SpeciesPair → Type*) [∀ pq, NormedAddCommGroup (H pq)]
    [∀ pq, InnerProductSpace ℝ (H pq)] [∀ pq, CompleteSpace (H pq)]
    [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ]
    (lam : SpeciesPair → ℝ) (Xdata : Fin M → Fin L → StateVec d N₁ N₂)
    (Zdata : ObsIdx d N₁ N₂ M L → ℝ) (pq : SpeciesPair) (idx : PairIdx N₁ N₂ M L) :
    heteroRepresenterLiteralCoeff H lam Xdata Zdata pq idx =
      let v := (datasetForceCov (rkhsKernelExtendZero H) Xdata +
          (lam pq * (totalAgents N₁ N₂ : ℝ) * (M : ℝ) * (L : ℝ)) • 1)⁻¹ *ᵥ Zdata
      if agentSpecies idx.2.1 = pq.1 ∧ agentSpecies idx.2.2 = pq.2 then
        ((totalAgents N₁ N₂ : ℝ)⁻¹) *
          ∑ α : Fin d, dispVec (Xdata idx.1.1 idx.1.2) idx.2.1 idx.2.2 α * v ⟨idx.1, ⟨idx.2.1, α⟩⟩
      else 0 := by unfold heteroRepresenterLiteralCoeff; rfl

private lemma errata_integrable_finset_sum_measure {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {ι : Type*} (s : Finset ι) (μ : ι → Measure α)
    {f : α → E} (hf : ∀ p ∈ s, Integrable f (μ p)) :
    Integrable f (∑ p ∈ s, μ p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add_measure
        (ih fun p hp ↦ hf p (Finset.mem_insert_of_mem hp))

private lemma errata_integral_finset_sum_measure {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} (s : Finset ι) (μ : ι → Measure α)
    {f : α → E} (hf : ∀ p ∈ s, Integrable f (μ p)) :
    ∫ x, f x ∂(∑ p ∈ s, μ p) = ∑ p ∈ s, ∫ x, f x ∂(μ p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        integral_add_measure (hf a (Finset.mem_insert_self a s))
          (errata_integrable_finset_sum_measure s μ
            fun p hp ↦ hf p (Finset.mem_insert_of_mem hp)),
        ih fun p hp ↦ hf p (Finset.mem_insert_of_mem hp)]

private noncomputable def errataX : StateVec 1 2 1
  | Sum.inl 0 => 0
  | Sum.inl 1 => (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 1) 1
  | Sum.inr 0 => (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 1) 1

private lemma errataX_pairDist_mem (i i' : AgentIdx 2 1) :
    pairDist errataX i i' ∈ Set.Icc (0 : ℝ) 1 := by
  have h12 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h01 : pairDist errataX (Sum.inl 0) (Sum.inl 1) = 1 / 2 := by
    simp only [pairDist_def, dispVec_def, errataX, sub_zero, norm_smul, EuclideanSpace.single,
      PiLp.norm_single, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), norm_one, mul_one]
  have h02 : pairDist errataX (Sum.inl 0) (Sum.inr 0) = 1 / 2 := by
    simp only [pairDist_def, dispVec_def, errataX, sub_zero, norm_smul, EuclideanSpace.single,
      PiLp.norm_single, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), norm_one, mul_one]
  have h12d : pairDist errataX (Sum.inl 1) (Sum.inr 0) = 0 := by
    simp only [pairDist_def, dispVec_def, errataX, sub_self, norm_zero]
  rcases i with i | i <;> rcases i' with i' | i' <;> fin_cases i <;> fin_cases i' <;> dsimp
  · simp
  · rw [h01]; exact h12
  · rw [pairDist_symm, h01]; exact h12
  · simp
  · rw [h02]; exact h12
  · rw [h12d]; norm_num
  · rw [pairDist_symm, h02]; exact h12
  · rw [pairDist_symm, h12d]; norm_num
  · simp

private lemma errataX_dispKernelDisp_entry (pq : SpeciesPair) (i j : AgentIdx 2 1) :
    (dispDesignMatrix (fun (_ _ : Fin 1) ↦ errataX) pq *
        pairKernelMatrix (rkhsKernelExtendZero (fun _ : SpeciesPair ↦ ConstUnitRKHS 1))
          (fun (_ _ : Fin 1) ↦ errataX) pq *
        (dispDesignMatrix (fun (_ _ : Fin 1) ↦ errataX) pq)ᵀ)
      ⟨⟨0, 0⟩, ⟨i, 0⟩⟩ ⟨⟨0, 0⟩, ⟨j, 0⟩⟩ =
      if agentSpecies i = pq.1 ∧ agentSpecies j = pq.1 then
        ∑ i' : AgentIdx 2 1, ∑ j' : AgentIdx 2 1,
          if agentSpecies i' = pq.2 ∧ agentSpecies j' = pq.2 then
            dispVec errataX i i' 0 * dispVec errataX j j' 0
          else 0
      else 0 := by
  have hk (a b c d : AgentIdx 2 1) :
      rkhsKernelExtendZero (fun _ : SpeciesPair ↦ ConstUnitRKHS 1) pq
        (pairDist errataX a b) (pairDist errataX c d) = 1 :=
    constUnit_kernelExtendZero pq (errataX_pairDist_mem a b) (errataX_pairDist_mem c d)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dispDesignMatrix_def, pairKernelMatrix_def,
    Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_one]
  have hy (x₁ x₂ : AgentIdx 2 1) :
      (∑ i₁ : AgentIdx 2 1, ∑ i₂ : AgentIdx 2 1,
        (if True ∧ i = i₁ ∧ agentSpecies i = pq.1 ∧
            agentSpecies i₂ = pq.2 then dispVec errataX i i₂ 0 else 0) *
        (if agentSpecies i₁ = pq.1 ∧ agentSpecies i₂ = pq.2 ∧ agentSpecies x₁ = pq.1 ∧
            agentSpecies x₂ = pq.2 then
          rkhsKernelExtendZero (fun _ : SpeciesPair ↦ ConstUnitRKHS 1) pq
            (pairDist errataX i₁ i₂) (pairDist errataX x₁ x₂)
        else 0)) =
      ∑ i' : AgentIdx 2 1,
        if agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 ∧ agentSpecies x₁ = pq.1 ∧
            agentSpecies x₂ = pq.2 then dispVec errataX i i' 0 else 0 := by
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun i' _ ↦ ?_
      by_cases hi : agentSpecies i = pq.1 <;> by_cases hi' : agentSpecies i' = pq.2 <;>
        by_cases hx1 : agentSpecies x₁ = pq.1 <;> by_cases hx2 : agentSpecies x₂ = pq.2 <;>
        simp [hi, hi', hx1, hx2, hk]
    · intro b _ hb; simp [Ne.symm hb]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  simp_rw [hy]
  rw [Finset.sum_eq_single j]
  · split_ifs with hij
    · simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
      by_cases hi' : agentSpecies i' = pq.2 <;> by_cases hj' : agentSpecies j' = pq.2 <;>
        simp [hij.1, hij.2, hi', hj']
    · simp only [not_and] at hij
      by_cases hi : agentSpecies i = pq.1
      · simp [hij hi]
      · simp [hi]
  · intro b _ hb; simp [Ne.symm hb]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma errataX_pairForceCov_entries (i j : AgentIdx 2 1) :
    (pairForceCov (fun _ : SpeciesPair ↦ ConstUnitRKHS 1) (fun (_ _ : Fin 1) ↦ errataX)
        (0, 0) ⟨⟨0, 0⟩, ⟨i, 0⟩⟩ ⟨⟨0, 0⟩, ⟨j, 0⟩⟩ =
      match i, j with
      | Sum.inl 0, Sum.inl 0 => 1 / 36
      | Sum.inl 0, Sum.inl 1 => -(1 / 36)
      | Sum.inl 1, Sum.inl 0 => -(1 / 36)
      | Sum.inl 1, Sum.inl 1 => 1 / 36
      | _, _ => 0) ∧
    (pairForceCov (fun _ : SpeciesPair ↦ ConstUnitRKHS 1) (fun (_ _ : Fin 1) ↦ errataX)
        (0, 1) ⟨⟨0, 0⟩, ⟨i, 0⟩⟩ ⟨⟨0, 0⟩, ⟨j, 0⟩⟩ =
      match i, j with
      | Sum.inl 0, Sum.inl 0 => 1 / 36
      | _, _ => 0) ∧
    (pairForceCov (fun _ : SpeciesPair ↦ ConstUnitRKHS 1) (fun (_ _ : Fin 1) ↦ errataX)
        (1, 0) ⟨⟨0, 0⟩, ⟨i, 0⟩⟩ ⟨⟨0, 0⟩, ⟨j, 0⟩⟩ =
      match i, j with
      | Sum.inr 0, Sum.inr 0 => 1 / 36
      | _, _ => 0) ∧
    (pairForceCov (fun _ : SpeciesPair ↦ ConstUnitRKHS 1) (fun (_ _ : Fin 1) ↦ errataX)
        (1, 1) ⟨⟨0, 0⟩, ⟨i, 0⟩⟩ ⟨⟨0, 0⟩, ⟨j, 0⟩⟩ = 0) := by
  simp only [pairForceCov_def, Matrix.smul_apply, smul_eq_mul, errataX_dispKernelDisp_entry,
    totalAgents_def]
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp only [agentSpecies_inl, agentSpecies_inr, Fintype.sum_sum_type, Fin.sum_univ_two,
      Fin.sum_univ_one, dispVec_def, errataX, sub_self, sub_zero, PiLp.zero_apply,
      PiLp.sub_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul] <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

private lemma errataX_pairForceCov_00 (i j : AgentIdx 2 1) :
    pairForceCov (fun _ : SpeciesPair ↦ ConstUnitRKHS 1) (fun (_ _ : Fin 1) ↦ errataX)
        (0, 0) ⟨⟨0, 0⟩, ⟨i, 0⟩⟩ ⟨⟨0, 0⟩, ⟨j, 0⟩⟩ =
      match i, j with
      | Sum.inl 0, Sum.inl 0 => 1 / 36
      | Sum.inl 0, Sum.inl 1 => -(1 / 36)
      | Sum.inl 1, Sum.inl 0 => -(1 / 36)
      | Sum.inl 1, Sum.inl 1 => 1 / 36
      | _, _ => 0 := (errataX_pairForceCov_entries i j).1

private lemma errataX_pairForceCov_01 (i j : AgentIdx 2 1) :
    pairForceCov (fun _ : SpeciesPair ↦ ConstUnitRKHS 1) (fun (_ _ : Fin 1) ↦ errataX)
        (0, 1) ⟨⟨0, 0⟩, ⟨i, 0⟩⟩ ⟨⟨0, 0⟩, ⟨j, 0⟩⟩ =
      match i, j with
      | Sum.inl 0, Sum.inl 0 => 1 / 36
      | _, _ => 0 := (errataX_pairForceCov_entries i j).2.1

private lemma errataX_pairForceCov_10 (i j : AgentIdx 2 1) :
    pairForceCov (fun _ : SpeciesPair ↦ ConstUnitRKHS 1) (fun (_ _ : Fin 1) ↦ errataX)
        (1, 0) ⟨⟨0, 0⟩, ⟨i, 0⟩⟩ ⟨⟨0, 0⟩, ⟨j, 0⟩⟩ =
      match i, j with
      | Sum.inr 0, Sum.inr 0 => 1 / 36
      | _, _ => 0 := (errataX_pairForceCov_entries i j).2.2.1

private lemma errataX_pairForceCov_11 (i j : AgentIdx 2 1) :
    pairForceCov (fun _ : SpeciesPair ↦ ConstUnitRKHS 1) (fun (_ _ : Fin 1) ↦ errataX)
        (1, 1) ⟨⟨0, 0⟩, ⟨i, 0⟩⟩ ⟨⟨0, 0⟩, ⟨j, 0⟩⟩ = 0 :=
  (errataX_pairForceCov_entries i j).2.2.2

/-- **Erratum Disproof 1 (`\eqref{solution1}`, `main_file.tex:1497, 1540`)**: the literal scalar
formula `heteroRepresenterLiteralCoeff` disagrees with the true heterogeneous KRR estimator
`krrEstimator` for `lam (0, 0) = 1`, `lam pq = 2` (`pq ≠ (0, 0)`). Standard Lean axioms only. -/
theorem representerElement_hetero_literal_ne_krrEstimator :
    let H := fun _ : SpeciesPair ↦ ConstUnitRKHS 1
    let Zdata : ObsIdx 1 2 1 1 1 → ℝ := fun idx ↦ if idx.2.1 = Sum.inl 0 then 1 else 0
    let lam : SpeciesPair → ℝ := fun pq ↦ if pq = (0, 0) then 1 else 2
    ∃ Xdata : Fin 1 → Fin 1 → StateVec 1 2 1,
      (∀ m l i i', pairDist (Xdata m l) i i' ∈ Set.Icc (0 : ℝ) 1) ∧
      representerElement H Xdata (heteroRepresenterLiteralCoeff H lam Xdata Zdata) ≠
        krrEstimator (H := H) lam Xdata Zdata := by
  intro H Zdata lam
  let Xdata : Fin 1 → Fin 1 → StateVec 1 2 1 := fun _ _ ↦ errataX
  refine ⟨Xdata, fun _ _ i i' ↦ errataX_pairDist_mem i i', ?_⟩
  intro heq
  have heval := congrArg (fun φ : ProdRKHS H ↦ (φ (0, 0)) ⟨0, Set.left_mem_Icc.2 zero_le_one⟩) heq
  have h0_eval (a b : AgentIdx 2 1) (x : Set.Icc (0 : ℝ) 1) :
      extendZeroKer H (0, 0) (pairDist errataX a b) x = 1 := by
    rw [extendZeroKer_of_mem H (0, 0) (errataX_pairDist_mem a b), constUnit_rkhsKer_apply]
  have hC0_pos :
      (datasetForceCov (rkhsKernelExtendZero H) Xdata +
        (lam (0, 0) * (totalAgents 2 1 : ℝ) * (1 : ℕ) * (1 : ℕ)) • 1).PosDef :=
    Matrix.PosDef.posSemidef_add (posSemidef_datasetForceCov_rkhsKernel H Xdata)
      (Matrix.PosDef.one.smul (by simp [lam, totalAgents_def]))
  let vLit : ObsIdx 1 2 1 1 1 → ℝ := fun idx ↦
    match idx.2.1 with
    | Sum.inl 0 => 3924 / 11989
    | Sum.inl 1 => 36 / 11989
    | Sum.inr 0 => 0
  have hvLit_eq :
      (datasetForceCov (rkhsKernelExtendZero H) Xdata +
        (lam (0, 0) * (totalAgents 2 1 : ℝ) * (1 : ℕ) * (1 : ℕ)) • 1)⁻¹ *ᵥ Zdata = vLit := by
    refine matrix_posDef_inv_mulVec_eq hC0_pos ?_
    ext ⟨⟨m, l⟩, ⟨i, α⟩⟩
    fin_cases m; fin_cases l; fin_cases α
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      ← sum_pairForceCov_eq_datasetForceCov H Xdata]
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.add_apply,
      smul_eq_mul, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one,
      Fintype.sum_sum_type, Fin.zero_eta, totalAgents_def, lam, ↓reduceIte]
    dsimp only [H, Xdata]
    rcases i with i | i <;> fin_cases i
    · dsimp only
      simp only [Fin.zero_eta, errataX_pairForceCov_00, errataX_pairForceCov_01,
        errataX_pairForceCov_10, errataX_pairForceCov_11]
      norm_num [vLit, Zdata]
    · dsimp only
      simp only [Fin.mk_one, errataX_pairForceCov_00, errataX_pairForceCov_01,
        errataX_pairForceCov_10, errataX_pairForceCov_11]
      norm_num [vLit, Zdata]
    · dsimp only
      simp only [Fin.zero_eta, errataX_pairForceCov_00, errataX_pairForceCov_01,
        errataX_pairForceCov_10, errataX_pairForceCov_11]
      norm_num [vLit, Zdata]
  have hCtrue_pos : (heteroRegForceCov H lam Xdata).PosDef :=
    posDef_heteroRegForceCov H (by decide) (by decide) (by simp [totalAgents_def])
      (fun pq ↦ by simp only [lam]; split_ifs <;> norm_num) Xdata
  let vTrue : ObsIdx 1 2 1 1 1 → ℝ := fun idx ↦
    match idx.2.1 with
    | Sum.inl 0 => 7848 / 23869
    | Sum.inl 1 => 72 / 23869
    | Sum.inr 0 => 0
  have hvTrue_eq : (heteroRegForceCov H lam Xdata)⁻¹ *ᵥ Zdata = vTrue := by
    refine matrix_posDef_inv_mulVec_eq hCtrue_pos ?_
    ext ⟨⟨m, l⟩, ⟨i, α⟩⟩
    fin_cases m; fin_cases l; fin_cases α
    rw [heteroRegForceCov_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one,
      Fintype.sum_sum_type, Fin.zero_eta, totalAgents_def, lam]
    dsimp only [H, Xdata]
    rcases i with i | i <;> fin_cases i
    · dsimp only
      simp only [Fin.zero_eta, errataX_pairForceCov_00, errataX_pairForceCov_01,
        errataX_pairForceCov_10, errataX_pairForceCov_11]
      norm_num [vTrue, Zdata]
    · dsimp only
      simp only [Fin.mk_one, errataX_pairForceCov_00, errataX_pairForceCov_01,
        errataX_pairForceCov_10, errataX_pairForceCov_11]
      norm_num [vTrue, Zdata]
    · dsimp only
      simp only [Fin.zero_eta, errataX_pairForceCov_00, errataX_pairForceCov_01,
        errataX_pairForceCov_10, errataX_pairForceCov_11]
      norm_num [vTrue, Zdata]
  have hLHS : (representerElement H Xdata
      (heteroRepresenterLiteralCoeff H lam Xdata Zdata) (0, 0))
        ⟨0, Set.left_mem_Icc.2 zero_le_one⟩ =
      648 / 11989 := by
    simp only [representerElement_def, heteroRepresenterLiteralCoeff_def, hvLit_eq,
      WithLp.ofLp_toLp, Fin.sum_univ_one, Fintype.sum_sum_type, Fin.sum_univ_two,
      agentSpecies_inl, agentSpecies_inr]
    simp only [Xdata, dispVec_def, errataX, totalAgents_def,
      PiLp.sub_apply, PiLp.zero_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply,
      smul_eq_mul, vLit]
    norm_num
    simp only [h0_eval]
    norm_num
  have hRHS : (krrEstimator (H := H) lam Xdata Zdata (0, 0))
      ⟨0, Set.left_mem_Icc.2 zero_le_one⟩ =
      1296 / 23869 := by
    rw [← representerElement_hetero_eq_krrEstimator H (by decide) (by decide)
      (by simp [totalAgents_def]) (fun pq ↦ by simp only [lam]; split_ifs <;> norm_num)
      Xdata Zdata]
    simp only [representerElement_def, heteroKRRDualCoeffs_def, hvTrue_eq, WithLp.ofLp_toLp,
      Fin.sum_univ_one, Fintype.sum_sum_type, Fin.sum_univ_two, agentSpecies_inl, agentSpecies_inr]
    simp only [Xdata, dispVec_def, errataX, totalAgents_def,
      lam, PiLp.sub_apply, PiLp.zero_apply, PiLp.smul_apply, EuclideanSpace.single,
      PiLp.single_apply, smul_eq_mul, vTrue]
    norm_num
    simp only [h0_eval]
    norm_num
  rw [hLHS, hRHS] at heval
  norm_num at heval

/-- Literal four-block kernel target vector from `\eqref{kr}` (`main_file.tex:850–857`),
where all four species-pair blocks $K_{r_*}^{pq}$ appear simultaneously rather than only block
$(p, q)$. -/
noncomputable def fourBlockKernelTargetZdata {d N₁ N₂ M L : ℕ} {R : ℝ}
    (H : SpeciesPair → Type*) [∀ pq, NormedAddCommGroup (H pq)]
    [∀ pq, InnerProductSpace ℝ (H pq)] [∀ pq, CompleteSpace (H pq)]
    [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ]
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) {rStar : ℝ}
    (hrStar : rStar ∈ Set.Icc (0 : ℝ) R) : ObsIdx d N₁ N₂ M L → ℝ :=
  empSamplingOp Xdata (WithLp.toLp 2 fun pq ↦ rkhsKer H pq ⟨rStar, hrStar⟩)

/-- Unfolding equation for `fourBlockKernelTargetZdata`. -/
theorem fourBlockKernelTargetZdata_def {d N₁ N₂ M L : ℕ} {R : ℝ}
    (H : SpeciesPair → Type*) [∀ pq, NormedAddCommGroup (H pq)]
    [∀ pq, InnerProductSpace ℝ (H pq)] [∀ pq, CompleteSpace (H pq)]
    [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ]
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) {rStar : ℝ}
    (hrStar : rStar ∈ Set.Icc (0 : ℝ) R) :
    fourBlockKernelTargetZdata H Xdata hrStar =
      empSamplingOp Xdata (WithLp.toLp 2 fun pq ↦ rkhsKer H pq ⟨rStar, hrStar⟩) := by
  unfold fourBlockKernelTargetZdata; rfl

/-- **Erratum Disproof 2 (`\eqref{kr}`, `main_file.tex:850–857`)**: replacing the single-block
target `kernelTargetZdata` with the four-block target `fourBlockKernelTargetZdata` produces
$325/11989 \neq 217/11989$ at $r_* = 1/2$, refuting `\eqref{kr}`. Standard Lean axioms only. -/
theorem gpPosteriorVar_fourBlock_target_ne :
    let H := fun _ : SpeciesPair ↦ ConstUnitRKHS 1
    let hrStar : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    ∃ Xdata : Fin 1 → Fin 1 → StateVec 1 2 1,
      (∀ m l i i', pairDist (Xdata m l) i i' ∈ Set.Icc (0 : ℝ) 1) ∧
      let Zfour := fourBlockKernelTargetZdata H Xdata hrStar
      gpPosteriorVar (scaledPriorKernel (N₁ := 2) (N₂ := 1) (M := 1) (L := 1) H 1 1)
          Xdata 1 (0, 0) (1 / 2) ≠
        ((1 : ℝ) ^ 2 / (1 * 1 * 1 * totalAgents 2 1)) *
          (rkhsKernelExtendZero H (0, 0) (1 / 2) (1 / 2) -
            (krrEstimator (H := H) (fun _ ↦ 1) Xdata Zfour (0, 0))
              ⟨1 / 2, hrStar⟩) := by
  intro H hrStar
  let Xdata : Fin 1 → Fin 1 → StateVec 1 2 1 := fun _ _ ↦ errataX
  refine ⟨Xdata, fun _ _ i i' ↦ errataX_pairDist_mem i i', ?_⟩
  intro Zfour heq
  have hC0_pos :
      (datasetForceCov (rkhsKernelExtendZero H) Xdata +
        (1 * (totalAgents 2 1 : ℝ) * (1 : ℕ) * (1 : ℕ)) • 1).PosDef :=
    Matrix.PosDef.posSemidef_add (posSemidef_datasetForceCov_rkhsKernel H Xdata)
      (Matrix.PosDef.one.smul (by simp [totalAgents_def]))
  have h12mem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := hrStar
  have hk_12 : rkhsKernelExtendZero H (0, 0) (1 / 2) (1 / 2) = 1 :=
    constUnit_kernelExtendZero (0, 0) h12mem h12mem
  have hk_ext (a b : AgentIdx 2 1) :
      rkhsKernelExtendZero H (0, 0) (pairDist errataX a b) (1 / 2) = 1 :=
    constUnit_kernelExtendZero (0, 0) (errataX_pairDist_mem a b) h12mem
  have hk_ker (pq : SpeciesPair) (a b : AgentIdx 2 1) :
      (rkhsKer H pq ⟨1 / 2, hrStar⟩) ⟨pairDist errataX a b, errataX_pairDist_mem a b⟩ = 1 :=
    constUnit_rkhsKer_apply pq _ _
  have hZtrue_eq : kernelTargetZdata H Xdata (0, 0) (1 / 2) = fun idx ↦
      match idx.2.1 with
      | Sum.inl 0 => 1 / 6
      | Sum.inl 1 => -(1 / 6)
      | Sum.inr 0 => 0 := by
    ext ⟨⟨m, l⟩, ⟨i, α⟩⟩
    fin_cases m; fin_cases l; fin_cases α
    rcases i with i | i <;> fin_cases i <;>
      simp only [kernelTargetZdata_def, speciesComponentForce_apply, Fintype.sum_sum_type,
        Fin.sum_univ_two, Fin.sum_univ_one, totalAgents_def, agentSpecies_inl, agentSpecies_inr,
        hk_ext, dispVec_def, errataX, EuclideanSpace.single, Xdata] <;>
      norm_num
  have hZfour_eq : Zfour = fun idx ↦
      match idx.2.1 with
      | Sum.inl 0 => 1 / 3
      | Sum.inl 1 => -(1 / 6)
      | Sum.inr 0 => -(1 / 6) := by
    ext ⟨⟨m, l⟩, ⟨i, α⟩⟩
    fin_cases m; fin_cases l; fin_cases α
    rcases i with i | i <;> fin_cases i <;>
      simp only [Zfour, fourBlockKernelTargetZdata_def, empSamplingOp_apply,
        interactionForce_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one,
        totalAgents_def, agentSpecies_inl, agentSpecies_inr, prodRKHSExtendZero_apply,
        extendZero_of_mem _ (errataX_pairDist_mem _ _),
        hk_ker, dispVec_def, errataX, PiLp.smul_apply, PiLp.add_apply,
        PiLp.sub_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul, Xdata] <;>
      norm_num
  let vTrue : ObsIdx 1 2 1 1 1 → ℝ := fun idx ↦
    match idx.2.1 with
    | Sum.inl 0 => 648 / 11989
    | Sum.inl 1 => -(654 / 11989)
    | Sum.inr 0 => 0
  let vFour : ObsIdx 1 2 1 1 1 → ℝ := fun idx ↦
    match idx.2.1 with
    | Sum.inl 0 => 1302 / 11989
    | Sum.inl 1 => -(648 / 11989)
    | Sum.inr 0 => -(6 / 109)
  have hcheck (v Z : ObsIdx 1 2 1 1 1 → ℝ)
      (h0 : (2 / 36 + 3) * v ⟨⟨0, 0⟩, ⟨Sum.inl 0, 0⟩⟩ -
        (1 / 36) * v ⟨⟨0, 0⟩, ⟨Sum.inl 1, 0⟩⟩ = Z ⟨⟨0, 0⟩, ⟨Sum.inl 0, 0⟩⟩)
      (h1 : -(1 / 36) * v ⟨⟨0, 0⟩, ⟨Sum.inl 0, 0⟩⟩ +
        (1 / 36 + 3) * v ⟨⟨0, 0⟩, ⟨Sum.inl 1, 0⟩⟩ = Z ⟨⟨0, 0⟩, ⟨Sum.inl 1, 0⟩⟩)
      (h2 : (1 / 36 + 3) * v ⟨⟨0, 0⟩, ⟨Sum.inr 0, 0⟩⟩ = Z ⟨⟨0, 0⟩, ⟨Sum.inr 0, 0⟩⟩) :
      (datasetForceCov (rkhsKernelExtendZero H) Xdata +
        (1 * (totalAgents 2 1 : ℝ) * (1 : ℕ) * (1 : ℕ)) • 1)⁻¹ *ᵥ Z = v := by
    refine matrix_posDef_inv_mulVec_eq hC0_pos ?_
    ext ⟨⟨m, l⟩, ⟨i, α⟩⟩
    fin_cases m; fin_cases l; fin_cases α
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      ← sum_pairForceCov_eq_datasetForceCov H Xdata]
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.add_apply,
      smul_eq_mul, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one,
      Fintype.sum_sum_type, Fin.zero_eta, totalAgents_def]
    dsimp only [H, Xdata]
    rcases i with i | i <;> fin_cases i
    · simp only [Fin.zero_eta, errataX_pairForceCov_00, errataX_pairForceCov_01,
        errataX_pairForceCov_10, errataX_pairForceCov_11]
      linarith [h0]
    · simp only [Fin.mk_one, errataX_pairForceCov_00, errataX_pairForceCov_01,
        errataX_pairForceCov_10, errataX_pairForceCov_11]
      linarith [h1]
    · simp only [Fin.zero_eta, errataX_pairForceCov_00, errataX_pairForceCov_01,
        errataX_pairForceCov_10, errataX_pairForceCov_11]
      linarith [h2]
  have hvT : (datasetForceCov (rkhsKernelExtendZero H) Xdata +
      (1 * (totalAgents 2 1 : ℝ) * (1 : ℕ) * (1 : ℕ)) • 1)⁻¹ *ᵥ
      kernelTargetZdata H Xdata (0, 0) (1 / 2) = vTrue :=
    hcheck vTrue _ (by rw [hZtrue_eq]; norm_num [vTrue]) (by rw [hZtrue_eq]; norm_num [vTrue])
      (by rw [hZtrue_eq]; norm_num [vTrue])
  have hvF : (datasetForceCov (rkhsKernelExtendZero H) Xdata +
      (1 * (totalAgents 2 1 : ℝ) * (1 : ℕ) * (1 : ℕ)) • 1)⁻¹ *ᵥ Zfour = vFour :=
    hcheck vFour _ (by rw [hZfour_eq]; norm_num [vFour]) (by rw [hZfour_eq]; norm_num [vFour])
      (by rw [hZfour_eq]; norm_num [vFour])
  have hk_eval (a b : AgentIdx 2 1) :
      extendZeroKer H (0, 0) (pairDist errataX a b) ⟨1 / 2, hrStar⟩ = 1 := by
    rw [extendZeroKer_of_mem H (0, 0) (errataX_pairDist_mem a b), constUnit_rkhsKer_apply]
  have heval_coeff (Z v : ObsIdx 1 2 1 1 1 → ℝ)
      (hv : (datasetForceCov (rkhsKernelExtendZero H) Xdata +
        (1 * (totalAgents 2 1 : ℝ) * (1 : ℕ) * (1 : ℕ)) • 1)⁻¹ *ᵥ Z = v) :
      (krrEstimator (H := H) (fun _ ↦ 1) Xdata Z (0, 0)) ⟨1 / 2, hrStar⟩ =
        (1 / 6 : ℝ) * (v ⟨⟨0, 0⟩, ⟨Sum.inl 0, 0⟩⟩ - v ⟨⟨0, 0⟩, ⟨Sum.inl 1, 0⟩⟩) := by
    rw [← representerElement_eq_krrEstimator H (by decide) (by decide)
      (by simp [totalAgents_def]) one_pos Xdata Z,
      representerElement_def]
    simp only [krrDualCoeffs_def, Fin.sum_univ_one, Fintype.sum_sum_type,
      Fin.sum_univ_two, agentSpecies_inl, agentSpecies_inr]
    rw [hv]
    simp only [Xdata, dispVec_def, errataX, totalAgents_def, PiLp.sub_apply, PiLp.zero_apply,
      PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul]
    norm_num
    simp only [hk_eval]
    ring
  have hLHS : gpPosteriorVar
      (scaledPriorKernel (N₁ := 2) (N₂ := 1) (M := 1) (L := 1) H 1 1) Xdata 1 (0, 0) (1 / 2) =
      (1 / 3 : ℝ) * (1 - 217 / 11989) := by
    rw [gpPosteriorVar_eq_krrKernelBias H (by decide) (by decide)
      (by simp [totalAgents_def]) one_pos one_pos Xdata (0, 0) hrStar, hk_12,
      heval_coeff _ vTrue hvT]
    simp [totalAgents_def, vTrue]; norm_num
  have hRHS : ((1 : ℝ) ^ 2 / (1 * 1 * 1 * totalAgents 2 1)) *
      (rkhsKernelExtendZero H (0, 0) (1 / 2) (1 / 2) -
        (krrEstimator (H := H) (fun _ ↦ 1) Xdata Zfour (0, 0)) ⟨1 / 2, hrStar⟩) =
      (1 / 3 : ℝ) * (1 - 325 / 11989) := by
    rw [hk_12, heval_coeff _ vFour hvF]
    simp [totalAgents_def, vFour]; norm_num
  rw [hLHS, hRHS] at heq
  norm_num at heq

private noncomputable def errataDimConfig {d : ℕ} (hd : 3 ≤ d) : StateVec d 2 2
  | Sum.inl 0 => 0
  | Sum.inl 1 => (1 / 2 : ℝ) • EuclideanSpace.single (⟨0, by omega⟩ : Fin d) 1
  | Sum.inr 0 => (1 / 2 : ℝ) • EuclideanSpace.single (⟨1, by omega⟩ : Fin d) 1
  | Sum.inr 1 => (1 / 2 : ℝ) • EuclideanSpace.single (⟨2, by omega⟩ : Fin d) 1

private lemma errataDimConfig_norm_half_single {d : ℕ} (k : Fin d) :
    ‖(1 / 2 : ℝ) • EuclideanSpace.single k (1 : ℝ)‖ = 1 / 2 := by
  simp [norm_smul, EuclideanSpace.single, PiLp.norm_single]

private lemma errataDimConfig_norm_half_sub_single {d : ℕ} {j k : Fin d} (hjk : j ≠ k) :
    ‖(1 / 2 : ℝ) • EuclideanSpace.single j (1 : ℝ) -
        (1 / 2 : ℝ) • EuclideanSpace.single k (1 : ℝ)‖ = Real.sqrt (1 / 2) := by
  have hsq :
      ‖(1 / 2 : ℝ) • EuclideanSpace.single j (1 : ℝ) -
          (1 / 2 : ℝ) • EuclideanSpace.single k (1 : ℝ)‖ ^ 2 = 1 / 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hterm (α : Fin d) :
        ‖((1 / 2 : ℝ) • EuclideanSpace.single j (1 : ℝ) -
            (1 / 2 : ℝ) • EuclideanSpace.single k (1 : ℝ)) α‖ ^ 2 =
          (if α = j then (1 / 4 : ℝ) else 0) + (if α = k then (1 / 4 : ℝ) else 0) := by
      simp only [PiLp.sub_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply,
        smul_eq_mul, Real.norm_eq_abs, sq_abs]
      by_cases hj : α = j
      · subst hj
        simp [hjk]
        norm_num
      · by_cases hk : α = k
        · subst hk
          simp [hj]
          norm_num
        · simp [hj, hk]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    norm_num
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private lemma errataDimConfig_pairDist_inl0_inl1 {d : ℕ} (hd : 3 ≤ d) :
    pairDist (errataDimConfig hd) (Sum.inl 0) (Sum.inl 1) = 1 / 2 := by
  simp only [pairDist_def, dispVec_def, errataDimConfig, sub_zero]
  exact errataDimConfig_norm_half_single _

private lemma errataDimConfig_pairDist_inl0_inr0 {d : ℕ} (hd : 3 ≤ d) :
    pairDist (errataDimConfig hd) (Sum.inl 0) (Sum.inr 0) = 1 / 2 := by
  simp only [pairDist_def, dispVec_def, errataDimConfig, sub_zero]
  exact errataDimConfig_norm_half_single _

private lemma errataDimConfig_pairDist_inl0_inr1 {d : ℕ} (hd : 3 ≤ d) :
    pairDist (errataDimConfig hd) (Sum.inl 0) (Sum.inr 1) = 1 / 2 := by
  simp only [pairDist_def, dispVec_def, errataDimConfig, sub_zero]
  exact errataDimConfig_norm_half_single _

private lemma errataDimConfig_pairDist_inl1_inr0 {d : ℕ} (hd : 3 ≤ d) :
    pairDist (errataDimConfig hd) (Sum.inl 1) (Sum.inr 0) = Real.sqrt (1 / 2) := by
  simp only [pairDist_def, dispVec_def, errataDimConfig]
  exact errataDimConfig_norm_half_sub_single (by simp)

private lemma errataDimConfig_pairDist_inl1_inr1 {d : ℕ} (hd : 3 ≤ d) :
    pairDist (errataDimConfig hd) (Sum.inl 1) (Sum.inr 1) = Real.sqrt (1 / 2) := by
  simp only [pairDist_def, dispVec_def, errataDimConfig]
  exact errataDimConfig_norm_half_sub_single (by simp)

private lemma errataDimConfig_pairDist_inr0_inr1 {d : ℕ} (hd : 3 ≤ d) :
    pairDist (errataDimConfig hd) (Sum.inr 0) (Sum.inr 1) = Real.sqrt (1 / 2) := by
  simp only [pairDist_def, dispVec_def, errataDimConfig]
  exact errataDimConfig_norm_half_sub_single (by simp)

private lemma errataDimConfig_pairDist_mem {d : ℕ} (hd : 3 ≤ d) (i i' : AgentIdx 2 2) :
    pairDist (errataDimConfig hd) i i' ∈ Set.Icc (0 : ℝ) 1 := by
  have hsqrt : Real.sqrt (1 / 2) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg _, (Real.sqrt_le_sqrt (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans (by norm_num)⟩
  rcases i with i | i <;> rcases i' with i' | i' <;> fin_cases i <;> fin_cases i' <;> dsimp
  · simp
  · rw [errataDimConfig_pairDist_inl0_inl1]; norm_num
  · rw [pairDist_symm, errataDimConfig_pairDist_inl0_inl1]; norm_num
  · simp
  · rw [errataDimConfig_pairDist_inl0_inr0]; norm_num
  · rw [errataDimConfig_pairDist_inl0_inr1]; norm_num
  · rw [errataDimConfig_pairDist_inl1_inr0]; exact hsqrt
  · rw [errataDimConfig_pairDist_inl1_inr1]; exact hsqrt
  · rw [pairDist_symm, errataDimConfig_pairDist_inl0_inr0]; norm_num
  · rw [pairDist_symm, errataDimConfig_pairDist_inl1_inr0]; exact hsqrt
  · rw [pairDist_symm, errataDimConfig_pairDist_inl0_inr1]; norm_num
  · rw [pairDist_symm, errataDimConfig_pairDist_inl1_inr1]; exact hsqrt
  · simp
  · rw [errataDimConfig_pairDist_inr0_inr1]; exact hsqrt
  · rw [pairDist_symm, errataDimConfig_pairDist_inr0_inr1]; exact hsqrt
  · simp

private lemma constUnit_apply_eq (φ : ProdRKHS (fun _ : SpeciesPair ↦ ConstUnitRKHS 1))
    (pq : SpeciesPair) (x y : Set.Icc (0 : ℝ) 1) :
    (φ pq) x = (φ pq) y := by
  have hx := inner_rkhsKer_left (H := fun _ : SpeciesPair ↦ ConstUnitRKHS 1) pq x (φ pq)
  have hy := inner_rkhsKer_left (H := fun _ : SpeciesPair ↦ ConstUnitRKHS 1) pq y (φ pq)
  rw [← hx, ← hy, constUnit_ker_eq pq x y]

private lemma errataDimConfig_coercivity {d : ℕ} (hd : 3 ≤ d) :
    let H := fun _ : SpeciesPair ↦ ConstUnitRKHS 1
    SatisfiesCoercivity H
      (trajStateMeasure (Measure.dirac (errataDimConfig hd)) (fun _ : Fin 1 ↦ id))
      (fun _ ↦ 1 / 256) := by
  intro H
  rw [satisfiesCoercivity_def]
  refine ⟨fun _ ↦ by norm_num, fun φ ↦ ?_⟩
  have htraj_eq : trajStateMeasure (Measure.dirac (errataDimConfig hd)) (fun _ : Fin 1 ↦ id) =
      Measure.dirac (errataDimConfig hd) := by
    simp [trajStateMeasure_def]
  rw [htraj_eq]
  let z0 : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.2 zero_le_one⟩
  set a00 := (φ (0, 0)) z0
  set a01 := (φ (0, 1)) z0
  set a10 := (φ (1, 0)) z0
  set a11 := (φ (1, 1)) z0
  have hval (pq : SpeciesPair) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
      prodRKHSExtendZero φ pq r = (φ pq) z0 := by
    rw [prodRKHSExtendZero_apply, extendZero_of_mem _ hr]
    exact constUnit_apply_eq φ pq ⟨r, hr⟩ z0
  have hval_pd (pq : SpeciesPair) (i i' : AgentIdx 2 2) :
      prodRKHSExtendZero φ pq (pairDist (errataDimConfig hd) i i') = (φ pq) z0 :=
    hval pq (errataDimConfig_pairDist_mem hd i i')
  have hlhs_pq (pq : SpeciesPair) :
      ∫ r, (prodRKHSExtendZero φ pq r) ^ 2 ∂(weightedPairDistMeasure
          (Measure.dirac (errataDimConfig hd)) pq) =
        ((pairNormConst 2 2 pq : ℝ)⁻¹) * ∑ p ∈ activePairs 2 2 pq,
          pairDist (errataDimConfig hd) p.1 p.2 ^ 2 * ((φ pq) z0) ^ 2 := by
    have hdens_meas : Measurable (fun r : ℝ ↦ ENNReal.ofReal (r ^ 2)) :=
      ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)
    have hdens_lt : ∀ᵐ r ∂(pairDistMeasure (Measure.dirac (errataDimConfig hd)) pq),
        ENNReal.ofReal (r ^ 2) < ⊤ :=
      Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
    rw [weightedPairDistMeasure_def,
      integral_withDensity_eq_integral_toReal_smul hdens_meas hdens_lt, pairDistMeasure_def]
    simp_rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, Measure.map_dirac]
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
      errata_integral_finset_sum_measure _ _ (fun _ _ ↦ integrable_dirac (by finiteness))]
    congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_dirac, hval_pd]
  have hsum_act (pq : SpeciesPair) (f : AgentIdx 2 2 × AgentIdx 2 2 → ℝ) :
      ∑ p ∈ activePairs 2 2 pq, f p =
        ∑ i : AgentIdx 2 2, ∑ i' : AgentIdx 2 2,
          if agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 ∧ i' ≠ i then f (i, i') else 0 := by
    rw [activePairs_def, Finset.sum_filter, Fintype.sum_prod_type]
  have hsq_half : (Real.sqrt (1 / 2)) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hd_10_inl : pairDist (errataDimConfig hd) (Sum.inl 1) (Sum.inl 0) = 1 / 2 := by
    rw [pairDist_symm, errataDimConfig_pairDist_inl0_inl1]
  have hd_r0_l0 : pairDist (errataDimConfig hd) (Sum.inr 0) (Sum.inl 0) = 1 / 2 := by
    rw [pairDist_symm, errataDimConfig_pairDist_inl0_inr0]
  have hd_r1_l0 : pairDist (errataDimConfig hd) (Sum.inr 1) (Sum.inl 0) = 1 / 2 := by
    rw [pairDist_symm, errataDimConfig_pairDist_inl0_inr1]
  have hd_r0_l1 : pairDist (errataDimConfig hd) (Sum.inr 0) (Sum.inl 1) = Real.sqrt (1 / 2) := by
    rw [pairDist_symm, errataDimConfig_pairDist_inl1_inr0]
  have hd_r1_l1 : pairDist (errataDimConfig hd) (Sum.inr 1) (Sum.inl 1) = Real.sqrt (1 / 2) := by
    rw [pairDist_symm, errataDimConfig_pairDist_inl1_inr1]
  have hd_r1_r0 : pairDist (errataDimConfig hd) (Sum.inr 1) (Sum.inr 0) = Real.sqrt (1 / 2) := by
    rw [pairDist_symm, errataDimConfig_pairDist_inr0_inr1]
  have hlhs_00 :
      ∫ r, (prodRKHSExtendZero φ (0, 0) r) ^ 2
          ∂(weightedPairDistMeasure (Measure.dirac (errataDimConfig hd)) (0, 0)) =
        (1 / 4 : ℝ) * a00 ^ 2 := by
    rw [hlhs_pq, hsum_act]
    simp only [pairNormConst_eq, Fintype.sum_sum_type, Fin.sum_univ_two,
      agentSpecies_inl, agentSpecies_inr]
    simp only [errataDimConfig_pairDist_inl0_inl1, hd_10_inl]
    dsimp only [a00]; norm_num; ring
  have hlhs_01 :
      ∫ r, (prodRKHSExtendZero φ (0, 1) r) ^ 2
          ∂(weightedPairDistMeasure (Measure.dirac (errataDimConfig hd)) (0, 1)) =
        (3 / 8 : ℝ) * a01 ^ 2 := by
    rw [hlhs_pq, hsum_act]
    simp only [pairNormConst_eq, Fintype.sum_sum_type, Fin.sum_univ_two,
      agentSpecies_inl, agentSpecies_inr]
    simp only [errataDimConfig_pairDist_inl0_inr0, errataDimConfig_pairDist_inl0_inr1,
      errataDimConfig_pairDist_inl1_inr0, errataDimConfig_pairDist_inl1_inr1, hsq_half]
    dsimp only [a01]; norm_num; ring
  have hlhs_10 :
      ∫ r, (prodRKHSExtendZero φ (1, 0) r) ^ 2
          ∂(weightedPairDistMeasure (Measure.dirac (errataDimConfig hd)) (1, 0)) =
        (3 / 8 : ℝ) * a10 ^ 2 := by
    rw [hlhs_pq, hsum_act]
    simp only [pairNormConst_eq, Fintype.sum_sum_type, Fin.sum_univ_two,
      agentSpecies_inl, agentSpecies_inr]
    simp only [hd_r0_l0, hd_r1_l0, hd_r0_l1, hd_r1_l1, hsq_half]
    dsimp only [a10]; norm_num; ring
  have hlhs_11 :
      ∫ r, (prodRKHSExtendZero φ (1, 1) r) ^ 2
          ∂(weightedPairDistMeasure (Measure.dirac (errataDimConfig hd)) (1, 1)) =
        (1 / 2 : ℝ) * a11 ^ 2 := by
    rw [hlhs_pq, hsum_act]
    simp only [pairNormConst_eq, Fintype.sum_sum_type, Fin.sum_univ_two,
      agentSpecies_inl, agentSpecies_inr]
    simp only [errataDimConfig_pairDist_inr0_inr1, hd_r1_r0, hsq_half]
    dsimp only [a11]; norm_num; ring
  let k0 : Fin d := ⟨0, by omega⟩
  let k1 : Fin d := ⟨1, by omega⟩
  let k2 : Fin d := ⟨2, by omega⟩
  have h01 : k0 ≠ k1 := by simp [k0, k1]
  have h02 : k0 ≠ k2 := by simp [k0, k2]
  have h12 : k1 ≠ k2 := by simp [k1, k2]
  have hrhs_ge :
      (1 / 256 : ℝ) * (a00 ^ 2 + 2 * a01 ^ 2 + a10 ^ 2 + a11 ^ 2) ≤
        stateL2NormSq (Measure.dirac (errataDimConfig hd))
          (fun X ↦ interactionForce (prodRKHSExtendZero φ) X) := by
    rw [stateL2NormSq_def, stateL2Inner_def]
    simp_rw [integral_dirac]
    simp only [totalAgents_def, Nat.reduceAdd, Nat.cast_ofNat, real_inner_self_eq_norm_sq,
      Fintype.sum_sum_type, Fin.sum_univ_two]
    have hF_inl0 :
        a00 ^ 2 / 64 + a01 ^ 2 / 32 ≤
          ‖interactionForce (prodRKHSExtendZero φ) (errataDimConfig hd) (Sum.inl 0)‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hsub_sum :
          ∑ α ∈ ({k0, k1, k2} : Finset (Fin d)),
              ‖(interactionForce (prodRKHSExtendZero φ) (errataDimConfig hd) (Sum.inl 0)) α‖ ^ 2 ≤
            ∑ α : Fin d,
              ‖(interactionForce (prodRKHSExtendZero φ) (errataDimConfig hd) (Sum.inl 0)) α‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      have hcoord (α : Fin d) :
          (interactionForce (prodRKHSExtendZero φ) (errataDimConfig hd) (Sum.inl 0)) α =
            (1 / 8 : ℝ) * (a00 * (if α = k0 then 1 else 0) +
              a01 * (if α = k1 then 1 else 0) + a01 * (if α = k2 then 1 else 0)) := by
        rw [interactionForce_inl]
        simp only [Fin.sum_univ_two, totalAgents_def, hval_pd,
          dispVec_def, errataDimConfig, sub_zero, PiLp.smul_apply, PiLp.add_apply,
          PiLp.zero_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul]
        dsimp only [a00, a01, k0, k1, k2]
        ring
      have hsum3 :
          ∑ α ∈ ({k0, k1, k2} : Finset (Fin d)),
              ‖(interactionForce (prodRKHSExtendZero φ) (errataDimConfig hd) (Sum.inl 0)) α‖ ^ 2 =
            a00 ^ 2 / 64 + a01 ^ 2 / 32 := by
        rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
          Finset.sum_singleton]
        simp only [hcoord, h01, h02, h12, h01.symm, h02.symm, h12.symm, ↓reduceIte,
          Real.norm_eq_abs, sq_abs]
        ring
      linarith
    have hF_inr0 :
        a10 ^ 2 / 64 + a11 ^ 2 / 64 ≤
          ‖interactionForce (prodRKHSExtendZero φ) (errataDimConfig hd) (Sum.inr 0)‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hsub_sum :
          ∑ α ∈ ({k0, k2} : Finset (Fin d)),
              ‖(interactionForce (prodRKHSExtendZero φ) (errataDimConfig hd) (Sum.inr 0)) α‖ ^ 2 ≤
            ∑ α : Fin d,
              ‖(interactionForce (prodRKHSExtendZero φ) (errataDimConfig hd) (Sum.inr 0)) α‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      have hcoord_k0 :
          (interactionForce (prodRKHSExtendZero φ) (errataDimConfig hd) (Sum.inr 0)) k0 =
            (1 / 8 : ℝ) * a10 := by
        rw [interactionForce_inr]
        simp only [Fin.sum_univ_two, totalAgents_def, hval_pd,
          dispVec_def, errataDimConfig, sub_self, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply,
          PiLp.zero_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul]
        dsimp only [a10, k0]
        norm_num; ring
      have hcoord_k2 :
          (interactionForce (prodRKHSExtendZero φ) (errataDimConfig hd) (Sum.inr 0)) k2 =
            (1 / 8 : ℝ) * a11 := by
        rw [interactionForce_inr]
        simp only [Fin.sum_univ_two, totalAgents_def, hval_pd,
          dispVec_def, errataDimConfig, sub_self, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply,
          PiLp.zero_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul]
        dsimp only [a11, k2]
        norm_num; ring
      have hsum2 :
          ∑ α ∈ ({k0, k2} : Finset (Fin d)),
              ‖(interactionForce (prodRKHSExtendZero φ) (errataDimConfig hd) (Sum.inr 0)) α‖ ^ 2 =
            a10 ^ 2 / 64 + a11 ^ 2 / 64 := by
        rw [Finset.sum_insert (by simp [h02]), Finset.sum_singleton, hcoord_k0, hcoord_k2]
        simp only [Real.norm_eq_abs, sq_abs]
        ring
      linarith
    have hnn1 : 0 ≤ ‖interactionForce (prodRKHSExtendZero φ)
        (errataDimConfig hd) (Sum.inl 1)‖ ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ ‖interactionForce (prodRKHSExtendZero φ)
        (errataDimConfig hd) (Sum.inr 1)‖ ^ 2 := sq_nonneg _
    linarith
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  rw [hlhs_00, hlhs_01, hlhs_10, hlhs_11]
  linarith [hrhs_ge, sq_nonneg a00, sq_nonneg a01, sq_nonneg a10, sq_nonneg a11]

private lemma krrEstimator_noise_norm_ge_one_div_288 {d : ℕ} (hd : 3 ≤ d)
    (w : ObsIdx d 2 2 1 1 → ℝ) :
    let H := fun _ : SpeciesPair ↦ ConstUnitRKHS 1
    let Xdata : Fin 1 → Fin 1 → StateVec d 2 2 := fun _ _ ↦ errataDimConfig hd
    let k0 : Fin d := ⟨0, by omega⟩
    (1 / 288 : ℝ) * |w ⟨⟨0, 0⟩, ⟨Sum.inl 0, k0⟩⟩ - w ⟨⟨0, 0⟩, ⟨Sum.inl 1, k0⟩⟩| ≤
      ‖krrEstimator (H := H) (fun _ ↦ 1) Xdata w‖ := by
  intro H Xdata k0
  let z0 : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.2 zero_le_one⟩
  let ψ : ProdRKHS H := PiLp.single 2 (0, 0) (rkhsKer H (0, 0) z0)
  have hψ_norm : ‖ψ‖ = 1 := by
    rw [PiLp.norm_single]
    have hsq : ‖rkhsKer H (0, 0) z0‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_rkhsKer_left, constUnit_rkhsKer_apply]
    nlinarith [norm_nonneg (rkhsKer H (0, 0) z0)]
  have hAψ : ∀ m l i α, empSamplingOp (H := H) Xdata ψ ⟨⟨m, l⟩, ⟨i, α⟩⟩ =
      if i = Sum.inl 0 ∧ α = k0 then (1 / 8 : ℝ)
      else if i = Sum.inl 1 ∧ α = k0 then -(1 / 8 : ℝ)
      else 0 := by
    intro m l i α
    rw [empSamplingOp_apply]
    have hs00 : ψ (0, 0) = rkhsKer H (0, 0) z0 := PiLp.single_eq_same (p := 2) (0, 0) _
    have hs01 : ψ (0, 1) = 0 := PiLp.single_eq_of_ne (p := 2) (by decide) _
    have hs10 : ψ (1, 0) = 0 := PiLp.single_eq_of_ne (p := 2) (by decide) _
    have hs11 : ψ (1, 1) = 0 := PiLp.single_eq_of_ne (p := 2) (by decide) _
    have hv00 (i₁ i₂ : AgentIdx 2 2) :
        prodRKHSExtendZero ψ (0, 0) (pairDist (errataDimConfig hd) i₁ i₂) = 1 := by
      rw [prodRKHSExtendZero_apply, extendZero_of_mem _ (errataDimConfig_pairDist_mem hd i₁ i₂),
        hs00, constUnit_rkhsKer_apply]
    have hv01 (i₁ i₂ : AgentIdx 2 2) :
        prodRKHSExtendZero ψ (0, 1) (pairDist (errataDimConfig hd) i₁ i₂) = 0 := by
      rw [prodRKHSExtendZero_apply, extendZero_of_mem _ (errataDimConfig_pairDist_mem hd i₁ i₂),
        hs01, ← inner_rkhsKer_left (0, 1) ⟨_, _⟩ 0, inner_zero_right]
    have hv10 (i₁ i₂ : AgentIdx 2 2) :
        prodRKHSExtendZero ψ (1, 0) (pairDist (errataDimConfig hd) i₁ i₂) = 0 := by
      rw [prodRKHSExtendZero_apply, extendZero_of_mem _ (errataDimConfig_pairDist_mem hd i₁ i₂),
        hs10, ← inner_rkhsKer_left (1, 0) ⟨_, _⟩ 0, inner_zero_right]
    have hv11 (i₁ i₂ : AgentIdx 2 2) :
        prodRKHSExtendZero ψ (1, 1) (pairDist (errataDimConfig hd) i₁ i₂) = 0 := by
      rw [prodRKHSExtendZero_apply, extendZero_of_mem _ (errataDimConfig_pairDist_mem hd i₁ i₂),
        hs11, ← inner_rkhsKer_left (1, 1) ⟨_, _⟩ 0, inner_zero_right]
    rcases i with i | i <;> fin_cases i <;> dsimp only [Xdata]
    · rw [interactionForce_inl]
      simp only [Fin.sum_univ_two, Fin.zero_eta, totalAgents_def,
        hv00, hv01, dispVec_def, errataDimConfig, sub_zero, zero_smul, one_smul,
        zero_add, add_zero, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul]
      by_cases hα : α = k0
      · subst hα; simp [k0]; norm_num
      · simp [hα, k0]
    · rw [interactionForce_inl]
      simp only [Fin.sum_univ_two, Fin.mk_one, totalAgents_def,
        hv00, hv01, dispVec_def, errataDimConfig, sub_self, zero_sub, zero_smul, one_smul,
        add_zero, PiLp.smul_apply, PiLp.neg_apply, EuclideanSpace.single,
        PiLp.single_apply, smul_eq_mul]
      by_cases hα : α = k0
      · subst hα; simp [k0]; norm_num
      · simp [hα, k0]
    · rw [interactionForce_inr]
      simp only [Fin.sum_univ_two, Fin.zero_eta, totalAgents_def,
        hv10, hv11, zero_smul, add_zero, smul_zero, PiLp.zero_apply]
      simp
    · rw [interactionForce_inr]
      simp only [Fin.sum_univ_two, Fin.mk_one, totalAgents_def,
        hv10, hv11, zero_smul, add_zero, smul_zero, PiLp.zero_apply]
      simp
  have hBψ_norm : ‖empNormalOp (H := H) Xdata ψ‖ ≤ 8 := by
    have hκ : HasBoundedKernel H (fun _ ↦ 1) := hasBoundedKernel_maternPullback _
    have hkmax : maxKappa (fun _ : SpeciesPair ↦ (1 : ℝ)) = 1 := by
      rw [maxKappa_def]; exact Finset.sup'_const _ _
    have hsup_le : supNorm 1 (prodRKHSExtendZero ψ) ≤ 1 := by
      have h1 := supNorm_prodRKHSExtendZero_le zero_le_one hκ ψ
      rw [hkmax, hψ_norm, mul_one] at h1
      exact h1
    have hbdd : ∀ pq, BddAbove ((fun r ↦ |prodRKHSExtendZero ψ pq r|) '' Set.Icc 0 1) :=
      bddAbove_abs_of_le (C := 1) fun pq r hr ↦ by
        rw [prodRKHSExtendZero_apply, extendZero_of_mem _ hr]
        have h1 := abs_apply_le_kappa_mul_norm hκ pq (ψ pq) ⟨r, hr⟩
        have h2 := PiLp.norm_apply_le ψ pq
        nlinarith [norm_nonneg (ψ pq)]
    have heq := empNormalOpOnFunc_prodRKHSExtendZero_eq_empNormalOp (H := H) Xdata ψ
    have hle := norm_empNormalOpOnFunc_le (H := H) (Xdata := Xdata) zero_le_one hκ hbdd
      (fun _ _ i i' ↦ errataDimConfig_pairDist_mem hd i i')
    rw [heq, hkmax] at hle
    nlinarith
  have hTψ_norm :
      ‖(empNormalOp (H := H) Xdata + empDiagPenaltyOp (H := H) (fun _ ↦ 1)) ψ‖ ≤ 9 := by
    have hpen : empDiagPenaltyOp (H := H) (fun _ ↦ 1) ψ = ψ :=
      WithLp.ofLp_injective (2 : ℝ≥0∞) (funext fun _ ↦ by simp)
    rw [add_apply, hpen]
    calc ‖empNormalOp (H := H) Xdata ψ + ψ‖
        ≤ ‖empNormalOp (H := H) Xdata ψ‖ + ‖ψ‖ := norm_add_le _ _
      _ ≤ 8 + 1 := by linarith [hBψ_norm, hψ_norm]
      _ = 9 := by norm_num
  set φ_hat := krrEstimator (H := H) (fun _ ↦ 1) Xdata w
  have hnorm_eq := krrEstimator_normalEq (H := H) Xdata (fun _ ↦ one_pos) w
  have hinner :
      ⟪(empNormalOp (H := H) Xdata + empDiagPenaltyOp (H := H) (fun _ ↦ 1)) ψ, φ_hat⟫_ℝ =
        (1 / 32 : ℝ) * (w ⟨⟨0, 0⟩, ⟨Sum.inl 0, k0⟩⟩ - w ⟨⟨0, 0⟩, ⟨Sum.inl 1, k0⟩⟩) := by
    calc ⟪(empNormalOp (H := H) Xdata + empDiagPenaltyOp (H := H) (fun _ ↦ 1)) ψ, φ_hat⟫_ℝ
        = ⟪ψ, (empNormalOp (H := H) Xdata + empDiagPenaltyOp (H := H) (fun _ ↦ 1)) φ_hat⟫_ℝ := by
          simp only [add_apply, inner_add_left, inner_add_right]
          congr 1
          · exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
              (empNormalOp_isSymmetric (H := H) Xdata)) ψ φ_hat
          · have hp1 : empDiagPenaltyOp (H := H) (fun _ ↦ 1) ψ = ψ :=
              WithLp.ofLp_injective (2 : ℝ≥0∞) (funext fun _ ↦ by simp)
            have hp2 : empDiagPenaltyOp (H := H) (fun _ ↦ 1) φ_hat = φ_hat :=
              WithLp.ofLp_injective (2 : ℝ≥0∞) (funext fun _ ↦ by simp)
            rw [hp1, hp2]
      _ = ⟪ψ, empSamplingOpAdjoint (H := H) Xdata w⟫_ℝ := by rw [hnorm_eq]
      _ = empVecInner (empSamplingOp Xdata ψ) w := by
          rw [← empVecInner_empSamplingOp_eq_inner_adjoint]
      _ = (1 / 32 : ℝ) * (w ⟨⟨0, 0⟩, ⟨Sum.inl 0, k0⟩⟩ - w ⟨⟨0, 0⟩, ⟨Sum.inl 1, k0⟩⟩) := by
          simp only [empVecInner_def, totalAgents_def, Fintype.sum_prod_type, Fin.sum_univ_one,
            Fintype.sum_sum_type, Fin.sum_univ_two, hAψ]
          have hs0 : ∑ α : Fin d,
              (if α = k0 then (1 / 8 : ℝ) else 0) * w ⟨⟨0, 0⟩, ⟨Sum.inl 0, α⟩⟩ =
                (1 / 8 : ℝ) * w ⟨⟨0, 0⟩, ⟨Sum.inl 0, k0⟩⟩ := by
            rw [Finset.sum_eq_single k0 (fun b _ hb ↦ by simp [hb])
              (fun h ↦ (h (Finset.mem_univ k0)).elim)]
            simp
          have hs1 : ∑ α : Fin d,
              (if α = k0 then -(1 / 8 : ℝ) else 0) * w ⟨⟨0, 0⟩, ⟨Sum.inl 1, α⟩⟩ =
                -(1 / 8 : ℝ) * w ⟨⟨0, 0⟩, ⟨Sum.inl 1, k0⟩⟩ := by
            rw [Finset.sum_eq_single k0 (fun b _ hb ↦ by simp [hb])
              (fun h ↦ (h (Finset.mem_univ k0)).elim)]
            simp
          have h01_f2 : ¬((0 : Fin 2) = 1) := by decide
          simp only [true_and, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero,
            Sum.inl.injEq, h01_f2, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, reduceCtorEq]
          rw [hs0, hs1]
          norm_num; ring
  have hcs :
      |(1 / 32 : ℝ) * (w ⟨⟨0, 0⟩, ⟨Sum.inl 0, k0⟩⟩ - w ⟨⟨0, 0⟩, ⟨Sum.inl 1, k0⟩⟩)| ≤
        9 * ‖φ_hat‖ := by
    calc |(1 / 32 : ℝ) * (w ⟨⟨0, 0⟩, ⟨Sum.inl 0, k0⟩⟩ - w ⟨⟨0, 0⟩, ⟨Sum.inl 1, k0⟩⟩)|
        = |⟪(empNormalOp (H := H) Xdata +
            empDiagPenaltyOp (H := H) (fun _ ↦ 1)) ψ, φ_hat⟫_ℝ| := by rw [hinner]
      _ ≤ ‖(empNormalOp (H := H) Xdata +
            empDiagPenaltyOp (H := H) (fun _ ↦ 1)) ψ‖ * ‖φ_hat‖ := abs_real_inner_le_norm _ _
      _ ≤ 9 * ‖φ_hat‖ := mul_le_mul_of_nonneg_right hTψ_norm (norm_nonneg _)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 32)] at hcs
  linarith

private lemma gaussianReal_abs_le_measureReal_le {σ : ℝ} (hσ : 0 < σ) {T : ℝ} (hT : 0 ≤ T) :
    (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real (Set.Icc (-T) T) ≤
      (2 * T) / (Real.sqrt (2 * Real.pi) * σ) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv_ne : v ≠ 0 := NNReal.coe_ne_zero.1 (by change σ ^ 2 ≠ 0; positivity)
  rw [Measure.real_def]
  change ((gaussianReal 0 v) (Set.Icc (-T) T)).toReal ≤ _
  rw [gaussianReal_apply 0 hv_ne]
  have hle_const : ∀ x ∈ Set.Icc (-T) T,
      gaussianPDF 0 v x ≤ ENNReal.ofReal ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹) := fun x _ ↦ by
    rw [gaussianPDF_def, gaussianPDFReal_def]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : Real.exp (-(x - 0) ^ 2 / (2 * (v : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _))
        (by positivity))
    have hv_coe : (v : ℝ) = σ ^ 2 := rfl
    calc (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * (v : ℝ)))
        ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * 1 := by gcongr
      _ = (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ := by rw [hv_coe, mul_one]
  have hint_le : (∫⁻ x in Set.Icc (-T) T, gaussianPDF 0 v x) ≤
      ENNReal.ofReal ((2 * T) / (Real.sqrt (2 * Real.pi) * σ)) := by
    calc (∫⁻ x in Set.Icc (-T) T, gaussianPDF 0 v x)
        ≤ ∫⁻ _ in Set.Icc (-T) T, ENNReal.ofReal ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹) :=
          setLIntegral_mono' measurableSet_Icc hle_const
      _ = ENNReal.ofReal ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹) * volume (Set.Icc (-T) T) :=
          setLIntegral_const (Set.Icc (-T) T) _
      _ = ENNReal.ofReal ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹) * ENNReal.ofReal (2 * T) := by
          rw [Real.volume_Icc]; congr 2; ring
      _ = ENNReal.ofReal ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * (2 * T)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal ((2 * T) / (Real.sqrt (2 * Real.pi) * σ)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]; ring_nf
  calc (∫⁻ x in Set.Icc (-T) T, gaussianPDF 0 v x).toReal
      ≤ (ENNReal.ofReal ((2 * T) / (Real.sqrt (2 * Real.pi) * σ))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hint_le
    _ = (2 * T) / (Real.sqrt (2 * Real.pi) * σ) :=
        ENNReal.toReal_ofReal (by positivity)

private lemma pi_gaussianReal_sub_abs_le_measureReal_le {ι : Type*} [Fintype ι]
    {i₀ i₁ : ι} (hne : i₀ ≠ i₁) {σ : ℝ} (hσ : 0 < σ) {T : ℝ} (hT : 0 ≤ T) :
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    let P : Measure (ι → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 v
    P.real {ω | |ω i₀ - ω i₁| ≤ T} ≤
      (2 * T) / (Real.sqrt (2 * Real.pi) * (Real.sqrt 2 * σ)) := by
  intro v P
  have hprob_v : ∀ _ : ι, IsProbabilityMeasure (gaussianReal 0 v) :=
    fun _ ↦ instIsProbabilityMeasureGaussianReal 0 v
  have hprob_P : IsProbabilityMeasure P :=
    @Measure.pi.instIsProbabilityMeasure _ _ _ _ (fun _ ↦ gaussianReal 0 v) hprob_v
  let X : (ι → ℝ) → ℝ := fun ω ↦ ω i₀
  let Y : (ι → ℝ) → ℝ := fun ω ↦ -ω i₁
  have hX : HasLaw X (gaussianReal 0 v) P :=
    (@measurePreserving_eval _ _ _ _ (fun _ : ι ↦ gaussianReal 0 v) hprob_v i₀).hasLaw
  have hY0 : HasLaw (fun ω : ι → ℝ ↦ ω i₁) (gaussianReal 0 v) P :=
    (@measurePreserving_eval _ _ _ _ (fun _ : ι ↦ gaussianReal 0 v) hprob_v i₁).hasLaw
  have hY : HasLaw Y (gaussianReal 0 v) P := by
    have hneg : HasLaw (fun x : ℝ ↦ -x) (gaussianReal 0 v) (gaussianReal 0 v) := by
      refine ⟨measurable_neg.aemeasurable, ?_⟩
      simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := v)
    exact hneg.comp hY0
  have hind_all : iIndepFun (fun (i : ι) (ω : ι → ℝ) ↦ ω i) P :=
    @iIndepFun_pi _ _ (fun _ ↦ ℝ) (fun _ ↦ inferInstance) (fun _ ↦ gaussianReal 0 v) hprob_v
      (fun _ ↦ ℝ) (fun _ ↦ inferInstance) (fun _ x ↦ x) (fun _ ↦ measurable_id.aemeasurable)
  have hXY : IndepFun X Y P := by
    simpa [X, Y, Function.comp_def] using (hind_all.indepFun hne).comp measurable_id measurable_neg
  have hmap : P.map (X + Y) = gaussianReal 0 ⟨(Real.sqrt 2 * σ) ^ 2, sq_nonneg _⟩ := by
    rw [gaussianReal_add_gaussianReal_of_indepFun hXY hX hY, add_zero]
    refine congrArg (gaussianReal 0) ?_
    apply NNReal.coe_injective
    change σ ^ 2 + σ ^ 2 = (Real.sqrt 2 * σ) ^ 2
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hpre : {ω : ι → ℝ | |ω i₀ - ω i₁| ≤ T} = (X + Y) ⁻¹' Set.Icc (-T) T := by
    ext ω
    simp [X, Y, abs_le, sub_eq_add_neg]
  have hmeas : Measurable (X + Y) := (measurable_pi_apply i₀).add (measurable_pi_apply i₁).neg
  have hreal : P.real {ω : ι → ℝ | |ω i₀ - ω i₁| ≤ T} =
      (gaussianReal 0 ⟨(Real.sqrt 2 * σ) ^ 2, sq_nonneg _⟩).real (Set.Icc (-T) T) := by
    rw [hpre, Measure.real_def, Measure.real_def, ← Measure.map_apply hmeas measurableSet_Icc, hmap]
  rw [hreal]
  exact gaussianReal_abs_le_measureReal_le (by positivity) hT

/-- **Erratum Disproof 3 (Theorem 5 / B.4 `1/d` noise scaling,
`main_file.tex:886, 1713, 1762`)**: no absolute constant `C_abs > 0` can make the paper's `1/d`
high-probability noise bound hold uniformly across all ambient dimensions `d ≥ 3` with
`N₁ = N₂ = 2` (all four `pairNormConst 2 2 pq > 0`) and `σ = d`. Standard Lean axioms only. -/
theorem noisy_sample_bound_one_div_d_false (C_abs c_hw : ℝ) (hC : 0 < C_abs)
    (hc_hw : 0 < c_hw) :
    ∃ (d : ℕ) (_ : 3 ≤ d)
      (μ₀ : Measure (StateVec d 2 2))
      (_ : IsProbabilityMeasure μ₀)
      (traj : Fin 1 → StateVec d 2 2 → StateVec d 2 2)
      (htraj : ∀ l, Measurable (traj l))
      (hsupp : ∀ᵐ X ∂(trajStateMeasure μ₀ traj), ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) 1)
      (Xdata : Fin 1 → (ObsIdx d 2 2 1 1 → ℝ) → Fin 1 → StateVec d 2 2),
      let H := fun _ : SpeciesPair ↦ ConstUnitRKHS 1
      let ρ := trajStateMeasure μ₀ traj
      let κ : SpeciesPair → ℝ := fun _ ↦ 1
      let c : SpeciesPair → ℝ := fun _ ↦ 1 / 256
      let Ω := ObsIdx d 2 2 1 1 → ℝ
      let P : Measure Ω := Measure.pi fun _ ↦ gaussianReal 0 ⟨(d : ℝ) ^ 2, sq_nonneg (d : ℝ)⟩
      let eps : ObsIdx d 2 2 1 1 → Ω → ℝ := fun idx ω ↦ ω idx
      let δ : ℝ := 1 / 2
      let σ : ℝ := d
      let rhs := C_abs *
        ((8 * maxKappa κ * 1 ^ 2 * supNorm 1 (prodRKHSExtendZero (0 : ProdRKHS H)) *
            Real.sqrt (2 * Real.log (8 / δ)) / (Real.sqrt 1 * minLambda (fun _ ↦ 1))) *
          (sampleErrConstH c +
            sampleErrConstParam κ 1 (fun _ ↦ 1) * Real.sqrt (2 * Real.log (8 / δ)) /
              Real.sqrt (1 * minLambda (fun _ ↦ 1))) +
          8 * maxKappa κ * 1 * σ * Real.log (8 / δ) /
            (Real.sqrt c_hw * minLambda (fun _ ↦ 1) * d * Real.sqrt (1 * 1 * totalAgents 2 2)))
      (SatisfiesCoercivity H ρ c ∧
        (∀ pq, Continuous (rkhsKer H pq)) ∧
        HasBoundedKernel H κ ∧
        iIndepFun Xdata P ∧
        (∀ m l, HasLaw (fun ω ↦ Xdata m ω l) (μ₀.map (traj l)) P) ∧
        iIndepFun eps P ∧
        (∀ idx, HasLaw (eps idx) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) ∧
        IndepFun (fun ω (m : Fin 1) (l : Fin 1) ↦ Xdata m ω l)
          (fun ω (idx : ObsIdx d 2 2 1 1) ↦ eps idx ω) P) ∧
      ¬ (1 - δ ≤ P.real {ω |
          ‖krrEstimator (H := H) (fun _ ↦ 1) (fun m ↦ Xdata m ω)
                (empSamplingOp (H := H) (fun m ↦ Xdata m ω) 0 + fun idx ↦ eps idx ω) -
              @popRegularizedEstimator d 2 2 1 H _ _ _ _ zero_le_one
                (fun pq ↦ continuous_rkhsKer_maternPullback continuous_const pq)
                κ (hasBoundedKernel_maternPullback _) ρ
                (isProbabilityMeasure_trajState Nat.one_pos htraj)
                hsupp (fun _ ↦ 1) 0‖ ≤ rhs}) := by
  let B₀ : ℝ := C_abs * (4 * Real.log 16 / Real.sqrt c_hw)
  have hB₀_nn : 0 ≤ B₀ := by positivity
  obtain ⟨d, hd⟩ := exists_nat_gt
    (2 * (2 * (288 * B₀)) / (Real.sqrt (2 * Real.pi) * Real.sqrt 2))
  have hd3 : 3 ≤ d + 3 := by omega
  let X₀ := errataDimConfig hd3
  let μ₀ : Measure (StateVec (d + 3) 2 2) := Measure.dirac X₀
  let traj : Fin 1 → StateVec (d + 3) 2 2 → StateVec (d + 3) 2 2 := fun _ ↦ id
  let ρ := trajStateMeasure μ₀ traj
  have hμ₀_prob : IsProbabilityMeasure μ₀ := inferInstance
  have htraj : ∀ l : Fin 1, Measurable (traj l) := fun _ ↦ measurable_id
  have hsupp : ∀ᵐ X ∂ρ, ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) 1 := by
    have hX : ρ = Measure.dirac X₀ := by simp [ρ, trajStateMeasure_def, traj, μ₀]
    rw [hX, ae_dirac_iff (by measurability)]
    exact errataDimConfig_pairDist_mem hd3
  let Xdata : Fin 1 → (ObsIdx (d + 3) 2 2 1 1 → ℝ) → Fin 1 → StateVec (d + 3) 2 2 :=
    fun _ _ _ ↦ X₀
  refine ⟨d + 3, hd3, μ₀, hμ₀_prob, traj, htraj, hsupp, Xdata, ?_⟩
  intro H ρ' κ c Ω P eps δ σ rhs
  have hP_prob : IsProbabilityMeasure P :=
    @Measure.pi.instIsProbabilityMeasure _ _ _ _
      (fun _ ↦ gaussianReal 0 ⟨((d + 3 : ℕ) : ℝ) ^ 2, sq_nonneg _⟩)
      (fun _ ↦ instIsProbabilityMeasureGaussianReal 0 ⟨((d + 3 : ℕ) : ℝ) ^ 2, sq_nonneg _⟩)
  have hcoerc : SatisfiesCoercivity H ρ c := errataDimConfig_coercivity hd3
  have hker_c : ∀ pq, Continuous (rkhsKer H pq) :=
    fun pq ↦ continuous_rkhsKer_maternPullback continuous_const pq
  have hκ : HasBoundedKernel H κ := hasBoundedKernel_maternPullback _
  have hindX : iIndepFun Xdata P :=
    @iIndepFun_const_fun _ _ _ _ _ P hP_prob (fun _ _ ↦ X₀)
  have hlawX (m l : Fin 1) : HasLaw (fun ω ↦ Xdata m ω l) (μ₀.map (traj l)) P := by
    refine ⟨measurable_const.aemeasurable, ?_⟩
    change P.map (fun _ : Ω ↦ X₀) = Measure.map id (Measure.dirac X₀)
    rw [Measure.map_const, Measure.map_id, measure_univ, one_smul]
  have hindEps : iIndepFun eps P :=
    @iIndepFun_pi _ _ (fun _ ↦ ℝ) (fun _ ↦ inferInstance)
      (fun _ ↦ gaussianReal 0 ⟨((d + 3 : ℕ) : ℝ) ^ 2, sq_nonneg _⟩)
      (fun _ ↦ instIsProbabilityMeasureGaussianReal 0 ⟨((d + 3 : ℕ) : ℝ) ^ 2, sq_nonneg _⟩)
      (fun _ ↦ ℝ) (fun _ ↦ inferInstance)
      (fun _ x ↦ x) (fun _ ↦ measurable_id.aemeasurable)
  have hlawEps (idx : ObsIdx (d + 3) 2 2 1 1) :
      HasLaw (eps idx) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P :=
    (@measurePreserving_eval _ _ _ _
      (fun _ : ObsIdx (d + 3) 2 2 1 1 ↦ gaussianReal 0 ⟨((d + 3 : ℕ) : ℝ) ^ 2, sq_nonneg _⟩)
      (fun _ ↦ instIsProbabilityMeasureGaussianReal 0 ⟨((d + 3 : ℕ) : ℝ) ^ 2, sq_nonneg _⟩)
      idx).hasLaw
  have hindXE : IndepFun (fun ω (m : Fin 1) (l : Fin 1) ↦ Xdata m ω l)
      (fun ω (idx : ObsIdx (d + 3) 2 2 1 1) ↦ eps idx ω) P :=
    @indepFun_const_left _ _ _ _ P _ _ (instIsZeroOrProbabilityMeasureOfIsProbabilityMeasure P)
      (fun (_ _ : Fin 1) ↦ X₀) _
  refine ⟨⟨hcoerc, hker_c, hκ, hindX, hlawX, hindEps, hlawEps, hindXE⟩, fun hbound ↦ ?_⟩
  have hsup0 : supNorm 1 (prodRKHSExtendZero (0 : ProdRKHS H)) = 0 := by
    have hzero : prodRKHSExtendZero (0 : ProdRKHS H) = 0 := by
      ext pq r; rw [prodRKHSExtendZero_apply]
      by_cases hr : r ∈ Set.Icc (0 : ℝ) 1
      · rw [extendZero_of_mem _ hr, PiLp.zero_apply,
          ← inner_rkhsKer_left pq ⟨r, hr⟩ 0, inner_zero_right]; rfl
      · rw [extendZero_of_notMem _ hr]; rfl
    rw [hzero]
    have hbdd : ∀ pq, BddAbove ((fun r ↦ |(0 : SpeciesPair → ℝ → ℝ) pq r|) '' Set.Icc 0 1) :=
      bddAbove_abs_of_le (φ := (0 : SpeciesPair → ℝ → ℝ)) (C := 0) fun _ _ _ ↦ by simp
    exact le_antisymm
      (supNorm_le_of_forall_le zero_le_one fun _ _ _ ↦ by simp)
      (supNorm_nonneg zero_le_one hbdd)
  have hkmax : maxKappa κ = 1 := by rw [maxKappa_def]; exact Finset.sup'_const _ _
  have hminLam : minLambda (fun _ : SpeciesPair ↦ (1 : ℝ)) = 1 := by
    rw [minLambda_def]; exact Finset.inf'_const _ _
  have hrhs_eq : rhs = B₀ := by
    have hdnz : ((d + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [rhs, hsup0, mul_zero, zero_mul, zero_div, zero_add, hkmax, hminLam, δ, σ,
      totalAgents_def, B₀]
    congr 1
    have h16 : (8 : ℝ) / (1 / 2) = 16 := by norm_num
    have h4 : Real.sqrt ((1 : ℝ) * 1 * ((2 + 2 : ℕ) : ℝ)) = 2 := by
      rw [show (1 : ℝ) * 1 * ((2 + 2 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h16, h4]
    field_simp [hdnz]
    ring
  have hpop0 : @popRegularizedEstimator (d + 3) 2 2 1 H _ _ _ _ zero_le_one hker_c κ hκ ρ'
      (isProbabilityMeasure_trajState Nat.one_pos htraj) hsupp (fun _ ↦ 1) 0 = 0 := by
    rw [popRegularizedEstimator_def, map_zero, map_zero]
  let k0 : Fin (d + 3) := ⟨0, by omega⟩
  let idx0 : ObsIdx (d + 3) 2 2 1 1 := ⟨⟨0, 0⟩, ⟨Sum.inl 0, k0⟩⟩
  let idx1 : ObsIdx (d + 3) 2 2 1 1 := ⟨⟨0, 0⟩, ⟨Sum.inl 1, k0⟩⟩
  have hidx_ne : idx0 ≠ idx1 := by simp [idx0, idx1]
  have hsub : {ω : Ω |
      ‖krrEstimator (H := H) (fun _ ↦ 1) (fun m ↦ Xdata m ω)
            (empSamplingOp (H := H) (fun m ↦ Xdata m ω) (0 : ProdRKHS H) +
              fun idx ↦ eps idx ω) - 0‖ ≤ B₀} ⊆
      {ω : Ω | |ω idx0 - ω idx1| ≤ 288 * B₀} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, map_zero, zero_add, sub_zero] at hω ⊢
    have hlow := krrEstimator_noise_norm_ge_one_div_288 hd3 (fun idx ↦ eps idx ω)
    dsimp only at hlow
    have hω_le : (1 / 288 : ℝ) * |ω idx0 - ω idx1| ≤ B₀ := hlow.trans hω
    linarith
  have hprob_le : P.real {ω : Ω | |ω idx0 - ω idx1| ≤ 288 * B₀} ≤
      (2 * (288 * B₀)) / (Real.sqrt (2 * Real.pi) * (Real.sqrt 2 * σ)) :=
    pi_gaussianReal_sub_abs_le_measureReal_le hidx_ne (by positivity) (by positivity)
  have hlt_half :
      (2 * (288 * B₀)) / (Real.sqrt (2 * Real.pi) * (Real.sqrt 2 * σ)) < 1 / 2 := by
    have hden : 0 < Real.sqrt (2 * Real.pi) * (Real.sqrt 2 * σ) := by positivity
    rw [div_lt_iff₀ hden]
    have hd_real :
        2 * (2 * (288 * B₀)) / (Real.sqrt (2 * Real.pi) * Real.sqrt 2) < ((d + 3 : ℕ) : ℝ) := by
      have : (d : ℝ) < ((d + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : d < d + 3)
      exact hd.trans this
    have h2 :
        2 * (2 * (288 * B₀)) <
          (Real.sqrt (2 * Real.pi) * Real.sqrt 2) * ((d + 3 : ℕ) : ℝ) := by
      rwa [div_lt_iff₀' (by positivity)] at hd_real
    change 2 * (288 * B₀) < 1 / 2 * (Real.sqrt (2 * Real.pi) * (Real.sqrt 2 * ((d + 3 : ℕ) : ℝ)))
    linarith
  rw [hrhs_eq, hpop0] at hbound
  have hle : 1 / 2 ≤ P.real {ω : Ω | |ω idx0 - ω idx1| ≤ 288 * B₀} :=
    (by norm_num [δ] : (1 / 2 : ℝ) ≤ 1 - δ).trans (hbound.trans (measureReal_mono hsub))
  linarith [hle, hprob_le, hlt_half]

/-- **Erratum Disproof 4 (Theorem 6 `1/d` noise scaling,
`main_file.tex:897–898, 1785–1792`)**: no absolute constant `C_abs > 0` can make Theorem 6's `1/d`
high-probability reconstruction bound hold uniformly over `d ≥ 3` with `N₁ = N₂ = 2` (all four
`pairNormConst 2 2 pq > 0`) and `σ = d` (taking `φ = 0`, `u = 0`, `M = 1`, `γ = 1/2`). Standard
Lean axioms only. -/
theorem convergence_one_div_d_false (C_abs c_hw : ℝ) (hC : 0 < C_abs) (hc_hw : 0 < c_hw) :
    ∃ (d : ℕ) (_ : 3 ≤ d)
      (μ₀ : Measure (StateVec d 2 2))
      (_ : IsProbabilityMeasure μ₀)
      (traj : Fin 1 → StateVec d 2 2 → StateVec d 2 2)
      (_ : ∀ l, Measurable (traj l))
      (_ : ∀ᵐ X ∂(trajStateMeasure μ₀ traj), ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) 1)
      (Xdata : Fin 1 → (ObsIdx d 2 2 1 1 → ℝ) → Fin 1 → StateVec d 2 2),
      let H := fun _ : SpeciesPair ↦ ConstUnitRKHS 1
      let ρ := trajStateMeasure μ₀ traj
      let κ : SpeciesPair → ℝ := fun _ ↦ 1
      let c : SpeciesPair → ℝ := fun _ ↦ 1 / 256
      let Ω := ObsIdx d 2 2 1 1 → ℝ
      let P : Measure Ω := Measure.pi fun _ ↦ gaussianReal 0 ⟨(d : ℝ) ^ 2, sq_nonneg (d : ℝ)⟩
      let eps : ObsIdx d 2 2 1 1 → Ω → ℝ := fun idx ω ↦ ω idx
      let δ : ℝ := 1 / 2
      let γ : ℝ := 1 / 2
      let σ : ℝ := d
      let lam₀ : ℝ := ((1 : ℕ) : ℝ) ^ (-(1 / (2 * γ + 1)))
      let C_paper := max (max (maxKappa κ * 1 ^ 2 *
            supNorm 1 (prodRKHSExtendZero (0 : ProdRKHS H)) / Real.sqrt (minCoercivity c))
          (2 * maxKappa κ * 1 * σ / (Real.sqrt (c_hw * 1 * totalAgents 2 2) * d)))
        ‖(0 : ProdRKHS H)‖
      let rhs := C_abs * C_paper * Real.log (8 / δ) * ((1 : ℕ) : ℝ) ^ (-(γ / (2 * γ + 1)))
      (SatisfiesCoercivity H ρ c ∧
        (∀ pq, Continuous (rkhsKer H pq)) ∧
        HasBoundedKernel H κ ∧
        iIndepFun Xdata P ∧
        (∀ m l, HasLaw (fun ω ↦ Xdata m ω l) (μ₀.map (traj l)) P) ∧
        iIndepFun eps P ∧
        (∀ idx, HasLaw (eps idx) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) ∧
        IndepFun (fun ω (m : Fin 1) (l : Fin 1) ↦ Xdata m ω l)
          (fun ω (idx : ObsIdx d 2 2 1 1) ↦ eps idx ω) P) ∧
      ¬ (1 - δ ≤ P.real {ω |
          ‖krrEstimator (H := H) (fun _ ↦ lam₀) (fun m ↦ Xdata m ω)
              (empSamplingOp (H := H) (fun m ↦ Xdata m ω) 0 + fun idx ↦ eps idx ω) - 0‖ ≤
            rhs}) := by
  let B₁ : ℝ := C_abs * (2 / Real.sqrt (c_hw * 4)) * Real.log 16
  have hB₁_nn : 0 ≤ B₁ := by positivity
  obtain ⟨d, hd⟩ := exists_nat_gt
    (2 * (2 * (288 * B₁)) / (Real.sqrt (2 * Real.pi) * Real.sqrt 2))
  have hd3 : 3 ≤ d + 3 := by omega
  let X₀ := errataDimConfig hd3
  let μ₀ : Measure (StateVec (d + 3) 2 2) := Measure.dirac X₀
  let traj : Fin 1 → StateVec (d + 3) 2 2 → StateVec (d + 3) 2 2 := fun _ ↦ id
  let ρ := trajStateMeasure μ₀ traj
  have hμ₀_prob : IsProbabilityMeasure μ₀ := inferInstance
  have htraj : ∀ l : Fin 1, Measurable (traj l) := fun _ ↦ measurable_id
  have hsupp : ∀ᵐ X ∂ρ, ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) 1 := by
    have hX : ρ = Measure.dirac X₀ := by simp [ρ, trajStateMeasure_def, traj, μ₀]
    rw [hX, ae_dirac_iff (by measurability)]
    exact errataDimConfig_pairDist_mem hd3
  let Xdata : Fin 1 → (ObsIdx (d + 3) 2 2 1 1 → ℝ) → Fin 1 → StateVec (d + 3) 2 2 :=
    fun _ _ _ ↦ X₀
  refine ⟨d + 3, hd3, μ₀, hμ₀_prob, traj, htraj, hsupp, Xdata, ?_⟩
  intro H ρ' κ c Ω P eps δ γ σ lam₀ C_paper rhs
  have hP_prob : IsProbabilityMeasure P :=
    @Measure.pi.instIsProbabilityMeasure _ _ _ _
      (fun _ ↦ gaussianReal 0 ⟨((d + 3 : ℕ) : ℝ) ^ 2, sq_nonneg _⟩)
      (fun _ ↦ instIsProbabilityMeasureGaussianReal 0 ⟨((d + 3 : ℕ) : ℝ) ^ 2, sq_nonneg _⟩)
  have hcoerc : SatisfiesCoercivity H ρ c := errataDimConfig_coercivity hd3
  have hker_c : ∀ pq, Continuous (rkhsKer H pq) :=
    fun pq ↦ continuous_rkhsKer_maternPullback continuous_const pq
  have hκ : HasBoundedKernel H κ := hasBoundedKernel_maternPullback _
  have hindX : iIndepFun Xdata P :=
    @iIndepFun_const_fun _ _ _ _ _ P hP_prob (fun _ _ ↦ X₀)
  have hlawX (m l : Fin 1) : HasLaw (fun ω ↦ Xdata m ω l) (μ₀.map (traj l)) P := by
    refine ⟨measurable_const.aemeasurable, ?_⟩
    change P.map (fun _ : Ω ↦ X₀) = Measure.map id (Measure.dirac X₀)
    rw [Measure.map_const, Measure.map_id, measure_univ, one_smul]
  have hindEps : iIndepFun eps P :=
    @iIndepFun_pi _ _ (fun _ ↦ ℝ) (fun _ ↦ inferInstance)
      (fun _ ↦ gaussianReal 0 ⟨((d + 3 : ℕ) : ℝ) ^ 2, sq_nonneg _⟩)
      (fun _ ↦ instIsProbabilityMeasureGaussianReal 0 ⟨((d + 3 : ℕ) : ℝ) ^ 2, sq_nonneg _⟩)
      (fun _ ↦ ℝ) (fun _ ↦ inferInstance)
      (fun _ x ↦ x) (fun _ ↦ measurable_id.aemeasurable)
  have hlawEps (idx : ObsIdx (d + 3) 2 2 1 1) :
      HasLaw (eps idx) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P :=
    (@measurePreserving_eval _ _ _ _
      (fun _ : ObsIdx (d + 3) 2 2 1 1 ↦ gaussianReal 0 ⟨((d + 3 : ℕ) : ℝ) ^ 2, sq_nonneg _⟩)
      (fun _ ↦ instIsProbabilityMeasureGaussianReal 0 ⟨((d + 3 : ℕ) : ℝ) ^ 2, sq_nonneg _⟩)
      idx).hasLaw
  have hindXE : IndepFun (fun ω (m : Fin 1) (l : Fin 1) ↦ Xdata m ω l)
      (fun ω (idx : ObsIdx (d + 3) 2 2 1 1) ↦ eps idx ω) P :=
    @indepFun_const_left _ _ _ _ P _ _ (instIsZeroOrProbabilityMeasureOfIsProbabilityMeasure P)
      (fun (_ _ : Fin 1) ↦ X₀) _
  refine ⟨⟨hcoerc, hker_c, hκ, hindX, hlawX, hindEps, hlawEps, hindXE⟩, fun hbound ↦ ?_⟩
  have hsup0 : supNorm 1 (prodRKHSExtendZero (0 : ProdRKHS H)) = 0 := by
    have hzero : prodRKHSExtendZero (0 : ProdRKHS H) = 0 := by
      ext pq r; rw [prodRKHSExtendZero_apply]
      by_cases hr : r ∈ Set.Icc (0 : ℝ) 1
      · rw [extendZero_of_mem _ hr, PiLp.zero_apply,
          ← inner_rkhsKer_left pq ⟨r, hr⟩ 0, inner_zero_right]; rfl
      · rw [extendZero_of_notMem _ hr]; rfl
    rw [hzero]
    have hbdd : ∀ pq, BddAbove ((fun r ↦ |(0 : SpeciesPair → ℝ → ℝ) pq r|) '' Set.Icc 0 1) :=
      bddAbove_abs_of_le (φ := (0 : SpeciesPair → ℝ → ℝ)) (C := 0) fun _ _ _ ↦ by simp
    exact le_antisymm
      (supNorm_le_of_forall_le zero_le_one fun _ _ _ ↦ by simp)
      (supNorm_nonneg zero_le_one hbdd)
  have hkmax : maxKappa κ = 1 := by rw [maxKappa_def]; exact Finset.sup'_const _ _
  have hdnz : ((d + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  have hC_eq : C_paper = 2 / Real.sqrt (c_hw * 4) := by
    have hpos : 0 ≤ 2 / Real.sqrt (c_hw * 4) := by positivity
    simp only [C_paper, hkmax, hsup0, norm_zero, mul_zero, zero_div, σ, totalAgents_def]
    have heq : 2 * 1 * 1 * ((d + 3 : ℕ) : ℝ) /
        (Real.sqrt (c_hw * 1 * ((2 + 2 : ℕ) : ℝ)) * ((d + 3 : ℕ) : ℝ)) =
        2 / Real.sqrt (c_hw * 4) := by
      have h4 : c_hw * 1 * ((2 + 2 : ℕ) : ℝ) = c_hw * 4 := by norm_num
      rw [h4]
      field_simp [hdnz]
    rw [heq, max_eq_right hpos, max_eq_left hpos]
  have hlam1 : lam₀ = 1 := by simp [lam₀]
  have hrhs_eq : rhs = B₁ := by
    simp only [rhs, hC_eq, δ, B₁]; norm_num
  let k0 : Fin (d + 3) := ⟨0, by omega⟩
  let idx0 : ObsIdx (d + 3) 2 2 1 1 := ⟨⟨0, 0⟩, ⟨Sum.inl 0, k0⟩⟩
  let idx1 : ObsIdx (d + 3) 2 2 1 1 := ⟨⟨0, 0⟩, ⟨Sum.inl 1, k0⟩⟩
  have hidx_ne : idx0 ≠ idx1 := by simp [idx0, idx1]
  have hsub : {ω : Ω |
      ‖krrEstimator (H := H) (fun _ ↦ lam₀) (fun m ↦ Xdata m ω)
            (empSamplingOp (H := H) (fun m ↦ Xdata m ω) (0 : ProdRKHS H) +
              fun idx ↦ eps idx ω) - 0‖ ≤ B₁} ⊆
      {ω : Ω | |ω idx0 - ω idx1| ≤ 288 * B₁} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, map_zero, zero_add, sub_zero, hlam1] at hω ⊢
    have hlow := krrEstimator_noise_norm_ge_one_div_288 hd3 (fun idx ↦ eps idx ω)
    dsimp only at hlow
    have hω_le : (1 / 288 : ℝ) * |ω idx0 - ω idx1| ≤ B₁ := hlow.trans hω
    linarith
  have hprob_le : P.real {ω : Ω | |ω idx0 - ω idx1| ≤ 288 * B₁} ≤
      (2 * (288 * B₁)) / (Real.sqrt (2 * Real.pi) * (Real.sqrt 2 * σ)) :=
    pi_gaussianReal_sub_abs_le_measureReal_le hidx_ne (by positivity) (by positivity)
  have hlt_half :
      (2 * (288 * B₁)) / (Real.sqrt (2 * Real.pi) * (Real.sqrt 2 * σ)) < 1 / 2 := by
    have hden : 0 < Real.sqrt (2 * Real.pi) * (Real.sqrt 2 * σ) := by positivity
    rw [div_lt_iff₀ hden]
    have hd_real :
        2 * (2 * (288 * B₁)) / (Real.sqrt (2 * Real.pi) * Real.sqrt 2) < ((d + 3 : ℕ) : ℝ) := by
      have : (d : ℝ) < ((d + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : d < d + 3)
      exact hd.trans this
    have h2 :
        2 * (2 * (288 * B₁)) <
          (Real.sqrt (2 * Real.pi) * Real.sqrt 2) * ((d + 3 : ℕ) : ℝ) := by
      rwa [div_lt_iff₀' (by positivity)] at hd_real
    change 2 * (288 * B₁) < 1 / 2 * (Real.sqrt (2 * Real.pi) * (Real.sqrt 2 * ((d + 3 : ℕ) : ℝ)))
    linarith
  rw [hrhs_eq] at hbound
  have hle : 1 / 2 ≤ P.real {ω : Ω | |ω idx0 - ω idx1| ≤ 288 * B₁} :=
    (by norm_num [δ] : (1 / 2 : ℝ) ≤ 1 - δ).trans (hbound.trans (measureReal_mono hsub))
  linarith [hle, hprob_le, hlt_half]

/-- **Erratum Disproof 5 (`\lambda = M^{-1/(2\gamma+1)}` schedule,
`main_file.tex:896–899, 1785–1790`)**: under the paper's literal regularization schedule
$\lambda = M^{-1/(2\gamma+1)}$ (`0 < γ ≤ 1/2`), the sample-error factor $(\sqrt{M}\lambda)^{-1}$
equals $M^{(1-2\gamma)/(2(2\gamma+1))}$, satisfies $(\sqrt{M}\lambda)^{-1} \ge 1$ for all
$M \ge 1$, and strictly exceeds $M^{-\gamma/(2\gamma+1)}$ for all $M \ge 2$. Standard Lean axioms
only. -/
theorem inv_sqrtM_lam_pow_ge_one {M : ℕ} (hM : 1 ≤ M) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1 / 2) :
    let lam : ℝ := (M : ℝ) ^ (-(1 / (2 * γ + 1)))
    (Real.sqrt M * lam)⁻¹ = (M : ℝ) ^ ((1 - 2 * γ) / (2 * (2 * γ + 1))) ∧
    1 ≤ (Real.sqrt M * lam)⁻¹ ∧
    (2 ≤ M → (M : ℝ) ^ (-(γ / (2 * γ + 1))) < (Real.sqrt M * lam)⁻¹) := by
  intro lam
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have h1M : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have heq : (Real.sqrt M * lam)⁻¹ = (M : ℝ) ^ ((1 - 2 * γ) / (2 * (2 * γ + 1))) := by
    rw [Real.sqrt_eq_rpow, show lam = (M : ℝ) ^ (-(1 / (2 * γ + 1))) from rfl,
      ← Real.rpow_add hM_pos, ← Real.rpow_neg hM_pos.le]
    congr 1; field_simp; ring
  have hden : 0 < 2 * γ + 1 := by positivity
  have hexp_nn : 0 ≤ (1 - 2 * γ) / (2 * (2 * γ + 1)) :=
    div_nonneg (by linarith) (by positivity)
  have hge1 : 1 ≤ (Real.sqrt M * lam)⁻¹ := by
    rw [heq]
    exact Real.one_le_rpow h1M hexp_nn
  refine ⟨heq, hge1, fun hM2 ↦ ?_⟩
  have h1ltM : (1 : ℝ) < M := by exact_mod_cast (by omega : 1 < M)
  have hneg : -(γ / (2 * γ + 1)) < 0 := neg_lt_zero.2 (div_pos hγ₀ hden)
  calc (M : ℝ) ^ (-(γ / (2 * γ + 1))) < 1 := Real.rpow_lt_one_of_one_lt_of_neg h1ltM hneg
    _ ≤ (Real.sqrt M * lam)⁻¹ := hge1

end ErrataDisproofs

end Papers.arxiv_2511_02053
