module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhui Zhang, Patrick Jaillet,
   "Multi-Timescale Primal Dual Hybrid Gradient with Application to Distributed Optimization",
   arXiv:2506.15387, https://arxiv.org/abs/2506.15387. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15387.SaddlePoint
public import PaperLib.Analysis.InnerProductSpace.MoorePenrose

import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Consensus Operators, Hierarchical Trees, and Function Similarity

Lifted distributed optimization setup, consensus averaging projection
`\Pi` and Moore–Penrose identity `K^*(K K^*)^{\dagger} K = I - \Pi`, `(ε, δ)`-solutions
(`\eqref{eq:def_eps_delta}`), decentralized doubly stochastic and hierarchical tree
realizations, penalty requirements under orthogonality and without
orthogonality,
block and global function similarity, and initialization distance bounds.

## Main declarations

* `Papers.arxiv_2506_15387.liftedConvexSet`, `Papers.arxiv_2506_15387.liftedObj`,
  `Papers.arxiv_2506_15387.liftedSubgrad`,
  `Papers.arxiv_2506_15387.isSubgradBregmanBounded_liftedObj`: lifted product space, separable
  objective, and subgradient Bregman bound.
* `Papers.arxiv_2506_15387.consensusProj`, `Papers.arxiv_2506_15387.HasConsensusKernel`,
  `Papers.arxiv_2506_15387.HasConsensusKernel.adjoint_comp_moorePenrose_comp_self`,
  `Papers.arxiv_2506_15387.IsEpsDeltaSolution`: consensus averaging projection, kernel
  assumption, Moore–Penrose projection identity, and `(ε, δ)`-approximate optimality.
* `Papers.arxiv_2506_15387.decentralizedBlockOp`, `Papers.arxiv_2506_15387.IsHierarchicalTree`,
  `Papers.arxiv_2506_15387.hierBlockOp`,
  `Papers.arxiv_2506_15387.hierBlockOp_comp_adjoint_eq_zero`,
  `Papers.arxiv_2506_15387.hierBlockOp_proj_inner_eq`: decentralized and hierarchical consensus
  operators and Lemma 4.1 via explicit Moore–Penrose verification.
* `Papers.arxiv_2506_15387.add_blockSumEReal_le_add_iSup_realDualityGap`,
  `Papers.arxiv_2506_15387.minNonzeroSingularVal`,
  `Papers.arxiv_2506_15387.isEpsDeltaSolution_of_orthogonal_penalty`,
  `Papers.arxiv_2506_15387.IsBlockFunctionSimilar`,
  `Papers.arxiv_2506_15387.IsGlobalFunctionSimilar`,
  `Papers.arxiv_2506_15387.isEpsDeltaSolution_of_general_penalty`,
  `Papers.arxiv_2506_15387.good_init_norm_sub_le`: suboptimality, constraint violation, function
  similarity, and initialization bounds.

## Source correspondence

Read against `arXiv:2506.15387v2` (`main_v2.tex`), Section 4 &
Appendix B:
* `\label{sec:do-setup}` (`\eqref{eq:objective_F}`,
  `\eqref{eq:def_eps_delta}`): `liftedConvexSet`, `liftedObj`, `liftedSubgrad`,
  `isSubgradBregmanBounded_liftedObj`, `consensusProj`, `HasConsensusKernel`,
  `HasConsensusKernel.adjoint_comp_moorePenrose_comp_self`, `IsEpsDeltaSolution`.
* `\label{sec:agents}`, `\eqref{eq:K_prod}`:
  `decentralizedBlockOp`, `hasConsensusKernel_blockDiagOp_decentralizedBlockOp`,
  `IsHierarchicalTree`, `nodeMean`, `hierBlockOp`, `hasConsensusKernel_blockDiagOp_hierBlockOp`,
  `hierBlockOp_comp_adjoint_eq_zero`, `hierBlockOp_comp_adjoint_moorePenrose`,
  `hierBlockOp_proj_inner_eq`.
* `\label{lm:eps-subopt}`, `\label{lm:good_init}`:
  `add_blockSumEReal_le_add_iSup_realDualityGap`, `minNonzeroSingularVal`,
  `isEpsDeltaSolution_of_orthogonal_penalty`, `IsBlockFunctionSimilar`,
  `IsGlobalFunctionSimilar`, `isEpsDeltaSolution_of_general_penalty`, `good_init_norm_sub_le`.

## Formalization notes

None.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2506_15387

/-! ### 1. Lifted space formulation, consensus projection, and `(ε, δ)`-solutions -/

section LiftedSpace
variable {V Ebar : Type*}

/-- Lifted product constraint set `𝒳 = ∏_{v ∈ V} Xbar` in `PiLp 2 (fun _ : V ↦ Ebar)`. -/
def liftedConvexSet (Xbar : Set Ebar) : Set (PiLp 2 (fun _ : V ↦ Ebar)) :=
  {X | ∀ v, X v ∈ Xbar}

/-- Defining formula of `liftedConvexSet`. -/
theorem liftedConvexSet_def (Xbar : Set Ebar) :
    liftedConvexSet (V := V) Xbar = {X | ∀ v, X v ∈ Xbar} := rfl

@[simp, grind =]
theorem mem_liftedConvexSet_iff (Xbar : Set Ebar) (X : PiLp 2 (fun _ : V ↦ Ebar)) :
    X ∈ liftedConvexSet Xbar ↔ ∀ v, X v ∈ Xbar := Iff.rfl

/-- Convexity of `liftedConvexSet Xbar` when `Xbar` is convex. -/
theorem convex_liftedConvexSet [NormedAddCommGroup Ebar] [InnerProductSpace ℝ Ebar]
    {Xbar : Set Ebar} (hXbar : Convex ℝ Xbar) :
    Convex ℝ (liftedConvexSet (V := V) Xbar) := fun _ hX _ hY _ _ ha hb hab v ↦
  hXbar (hX v) (hY v) ha hb hab

/-- Lifted separable objective `F(X) = ∑ v ∈ V, f v (X v)` (`\eqref{eq:objective_F}`). -/
def liftedObj [Fintype V] (f : V → Ebar → ℝ) (X : PiLp 2 (fun _ : V ↦ Ebar)) : ℝ :=
  ∑ v, f v (X v)

/-- Defining formula of `liftedObj`. -/
theorem liftedObj_def [Fintype V] (f : V → Ebar → ℝ) (X : PiLp 2 (fun _ : V ↦ Ebar)) :
    liftedObj f X = ∑ v, f v (X v) := rfl

@[simp, grind =]
theorem liftedObj_apply [Fintype V] (f : V → Ebar → ℝ) (X : PiLp 2 (fun _ : V ↦ Ebar)) :
    liftedObj f X = ∑ v, f v (X v) := rfl

/-- Lifted subgradient `(F' X)_v = f' v (X v)` in `PiLp 2 (fun _ : V ↦ Ebar)`. -/
def liftedSubgrad (f' : V → Ebar → Ebar) (X : PiLp 2 (fun _ : V ↦ Ebar)) :
    PiLp 2 (fun _ : V ↦ Ebar) :=
  (WithLp.equiv 2 (∀ _ : V, Ebar)).symm (fun v ↦ f' v (X v))

/-- Defining formula of `liftedSubgrad`. -/
theorem liftedSubgrad_def (f' : V → Ebar → Ebar) (X : PiLp 2 (fun _ : V ↦ Ebar)) :
    liftedSubgrad f' X = (WithLp.equiv 2 (∀ _ : V, Ebar)).symm (fun v ↦ f' v (X v)) := rfl

@[simp, grind =]
theorem liftedSubgrad_apply (f' : V → Ebar → Ebar) (X : PiLp 2 (fun _ : V ↦ Ebar)) (v : V) :
    liftedSubgrad f' X v = f' v (X v) := rfl

/-- If each `f v` has subgradient oracle `f' v` on `Xbar`, then `liftedSubgrad f'` is a subgradient
oracle for `liftedObj f` on `liftedConvexSet Xbar`. -/
theorem isSubgradOracleOn_liftedObj [Fintype V] [NormedAddCommGroup Ebar]
    [InnerProductSpace ℝ Ebar] {Xbar : Set Ebar} {f : V → Ebar → ℝ} {f' : V → Ebar → Ebar}
    (hf : ∀ v, IsSubgradOracleOn Xbar (f v) (f' v)) :
    IsSubgradOracleOn (liftedConvexSet Xbar) (liftedObj f) (liftedSubgrad f') := by
  intro X' hX' X hX
  simp only [liftedObj_apply, PiLp.inner_apply, liftedSubgrad_apply, PiLp.sub_apply]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun v _ ↦ hf v (X' v) (hX' v) (X v) (hX v)

/-- `ℓ₁`-to-`ℓ₂` Cauchy–Schwarz bound `∑ v, ‖X v‖ ≤ √|V| * ‖X‖` on `PiLp 2 (fun _ : V ↦ Ebar)`. -/
theorem sum_norm_le_sqrt_card_mul_norm [Fintype V] [NormedAddCommGroup Ebar]
    (X : PiLp 2 (fun _ : V ↦ Ebar)) :
    ∑ v : V, ‖X v‖ ≤ Real.sqrt (Fintype.card V) * ‖X‖ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) (fun _ : V ↦ (1 : ℝ))
    (fun v ↦ ‖X v‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  have hnorm : ∑ v : V, ‖X v‖ ^ 2 = ‖X‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]
  rw [hnorm] at hcs
  have hsq : (∑ v : V, ‖X v‖) ^ 2 ≤ (Real.sqrt (Fintype.card V) * ‖X‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; exact hcs
  have hnn1 : 0 ≤ ∑ v : V, ‖X v‖ := Finset.sum_nonneg fun v _ ↦ norm_nonneg (X v)
  have hnn2 : 0 ≤ Real.sqrt (Fintype.card V) * ‖X‖ := by positivity
  nlinarith

/-- **Lifted subgradient Bregman bound (`main_v2.tex` line 783)**: if each `f v` satisfies
`\eqref{eq:prop-f}` with `(μ_f, M_f)`, then `liftedObj f` satisfies `\eqref{eq:prop-F}` with
`(μ_f, √|V| * M_f)`. -/
theorem isSubgradBregmanBounded_liftedObj [Fintype V] [Nonempty V] [NormedAddCommGroup Ebar]
    [InnerProductSpace ℝ Ebar] {Xbar : Set Ebar} {μ_f M_f : ℝ}
    {f : V → Ebar → ℝ} {f' : V → Ebar → Ebar}
    (hf : ∀ v, IsSubgradBregmanBounded Xbar (normSeminorm ℝ Ebar) μ_f M_f (f v) (f' v)) :
    IsSubgradBregmanBounded (liftedConvexSet Xbar) (normSeminorm ℝ (PiLp 2 (fun _ : V ↦ Ebar)))
      μ_f (Real.sqrt (Fintype.card V) * M_f) (liftedObj f) (liftedSubgrad f') := by
  obtain ⟨hXbar, hμ, hM, _⟩ := hf (Classical.arbitrary V)
  refine ⟨convex_liftedConvexSet hXbar, hμ, by positivity, fun X hX X' hX' ↦ ?_⟩
  have hdiff : liftedObj f X - liftedObj f X' - ⟪liftedSubgrad f' X', X - X'⟫_ℝ =
      ∑ v : V, (f v (X v) - f v (X' v) - ⟪f' v (X' v), X v - X' v⟫_ℝ) := by
    simp only [liftedObj_apply, PiLp.inner_apply, liftedSubgrad_apply, PiLp.sub_apply,
      ← Finset.sum_sub_distrib]
  rw [hdiff]; refine ⟨?_, ?_⟩
  · calc (μ_f / 2) * (normSeminorm ℝ (PiLp 2 (fun _ : V ↦ Ebar)) (X - X')) ^ 2 =
          (μ_f / 2) * ∑ v : V, ‖(X - X') v‖ ^ 2 := by
            simp only [coe_normSeminorm]; rw [PiLp.norm_sq_eq_of_L2]
      _ = ∑ v : V, (μ_f / 2) * (normSeminorm ℝ Ebar (X v - X' v)) ^ 2 := by
            rw [Finset.mul_sum]; simp [coe_normSeminorm]
      _ ≤ ∑ v : V, (f v (X v) - f v (X' v) - ⟪f' v (X' v), X v - X' v⟫_ℝ) :=
            Finset.sum_le_sum fun v _ ↦ ((hf v).2.2.2 (X v) (hX v) (X' v) (hX' v)).1
  · calc ∑ v : V, (f v (X v) - f v (X' v) - ⟪f' v (X' v), X v - X' v⟫_ℝ) ≤
          ∑ v : V, M_f * normSeminorm ℝ Ebar (X v - X' v) :=
            Finset.sum_le_sum fun v _ ↦ ((hf v).2.2.2 (X v) (hX v) (X' v) (hX' v)).2
      _ = M_f * ∑ v : V, ‖(X - X') v‖ := by
            simp only [coe_normSeminorm, PiLp.sub_apply, ← Finset.mul_sum]
      _ ≤ M_f * (Real.sqrt (Fintype.card V) * ‖X - X'‖) :=
            mul_le_mul_of_nonneg_left (sum_norm_le_sqrt_card_mul_norm (X - X')) hM
      _ = (Real.sqrt (Fintype.card V) * M_f) *
            normSeminorm ℝ (PiLp 2 (fun _ : V ↦ Ebar)) (X - X') := by
            simp only [coe_normSeminorm]; ring

/-- Consensus averaging projection `Π : PiLp 2 (fun _ : V ↦ Ebar) →L[ℝ] PiLp 2 (fun _ : V ↦ Ebar)`
mapping `X` to `(v ↦ |V|⁻¹ • ∑ v', X v')` (`main_v2.tex` line 793). -/
def consensusProj [Fintype V] [NormedAddCommGroup Ebar] [InnerProductSpace ℝ Ebar] :
    PiLp 2 (fun _ : V ↦ Ebar) →L[ℝ] PiLp 2 (fun _ : V ↦ Ebar) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : V ↦ Ebar)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun _ : V ↦
      (Fintype.card V : ℝ)⁻¹ • ∑ v' : V, PiLp.proj (𝕜 := ℝ) 2 (fun _ : V ↦ Ebar) v')

/-- Defining formula of `consensusProj`. -/
theorem consensusProj_def [Fintype V] [NormedAddCommGroup Ebar] [InnerProductSpace ℝ Ebar]
    (X : PiLp 2 (fun _ : V ↦ Ebar)) (v : V) :
    consensusProj (V := V) (Ebar := Ebar) X v = (Fintype.card V : ℝ)⁻¹ • ∑ v', X v' := by
  simp [consensusProj, Finset.smul_sum]

@[simp, grind =]
theorem consensusProj_apply [Fintype V] [NormedAddCommGroup Ebar] [InnerProductSpace ℝ Ebar]
    (X : PiLp 2 (fun _ : V ↦ Ebar)) (v : V) :
    consensusProj (V := V) (Ebar := Ebar) X v = (Fintype.card V : ℝ)⁻¹ • ∑ v', X v' :=
  consensusProj_def X v

/-- `consensusProj` preserves membership in `liftedConvexSet Xbar` when `Xbar` is convex. -/
theorem Convex.consensusProj_mem_liftedConvexSet [Fintype V] [Nonempty V]
    [NormedAddCommGroup Ebar] [InnerProductSpace ℝ Ebar] {Xbar : Set Ebar}
    (hXbar : Convex ℝ Xbar) {X : PiLp 2 (fun _ : V ↦ Ebar)}
    (hX : X ∈ liftedConvexSet (V := V) Xbar) :
    consensusProj X ∈ liftedConvexSet (V := V) Xbar := by
  intro v; rw [consensusProj_apply, Finset.smul_sum]
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_pos.ne'
  exact hXbar.sum_mem (fun _ _ ↦ inv_nonneg.2 (Nat.cast_nonneg _))
    (by simp [hcard]) (fun v' _ ↦ hX v')

/-- `consensusProj` is idempotent: `Π ∘L Π = Π`. -/
@[simp, grind =]
theorem consensusProj_idem [Fintype V] [Nonempty V] [NormedAddCommGroup Ebar]
    [InnerProductSpace ℝ Ebar] :
    (consensusProj (V := V) (Ebar := Ebar)) ∘L consensusProj = consensusProj := by
  ext X v
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_pos.ne'
  simp only [ContinuousLinearMap.comp_apply, consensusProj_apply, Finset.sum_const,
    Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

/-- `consensusProj` is self-adjoint on `PiLp 2 (fun _ : V ↦ Ebar)`. -/
@[simp, grind =]
theorem consensusProj_adjoint [Fintype V] [NormedAddCommGroup Ebar]
    [InnerProductSpace ℝ Ebar] [CompleteSpace Ebar] :
    (consensusProj (V := V) (Ebar := Ebar)).adjoint = consensusProj := by
  refine ContinuousLinearMap.ext fun Y ↦ ext_inner_left ℝ fun X ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [PiLp.inner_apply, consensusProj_apply, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, inner_sum, sum_inner, ← Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Kernel characterization of `1 - consensusProj`: `(I - Π) X = 0` iff `X` is constant across
agents. -/
theorem sub_consensusProj_eq_zero_iff [Fintype V] [Nonempty V] [NormedAddCommGroup Ebar]
    [InnerProductSpace ℝ Ebar] (X : PiLp 2 (fun _ : V ↦ Ebar)) :
    (1 - consensusProj (V := V) (Ebar := Ebar)) X = 0 ↔ ∀ v v' : V, X v = X v' := by
  refine ⟨fun h v v' ↦ ?_, fun h ↦ ?_⟩
  · have hv : X v = consensusProj X v :=
      sub_eq_zero.1 (congrArg (fun Z : PiLp 2 (fun _ : V ↦ Ebar) ↦ Z v) h)
    have hv' : X v' = consensusProj X v' :=
      sub_eq_zero.1 (congrArg (fun Z : PiLp 2 (fun _ : V ↦ Ebar) ↦ Z v') h)
    rw [hv, hv', consensusProj_apply, consensusProj_apply]
  · ext v
    have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_pos.ne'
    simp only [sub_apply, one_apply_eq_self, PiLp.sub_apply,
      consensusProj_apply, PiLp.zero_apply]
    have h1 : ∀ v' ∈ (Finset.univ : Finset V), X v' = X v := fun v' _ ↦ h v' v
    have hsum : ∑ v' : V, X v' = (Fintype.card V : ℝ) • X v := by
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
    rw [hsum, smul_smul, inv_mul_cancel₀ hcard, one_smul, sub_self]

/-- **Assumption 4.1**: `K` has the consensus subspace as kernel. -/
def HasConsensusKernel [NormedAddCommGroup Ebar] [InnerProductSpace ℝ Ebar]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (K : PiLp 2 (fun _ : V ↦ Ebar) →L[ℝ] F) : Prop :=
  ∀ X : PiLp 2 (fun _ : V ↦ Ebar), K X = 0 ↔ ∀ v v' : V, X v = X v'

/-- Defining formula of `HasConsensusKernel`. -/
theorem hasConsensusKernel_def [NormedAddCommGroup Ebar] [InnerProductSpace ℝ Ebar]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (K : PiLp 2 (fun _ : V ↦ Ebar) →L[ℝ] F) :
    HasConsensusKernel K ↔ ∀ X, K X = 0 ↔ ∀ v v' : V, X v = X v' := Iff.rfl

/-- `1 - consensusProj` satisfies `HasConsensusKernel`. -/
theorem hasConsensusKernel_one_sub_consensusProj [Fintype V] [Nonempty V]
    [NormedAddCommGroup Ebar] [InnerProductSpace ℝ Ebar] :
    HasConsensusKernel (1 - consensusProj (V := V) (Ebar := Ebar)) :=
  sub_consensusProj_eq_zero_iff

/-- For any real Hilbert-space operator `A` with closed range and `A ∘L A.adjoint` having closed
range, `A.adjoint ∘L (A ∘L A.adjoint)† ∘L A` is the orthogonal projection onto `A.kerᗮ`. -/
theorem adjoint_comp_self_comp_adjoint_moorePenrose_comp_self
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (A : H₁ →L[ℝ] H₂) (hA : IsClosed (A.range : Set H₂))
    (hAA : IsClosed ((A ∘L A.adjoint).range : Set H₂)) :
    A.adjoint ∘L (A ∘L A.adjoint).moorePenrose hAA ∘L A = A.kerᗮ.starProjection := by
  have : CompleteSpace A.range := hA.completeSpace_coe
  have : CompleteSpace (A ∘L A.adjoint).range := hAA.completeSpace_coe
  have hker_eq : (A ∘L A.adjoint).ker = A.adjoint.ker := by
    ext y
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
    refine ⟨fun hy ↦ ?_, fun hy ↦ by rw [hy, map_zero]⟩
    have h0 : ⟪y, A (A.adjoint y)⟫_ℝ = 0 := by rw [hy, inner_zero_right]
    rw [← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq, sq_eq_zero_iff,
      norm_eq_zero] at h0
    exact h0
  have hrange_eq : (A ∘L A.adjoint).range = A.range := by
    rw [← hAA.submodule_topologicalClosure_eq, ← Submodule.orthogonal_orthogonal_eq_closure,
      ← hA.submodule_topologicalClosure_eq, ← Submodule.orthogonal_orthogonal_eq_closure]
    congr 1
    rw [ContinuousLinearMap.orthogonal_range, ContinuousLinearMap.orthogonal_range,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, hker_eq]
  refine ContinuousLinearMap.ext fun x ↦ ?_
  let y := A.adjoint ((A ∘L A.adjoint).moorePenrose hAA (A x))
  change y = A.kerᗮ.starProjection x
  have hAy : A y = A x := by
    have hmem : A x ∈ (A ∘L A.adjoint).range := hrange_eq.symm ▸ ⟨x, rfl⟩
    exact (A ∘L A.adjoint).apply_moorePenrose_of_mem_range hAA hmem
  symm; refine Submodule.eq_starProjection_of_mem_orthogonal (K := A.kerᗮ) ?_ ?_
  · rw [Submodule.mem_orthogonal']
    intro u hu; rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hu
    simp only [y, ContinuousLinearMap.adjoint_inner_left, hu, inner_zero_right]
  · exact Submodule.le_orthogonal_orthogonal _ (by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hAy, sub_self])

/-- **Moore–Penrose consensus identity (`main_v2.tex` line 793)**: for any `K` satisfying
Assumption 4.1 (`HasConsensusKernel K`), `K^* (K K^*)† K = I - Π`. -/
theorem HasConsensusKernel.adjoint_comp_moorePenrose_comp_self [Fintype V] [Nonempty V]
    [NormedAddCommGroup Ebar] [InnerProductSpace ℝ Ebar] [FiniteDimensional ℝ Ebar]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {K : PiLp 2 (fun _ : V ↦ Ebar) →L[ℝ] F} (hK : HasConsensusKernel K) :
    K.adjoint ∘L (K ∘L K.adjoint).moorePenrose (Submodule.isClosed_of_finiteDimensional _) ∘L K =
      1 - consensusProj (V := V) (Ebar := Ebar) := by
  rw [adjoint_comp_self_comp_adjoint_moorePenrose_comp_self K
    (Submodule.isClosed_of_finiteDimensional _) (Submodule.isClosed_of_finiteDimensional _)]
  have hker : K.ker = (1 - consensusProj (V := V) (Ebar := Ebar)).ker := by
    ext X; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hK X,
      sub_consensusProj_eq_zero_iff]
  have hproj_eq : K.kerᗮ.starProjection =
      (1 - consensusProj (V := V) (Ebar := Ebar)).kerᗮ.starProjection := by
    congr 1; exact congrArg Submodule.orthogonal hker
  rw [hproj_eq]
  refine ContinuousLinearMap.ext fun X ↦ Submodule.eq_starProjection_of_mem_orthogonal
    (K := (1 - consensusProj (V := V) (Ebar := Ebar)).kerᗮ) ?_ ?_
  · rw [Submodule.mem_orthogonal']; intro U hU
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hU
    rw [← ContinuousLinearMap.adjoint_inner_right, map_sub, ContinuousLinearMap.adjoint_one,
      consensusProj_adjoint, hU, inner_zero_right]
  · exact Submodule.le_orthogonal_orthogonal _ (by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, one_apply_eq_self, sub_apply,
        one_apply_eq_self, sub_sub_cancel]
      exact sub_eq_zero.2 (congrArg (· X) consensusProj_idem.symm))

/-- **`(ε, δ)`-approximate solution (`\eqref{eq:def_eps_delta}`)**: `X ∈ 𝒳`, `F X ≤ F Xstar + ε`,
and `pE ((1 - consensusProj) X) ≤ δ`. -/
def IsEpsDeltaSolution [Fintype V] [NormedAddCommGroup Ebar] [InnerProductSpace ℝ Ebar]
    (𝒳 : Set (PiLp 2 (fun _ : V ↦ Ebar)))
    (F : PiLp 2 (fun _ : V ↦ Ebar) → ℝ) (pE : Seminorm ℝ (PiLp 2 (fun _ : V ↦ Ebar)))
    (Xstar : PiLp 2 (fun _ : V ↦ Ebar)) (ε δ : ℝ) (X : PiLp 2 (fun _ : V ↦ Ebar)) : Prop :=
  X ∈ 𝒳 ∧ F X ≤ F Xstar + ε ∧ pE ((1 - consensusProj (V := V) (Ebar := Ebar)) X) ≤ δ

/-- Defining formula of `IsEpsDeltaSolution`. -/
theorem isEpsDeltaSolution_def [Fintype V] [NormedAddCommGroup Ebar] [InnerProductSpace ℝ Ebar]
    (𝒳 : Set (PiLp 2 (fun _ : V ↦ Ebar)))
    (F : PiLp 2 (fun _ : V ↦ Ebar) → ℝ) (pE : Seminorm ℝ (PiLp 2 (fun _ : V ↦ Ebar)))
    (Xstar : PiLp 2 (fun _ : V ↦ Ebar)) (ε δ : ℝ) (X : PiLp 2 (fun _ : V ↦ Ebar)) :
    IsEpsDeltaSolution 𝒳 F pE Xstar ε δ X ↔
      X ∈ 𝒳 ∧ F X ≤ F Xstar + ε ∧
        pE ((1 - consensusProj (V := V) (Ebar := Ebar)) X) ≤ δ := Iff.rfl
end LiftedSpace


/-! ### 2. Decentralized and hierarchical consensus realizations -/

section DecentralizedRealization
variable {V Ebar : Type*} [Fintype V] [NormedAddCommGroup Ebar] [InnerProductSpace ℝ Ebar]

/-- Decentralized block operator `(K_s X) = X s - ∑ v, W s v • X v` (`main_v2.tex` line 846). -/
def decentralizedBlockOp (W : V → V → ℝ) (s : V) : PiLp 2 (fun _ : V ↦ Ebar) →L[ℝ] Ebar :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : V ↦ Ebar) s -
    ∑ v : V, W s v • PiLp.proj (𝕜 := ℝ) 2 (fun _ : V ↦ Ebar) v

/-- Defining formula of `decentralizedBlockOp`. -/
theorem decentralizedBlockOp_def (W : V → V → ℝ) (s : V) (X : PiLp 2 (fun _ : V ↦ Ebar)) :
    decentralizedBlockOp (Ebar := Ebar) W s X = X s - ∑ v : V, W s v • X v := by
  simp [decentralizedBlockOp]

@[simp, grind =]
theorem decentralizedBlockOp_apply (W : V → V → ℝ) (s : V) (X : PiLp 2 (fun _ : V ↦ Ebar)) :
    decentralizedBlockOp (Ebar := Ebar) W s X = X s - ∑ v : V, W s v • X v :=
  decentralizedBlockOp_def W s X

/-- If `W` has row sums `1` and `ker(I - W) = span(1)`, then `blockDiagOp (decentralizedBlockOp W)`
satisfies Assumption 4.1 (`HasConsensusKernel`). -/
theorem hasConsensusKernel_blockDiagOp_decentralizedBlockOp {W : V → V → ℝ}
    (hrow : ∀ v : V, ∑ v' : V, W v v' = 1)
    (hker : ∀ x : V → ℝ, (∀ v : V, x v - ∑ v' : V, W v v' * x v' = 0) ↔ ∀ v v' : V, x v = x v') :
    HasConsensusKernel (blockDiagOp (decentralizedBlockOp (Ebar := Ebar) W)) := by
  intro X; refine ⟨fun h v v' ↦ ?_, fun h ↦ ?_⟩
  · refine ext_inner_left ℝ fun y ↦ ?_
    refine (hker fun u ↦ ⟪y, X u⟫_ℝ).1 (fun s ↦ ?_) v v'
    have hs := congrArg (fun Z : PiLp 2 (fun _ : V ↦ Ebar) ↦ ⟪y, Z s⟫_ℝ) h
    simp only [blockDiagOp_apply, decentralizedBlockOp_apply, PiLp.zero_apply, inner_zero_right,
      inner_sub_right, inner_sum, inner_smul_right] at hs
    exact hs
  · ext s; simp only [blockDiagOp_apply, decentralizedBlockOp_apply, PiLp.zero_apply]
    have hsum : ∑ v : V, W s v • X v = (∑ v : V, W s v) • X s := by
      have h1 : ∀ v ∈ (Finset.univ : Finset V), W s v • X v = W s v • X s := fun v _ ↦ by rw [h v s]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_smul]
    rw [hsum, hrow s, one_smul, sub_self]
end DecentralizedRealization

section HierarchicalRealization
variable {S V Ebar : Type*} [Fintype V] [NormedAddCommGroup Ebar] [InnerProductSpace ℝ Ebar]

/-- Finite rooted communication tree with internal dual nodes `S`, leaf primal nodes `V`, child
relation `child`, and descendant leaf sets `desc` (`main_v2.tex` line 852). -/
def IsHierarchicalTree [DecidableEq V] (child : S → Finset (S ⊕ V))
    (desc : S ⊕ V → Finset V) : Prop :=
  (∀ v : V, desc (Sum.inr v) = {v}) ∧
  (∀ s : S, (desc (Sum.inl s)).Nonempty) ∧
  (∀ s : S, (child s).Nonempty) ∧
  (∀ s : S, desc (Sum.inl s) = (child s).biUnion desc) ∧
  (∀ s : S, ∀ i ∈ child s, ∀ j ∈ child s, i ≠ j → Disjoint (desc i) (desc j)) ∧
  (∃ r : S, desc (Sum.inl r) = Finset.univ) ∧
  (∀ s s' : S, s ≠ s' →
    Disjoint (desc (Sum.inl s)) (desc (Sum.inl s')) ∨
    (∃ j ∈ child s', desc (Sum.inl s) ⊆ desc j) ∨
    (∃ j ∈ child s, desc (Sum.inl s') ⊆ desc j)) ∧
  (∃ height : S ⊕ V → ℕ, ∀ s : S, ∀ i ∈ child s, height i < height (Sum.inl s))

/-- Defining formula of `IsHierarchicalTree`. -/
theorem isHierarchicalTree_def [DecidableEq V] (child : S → Finset (S ⊕ V))
    (desc : S ⊕ V → Finset V) :
    IsHierarchicalTree child desc ↔
      (∀ v : V, desc (Sum.inr v) = {v}) ∧
      (∀ s : S, (desc (Sum.inl s)).Nonempty) ∧
      (∀ s : S, (child s).Nonempty) ∧
      (∀ s : S, desc (Sum.inl s) = (child s).biUnion desc) ∧
      (∀ s : S, ∀ i ∈ child s, ∀ j ∈ child s, i ≠ j → Disjoint (desc i) (desc j)) ∧
      (∃ r : S, desc (Sum.inl r) = Finset.univ) ∧
      (∀ s s' : S, s ≠ s' →
        Disjoint (desc (Sum.inl s)) (desc (Sum.inl s')) ∨
        (∃ j ∈ child s', desc (Sum.inl s) ⊆ desc j) ∨
        (∃ j ∈ child s, desc (Sum.inl s') ⊆ desc j)) ∧
      (∃ height : S ⊕ V → ℕ, ∀ s : S, ∀ i ∈ child s, height i < height (Sum.inl s)) := Iff.rfl

/-- Concrete non-degenerate 2-level binary hierarchical tree witness (`V = Fin 4` primal agents,
`S = Fin 3` dual agents: root `2` with children `{inl 0, inl 1}`, node `0` with `{inr 0, inr 1}`,
and node `1` with `{inr 2, inr 3}`, matching Figure 2 right). -/
theorem exists_isHierarchicalTree_binary :
    ∃ (child : Fin 3 → Finset (Fin 3 ⊕ Fin 4)) (desc : Fin 3 ⊕ Fin 4 → Finset (Fin 4)),
      IsHierarchicalTree child desc ∧
        (∀ s : Fin 3, 2 ≤ (child s).card) ∧
        (∃ s s' : Fin 3, s ≠ s' ∧ ∃ j ∈ child s', desc (Sum.inl s) ⊆ desc j) := by
  let child : Fin 3 → Finset (Fin 3 ⊕ Fin 4) := fun s ↦
    if s = 0 then {Sum.inr 0, Sum.inr 1}
    else if s = 1 then {Sum.inr 2, Sum.inr 3}
    else {Sum.inl 0, Sum.inl 1}
  let desc : Fin 3 ⊕ Fin 4 → Finset (Fin 4) := fun u ↦
    match u with
    | Sum.inr v => {v}
    | Sum.inl s =>
      if s = 0 then {0, 1}
      else if s = 1 then {2, 3}
      else {0, 1, 2, 3}
  let height : Fin 3 ⊕ Fin 4 → ℕ := fun u ↦
    match u with
    | Sum.inr _ => 0
    | Sum.inl s => if s = 2 then 2 else 1
  have hdisj_child : ∀ s : Fin 3, ∀ i ∈ child s, ∀ j ∈ child s, i ≠ j →
      Disjoint (desc i) (desc j) := by
    have h : ∀ s : Fin 3, ∀ i ∈ child s, ∀ j ∈ child s, i ≠ j →
        desc i ∩ desc j = ∅ := by decide
    exact fun s i hi j hj hij ↦ Finset.disjoint_iff_inter_eq_empty.2 (h s i hi j hj hij)
  have hdesc_ne : ∀ s : Fin 3, (desc (Sum.inl s)).Nonempty := fun s ↦ by
    fin_cases s
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨0, by decide⟩
  have hchild_ne : ∀ s : Fin 3, (child s).Nonempty := fun s ↦ by
    fin_cases s
    · exact ⟨Sum.inr 0, by decide⟩
    · exact ⟨Sum.inr 2, by decide⟩
    · exact ⟨Sum.inl 0, by decide⟩
  have htree_rel : ∀ s s' : Fin 3, s ≠ s' →
      Disjoint (desc (Sum.inl s)) (desc (Sum.inl s')) ∨
      (∃ j ∈ child s', desc (Sum.inl s) ⊆ desc j) ∨
      (∃ j ∈ child s, desc (Sum.inl s') ⊆ desc j) := fun s s' hne ↦ by
    fin_cases s <;> fin_cases s'
    · exact absurd rfl hne
    · exact Or.inl (Finset.disjoint_iff_inter_eq_empty.2 (by decide))
    · exact Or.inr (Or.inl ⟨Sum.inl 0, by decide, Finset.Subset.rfl⟩)
    · exact Or.inl (Finset.disjoint_iff_inter_eq_empty.2 (by decide))
    · exact absurd rfl hne
    · exact Or.inr (Or.inl ⟨Sum.inl 1, by decide, Finset.Subset.rfl⟩)
    · exact Or.inr (Or.inr ⟨Sum.inl 0, by decide, Finset.Subset.rfl⟩)
    · exact Or.inr (Or.inr ⟨Sum.inl 1, by decide, Finset.Subset.rfl⟩)
    · exact absurd rfl hne
  refine ⟨child, desc, ⟨fun _ ↦ rfl, hdesc_ne, hchild_ne, by decide, hdisj_child,
    ⟨2, by decide⟩, htree_rel, ⟨height, by decide⟩⟩,
    by decide, ⟨0, 2, by decide, Sum.inl 0, by decide, Finset.Subset.rfl⟩⟩

private lemma IsHierarchicalTree.desc_nonempty [DecidableEq V] {child : S → Finset (S ⊕ V)}
    {desc : S ⊕ V → Finset V} (ht : IsHierarchicalTree child desc) (u : S ⊕ V) :
    (desc u).Nonempty := by
  cases u with
  | inl s => exact ht.2.1 s
  | inr v => rw [ht.1 v]; exact Finset.singleton_nonempty v

private lemma IsHierarchicalTree.card_desc_pos [DecidableEq V] {child : S → Finset (S ⊕ V)}
    {desc : S ⊕ V → Finset V} (ht : IsHierarchicalTree child desc) (u : S ⊕ V) :
    0 < (desc u).card := (ht.desc_nonempty u).card_pos

private lemma IsHierarchicalTree.card_desc_inl_eq_sum [DecidableEq V] {child : S → Finset (S ⊕ V)}
    {desc : S ⊕ V → Finset V} (ht : IsHierarchicalTree child desc) (s : S) :
    ((desc (Sum.inl s)).card : ℝ) = ∑ i : child s, ((desc i.1).card : ℝ) := by
  have hcard : (desc (Sum.inl s)).card = ∑ i ∈ child s, (desc i).card := by
    rw [ht.2.2.2.1 s]; exact Finset.card_biUnion (ht.2.2.2.2.1 s)
  rw [hcard, Nat.cast_sum, ← Finset.sum_coe_sort (s := child s) (f := fun i ↦ ((desc i).card : ℝ))]

/-- Subtree mean `x̄_u = |Descendant(u)|⁻¹ ∑_{v ∈ Descendant(u)} x_v` (`main_v2.tex` line 854). -/
def nodeMean (desc : S ⊕ V → Finset V) (u : S ⊕ V) (X : PiLp 2 (fun _ : V ↦ Ebar)) : Ebar :=
  ((desc u).card : ℝ)⁻¹ • ∑ v ∈ desc u, X v

omit [Fintype V] in
/-- Defining formula of `nodeMean`. -/
theorem nodeMean_def (desc : S ⊕ V → Finset V) (u : S ⊕ V) (X : PiLp 2 (fun _ : V ↦ Ebar)) :
    nodeMean desc u X = ((desc u).card : ℝ)⁻¹ • ∑ v ∈ desc u, X v := by
  simp [nodeMean]

omit [Fintype V] in
@[simp, grind =]
theorem nodeMean_apply (desc : S ⊕ V → Finset V) (u : S ⊕ V) (X : PiLp 2 (fun _ : V ↦ Ebar)) :
    nodeMean desc u X = ((desc u).card : ℝ)⁻¹ • ∑ v ∈ desc u, X v :=
  nodeMean_def desc u X

/-- Hierarchical block consensus operator `(K_s X)_i = x̄_i - x̄_s` (`\eqref{eq:def_K}`). -/
def hierBlockOp (child : S → Finset (S ⊕ V)) (desc : S ⊕ V → Finset V) (s : S) :
    PiLp 2 (fun _ : V ↦ Ebar) →L[ℝ] PiLp 2 (fun _ : child s ↦ Ebar) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : child s ↦ Ebar)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : child s ↦
      ((desc i.1).card : ℝ)⁻¹ • ∑ v ∈ desc i.1, PiLp.proj (𝕜 := ℝ) 2 (fun _ : V ↦ Ebar) v -
      ((desc (Sum.inl s)).card : ℝ)⁻¹ •
        ∑ v ∈ desc (Sum.inl s), PiLp.proj (𝕜 := ℝ) 2 (fun _ : V ↦ Ebar) v)

omit [Fintype V] in
/-- Defining formula of `hierBlockOp`. -/
theorem hierBlockOp_def (child : S → Finset (S ⊕ V)) (desc : S ⊕ V → Finset V) (s : S)
    (X : PiLp 2 (fun _ : V ↦ Ebar)) (i : child s) :
    hierBlockOp (Ebar := Ebar) child desc s X i =
      nodeMean desc i.1 X - nodeMean desc (Sum.inl s) X := by
  simp [hierBlockOp, nodeMean]

omit [Fintype V] in
@[simp, grind =]
theorem hierBlockOp_apply (child : S → Finset (S ⊕ V)) (desc : S ⊕ V → Finset V) (s : S)
    (X : PiLp 2 (fun _ : V ↦ Ebar)) (i : child s) :
    hierBlockOp (Ebar := Ebar) child desc s X i =
      nodeMean desc i.1 X - nodeMean desc (Sum.inl s) X :=
  hierBlockOp_def child desc s X i

/-- Weighted child sum `∑ i : child s, |Descendant(i)| • (K_s X)_i = 0`. -/
theorem weighted_sum_hierBlockOp_eq_zero [DecidableEq V] {child : S → Finset (S ⊕ V)}
    {desc : S ⊕ V → Finset V} (ht : IsHierarchicalTree child desc) (s : S)
    (X : PiLp 2 (fun _ : V ↦ Ebar)) :
    ∑ i : child s, ((desc i.1).card : ℝ) • hierBlockOp child desc s X i = 0 := by
  have hsum : ∑ i : child s, ((desc i.1).card : ℝ) • nodeMean desc i.1 X =
      ∑ v ∈ desc (Sum.inl s), X v := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (child s)),
        ((desc i.1).card : ℝ) • nodeMean desc i.1 X = ∑ v ∈ desc i.1, X v := fun i _ ↦ by
      have hne : ((desc i.1).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ht.card_desc_pos i.1).ne'
      rw [nodeMean_apply, smul_smul, mul_inv_cancel₀ hne, one_smul]
    rw [Finset.sum_congr rfl hterm,
      Finset.sum_coe_sort (s := child s) (f := fun i ↦ ∑ v ∈ desc i, X v),
      ht.2.2.2.1 s, Finset.sum_biUnion (ht.2.2.2.2.1 s)]
  have hne_s : ((desc (Sum.inl s)).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (ht.card_desc_pos (Sum.inl s)).ne'
  simp_rw [hierBlockOp_apply, smul_sub, Finset.sum_sub_distrib, hsum, ← Finset.sum_smul,
    ← ht.card_desc_inl_eq_sum s, nodeMean_apply, smul_smul, mul_inv_cancel₀ hne_s, one_smul,
    sub_self]

/-- On any finite rooted tree, `blockDiagOp (hierBlockOp child desc)` satisfies Assumption 4.1
(`HasConsensusKernel`). -/
theorem hasConsensusKernel_blockDiagOp_hierBlockOp [Fintype S] [Nonempty V] [DecidableEq V]
    {child : S → Finset (S ⊕ V)} {desc : S ⊕ V → Finset V} (ht : IsHierarchicalTree child desc) :
    HasConsensusKernel (blockDiagOp (hierBlockOp (Ebar := Ebar) child desc)) := by
  intro X; refine ⟨fun h v v' ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨height, hheight⟩ := ht.2.2.2.2.2.2.2
    have hmean : ∀ n : ℕ, ∀ u : S ⊕ V, height u = n → ∀ w ∈ desc u, X w = nodeMean desc u X := by
      intro n; induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro u hu w hw
        cases u with
        | inr z =>
          rw [ht.1 z, Finset.mem_singleton] at hw
          simp [hw, nodeMean_apply, ht.1 z]
        | inl s =>
          rw [ht.2.2.2.1 s, Finset.mem_biUnion] at hw
          obtain ⟨i, hi, hwi⟩ := hw
          have hhi : height i < n := hu ▸ hheight s i hi
          have hKi : hierBlockOp child desc s X ⟨i, hi⟩ = 0 := by
            have hs := congrArg (fun Z : PiLp 2 (fun s ↦ PiLp 2 (fun _ : child s ↦ Ebar)) ↦
              Z s ⟨i, hi⟩) h
            simpa using hs
          rw [hierBlockOp_apply, sub_eq_zero] at hKi
          exact (ih (height i) hhi i rfl w hwi).trans hKi
    obtain ⟨r, hr⟩ := ht.2.2.2.2.2.1
    exact (hmean _ (Sum.inl r) rfl v (hr ▸ Finset.mem_univ v)).trans
      (hmean _ (Sum.inl r) rfl v' (hr ▸ Finset.mem_univ v')).symm
  · ext s i
    simp only [blockDiagOp_apply, hierBlockOp_apply, PiLp.zero_apply, sub_eq_zero]
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hconst : ∀ u : S ⊕ V, nodeMean desc u X = X v₀ := fun u ↦ by
      have hne : ((desc u).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ht.card_desc_pos u).ne'
      have h1 : ∀ v ∈ desc u, X v = X v₀ := fun v _ ↦ h v v₀
      have hsum : ∑ v ∈ desc u, X v = ((desc u).card : ℝ) • X v₀ := by
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.cast_smul_eq_nsmul]
      rw [nodeMean_apply, hsum, smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [hconst i.1, hconst (Sum.inl s)]

private def hierCoeff [DecidableEq V] (desc : S ⊕ V → Finset V) (s : S) (i : S ⊕ V)
    (v : V) : ℝ :=
  (if v ∈ desc i then ((desc i).card : ℝ)⁻¹ else 0) -
    (if v ∈ desc (Sum.inl s) then ((desc (Sum.inl s)).card : ℝ)⁻¹ else 0)

private lemma hierBlockOp_eq_sum_hierCoeff [DecidableEq V] {child : S → Finset (S ⊕ V)}
    {desc : S ⊕ V → Finset V} (s : S) (X : PiLp 2 (fun _ : V ↦ Ebar)) (i : child s) :
    hierBlockOp child desc s X i = ∑ v : V, hierCoeff desc s i.1 v • X v := by
  have hs : ∀ u : S ⊕ V,
      ∑ v : V, (if v ∈ desc u then ((desc u).card : ℝ)⁻¹ else 0) • X v = nodeMean desc u X :=
    fun u ↦ by
      simp_rw [ite_smul, zero_smul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter, ← Finset.smul_sum, nodeMean_apply]
  simp_rw [hierBlockOp_apply, hierCoeff, sub_smul, Finset.sum_sub_distrib, hs]

/-- Explicit coordinate formula for the adjoint `(hierBlockOp child desc s).adjoint`. -/
theorem hierBlockOp_adjoint_apply [CompleteSpace Ebar] [DecidableEq V]
    (child : S → Finset (S ⊕ V)) (desc : S ⊕ V → Finset V) (s : S)
    (Y : PiLp 2 (fun _ : child s ↦ Ebar)) (v : V) :
    (hierBlockOp (Ebar := Ebar) child desc s).adjoint Y v =
      ∑ i : child s,
        ((if v ∈ desc i.1 then ((desc i.1).card : ℝ)⁻¹ else 0) -
          (if v ∈ desc (Sum.inl s) then ((desc (Sum.inl s)).card : ℝ)⁻¹ else 0)) • Y i := by
  have hinner : ∀ X : PiLp 2 (fun _ : V ↦ Ebar),
      ⟪X, (hierBlockOp (Ebar := Ebar) child desc s).adjoint Y⟫_ℝ =
        ⟪X, (WithLp.equiv 2 (∀ _ : V, Ebar)).symm
          (fun w ↦ ∑ i : child s, hierCoeff desc s i.1 w • Y i)⟫_ℝ := fun X ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
    simp_rw [hierBlockOp_eq_sum_hierCoeff s X, sum_inner, inner_smul_left, RCLike.conj_to_real]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp [inner_sum, inner_smul_right]
  have hres := congrArg (fun Z : PiLp 2 (fun _ : V ↦ Ebar) ↦ Z v) (ext_inner_left ℝ hinner)
  simpa only [hierCoeff, WithLp.equiv_symm_apply] using hres

private lemma sum_hierCoeff_eq_zero [DecidableEq V] {child : S → Finset (S ⊕ V)}
    {desc : S ⊕ V → Finset V} (ht : IsHierarchicalTree child desc) (s : S) (i : child s) :
    ∑ v ∈ desc (Sum.inl s), hierCoeff desc s i.1 v = 0 := by
  have hsub : desc i.1 ⊆ desc (Sum.inl s) := by
    rw [ht.2.2.2.1 s]; exact Finset.subset_biUnion_of_mem desc i.2
  have hne_i : ((desc i.1).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ht.card_desc_pos i.1).ne'
  have hne_s : ((desc (Sum.inl s)).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (ht.card_desc_pos (Sum.inl s)).ne'
  have h1 : ∑ v ∈ desc (Sum.inl s), (if v ∈ desc i.1 then ((desc i.1).card : ℝ)⁻¹ else 0) = 1 := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub, Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ hne_i]
  have h2 : ∑ _v ∈ desc (Sum.inl s), ((desc (Sum.inl s)).card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hne_s]
  have hterm : ∀ v ∈ desc (Sum.inl s),
      hierCoeff desc s i.1 v =
        (if v ∈ desc i.1 then ((desc i.1).card : ℝ)⁻¹ else 0) -
          ((desc (Sum.inl s)).card : ℝ)⁻¹ := fun v hv ↦ by simp [hierCoeff, hv]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, h1, h2, sub_self]

/-- **Lemma 4.1 (`\label{lm:K_prop}`, part 1)**: distinct internal nodes in a hierarchical tree
have orthogonal block operators: `K_s K_{s'}^* = 0` for `s ≠ s'`. -/
theorem hierBlockOp_comp_adjoint_eq_zero [CompleteSpace Ebar] [DecidableEq V]
    {child : S → Finset (S ⊕ V)} {desc : S ⊕ V → Finset V}
    (ht : IsHierarchicalTree child desc) {s s' : S} (hne : s ≠ s') :
    hierBlockOp (Ebar := Ebar) child desc s ∘L
      (hierBlockOp (Ebar := Ebar) child desc s').adjoint = 0 := by
  classical
  have hadj : ∀ (u : S) (Z : PiLp 2 (fun _ : child u ↦ Ebar)) (v : V),
      (hierBlockOp (Ebar := Ebar) child desc u).adjoint Z v =
        ∑ j : child u, hierCoeff desc u j.1 v • Z j :=
    fun u Z v ↦ hierBlockOp_adjoint_apply child desc u Z v
  ext Y i
  simp only [ContinuousLinearMap.comp_apply, zero_apply, PiLp.zero_apply,
    hierBlockOp_eq_sum_hierCoeff s, hadj s', Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← Finset.sum_smul]
  suffices hzero : ∑ v : V, hierCoeff desc s i.1 v * hierCoeff desc s' j.1 v = 0 by
    rw [hzero, zero_smul]
  have hsub_i : desc i.1 ⊆ desc (Sum.inl s) := by
    rw [ht.2.2.2.1 s]; exact Finset.subset_biUnion_of_mem desc i.2
  have hsub_j : desc j.1 ⊆ desc (Sum.inl s') := by
    rw [ht.2.2.2.1 s']; exact Finset.subset_biUnion_of_mem desc j.2
  have hout : ∀ (u : S) (c : child u) (v : V), desc c.1 ⊆ desc (Sum.inl u) →
      v ∉ desc (Sum.inl u) → hierCoeff desc u c.1 v = 0 := fun u c v hsub hv ↦ by
    simp [hierCoeff, hv, show v ∉ desc c.1 from fun h ↦ hv (hsub h)]
  have hconst_child : ∀ (u : S) (c : child u) (k : S ⊕ V), k ∈ child u →
      ∀ v ∈ desc k, hierCoeff desc u c.1 v =
        (if c.1 = k then ((desc k).card : ℝ)⁻¹ else 0) - ((desc (Sum.inl u)).card : ℝ)⁻¹ :=
    fun u c k hk v hvk ↦ by
      have hvu : v ∈ desc (Sum.inl u) := by
        rw [ht.2.2.2.1 u]; exact Finset.mem_biUnion.2 ⟨k, hk, hvk⟩
      simp only [hierCoeff, hvu, ↓reduceIte, sub_left_inj]
      by_cases hck : c.1 = k
      · subst hck; simp [hvk]
      · have hvc : v ∉ desc c.1 :=
          Finset.disjoint_right.1 (ht.2.2.2.2.1 u c.1 c.2 k hk hck) hvk
        simp [hck, hvc]
  rcases ht.2.2.2.2.2.2.1 s s' hne with hdisj | ⟨k, hk, hsub⟩ | ⟨k, hk, hsub⟩
  · refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hv : v ∈ desc (Sum.inl s)
    · rw [hout s' j v hsub_j (Finset.disjoint_left.1 hdisj hv), mul_zero]
    · rw [hout s i v hsub_i hv, zero_mul]
  · calc ∑ v : V, hierCoeff desc s i.1 v * hierCoeff desc s' j.1 v =
          ∑ v ∈ desc (Sum.inl s), hierCoeff desc s i.1 v * hierCoeff desc s' j.1 v := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
            rw [hout s i v hsub_i hv, zero_mul]
      _ = (∑ v ∈ desc (Sum.inl s), hierCoeff desc s i.1 v) *
            ((if j.1 = k then ((desc k).card : ℝ)⁻¹ else 0) -
              ((desc (Sum.inl s')).card : ℝ)⁻¹) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun v hv ↦ by rw [hconst_child s' j k hk v (hsub hv)]
      _ = 0 := by rw [sum_hierCoeff_eq_zero ht s i, zero_mul]
  · calc ∑ v : V, hierCoeff desc s i.1 v * hierCoeff desc s' j.1 v =
          ∑ v ∈ desc (Sum.inl s'), hierCoeff desc s i.1 v * hierCoeff desc s' j.1 v := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
            rw [hout s' j v hsub_j hv, mul_zero]
      _ = ((if i.1 = k then ((desc k).card : ℝ)⁻¹ else 0) -
            ((desc (Sum.inl s)).card : ℝ)⁻¹) *
            ∑ v ∈ desc (Sum.inl s'), hierCoeff desc s' j.1 v := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun v hv ↦ by rw [hconst_child s i k hk v (hsub hv)]
      _ = 0 := by rw [sum_hierCoeff_eq_zero ht s' j, mul_zero]

/-- Explicit formula `(K_s K_s^*) Y i = |Descendant(i)|⁻¹ • Y i - |Descendant(s)|⁻¹ • ∑ j, Y j`
(`\eqref{eq:K_prod}`, first equation). -/
theorem hierBlockOp_comp_adjoint_apply [CompleteSpace Ebar] [DecidableEq V]
    {child : S → Finset (S ⊕ V)} {desc : S ⊕ V → Finset V}
    (ht : IsHierarchicalTree child desc) (s : S)
    (Y : PiLp 2 (fun _ : child s ↦ Ebar)) (i : child s) :
    (hierBlockOp (Ebar := Ebar) child desc s ∘L
      (hierBlockOp (Ebar := Ebar) child desc s).adjoint) Y i =
      ((desc i.1).card : ℝ)⁻¹ • Y i -
        ((desc (Sum.inl s)).card : ℝ)⁻¹ • ∑ j : child s, Y j := by
  classical
  have hadj : ∀ (Z : PiLp 2 (fun _ : child s ↦ Ebar)) (v : V),
      (hierBlockOp (Ebar := Ebar) child desc s).adjoint Z v =
        ∑ j : child s, hierCoeff desc s j.1 v • Z j :=
    fun Z v ↦ hierBlockOp_adjoint_apply child desc s Z v
  have hsub_i : desc i.1 ⊆ desc (Sum.inl s) := by
    rw [ht.2.2.2.1 s]; exact Finset.subset_biUnion_of_mem desc i.2
  have hne_i : ((desc i.1).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ht.card_desc_pos i.1).ne'
  have hne_s : ((desc (Sum.inl s)).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (ht.card_desc_pos (Sum.inl s)).ne'
  simp only [ContinuousLinearMap.comp_apply, hierBlockOp_eq_sum_hierCoeff s, hadj,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]; simp_rw [← Finset.sum_smul]
  have hterm : ∀ j ∈ (Finset.univ : Finset (child s)),
      (∑ v : V, hierCoeff desc s i.1 v * hierCoeff desc s j.1 v) • Y j =
        (if i = j then ((desc i.1).card : ℝ)⁻¹ else 0) • Y j -
          ((desc (Sum.inl s)).card : ℝ)⁻¹ • Y j := by
    intro j _
    have hsub_j : desc j.1 ⊆ desc (Sum.inl s) := by
      rw [ht.2.2.2.1 s]; exact Finset.subset_biUnion_of_mem desc j.2
    have hne_j : ((desc j.1).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ht.card_desc_pos j.1).ne'
    have hsum_v : ∑ v : V, hierCoeff desc s i.1 v * hierCoeff desc s j.1 v =
        (if i = j then ((desc i.1).card : ℝ)⁻¹ else 0) -
          ((desc (Sum.inl s)).card : ℝ)⁻¹ := by
      have hout : ∑ v : V, hierCoeff desc s i.1 v * hierCoeff desc s j.1 v =
          ∑ v ∈ desc (Sum.inl s), hierCoeff desc s i.1 v * hierCoeff desc s j.1 v := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
        simp [hierCoeff, hv, show v ∉ desc i.1 from fun h ↦ hv (hsub_i h)]
      rw [hout]
      have hexp : ∀ v ∈ desc (Sum.inl s), hierCoeff desc s i.1 v * hierCoeff desc s j.1 v =
          (if v ∈ desc i.1 then ((desc i.1).card : ℝ)⁻¹ else 0) *
            (if v ∈ desc j.1 then ((desc j.1).card : ℝ)⁻¹ else 0) -
          (if v ∈ desc i.1 then ((desc i.1).card : ℝ)⁻¹ else 0) *
            ((desc (Sum.inl s)).card : ℝ)⁻¹ -
          ((desc (Sum.inl s)).card : ℝ)⁻¹ *
            (if v ∈ desc j.1 then ((desc j.1).card : ℝ)⁻¹ else 0) +
          ((desc (Sum.inl s)).card : ℝ)⁻¹ * ((desc (Sum.inl s)).card : ℝ)⁻¹ := fun v hv ↦ by
        simp only [hierCoeff, hv, ↓reduceIte]; ring_nf
      simp_rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h1 : ∑ v ∈ desc (Sum.inl s),
          (if v ∈ desc i.1 then ((desc i.1).card : ℝ)⁻¹ else 0) *
            (if v ∈ desc j.1 then ((desc j.1).card : ℝ)⁻¹ else 0) =
          if i = j then ((desc i.1).card : ℝ)⁻¹ else 0 := by
        split_ifs with hij
        · subst hij
          have hsq : ∀ v ∈ desc (Sum.inl s),
              (if v ∈ desc i.1 then ((desc i.1).card : ℝ)⁻¹ else 0) *
                (if v ∈ desc i.1 then ((desc i.1).card : ℝ)⁻¹ else 0) =
              if v ∈ desc i.1 then ((desc i.1).card : ℝ)⁻¹ * ((desc i.1).card : ℝ)⁻¹ else 0 :=
            fun v _ ↦ by split_ifs <;> ring
          rw [Finset.sum_congr rfl hsq, Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub_i,
            Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hne_i, one_mul]
        · refine Finset.sum_eq_zero fun v _ ↦ ?_
          split_ifs with hvi hvj
          · exact absurd (Finset.disjoint_left.1
              (ht.2.2.2.2.1 s i.1 i.2 j.1 j.2 (Subtype.coe_ne_coe.2 hij)) hvi hvj) False.elim
          · simp
          · simp
          · simp
      have h2 : ∑ v ∈ desc (Sum.inl s),
          (if v ∈ desc i.1 then ((desc i.1).card : ℝ)⁻¹ else 0) *
            ((desc (Sum.inl s)).card : ℝ)⁻¹ = ((desc (Sum.inl s)).card : ℝ)⁻¹ := by
        rw [← Finset.sum_mul, Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub_i,
          Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hne_i, one_mul]
      have h3 : ∑ v ∈ desc (Sum.inl s),
          ((desc (Sum.inl s)).card : ℝ)⁻¹ *
            (if v ∈ desc j.1 then ((desc j.1).card : ℝ)⁻¹ else 0) =
          ((desc (Sum.inl s)).card : ℝ)⁻¹ := by
        rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub_j,
          Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hne_j, mul_one]
      have h4 : ∑ _v ∈ desc (Sum.inl s),
          ((desc (Sum.inl s)).card : ℝ)⁻¹ * ((desc (Sum.inl s)).card : ℝ)⁻¹ =
          ((desc (Sum.inl s)).card : ℝ)⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hne_s, one_mul]
      rw [h1, h2, h3, h4]; ring
    rw [hsum_v, sub_smul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.smul_sum]
  have hdiag : ∑ j : child s, (if i = j then ((desc i.1).card : ℝ)⁻¹ else 0) • Y j =
      ((desc i.1).card : ℝ)⁻¹ • Y i := by
    have hite : ∀ j ∈ (Finset.univ : Finset (child s)),
        (if i = j then ((desc i.1).card : ℝ)⁻¹ else 0) • Y j =
          if j = i then ((desc i.1).card : ℝ)⁻¹ • Y i else 0 := fun j _ ↦ by
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]
    rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' Finset.univ i]; simp
  rw [hdiag]

/-- Explicit Moore–Penrose candidate `D - v v^T D - D v v^T + (v^T D v) v v^T` for `K_s K_s^*`
(`\eqref{eq:K_prod}`, second equation). -/
def hierPseudoInvOp (child : S → Finset (S ⊕ V)) (desc : S ⊕ V → Finset V) (s : S) :
    PiLp 2 (fun _ : child s ↦ Ebar) →L[ℝ] PiLp 2 (fun _ : child s ↦ Ebar) :=
  let S₂ : ℝ := ∑ j : child s, ((desc j.1).card : ℝ) ^ 2
  let S₃ : ℝ := ∑ j : child s, ((desc j.1).card : ℝ) ^ 3
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : child s ↦ Ebar)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : child s ↦
      ((desc i.1).card : ℝ) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : child s ↦ Ebar) i -
      (S₂⁻¹ * ((desc i.1).card : ℝ)) •
        ∑ j : child s, ((desc j.1).card : ℝ) ^ 2 •
          PiLp.proj (𝕜 := ℝ) 2 (fun _ : child s ↦ Ebar) j -
      (S₂⁻¹ * ((desc i.1).card : ℝ) ^ 2) •
        ∑ j : child s, ((desc j.1).card : ℝ) •
          PiLp.proj (𝕜 := ℝ) 2 (fun _ : child s ↦ Ebar) j +
      (S₃ * (S₂ ^ 2)⁻¹ * ((desc i.1).card : ℝ)) •
        ∑ j : child s, ((desc j.1).card : ℝ) •
          PiLp.proj (𝕜 := ℝ) 2 (fun _ : child s ↦ Ebar) j)

omit [Fintype V] in
/-- Defining formula of `hierPseudoInvOp`. -/
theorem hierPseudoInvOp_def (child : S → Finset (S ⊕ V)) (desc : S ⊕ V → Finset V) (s : S)
    (Z : PiLp 2 (fun _ : child s ↦ Ebar)) (i : child s) :
    hierPseudoInvOp (Ebar := Ebar) child desc s Z i =
      ((desc i.1).card : ℝ) • Z i -
        ((∑ j : child s, ((desc j.1).card : ℝ) ^ 2)⁻¹ * ((desc i.1).card : ℝ)) •
          ∑ j : child s, ((desc j.1).card : ℝ) ^ 2 • Z j -
        ((∑ j : child s, ((desc j.1).card : ℝ) ^ 2)⁻¹ * ((desc i.1).card : ℝ) ^ 2) •
          ∑ j : child s, ((desc j.1).card : ℝ) • Z j +
        ((∑ j : child s, ((desc j.1).card : ℝ) ^ 3) *
            ((∑ j : child s, ((desc j.1).card : ℝ) ^ 2) ^ 2)⁻¹ * ((desc i.1).card : ℝ)) •
          ∑ j : child s, ((desc j.1).card : ℝ) • Z j := by
  simp [hierPseudoInvOp, Finset.smul_sum]

omit [Fintype V] in
@[simp, grind =]
theorem hierPseudoInvOp_apply (child : S → Finset (S ⊕ V)) (desc : S ⊕ V → Finset V) (s : S)
    (Z : PiLp 2 (fun _ : child s ↦ Ebar)) (i : child s) :
    hierPseudoInvOp (Ebar := Ebar) child desc s Z i =
      ((desc i.1).card : ℝ) • Z i -
        ((∑ j : child s, ((desc j.1).card : ℝ) ^ 2)⁻¹ * ((desc i.1).card : ℝ)) •
          ∑ j : child s, ((desc j.1).card : ℝ) ^ 2 • Z j -
        ((∑ j : child s, ((desc j.1).card : ℝ) ^ 2)⁻¹ * ((desc i.1).card : ℝ) ^ 2) •
          ∑ j : child s, ((desc j.1).card : ℝ) • Z j +
        ((∑ j : child s, ((desc j.1).card : ℝ) ^ 3) *
            ((∑ j : child s, ((desc j.1).card : ℝ) ^ 2) ^ 2)⁻¹ * ((desc i.1).card : ℝ)) •
          ∑ j : child s, ((desc j.1).card : ℝ) • Z j :=
  hierPseudoInvOp_def child desc s Z i

/-- **Explicit Moore–Penrose pseudoinverse of `K_s K_s^*` (`\eqref{eq:K_prod}`)**: proved by
verifying the 4 Penrose equations directly and invoking
`ContinuousLinearMap.eq_moorePenrose_iff_isMoorePenroseInverse`. -/
theorem hierBlockOp_comp_adjoint_moorePenrose [FiniteDimensional ℝ Ebar] [DecidableEq V]
    {child : S → Finset (S ⊕ V)} {desc : S ⊕ V → Finset V}
    (ht : IsHierarchicalTree child desc) (s : S) :
    (hierBlockOp (Ebar := Ebar) child desc s ∘L
      (hierBlockOp (Ebar := Ebar) child desc s).adjoint).moorePenrose
      (Submodule.isClosed_of_finiteDimensional _) =
      hierPseudoInvOp (Ebar := Ebar) child desc s := by
  let A_s := hierBlockOp (Ebar := Ebar) child desc s ∘L
    (hierBlockOp (Ebar := Ebar) child desc s).adjoint
  let B_s := hierPseudoInvOp (Ebar := Ebar) child desc s
  let d : child s → ℝ := fun i ↦ ((desc i.1).card : ℝ)
  let N_s : ℝ := ((desc (Sum.inl s)).card : ℝ)
  let S₂ : ℝ := ∑ j : child s, d j ^ 2
  let S₃ : ℝ := ∑ j : child s, d j ^ 3
  have hd_pos : ∀ i : child s, 0 < d i := fun i ↦ Nat.cast_pos.2 (ht.card_desc_pos i.1)
  have hN_ne : N_s ≠ 0 := Nat.cast_ne_zero.2 (ht.card_desc_pos (Sum.inl s)).ne'
  have hN_sum : ∑ i : child s, d i = N_s := (ht.card_desc_inl_eq_sum s).symm
  have hS₂_pos : 0 < S₂ := by
    obtain ⟨i₀⟩ := (ht.2.2.1 s).coe_sort
    exact lt_of_lt_of_le (sq_pos_of_pos (hd_pos i₀))
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (d j)) (Finset.mem_univ i₀))
  have hS₂_ne : S₂ ≠ 0 := hS₂_pos.ne'
  have hAB_apply : ∀ Z : PiLp 2 (fun _ : child s ↦ Ebar), ∀ i : child s,
      (A_s (B_s Z)) i = Z i - (S₂⁻¹ * d i) • ∑ j : child s, d j • Z j := by
    intro Z i
    have hsumB : ∑ k : child s, (B_s Z) k =
        -(S₂⁻¹ * N_s) • ∑ j : child s, d j ^ 2 • Z j +
          (S₃ * (S₂ ^ 2)⁻¹ * N_s) • ∑ j : child s, d j • Z j := by
      simp only [B_s, hierPseudoInvOp_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_smul]
      change (∑ k, d k • Z k) - (∑ k, S₂⁻¹ * d k) • (∑ j, d j ^ 2 • Z j) -
        (∑ k, S₂⁻¹ * d k ^ 2) • (∑ j, d j • Z j) +
        (∑ k, S₃ * (S₂ ^ 2)⁻¹ * d k) • (∑ j, d j • Z j) = _
      have h1 : ∑ k : child s, S₂⁻¹ * d k = S₂⁻¹ * N_s := by rw [← Finset.mul_sum, hN_sum]
      have h2 : ∑ k : child s, S₂⁻¹ * d k ^ 2 = 1 := by
        rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hS₂_ne
      have h3 : ∑ k : child s, S₃ * (S₂ ^ 2)⁻¹ * d k = S₃ * (S₂ ^ 2)⁻¹ * N_s := by
        rw [← Finset.mul_sum, hN_sum]
      rw [h1, h2, h3, one_smul]; module
    have hdiB : (d i)⁻¹ • (B_s Z) i =
        Z i - S₂⁻¹ • ∑ j : child s, d j ^ 2 • Z j -
          (S₂⁻¹ * d i) • ∑ j : child s, d j • Z j +
          (S₃ * (S₂ ^ 2)⁻¹) • ∑ j : child s, d j • Z j := by
      have hdi_ne : d i ≠ 0 := (hd_pos i).ne'
      simp only [B_s, hierPseudoInvOp_apply, smul_add, smul_sub, smul_smul]
      change ((d i)⁻¹ * d i) • Z i - ((d i)⁻¹ * (S₂⁻¹ * d i)) • (∑ j, d j ^ 2 • Z j) -
        ((d i)⁻¹ * (S₂⁻¹ * d i ^ 2)) • (∑ j, d j • Z j) +
        ((d i)⁻¹ * (S₃ * (S₂ ^ 2)⁻¹ * d i)) • (∑ j, d j • Z j) = _
      rw [inv_mul_cancel₀ hdi_ne, one_smul,
        show (d i)⁻¹ * (S₂⁻¹ * d i) = S₂⁻¹ by field_simp,
        show (d i)⁻¹ * (S₂⁻¹ * d i ^ 2) = S₂⁻¹ * d i by field_simp,
        show (d i)⁻¹ * (S₃ * (S₂ ^ 2)⁻¹ * d i) = S₃ * (S₂ ^ 2)⁻¹ by field_simp]
    change (A_s (B_s Z)) i = _
    rw [hierBlockOp_comp_adjoint_apply ht s (B_s Z) i]
    change (d i)⁻¹ • (B_s Z) i - N_s⁻¹ • ∑ k : child s, (B_s Z) k = _
    rw [hdiB, hsumB, smul_add, smul_smul, smul_smul,
      show N_s⁻¹ * -(S₂⁻¹ * N_s) = -S₂⁻¹ by field_simp,
      show N_s⁻¹ * (S₃ * (S₂ ^ 2)⁻¹ * N_s) = S₃ * (S₂ ^ 2)⁻¹ by field_simp, neg_smul]; abel
  have hsumA1 : ∀ Z : PiLp 2 (fun _ : child s ↦ Ebar), ∑ k : child s, d k • (A_s Z) k = 0 := by
    intro Z
    have ht1 : ∀ k ∈ (Finset.univ : Finset (child s)),
        d k • (A_s Z) k = Z k - (d k * N_s⁻¹) • ∑ j : child s, Z j := fun k _ ↦ by
      rw [hierBlockOp_comp_adjoint_apply ht s Z k]
      change d k • ((d k)⁻¹ • Z k - N_s⁻¹ • ∑ j : child s, Z j) = _
      rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ (hd_pos k).ne', one_smul]
    rw [Finset.sum_congr rfl ht1, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.sum_mul,
      hN_sum, mul_inv_cancel₀ hN_ne, one_smul, sub_self]
  have hBA_apply : ∀ Z : PiLp 2 (fun _ : child s ↦ Ebar), ∀ i : child s,
      (B_s (A_s Z)) i = Z i - (S₂⁻¹ * d i) • ∑ j : child s, d j • Z j := by
    intro Z i
    have hsum2 : ∑ k : child s, d k ^ 2 • (A_s Z) k =
        (∑ k : child s, d k • Z k) - (S₂ * N_s⁻¹) • ∑ j : child s, Z j := by
      have ht2 : ∀ k ∈ (Finset.univ : Finset (child s)),
          d k ^ 2 • (A_s Z) k = d k • Z k - (d k ^ 2 * N_s⁻¹) • ∑ j : child s, Z j := fun k _ ↦ by
        rw [hierBlockOp_comp_adjoint_apply ht s Z k]
        change d k ^ 2 • ((d k)⁻¹ • Z k - N_s⁻¹ • ∑ j : child s, Z j) = _
        have hdk_ne : d k ≠ 0 := (hd_pos k).ne'
        rw [smul_sub, smul_smul, smul_smul, show d k ^ 2 * (d k)⁻¹ = d k by field_simp]
      rw [Finset.sum_congr rfl ht2, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.sum_mul]
    change (B_s (A_s Z)) i = _
    rw [hierPseudoInvOp_apply]
    change d i • (A_s Z) i - (S₂⁻¹ * d i) • ∑ k : child s, d k ^ 2 • (A_s Z) k -
        (S₂⁻¹ * d i ^ 2) • ∑ k : child s, d k • (A_s Z) k +
        (S₃ * (S₂ ^ 2)⁻¹ * d i) • ∑ k : child s, d k • (A_s Z) k = _
    rw [hsumA1 Z, hsum2, smul_zero, smul_zero, sub_zero, add_zero, smul_sub, smul_smul]
    have hdiA : d i • (A_s Z) i = Z i - (d i * N_s⁻¹) • ∑ j : child s, Z j := by
      rw [hierBlockOp_comp_adjoint_apply ht s Z i]
      change d i • ((d i)⁻¹ • Z i - N_s⁻¹ • ∑ j : child s, Z j) = _
      rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ (hd_pos i).ne', one_smul]
    rw [hdiA, show S₂⁻¹ * d i * (S₂ * N_s⁻¹) = d i * N_s⁻¹ by field_simp]; abel
  have hAB_eq_BA : A_s ∘L B_s = B_s ∘L A_s := by
    ext Z i; exact (hAB_apply Z i).trans (hBA_apply Z i).symm
  have hAB_symm : (A_s ∘L B_s : PiLp 2 (fun _ : child s ↦ Ebar) →ₗ[ℝ]
      PiLp 2 (fun _ : child s ↦ Ebar)).IsSymmetric := by
    intro Y Z
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, PiLp.inner_apply,
      hAB_apply, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, Finset.sum_sub_distrib, inner_sum, sum_inner, Finset.mul_sum]
    refine congrArg₂ (· - ·) rfl ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  symm
  refine (A_s.eq_moorePenrose_iff_isMoorePenroseInverse
    (Submodule.isClosed_of_finiteDimensional _) B_s).1 ?_
  refine
    { comp_comp_self := LinearMap.ext fun Z ↦ ?_
      comp_comp_self' := LinearMap.ext fun Z ↦ ?_
      isSymmetric_comp := hAB_symm
      isSymmetric_comp' := ?_ }
  · ext i; simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
    change (A_s (B_s (A_s Z))) i = (A_s Z) i
    rw [hAB_apply, hsumA1 Z, smul_zero, sub_zero]
  · ext i; simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
    change (B_s (A_s (B_s Z))) i = (B_s Z) i
    rw [hBA_apply]
    have hzero : ∑ j : child s, d j • (B_s Z) j = 0 := by
      simp only [B_s, hierPseudoInvOp_apply, smul_add, smul_sub, smul_smul,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_smul]
      change (∑ j, (d j * d j) • Z j) - (∑ j, d j * (S₂⁻¹ * d j)) • (∑ k, d k ^ 2 • Z k) -
        (∑ j, d j * (S₂⁻¹ * d j ^ 2)) • (∑ k, d k • Z k) +
        (∑ j, d j * (S₃ * (S₂ ^ 2)⁻¹ * d j)) • (∑ k, d k • Z k) = _
      have c1 : ∑ j : child s, d j * (S₂⁻¹ * d j) = 1 := by
        have : ∀ j ∈ (Finset.univ : Finset (child s)),
            d j * (S₂⁻¹ * d j) = S₂⁻¹ * d j ^ 2 := fun j _ ↦ by ring
        rw [Finset.sum_congr rfl this, ← Finset.mul_sum]; exact inv_mul_cancel₀ hS₂_ne
      have c2 : ∑ j : child s, d j * (S₂⁻¹ * d j ^ 2) = S₂⁻¹ * S₃ := by
        have : ∀ j ∈ (Finset.univ : Finset (child s)),
            d j * (S₂⁻¹ * d j ^ 2) = S₂⁻¹ * d j ^ 3 := fun j _ ↦ by ring
        rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
      have c3 : ∑ j : child s, d j * (S₃ * (S₂ ^ 2)⁻¹ * d j) = S₂⁻¹ * S₃ := by
        have : ∀ j ∈ (Finset.univ : Finset (child s)),
            d j * (S₃ * (S₂ ^ 2)⁻¹ * d j) = S₃ * (S₂ ^ 2)⁻¹ * d j ^ 2 := fun j _ ↦ by ring
        rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
        change S₃ * (S₂ ^ 2)⁻¹ * S₂ = S₂⁻¹ * S₃; field_simp
      rw [c1, c2, c3, one_smul]; simp only [sq]; module
    rw [hzero, smul_zero, sub_zero]
  · rw [show (B_s : PiLp 2 (fun _ : child s ↦ Ebar) →ₗ[ℝ] PiLp 2 (fun _ : child s ↦ Ebar)) ∘ₗ
        (A_s : PiLp 2 (fun _ : child s ↦ Ebar) →ₗ[ℝ] PiLp 2 (fun _ : child s ↦ Ebar)) =
        (A_s : PiLp 2 (fun _ : child s ↦ Ebar) →ₗ[ℝ] PiLp 2 (fun _ : child s ↦ Ebar)) ∘ₗ
        (B_s : PiLp 2 (fun _ : child s ↦ Ebar) →ₗ[ℝ] PiLp 2 (fun _ : child s ↦ Ebar)) from
        congrArg ContinuousLinearMap.toLinearMap hAB_eq_BA.symm]
    exact hAB_symm

/-- **Lemma 4.1 (`\label{lm:K_prop}`, part 2)**: for `P_s := K_s^* (K_s K_s^*)† K_s`,
`⟪Xhat, P_s Xtilde⟫_ℝ = ⟪P_s Xhat, P_s Xtilde⟫_ℝ` and both equal
`∑ i ∈ child(s), |Descendant(i)| ⟪(K_s Xhat)_i, (K_s Xtilde)_i⟫_ℝ`. -/
theorem hierBlockOp_proj_inner_eq [FiniteDimensional ℝ Ebar] [DecidableEq V]
    {child : S → Finset (S ⊕ V)} {desc : S ⊕ V → Finset V}
    (ht : IsHierarchicalTree child desc) (s : S)
    (Xhat Xtilde : PiLp 2 (fun _ : V ↦ Ebar)) :
    let K_s := hierBlockOp (Ebar := Ebar) child desc s
    let P_s := K_s.adjoint ∘L (K_s ∘L K_s.adjoint).moorePenrose
      (Submodule.isClosed_of_finiteDimensional _) ∘L K_s
    ⟪Xhat, P_s Xtilde⟫_ℝ = ⟪P_s Xhat, P_s Xtilde⟫_ℝ ∧
      ⟪Xhat, P_s Xtilde⟫_ℝ =
        ∑ i : child s, ((desc i.1).card : ℝ) * ⟪K_s Xhat i, K_s Xtilde i⟫_ℝ := by
  intro K_s P_s
  have hP_proj : P_s = K_s.kerᗮ.starProjection :=
    adjoint_comp_self_comp_adjoint_moorePenrose_comp_self K_s
      (Submodule.isClosed_of_finiteDimensional _) (Submodule.isClosed_of_finiteDimensional _)
  have h1 : ⟪Xhat, P_s Xtilde⟫_ℝ = ⟪P_s Xhat, P_s Xtilde⟫_ℝ := by
    rw [hP_proj]
    have hdiff : Xhat - K_s.kerᗮ.starProjection Xhat ∈ K_s.kerᗮᗮ :=
      K_s.kerᗮ.sub_starProjection_mem_orthogonal Xhat
    rw [Submodule.mem_orthogonal'] at hdiff
    have horth := hdiff (K_s.kerᗮ.starProjection Xtilde)
      (K_s.kerᗮ.starProjection_apply_mem Xtilde)
    rw [inner_sub_left] at horth; linarith
  have h2 : ⟪Xhat, P_s Xtilde⟫_ℝ =
      ∑ i : child s, ((desc i.1).card : ℝ) * ⟪K_s Xhat i, K_s Xtilde i⟫_ℝ := by
    have hadj : ⟪Xhat, P_s Xtilde⟫_ℝ =
        ⟪K_s Xhat, (K_s ∘L K_s.adjoint).moorePenrose (Submodule.isClosed_of_finiteDimensional _)
          (K_s Xtilde)⟫_ℝ :=
      ContinuousLinearMap.adjoint_inner_right K_s Xhat _
    rw [hadj, hierBlockOp_comp_adjoint_moorePenrose ht s, PiLp.inner_apply]
    have hzero_tilde : ∑ j : child s, ((desc j.1).card : ℝ) • K_s Xtilde j = 0 :=
      weighted_sum_hierBlockOp_eq_zero ht s Xtilde
    have hzero_hat : ∑ i : child s, ((desc i.1).card : ℝ) • K_s Xhat i = 0 :=
      weighted_sum_hierBlockOp_eq_zero ht s Xhat
    set W : Ebar := ∑ j : child s, ((desc j.1).card : ℝ) ^ 2 • K_s Xtilde j
    set S₂ : ℝ := ∑ j : child s, ((desc j.1).card : ℝ) ^ 2
    have hterm : ∀ i ∈ (Finset.univ : Finset (child s)),
        ⟪K_s Xhat i, hierPseudoInvOp (Ebar := Ebar) child desc s (K_s Xtilde) i⟫_ℝ =
          ((desc i.1).card : ℝ) * ⟪K_s Xhat i, K_s Xtilde i⟫_ℝ -
            S₂⁻¹ * ⟪((desc i.1).card : ℝ) • K_s Xhat i, W⟫_ℝ := fun i _ ↦ by
      rw [hierPseudoInvOp_apply]
      change ⟪K_s Xhat i, ((desc i.1).card : ℝ) • K_s Xtilde i -
          (S₂⁻¹ * ((desc i.1).card : ℝ)) • W -
          (S₂⁻¹ * ((desc i.1).card : ℝ) ^ 2) •
            ∑ j : child s, ((desc j.1).card : ℝ) • K_s Xtilde j +
          ((∑ j : child s, ((desc j.1).card : ℝ) ^ 3) * (S₂ ^ 2)⁻¹ * ((desc i.1).card : ℝ)) •
            ∑ j : child s, ((desc j.1).card : ℝ) • K_s Xtilde j⟫_ℝ = _
      rw [hzero_tilde, smul_zero, smul_zero, sub_zero, add_zero, inner_sub_right,
        inner_smul_right, inner_smul_right, inner_smul_left, RCLike.conj_to_real]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_inner,
      hzero_hat, inner_zero_left, mul_zero, sub_zero]
  exact ⟨h1, h2⟩
end HierarchicalRealization

end Papers.arxiv_2506_15387
