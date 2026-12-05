module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Klein, Mario Ohlberger,
   "Multi-fidelity Learning of Reduced Order Models for Parabolic PDE Constrained Optimization",
   arXiv:2503.21252, https://arxiv.org/abs/2503.21252. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21252.ReducedBasisError
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.NumericalAnalysis.ModelReduction.Snapshots
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Reduced-Basis Exact Reproduction, POD Space Update, and Offline/Online Decomposition

Establishes exact high-fidelity reproduction and vanishing error bounds when the high-fidelity
primal and adjoint trajectories belong to $V_{\mathrm{RB}}$, orthonormal reduced-basis coordinate
expansions, the snapshot orthogonal-projection residual and unconditional Sirovich POD mode
extraction below any positive tolerance $\epsilon_{\mathrm{pod}} > 0$, subspace enrichment, and
offline/online affine reduced matrix-vector assembly.

## Main declarations

- `Papers.arxiv_2503_21252.ParabolicProblem.rb_reproduces_of_mem`,
  `Papers.arxiv_2503_21252.ParabolicProblem.rbErrBounds_eq_zero_of_mem`
- `Papers.arxiv_2503_21252.ParabolicProblem.rbDofCoeff`,
  `Papers.arxiv_2503_21252.ParabolicProblem.rbPrimalTrajectory_val_eq_sum_orthonormal`
- `Papers.arxiv_2503_21252.ParabolicProblem.snapshotProjResidual`,
  `Papers.arxiv_2503_21252.exists_orthonormal_podBasis_lt`
- `Papers.arxiv_2503_21252.ParabolicProblem.extendRBSubspace`,
  `Papers.arxiv_2503_21252.ParabolicProblem.sum_sq_dist_extendRBSubspace_le`
- `Papers.arxiv_2503_21252.ParabolicProblem.offlineMassMatrix`,
  `Papers.arxiv_2503_21252.AffineDecomposition.offlineStiffnessMatrix`,
  `Papers.arxiv_2503_21252.AffineDecomposition.offlineForcingVec`,
  `Papers.arxiv_2503_21252.AffineDecomposition.onlineBilinMatrix_dot_mulVec_eq`

## Source correspondence

- `RB_ML_1.tex` (`arXiv:2503.21252v1`), Subsection 3.1, Subsection 3.2
  (`\label{proc:RB_update}`, offline/online
  decomposition), and Section 4.
-/

public section

noncomputable section

open scoped InnerProductSpace BigOperators
open PaperLib

namespace Papers.arxiv_2503_21252

/-! ### 1. Unconditional Sirovich POD Mode Extraction Below Any Positive Tolerance -/

/-- Unconditional finite-ensemble POD truncation theorem: for any snapshot family
$S : \mathrm{Fin}\,K \to V$ in a real inner product space and any tolerance $\epsilon > 0$, there
exist a mode count $r \le K$ and an orthonormal family $\varphi : \mathrm{Fin}\,r \to V$ in
$\mathrm{span}\{S_k\}$ such that
$\sum_{k=1}^K \|S_k - \Pi_{\mathrm{span}\,\varphi} S_k\|_V^2 < \epsilon$ (in fact $= 0$ at the
positive correlation-eigenvalue rank $r$). -/
theorem exists_orthonormal_podBasis_lt {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K : ℕ} (S : Fin K → V) {eps : ℝ} (heps : 0 < eps) :
    ∃ (r : ℕ) (_ : r ≤ K) (phi : Fin r → V),
      Orthonormal ℝ phi ∧
        ∑ k : Fin K, ‖S k - ReducedOrder.podProject phi (S k)‖ ^ 2 < eps := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · refine ⟨0, le_rfl, Fin.elim0, ?_, by simp [heps]⟩
    exact ⟨fun i ↦ Fin.elim0 i, fun {i} ↦ Fin.elim0 i⟩
  · obtain ⟨σ, a, heig⟩ := ReducedOrder.exists_isCorrelationEigenSystem S
    have hanti : Antitone σ := (ReducedOrder.isCorrelationEigenSystem_def S σ a).mp heig |>.1
    have hnn : ∀ j : Fin K, 0 ≤ σ j :=
      (ReducedOrder.isCorrelationEigenSystem_def S σ a).mp heig |>.2.1
    let posSet : Finset (Fin K) := Finset.univ.filter (fun j : Fin K ↦ 0 < σ j)
    let r : ℕ := posSet.card
    have hr_le : r ≤ K := (Finset.card_le_univ posSet).trans_eq (Fintype.card_fin K)
    have hpos_prefix : ∀ j : Fin K, j.val < r ↔ 0 < σ j := by
      intro j
      have hsub : posSet = Finset.univ.filter (fun m : Fin K ↦ m.val < r) := by
        by_contra hne
        by_cases h1 : ∀ m ∈ posSet, m.val < r
        · have hsub' : posSet ⊆ Finset.univ.filter (fun m : Fin K ↦ m.val < r) := fun m hm ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ m, h1 m hm⟩
          have hcard_filt : (Finset.univ.filter (fun m : Fin K ↦ m.val < r)).card = r := by
            have heq_map : Finset.univ.filter (fun m : Fin K ↦ m.val < r) =
                Finset.univ.map ⟨Fin.castLE hr_le, Fin.castLE_injective hr_le⟩ := by
              ext m
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
              refine ⟨fun hm ↦ ⟨⟨m.val, hm⟩, rfl⟩, ?_⟩
              rintro ⟨i, rfl⟩
              exact i.isLt
            rw [heq_map, Finset.card_map, Finset.card_fin]
          exact hne (Finset.eq_of_subset_of_card_le hsub' (by rw [hcard_filt]))
        · push Not at h1
          obtain ⟨m₀, hm₀_mem, hm₀_ge⟩ := h1
          have hm₀_pos : 0 < σ m₀ := (Finset.mem_filter.mp hm₀_mem).2
          have hall_lt : Finset.univ.filter (fun m : Fin K ↦ m.val ≤ m₀.val) ⊆ posSet := by
            intro m hm
            have hle : m ≤ m₀ := (Finset.mem_filter.mp hm).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ m, lt_of_lt_of_le hm₀_pos (hanti hle)⟩
          have hcard_le : (Finset.univ.filter (fun m : Fin K ↦ m.val ≤ m₀.val)).card ≤ r :=
            Finset.card_le_card hall_lt
          have hcard_eq : (Finset.univ.filter (fun m : Fin K ↦ m.val ≤ m₀.val)).card =
              m₀.val + 1 := by
            have hm1 : m₀.val + 1 ≤ K := m₀.isLt
            have heq_map : Finset.univ.filter (fun m : Fin K ↦ m.val ≤ m₀.val) =
                Finset.univ.map ⟨Fin.castLE hm1, Fin.castLE_injective hm1⟩ := by
              ext m
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
              refine ⟨fun hm ↦ ⟨⟨m.val, Nat.lt_succ_of_le hm⟩, rfl⟩, ?_⟩
              rintro ⟨i, rfl⟩
              exact Nat.le_of_lt_succ i.isLt
            rw [heq_map, Finset.card_map, Finset.card_fin]
          omega
      have hmem : j ∈ posSet ↔ j ∈ Finset.univ.filter (fun m : Fin K ↦ m.val < r) := by
        rw [hsub]
      simpa [posSet] using hmem.symm
    let phi : Fin r → V := ReducedOrder.snapshotPodBasis S σ a r hr_le
    have horth : Orthonormal ℝ phi :=
      ReducedOrder.orthonormal_snapshotPodBasis heig hK hr_le fun i ↦
        (hpos_prefix (Fin.castLE hr_le i)).mp i.isLt
    have herr_zero : ∑ k : Fin K, ‖S k - ReducedOrder.podProject phi (S k)‖ ^ 2 = 0 := by
      rw [ReducedOrder.sum_norm_sub_podProject_snapshotPodBasis_sq heig hr_le]
      have htail : ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ r ≤ j.val), σ j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj_ge : r ≤ j.val := (Finset.mem_filter.mp hj).2
        have hnot_pos : ¬ 0 < σ j := fun hp ↦ by
          have hlt := (hpos_prefix j).mpr hp
          omega
        exact le_antisymm (not_lt.mp hnot_pos) (hnn j)
      rw [htail, mul_zero]
    exact ⟨r, hr_le, phi, horth, herr_zero.trans_lt heps⟩

namespace ParabolicProblem

variable {V L D : Type*} {P K : ℕ}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D]

/-! ### 2. Exact High-Fidelity Reproduction and Orthonormal DoF Expansion -/

/-- If the high-fidelity trajectories $u_h(\mu)$ and $p_h(\mu)$ belong to $V_{\mathrm{RB}}$ at
every step, then the reduced-basis approximations $u_{\mathrm{RB}}(\mu)$ and $p_{\mathrm{RB}}(\mu)$
coincide with them identically. -/
theorem rb_reproduces_of_mem (prob : ParabolicProblem V L D P K) (V_RB : Submodule ℝ V)
    [CompleteSpace V_RB] {μ : EuclideanSpace ℝ (Fin P)}
    (hu : ∀ i : Fin (K + 1), (prob.primalTrajectory μ).val i ∈ V_RB)
    (hp : ∀ i : Fin (K + 1),
      (prob.adjointTrajectory μ (prob.primalTrajectory μ)).val i ∈ V_RB) :
    prob.rbPrimalTrajectory V_RB μ = prob.primalTrajectory μ ∧
      prob.rbAdjointTrajectory V_RB μ =
        prob.adjointTrajectory μ (prob.primalTrajectory μ) := by
  let uSub : BochnerPrimal V_RB K :=
    { val := fun i ↦ ⟨(prob.primalTrajectory μ).val i, hu i⟩
      zero_at_start := Subtype.ext (prob.primalTrajectory μ).zero_at_start }
  have huH := prob.isPrimalSolution_primalTrajectory μ
  rw [isPrimalSolution_iff] at huH
  have huSub : (prob.toSubspace V_RB).IsPrimalSolution μ uSub := by
    rw [isPrimalSolution_iff]
    intro k v
    simp only [toSubspace_dt, toSubspace_ι, toSubspace_a, toSubspace_b, toSubspace_T,
      toSubspace_f, Submodule.coe_sub]
    exact huH k v.1
  have hu_eq : (prob.toSubspace V_RB).primalTrajectory μ = uSub :=
    ((prob.toSubspace V_RB).eq_primalTrajectory_of_isPrimalSolution μ huSub).symm
  have hpr : prob.rbPrimalTrajectory V_RB μ = prob.primalTrajectory μ := by
    ext i
    rw [rbPrimalTrajectory_def, liftPrimal_val, hu_eq]
  let pSub : BochnerAdjoint V_RB K :=
    { val := fun i ↦ ⟨(prob.adjointTrajectory μ (prob.primalTrajectory μ)).val i, hp i⟩
      zero_at_end := Subtype.ext
        (prob.adjointTrajectory μ (prob.primalTrajectory μ)).zero_at_end }
  have hpH := prob.isAdjointSolution_adjointTrajectory μ (prob.primalTrajectory μ)
  rw [isAdjointSolution_iff] at hpH
  have hpSub : (prob.toSubspace V_RB).IsAdjointSolution μ uSub pSub := by
    rw [isAdjointSolution_iff]
    intro k v
    simp only [toSubspace_dt, toSubspace_ι, toSubspace_a, toSubspace_outputBilin,
      toSubspace_outputLinear, Submodule.coe_sub]
    exact hpH k v.1
  have hp_eq : (prob.toSubspace V_RB).adjointTrajectory μ
      ((prob.toSubspace V_RB).primalTrajectory μ) = pSub := by
    rw [hu_eq]
    exact ((prob.toSubspace V_RB).eq_adjointTrajectory_of_isAdjointSolution μ uSub hpSub).symm
  have had : prob.rbAdjointTrajectory V_RB μ =
      prob.adjointTrajectory μ (prob.primalTrajectory μ) := by
    ext i
    rw [rbAdjointTrajectory_def, liftAdjoint_val, hp_eq]
  exact ⟨hpr, had⟩

/-- When $u_h(\mu)$ and $p_h(\mu)$ belong to $V_{\mathrm{RB}}$ at every step, both certified error
estimators $\Delta^{\mathcal{J}_{\mathrm{RB}}}(\mu)$ and
$\Delta^{d_{\mu_i}\mathcal{J}_{\mathrm{RB}}}(\mu)$ vanish identically. -/
theorem rbErrBounds_eq_zero_of_mem (prob : ParabolicProblem V L D P K) (V_RB : Submodule ℝ V)
    [CompleteSpace V_RB] {μ : EuclideanSpace ℝ (Fin P)}
    (hu : ∀ i : Fin (K + 1), (prob.primalTrajectory μ).val i ∈ V_RB)
    (hp : ∀ i : Fin (K + 1),
      (prob.adjointTrajectory μ (prob.primalTrajectory μ)).val i ∈ V_RB)
    (fDerivDir : StrongDual ℝ V) (gammaAUB : ℝ) :
    prob.rbObjErrBound V_RB μ = 0 ∧
      prob.rbGradErrBound V_RB fDerivDir gammaAUB μ = 0 := by
  obtain ⟨hpr, had⟩ := prob.rb_reproduces_of_mem V_RB hu hp
  have hresPr : prob.primalResidual (prob.rbPrimalTrajectory V_RB μ) μ = 0 := by
    rw [hpr]
    ext k v
    exact congrArg (fun φ : StrongDual ℝ V ↦ φ v)
      (prob.primalResidual_eq_zero_of_isPrimalSolution
        (prob.isPrimalSolution_primalTrajectory μ) k)
  have hresAd : prob.adjointResidual (prob.rbPrimalTrajectory V_RB μ)
      (prob.rbAdjointTrajectory V_RB μ) μ = 0 := by
    rw [hpr, had]
    ext k v
    exact congrArg (fun φ : StrongDual ℝ V ↦ φ v)
      (prob.adjointResidual_eq_zero_of_isAdjointSolution
        (prob.isAdjointSolution_adjointTrajectory μ (prob.primalTrajectory μ)) k)
  have hdPr : prob.primalErrBound (prob.rbPrimalTrajectory V_RB μ) μ = 0 := by
    simp [primalErrBound_def, hresPr]
  have hdAd : prob.adjointErrBound (prob.rbPrimalTrajectory V_RB μ)
      (prob.rbAdjointTrajectory V_RB μ) μ = 0 := by
    simp [adjointErrBound_def, hdPr, hresAd]
  refine ⟨?_, ?_⟩
  · simp [rbObjErrBound_def, hdPr, hresAd]
  · simp only [rbGradErrBound_def]
    rw [hdPr, hdAd]
    ring

/-- Coordinate degree-of-freedom coefficient $\underline{u^k_{\mathrm{RB}}(\mu)}_n :=
\langle u^k_{\mathrm{RB}}(\mu), \psi_n \rangle_V$ with respect to an orthonormal reduced basis
$\psi : \mathrm{Fin}\,N_{\mathrm{RB}} \to V$. -/
def rbDofCoeff (prob : ParabolicProblem V L D P K) (V_RB : Submodule ℝ V)
    [CompleteSpace V_RB] {N : ℕ} (psi : Fin N → V) (μ : EuclideanSpace ℝ (Fin P))
    (k : Fin (K + 1)) (n : Fin N) : ℝ :=
  ⟪(prob.rbPrimalTrajectory V_RB μ).val k, psi n⟫_ℝ

@[simp] theorem rbDofCoeff_zero (prob : ParabolicProblem V L D P K) (V_RB : Submodule ℝ V)
    [CompleteSpace V_RB] {N : ℕ} (psi : Fin N → V) (μ : EuclideanSpace ℝ (Fin P)) (n : Fin N) :
    prob.rbDofCoeff V_RB psi μ 0 n = 0 := by
  simp [rbDofCoeff]

/-- Exact reduced-basis expansion
$u^k_{\mathrm{RB}}(\mu) = \sum_{n=1}^{N_{\mathrm{RB}}} \underline{u^k_{\mathrm{RB}}(\mu)}_n \psi_n$
when $\psi$ is an orthonormal basis spanning $V_{\mathrm{RB}} = \mathrm{span}\{\psi_n\}$. -/
theorem rbPrimalTrajectory_val_eq_sum_orthonormal (prob : ParabolicProblem V L D P K)
    {N : ℕ} (psi : Fin N → V) (hpsi : Orthonormal ℝ psi)
    [CompleteSpace (ReducedOrder.podSubspace psi)]
    (μ : EuclideanSpace ℝ (Fin P)) (k : Fin (K + 1)) :
    (prob.rbPrimalTrajectory (ReducedOrder.podSubspace psi) μ).val k =
      ∑ n : Fin N, prob.rbDofCoeff (ReducedOrder.podSubspace psi) psi μ k n • psi n := by
  let V_RB := ReducedOrder.podSubspace psi
  have hmem : (prob.rbPrimalTrajectory V_RB μ).val k ∈ V_RB := by
    rw [rbPrimalTrajectory_def, liftPrimal_val]
    exact (((prob.toSubspace V_RB).primalTrajectory μ).val k).2
  have hspan : V_RB = Submodule.span ℝ (Set.range psi) := ReducedOrder.podSubspace_def psi
  have hmem' : (prob.rbPrimalTrajectory V_RB μ).val k ∈ Submodule.span ℝ (Set.range psi) := by
    rwa [← hspan]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem'
  simp_rw [rbDofCoeff]
  rw [← hc]
  symm
  calc ∑ n : Fin N, ⟪∑ m : Fin N, c m • psi m, psi n⟫_ℝ • psi n
      = ∑ n : Fin N, (∑ m : Fin N, c m * ⟪psi m, psi n⟫_ℝ) • psi n := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [sum_inner]
          congr 1
          exact Finset.sum_congr rfl fun m _ ↦ real_inner_smul_left (psi m) (psi n) (c m)
    _ = ∑ n : Fin N, c n • psi n := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          congr 1
          rw [Finset.sum_eq_single n]
          · rw [real_inner_self_eq_norm_sq, hpsi.1 n]
            norm_num
          · intro m _ hmn
            rw [hpsi.2 hmn, mul_zero]
          · intro hn; exact absurd (Finset.mem_univ n) hn

/-- Offline $L^2$-pivot Gram matrix $M_{ij} = \langle \iota \phi_j, \iota \phi_i \rangle_L$ on a
reduced basis $\phi : \mathrm{Fin}\,N \to V$, defined via `Matrix.gramMass`. -/
def offlineMassMatrix (prob : ParabolicProblem V L D P K) {N : ℕ} (phi : Fin N → V) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.gramMass prob.ι.toLinearMap phi

theorem offlineMassMatrix_eq_gramMass (prob : ParabolicProblem V L D P K) {N : ℕ}
    (phi : Fin N → V) :
    prob.offlineMassMatrix phi = Matrix.gramMass prob.ι.toLinearMap phi := by rfl

@[simp] theorem offlineMassMatrix_apply (prob : ParabolicProblem V L D P K) {N : ℕ}
    (phi : Fin N → V) (i j : Fin N) :
    prob.offlineMassMatrix phi i j = ⟪prob.ι (phi j), prob.ι (phi i)⟫_ℝ := by rfl

/-- Offline/online exactness for the reduced $L^2$-pivot mass matrix: evaluating the matrix
quadratic form $v \cdot (M_{\mathrm{RB}} w)$ reproduces $\langle \iota(\sum_j w_j \phi_j),
\iota(\sum_i v_i \phi_i) \rangle_L$. -/
theorem offlineMassMatrix_dot_mulVec_eq (prob : ParabolicProblem V L D P K) {N : ℕ}
    (phi : Fin N → V) (w v : Fin N → ℝ) :
    dotProduct v ((prob.offlineMassMatrix phi).mulVec w) =
      ⟪prob.ι (∑ j : Fin N, w j • phi j), prob.ι (∑ i : Fin N, v i • phi i)⟫_ℝ :=
  Matrix.dotProduct_mulVec_gramMass prob.ι.toLinearMap phi v w

/-- Every offline reduced mass matrix `prob.offlineMassMatrix phi` is positive semidefinite. -/
theorem posSemidef_offlineMassMatrix (prob : ParabolicProblem V L D P K) {N : ℕ}
    (phi : Fin N → V) : (prob.offlineMassMatrix phi).PosSemidef :=
  Matrix.posSemidef_gramMass prob.ι.toLinearMap phi

/-! ### 3. Snapshot Residuals and Subspace Extension -/

section SnapshotUpdate

omit [CompleteSpace V]

/-- Orthogonal-projection snapshot residual $u^k - \Pi_{V_{\mathrm{RB}}} u^k$ in $V$. -/
def snapshotProjResidual (V_RB : Submodule ℝ V) [CompleteSpace V_RB]
    (u : Fin K → V) (k : Fin K) : V :=
  u k - V_RB.starProjection (u k)

theorem snapshotProjResidual_def (V_RB : Submodule ℝ V) [CompleteSpace V_RB]
    (u : Fin K → V) (k : Fin K) :
    snapshotProjResidual V_RB u k = u k - V_RB.starProjection (u k) := by rfl

/-- Each snapshot residual $u^k - \Pi_{V_{\mathrm{RB}}} u^k$ is orthogonal to $V_{\mathrm{RB}}$. -/
theorem inner_snapshotProjResidual_eq_zero (V_RB : Submodule ℝ V) [CompleteSpace V_RB]
    (u : Fin K → V) (k : Fin K) {w : V} (hw : w ∈ V_RB) :
    ⟪snapshotProjResidual V_RB u k, w⟫_ℝ = 0 := by
  rw [snapshotProjResidual_def, real_inner_comm]
  exact Submodule.inner_right_of_mem_orthogonal hw (Submodule.sub_starProjection_mem_orthogonal _)

/-- Enlarged reduced subspace $V_{\mathrm{RB}} \sqcup \mathrm{span}\,\Phi^{\mathrm{pr}} \sqcup
\mathrm{span}\,\Phi^{\mathrm{ad}}$ obtained after appending primal and adjoint POD modes. -/
def extendRBSubspace (V_RB : Submodule ℝ V) {rPr rAd : ℕ}
    (phiPr : Fin rPr → V) (phiAd : Fin rAd → V) : Submodule ℝ V :=
  V_RB ⊔ ReducedOrder.podSubspace phiPr ⊔ ReducedOrder.podSubspace phiAd

theorem le_extendRBSubspace (V_RB : Submodule ℝ V) {rPr rAd : ℕ}
    (phiPr : Fin rPr → V) (phiAd : Fin rAd → V) :
    V_RB ≤ extendRBSubspace V_RB phiPr phiAd :=
  le_sup_left.trans le_sup_left

/-- If $\Phi^{\mathrm{pr}}$ approximates the primal snapshot residuals within tolerance
$\epsilon_{\mathrm{pod}}$, then the cumulative squared distance from the snapshots $u^k$ to the
extended reduced subspace `extendRBSubspace V_RB phiPr phiAd` is strictly below
$\epsilon_{\mathrm{pod}}$. -/
theorem sum_sq_dist_extendRBSubspace_le (V_RB : Submodule ℝ V) [CompleteSpace V_RB]
    (u : Fin K → V) {rPr rAd : ℕ} {phiPr : Fin rPr → V} {phiAd : Fin rAd → V}
    {eps : ℝ}
    (hTol : ∑ k : Fin K, ‖snapshotProjResidual V_RB u k -
        ReducedOrder.podProject phiPr (snapshotProjResidual V_RB u k)‖ ^ 2 < eps) :
    ∑ k : Fin K, Metric.infDist (u k) (extendRBSubspace V_RB phiPr phiAd : Set V) ^ 2 < eps := by
  refine lt_of_le_of_lt (Finset.sum_le_sum fun k _ ↦ ?_) hTol
  let w : V := (V_RB.starProjection (u k) : V) +
    ReducedOrder.podProject phiPr (snapshotProjResidual V_RB u k)
  have hw : w ∈ (extendRBSubspace V_RB phiPr phiAd : Set V) := by
    have hproj_mem : (V_RB.starProjection (u k) : V) ∈ V_RB := Submodule.coe_mem _
    have hpod_mem : ReducedOrder.podProject phiPr (snapshotProjResidual V_RB u k) ∈
        ReducedOrder.podSubspace phiPr :=
      ReducedOrder.podProject_mem_podSubspace phiPr _
    have hsub1 : V_RB ≤ extendRBSubspace V_RB phiPr phiAd :=
      le_extendRBSubspace V_RB phiPr phiAd
    have hsub2 : ReducedOrder.podSubspace phiPr ≤ extendRBSubspace V_RB phiPr phiAd :=
      le_sup_right.trans le_sup_left
    exact (extendRBSubspace V_RB phiPr phiAd).add_mem (hsub1 hproj_mem) (hsub2 hpod_mem)
  have hle : Metric.infDist (u k) (extendRBSubspace V_RB phiPr phiAd : Set V) ≤
      ‖snapshotProjResidual V_RB u k -
        ReducedOrder.podProject phiPr (snapshotProjResidual V_RB u k)‖ := by
    refine (Metric.infDist_le_dist_of_mem hw).trans_eq ?_
    rw [dist_eq_norm]
    congr 1
    dsimp only [w]
    rw [snapshotProjResidual_def]
    abel
  exact pow_le_pow_left₀ Metric.infDist_nonneg hle 2

/-- Symmetric adjoint-snapshot version of `sum_sq_dist_extendRBSubspace_le`: if $\Phi^{\mathrm{ad}}$
approximates the adjoint snapshot residuals within tolerance $\epsilon_{\mathrm{pod}}$, then the
cumulative squared distance from the adjoint snapshots $p^k$ to `extendRBSubspace V_RB phiPr phiAd`
is strictly below $\epsilon_{\mathrm{pod}}$. -/
theorem sum_sq_dist_extendRBSubspace_adjoint_le (V_RB : Submodule ℝ V) [CompleteSpace V_RB]
    (p : Fin K → V) {rPr rAd : ℕ} {phiPr : Fin rPr → V} {phiAd : Fin rAd → V}
    {eps : ℝ}
    (hTol : ∑ k : Fin K, ‖snapshotProjResidual V_RB p k -
        ReducedOrder.podProject phiAd (snapshotProjResidual V_RB p k)‖ ^ 2 < eps) :
    ∑ k : Fin K, Metric.infDist (p k) (extendRBSubspace V_RB phiPr phiAd : Set V) ^ 2 < eps := by
  refine lt_of_le_of_lt (Finset.sum_le_sum fun k _ ↦ ?_) hTol
  let w : V := (V_RB.starProjection (p k) : V) +
    ReducedOrder.podProject phiAd (snapshotProjResidual V_RB p k)
  have hw : w ∈ (extendRBSubspace V_RB phiPr phiAd : Set V) := by
    have hproj_mem : (V_RB.starProjection (p k) : V) ∈ V_RB := Submodule.coe_mem _
    have hpod_mem : ReducedOrder.podProject phiAd (snapshotProjResidual V_RB p k) ∈
        ReducedOrder.podSubspace phiAd :=
      ReducedOrder.podProject_mem_podSubspace phiAd _
    have hsub1 : V_RB ≤ extendRBSubspace V_RB phiPr phiAd :=
      le_extendRBSubspace V_RB phiPr phiAd
    have hsub2 : ReducedOrder.podSubspace phiAd ≤ extendRBSubspace V_RB phiPr phiAd :=
      le_sup_right
    exact (extendRBSubspace V_RB phiPr phiAd).add_mem (hsub1 hproj_mem) (hsub2 hpod_mem)
  have hle : Metric.infDist (p k) (extendRBSubspace V_RB phiPr phiAd : Set V) ≤
      ‖snapshotProjResidual V_RB p k -
        ReducedOrder.podProject phiAd (snapshotProjResidual V_RB p k)‖ := by
    refine (Metric.infDist_le_dist_of_mem hw).trans_eq ?_
    rw [dist_eq_norm]
    congr 1
    dsimp only [w]
    rw [snapshotProjResidual_def]
    abel
  exact pow_le_pow_left₀ Metric.infDist_nonneg hle 2

end SnapshotUpdate

/-- Extending a complete reduced subspace $V_{\mathrm{RB}} \subseteq V$ by finitely many primal and
adjoint POD modes preserves completeness. -/
theorem completeSpace_extendRBSubspace (V_RB : Submodule ℝ V) [CompleteSpace V_RB]
    {rPr rAd : ℕ} (phiPr : Fin rPr → V) (phiAd : Fin rAd → V) :
    CompleteSpace (extendRBSubspace V_RB phiPr phiAd) := by
  have hV_closed : IsClosed (V_RB : Set V) :=
    (completeSpace_coe_iff_isComplete.mp inferInstance).isClosed
  have : FiniteDimensional ℝ (ReducedOrder.podSubspace phiPr) := by
    rw [ReducedOrder.podSubspace_def]
    exact FiniteDimensional.span_of_finite ℝ (Set.finite_range phiPr)
  have : FiniteDimensional ℝ (ReducedOrder.podSubspace phiAd) := by
    rw [ReducedOrder.podSubspace_def]
    exact FiniteDimensional.span_of_finite ℝ (Set.finite_range phiAd)
  have h1 : IsClosed ((V_RB ⊔ ReducedOrder.podSubspace phiPr : Submodule ℝ V) : Set V) :=
    Submodule.isClosed_sup_finiteDimensional V_RB (ReducedOrder.podSubspace phiPr) hV_closed
  have h2 : IsClosed ((extendRBSubspace V_RB phiPr phiAd : Submodule ℝ V) : Set V) :=
    Submodule.isClosed_sup_finiteDimensional _ (ReducedOrder.podSubspace phiAd) h1
  exact h2.completeSpace_coe

local instance instCompleteSpaceExtendRBSubspace (V_RB : Submodule ℝ V) [CompleteSpace V_RB]
    {rPr rAd : ℕ} (phiPr : Fin rPr → V) (phiAd : Fin rAd → V) :
    CompleteSpace (extendRBSubspace V_RB phiPr phiAd) :=
  completeSpace_extendRBSubspace V_RB phiPr phiAd

/-- Orthogonal projection error onto `extendRBSubspace V_RB phiPr phiAd` satisfies the cumulative
squared tolerance bound `< eps` for primal snapshots $u^k$. -/
theorem sum_sq_starProjection_extendRBSubspace_lt (V_RB : Submodule ℝ V) [CompleteSpace V_RB]
    (u : Fin K → V) {rPr rAd : ℕ} {phiPr : Fin rPr → V} {phiAd : Fin rAd → V}
    {eps : ℝ}
    (hTol : ∑ k : Fin K, ‖snapshotProjResidual V_RB u k -
        ReducedOrder.podProject phiPr (snapshotProjResidual V_RB u k)‖ ^ 2 < eps) :
    ∑ k : Fin K, ‖u k - (extendRBSubspace V_RB phiPr phiAd).starProjection (u k)‖ ^ 2 < eps := by
  refine lt_of_le_of_lt (Finset.sum_le_sum fun k _ ↦ ?_) hTol
  let Vext := extendRBSubspace V_RB phiPr phiAd
  let w : V := (V_RB.starProjection (u k) : V) +
    ReducedOrder.podProject phiPr (snapshotProjResidual V_RB u k)
  have hw : w ∈ Vext := by
    have hsub1 : V_RB ≤ Vext := le_extendRBSubspace V_RB phiPr phiAd
    have hsub2 : ReducedOrder.podSubspace phiPr ≤ Vext := le_sup_right.trans le_sup_left
    exact Vext.add_mem (hsub1 (Submodule.coe_mem _))
      (hsub2 (ReducedOrder.podProject_mem_podSubspace phiPr _))
  have hortho : ⟪u k - Vext.starProjection (u k), (Vext.starProjection (u k) : V) - w⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal (Vext.sub_mem (Submodule.coe_mem _) hw)
      (Submodule.sub_starProjection_mem_orthogonal _)
  have hpyth : ‖u k - w‖ ^ 2 =
      ‖u k - Vext.starProjection (u k)‖ ^ 2 + ‖(Vext.starProjection (u k) : V) - w‖ ^ 2 := by
    have hsplit : u k - w = (u k - Vext.starProjection (u k)) +
        ((Vext.starProjection (u k) : V) - w) := by abel
    rw [hsplit, norm_add_sq_real, hortho, mul_zero, add_zero]
  have hrew : u k - w = snapshotProjResidual V_RB u k -
      ReducedOrder.podProject phiPr (snapshotProjResidual V_RB u k) := by
    dsimp only [w]; rw [snapshotProjResidual_def]; abel
  rw [← hrew, hpyth]
  linarith [sq_nonneg ‖(Vext.starProjection (u k) : V) - w‖]

/-- Orthogonal projection error onto `extendRBSubspace V_RB phiPr phiAd` satisfies the cumulative
squared tolerance bound `< eps` for adjoint snapshots $p^k$. -/
theorem sum_sq_starProjection_extendRBSubspace_adjoint_lt (V_RB : Submodule ℝ V)
    [CompleteSpace V_RB] (p : Fin K → V) {rPr rAd : ℕ} {phiPr : Fin rPr → V}
    {phiAd : Fin rAd → V} {eps : ℝ}
    (hTol : ∑ k : Fin K, ‖snapshotProjResidual V_RB p k -
        ReducedOrder.podProject phiAd (snapshotProjResidual V_RB p k)‖ ^ 2 < eps) :
    ∑ k : Fin K, ‖p k - (extendRBSubspace V_RB phiPr phiAd).starProjection (p k)‖ ^ 2 < eps := by
  refine lt_of_le_of_lt (Finset.sum_le_sum fun k _ ↦ ?_) hTol
  let Vext := extendRBSubspace V_RB phiPr phiAd
  let w : V := (V_RB.starProjection (p k) : V) +
    ReducedOrder.podProject phiAd (snapshotProjResidual V_RB p k)
  have hw : w ∈ Vext := by
    have hsub1 : V_RB ≤ Vext := le_extendRBSubspace V_RB phiPr phiAd
    have hsub2 : ReducedOrder.podSubspace phiAd ≤ Vext := le_sup_right
    exact Vext.add_mem (hsub1 (Submodule.coe_mem _))
      (hsub2 (ReducedOrder.podProject_mem_podSubspace phiAd _))
  have hortho : ⟪p k - Vext.starProjection (p k), (Vext.starProjection (p k) : V) - w⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal (Vext.sub_mem (Submodule.coe_mem _) hw)
      (Submodule.sub_starProjection_mem_orthogonal _)
  have hpyth : ‖p k - w‖ ^ 2 =
      ‖p k - Vext.starProjection (p k)‖ ^ 2 + ‖(Vext.starProjection (p k) : V) - w‖ ^ 2 := by
    have hsplit : p k - w = (p k - Vext.starProjection (p k)) +
        ((Vext.starProjection (p k) : V) - w) := by abel
    rw [hsplit, norm_add_sq_real, hortho, mul_zero, add_zero]
  have hrew : p k - w = snapshotProjResidual V_RB p k -
      ReducedOrder.podProject phiAd (snapshotProjResidual V_RB p k) := by
    dsimp only [w]; rw [snapshotProjResidual_def]; abel
  rw [← hrew, hpyth]
  linarith [sq_nonneg ‖(Vext.starProjection (p k) : V) - w‖]

end ParabolicProblem

namespace AffineDecomposition

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P Qa Qf : ℕ}

/-- Offline reduced stiffness matrix $A^q_{ij} = a^q(\phi_j, \phi_i)$ for affine component $q$,
defined via `Matrix.galerkinStiffness`. -/
def offlineStiffnessMatrix (decomp : AffineDecomposition V P Qa Qf) {N : ℕ} (phi : Fin N → V)
    (q : Fin Qa) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.galerkinStiffness (decomp.bilinComp q).toLinearMap₁₂ phi

theorem offlineStiffnessMatrix_eq_galerkinStiffness (decomp : AffineDecomposition V P Qa Qf)
    {N : ℕ} (phi : Fin N → V) (q : Fin Qa) :
    decomp.offlineStiffnessMatrix phi q =
      Matrix.galerkinStiffness (decomp.bilinComp q).toLinearMap₁₂ phi := by rfl

@[simp] theorem offlineStiffnessMatrix_apply (decomp : AffineDecomposition V P Qa Qf) {N : ℕ}
    (phi : Fin N → V) (q : Fin Qa) (i j : Fin N) :
    decomp.offlineStiffnessMatrix phi q i j = decomp.bilinComp q (phi j) (phi i) := by rfl

/-- Offline/online exactness for each affine stiffness component matrix $A^q$:
$v \cdot (A^q w) = a^q(\sum_j w_j \phi_j, \sum_i v_i \phi_i)$. -/
theorem offlineStiffnessMatrix_dot_mulVec_eq (decomp : AffineDecomposition V P Qa Qf) {N : ℕ}
    (phi : Fin N → V) (q : Fin Qa) (w v : Fin N → ℝ) :
    dotProduct v ((decomp.offlineStiffnessMatrix phi q).mulVec w) =
      decomp.bilinComp q (∑ j : Fin N, w j • phi j) (∑ i : Fin N, v i • phi i) :=
  Matrix.dotProduct_mulVec_galerkinStiffness (decomp.bilinComp q).toLinearMap₁₂ phi v w

/-- Offline reduced forcing vector $F^{\tilde{q}}_i = f^{\tilde{q}}(\phi_i)$ for affine component
$\tilde{q}$. -/
def offlineForcingVec (decomp : AffineDecomposition V P Qa Qf) {N : ℕ} (phi : Fin N → V)
    (q : Fin Qf) : Fin N → ℝ :=
  fun i ↦ decomp.linearComp q (phi i)

@[simp] theorem offlineForcingVec_apply (decomp : AffineDecomposition V P Qa Qf) {N : ℕ}
    (phi : Fin N → V) (q : Fin Qf) (i : Fin N) :
    decomp.offlineForcingVec phi q i = decomp.linearComp q (phi i) := by rfl

/-- Online assembled reduced stiffness matrix $\sum_{q=1}^{Q_a} \Theta_a^q(\mu) A^q$. -/
def onlineBilinMatrix (decomp : AffineDecomposition V P Qa Qf) {N : ℕ} (phi : Fin N → V)
    (μ : EuclideanSpace ℝ (Fin P)) : Matrix (Fin N) (Fin N) ℝ :=
  ∑ q : Fin Qa, decomp.thetaA q μ • decomp.offlineStiffnessMatrix phi q

/-- Online assembled reduced forcing vector $\sum_{\tilde{q}=1}^{Q_f} \Theta_f^{\tilde{q}}(\mu)
F^{\tilde{q}}$. -/
def onlineForcingVec (decomp : AffineDecomposition V P Qa Qf) {N : ℕ} (phi : Fin N → V)
    (μ : EuclideanSpace ℝ (Fin P)) : Fin N → ℝ :=
  ∑ q : Fin Qf, decomp.thetaF q μ • decomp.offlineForcingVec phi q

/-- Offline/online exactness for the affine bilinear form: evaluating the online assembled matrix
quadratic form $v \cdot (A_{\mathrm{RB}}(\mu) w)$ reproduces $a(\sum_j w_j \phi_j,
\sum_i v_i \phi_i; \mu)$ without touching full-order vectors online. -/
theorem onlineBilinMatrix_dot_mulVec_eq (decomp : AffineDecomposition V P Qa Qf) {N : ℕ}
    (phi : Fin N → V) (μ : EuclideanSpace ℝ (Fin P)) (w v : Fin N → ℝ) :
    dotProduct v ((decomp.onlineBilinMatrix phi μ).mulVec w) =
      decomp.evalBilin μ (∑ j : Fin N, w j • phi j) (∑ i : Fin N, v i • phi i) := by
  simp only [onlineBilinMatrix, evalBilin_apply, Matrix.sum_mulVec, Matrix.smul_mulVec,
    dotProduct_sum, dotProduct_smul, smul_eq_mul, offlineStiffnessMatrix_dot_mulVec_eq]

/-- Offline/online exactness for the affine forcing functional: $v \cdot F_{\mathrm{RB}}(\mu) =
f(\sum_i v_i \phi_i; \mu)$. -/
theorem onlineForcingVec_dot_eq (decomp : AffineDecomposition V P Qa Qf) {N : ℕ}
    (phi : Fin N → V) (μ : EuclideanSpace ℝ (Fin P)) (v : Fin N → ℝ) :
    dotProduct v (decomp.onlineForcingVec phi μ) =
      decomp.evalLinear μ (∑ i : Fin N, v i • phi i) := by
  simp only [onlineForcingVec, evalLinear_apply, dotProduct, Finset.sum_apply, Pi.smul_apply,
    offlineForcingVec_apply, smul_eq_mul, map_sum, map_smul]

end AffineDecomposition

end Papers.arxiv_2503_21252
