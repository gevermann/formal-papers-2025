module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Schildbach, "Robust MPC for
   Large-scale Linear Systems", arXiv:2510.01794, https://arxiv.org/abs/2510.01794. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01794.DiscreteISS

import Papers.arxiv_2510_01794.PolyhedralSelection

/-!
# Input-to-State Stability of Deadbeat Robust Model Predictive Control

This module formalizes Theorem 17 of Georg Schildbach, *Robust MPC for
Large-scale Linear Systems* (`arXiv:2510.01794v1`) by establishing the ISS-Lyapunov bounds for the
DRMPC value function $V_N$ and applying `isDiscreteISSOn_of_issLyapunov`:

1. **Lower bound on $V_N$ (`drmpcValue_ge_of_mem_drmpcFeasibleSet`)**:
   proves $\varepsilon_1(\|x_0\|) \le V_N(x_0)$ for every $x_0 \in \mathcal{X}_N$.
2. **Feasible trajectory invariance (`controlTrajectory_mem_drmpcFeasibleSet`)**:
   proves that every predicted nominal state $x_{j|0}$ ($j \le N$) along a DRMPC-feasible
   trajectory starting in $\mathcal{X}_N$ remains in $\mathcal{X}_N$.
3. **Global $\mathcal{K}_\infty$ upper bound (`exists_isClassKInf_drmpcValue_le`)**:
   constructs $\alpha_2 \in \mathcal{K}_\infty$ with $V_N(x_0) \le \alpha_2(\|x_0\|)$ on
   $\mathcal{X}_N$ via polyhedral linear selection (`exists_matrixPolyhedron_fst_linear_selection`)
   on the joint H-representation of $\mathcal{X}_N$ when $0 \in \mathbb{X}_M$, and vacuously
   when $0 \notin \mathbb{X}_M$ ($\mathcal{X}_N = \emptyset$).
4. **One-step ISS-Lyapunov decrease (`exists_isClassK_drmpcValue_step_le`)**:
   proves $V_N(A x_0 + B \kappa_N(x_0) + d_0) - V_N(x_0) \le -\varepsilon_1(\|x_0\|) +
   \sigma(\|d_0\|)$ for $\sigma \in \mathcal{K}$ using `drmpcObjective_shiftedDRMPCInput_add`,
   segment subdivision on the convex constraint set $\mathbb{X} \times \mathbb{U}$, and uniform
   continuity of $\ell$ on $\mathbb{X} \times \mathbb{U}$.
5. **Theorem 17 (`isDiscreteISSOn_drmpc` and `isDiscreteISSOn_drmpc_of_isPolytope`)**:
   concludes that the closed-loop DRMPC system is input-to-state stable on $\mathcal{X}_N$,
   without extra reachability, origin-interiority, or boundedness assumptions, together with a
   polytope/continuity specialization.

## Main declarations

- `Papers.arxiv_2510_01794.drmpcValue_ge_of_mem_drmpcFeasibleSet`,
  `Papers.arxiv_2510_01794.controlTrajectory_mem_drmpcFeasibleSet`,
  `Papers.arxiv_2510_01794.exists_isClassKInf_drmpcValue_le`,
  `Papers.arxiv_2510_01794.exists_isClassK_drmpcValue_step_le`,
  `Papers.arxiv_2510_01794.isDiscreteISSOn_drmpc`,
  `Papers.arxiv_2510_01794.isDiscreteISSOn_drmpc_of_isPolytope`.

## Source correspondence

In `RMPCforLSLinear_vs.tex` (`arXiv:2510.01794v1`):
- Section 4.3, Theorem 17:
  `drmpcValue_ge_of_mem_drmpcFeasibleSet`, `exists_isClassKInf_drmpcValue_le`,
  `exists_isClassK_drmpcValue_step_le`, `isDiscreteISSOn_drmpc`,
  `isDiscreteISSOn_drmpc_of_isPolytope`.

## Formalization notes

- Theorem 17 (`\label{The:Stability}`, `RMPCforLSLinear_vs.tex:553`) is established here under
  `UniformContinuousOn (Function.uncurry ℓ) (𝕏 ×ˢ 𝕌)` (`isDiscreteISSOn_drmpc`), or under
  compact polytope constraints and `ContinuousOn` (`isDiscreteISSOn_drmpc_of_isPolytope`). See
  `Papers/arxiv_2510_01794/StabilitySharpness.lean` for counterexamples when uniform continuity on
  $\mathbb{X} \times \mathbb{U}$ is dropped.
-/

@[expose] public section

namespace Papers.arxiv_2510_01794

open Filter Metric Set Topology
open scoped Matrix

/-! ### 1. Lower and upper $\mathcal{K}_\infty$ bounds on the DRMPC value function -/

section DRMPCValueBounds

private lemma bddBelow_drmpcObjective {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {𝕏 : Set (n → ℝ)} {𝕌 : Set (m → ℝ)}
    {𝔻 : Set (n → ℝ)} {M N : ℕ} {K : Fin M → Matrix m n ℝ}
    (h0D : (0 : n → ℝ) ∈ 𝔻) {ℓ : (n → ℝ) → (m → ℝ) → ℝ} {ε₁ ε₂ : ℝ → ℝ}
    (hℓ : HasStageCostBounds 𝕏 𝕌 ℓ ε₁ ε₂) {x₀ : n → ℝ} (hx₀X : x₀ ∈ 𝕏) :
    BddBelow (drmpcObjective ℓ A B x₀ '' {u | IsDRMPCFeasible A B 𝕏 𝕌 𝔻 K N x₀ u}) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact Finset.sum_nonneg fun j _ ↦ by
    have hvj : v j ∈ 𝕌 := tightenedInputSet_antitone 𝕌 h0D K (Nat.zero_le j.1) (hv.1 j)
    have hxj : Matrix.controlTrajectory A B x₀ (extendInputZero v) j.1 ∈ 𝕏 := by
      rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
      · rw [hj0, Matrix.controlTrajectory_zero]
        exact hx₀X
      · have hprev := hv.2.1 ⟨j.1 - 1, by omega⟩
        rw [Nat.sub_add_cancel hjpos] at hprev
        exact tightenedStateSet_antitone 𝕏 h0D A B K (Nat.zero_le j.1) hprev
    exact (hℓ.1.isClassK.nonneg (norm_nonneg _)).trans (hℓ.2.2 _ hxj _ hvj).1

/-- **Lower bound on the DRMPC optimal value function $V_N$**: for $N \ge 1$, $0 \in \mathbb{D}$,
and stage cost bounded below by $\varepsilon_1(\|x\|)$, every $x_0 \in \mathcal{X}_N$ satisfies
$\varepsilon_1(\|x_0\|) \le V_N(x_0)$. -/
theorem drmpcValue_ge_of_mem_drmpcFeasibleSet {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {𝕏 : Set (n → ℝ)} {𝕌 : Set (m → ℝ)}
    {𝔻 : Set (n → ℝ)} {M N : ℕ} {K : Fin M → Matrix m n ℝ} (hN : 1 ≤ N)
    (h0D : (0 : n → ℝ) ∈ 𝔻) {ℓ : (n → ℝ) → (m → ℝ) → ℝ} {ε₁ ε₂ : ℝ → ℝ}
    (hℓ : HasStageCostBounds 𝕏 𝕌 ℓ ε₁ ε₂)
    {x₀ : n → ℝ} (hx₀ : x₀ ∈ drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K N) :
    ε₁ ‖x₀‖ ≤ drmpcValue A B 𝕏 𝕌 𝔻 K N ℓ x₀ := by
  obtain ⟨hx₀X, u₀, hu₀⟩ := hx₀
  have hne : (drmpcObjective ℓ A B x₀ '' {u | IsDRMPCFeasible A B 𝕏 𝕌 𝔻 K N x₀ u}).Nonempty :=
    ⟨drmpcObjective ℓ A B x₀ u₀, ⟨u₀, hu₀, rfl⟩⟩
  refine le_csInf hne ?_
  rintro _ ⟨u, ⟨hu_in, hx_in, _⟩, rfl⟩
  have hterm_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin N)),
      0 ≤ ℓ (Matrix.controlTrajectory A B x₀ (extendInputZero u) j.1) (u j) := by
    intro j _
    have huj : u j ∈ 𝕌 := tightenedInputSet_antitone 𝕌 h0D K (Nat.zero_le j.1) (hu_in j)
    have hxj : Matrix.controlTrajectory A B x₀ (extendInputZero u) j.1 ∈ 𝕏 := by
      rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
      · rwa [hj0, Matrix.controlTrajectory_zero]
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hjpos
        have hk_eq : j.1 = k + 1 := by omega
        rw [hk_eq]
        have hxk := tightenedStateSet_antitone 𝕏 h0D A B K (Nat.zero_le (k + 1))
          (hx_in ⟨k, by omega⟩)
        exact hxk
    exact (hℓ.1.isClassK.nonneg (norm_nonneg _)).trans (hℓ.2.2 _ hxj _ huj).1
  have h0_mem : (⟨0, by omega⟩ : Fin N) ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
  have hle_sum := Finset.single_le_sum hterm_nonneg h0_mem
  rw [Matrix.controlTrajectory_zero] at hle_sum
  have hu0_in : u ⟨0, by omega⟩ ∈ 𝕌 := by
    simpa [tightenedInputSet_zero] using hu_in ⟨0, by omega⟩
  exact (hℓ.2.2 x₀ hx₀X (u ⟨0, by omega⟩) hu0_in).1.trans hle_sum

/-- Along any DRMPC-feasible trajectory starting from $x_0 \in \mathcal{X}_N$, every predicted
nominal state $x_{j|0}$ ($j \le N$) remains inside $\mathcal{X}_N$. -/
lemma controlTrajectory_mem_drmpcFeasibleSet {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {𝕏 : Set (n → ℝ)} {𝕌 : Set (m → ℝ)}
    {𝔻 : Set (n → ℝ)} {M N : ℕ} {K : Fin M → Matrix m n ℝ}
    (hK : IsDeadbeatGainSeq A B M K) (hM1 : 1 ≤ M) (hMN : M ≤ N)
    (h0D : (0 : n → ℝ) ∈ 𝔻) (h0U : (0 : m → ℝ) ∈ tightenedInputSet 𝕌 𝔻 K M)
    {x₀ : n → ℝ} (hx₀ : x₀ ∈ drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K N)
    {u : Fin N → m → ℝ} (hfeas : IsDRMPCFeasible A B 𝕏 𝕌 𝔻 K N x₀ u)
    {j : ℕ} (hj : j ≤ N) :
    Matrix.controlTrajectory A B x₀ (extendInputZero u) j ∈
      drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K N := by
  have hgen : ∀ (k : ℕ) (z : n → ℝ) (v : Fin N → m → ℝ),
      z ∈ drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K N →
      IsDRMPCFeasible A B 𝕏 𝕌 𝔻 K N z v →
      k ≤ N →
      Matrix.controlTrajectory A B z (extendInputZero v) k ∈
        drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K N := by
    intro k
    induction k with
    | zero => intro z _ hz _ _; simpa using hz
    | succ k ih =>
      intro z v _ hv hkN
      have h0N : 0 < N := by omega
      have hstep_eq :
          Matrix.controlTrajectory A B z (extendInputZero v) (k + 1) =
            Matrix.controlTrajectory A B
              (dtStep A B z (v ⟨0, h0N⟩) 0)
              (extendInputZero (shiftedDRMPCInput K v 0)) k := by
        clear ih
        induction k with
        | zero =>
          simp [Matrix.controlTrajectory_succ, dtStep_def, extendInputZero_of_lt v h0N]
        | succ k ihk =>
          rw [Matrix.controlTrajectory_succ, ihk (by omega), Matrix.controlTrajectory_succ,
            extendInputZero_of_lt _ (by omega : k < N), shiftedDRMPCInput_zero]
      rw [hstep_eq]
      obtain ⟨hz1, hv1⟩ := hv.step hK hM1 hMN h0D h0U h0D
      exact ih _ _ ⟨hz1, shiftedDRMPCInput K v 0, hv1⟩ hv1 (Nat.le_of_succ_le hkN)
  exact hgen j x₀ u hx₀ hfeas hj

/-- **Global $\mathcal{K}_\infty$ upper bound on $V_N$**: when $\mathbb{X}, \mathbb{U}$ are
convex polyhedra, $\mathbb{D}$ is compact with $0 \in \mathbb{D}$, $0 \in \mathbb{U}_M$, and
$1 \le M \le N$, there exists $\alpha_2 \in \mathcal{K}_\infty$ such that
$V_N(x_0) \le \alpha_2(\|x_0\|)$ for all $x_0 \in \mathcal{X}_N$. -/
theorem exists_isClassKInf_drmpcValue_le {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {𝕏 : Set (n → ℝ)} {𝕌 : Set (m → ℝ)}
    {𝔻 : Set (n → ℝ)} {M N : ℕ} {K : Fin M → Matrix m n ℝ}
    (hX : TauCeti.IsConvexPolyhedron 𝕏) (hU : TauCeti.IsConvexPolyhedron 𝕌)
    (hD_cpt : IsCompact 𝔻) (hM1 : 1 ≤ M) (hMN : M ≤ N)
    (h0D : (0 : n → ℝ) ∈ 𝔻) (h0U : (0 : m → ℝ) ∈ tightenedInputSet 𝕌 𝔻 K M)
    {ℓ : (n → ℝ) → (m → ℝ) → ℝ} {ε₁ ε₂ : ℝ → ℝ}
    (hℓ : HasStageCostBounds 𝕏 𝕌 ℓ ε₁ ε₂) :
    ∃ α₂ : ℝ → ℝ, ODE.IsClassKInf α₂ ∧
      ∀ x₀ ∈ drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K N, drmpcValue A B 𝕏 𝕌 𝔻 K N ℓ x₀ ≤ α₂ ‖x₀‖ := by
  have hN_pos : 0 < N := by omega
  by_cases h0X_M : (0 : n → ℝ) ∈ tightenedStateSet 𝕏 𝔻 A B K M
  · have h0X : (0 : n → ℝ) ∈ 𝕏 := by
      have hsub := tightenedStateSet_antitone 𝕏 h0D A B K (Nat.zero_le M) h0X_M
      rwa [tightenedStateSet_zero] at hsub
    have hfeas0 : IsDRMPCFeasible A B 𝕏 𝕌 𝔻 K N 0 0 := by
      have hext0 : extendInputZero (0 : Fin N → m → ℝ) = 0 := by
        ext k r
        simp [extendInputZero_def]
      have htraj0 : ∀ k : ℕ, Matrix.controlTrajectory A B (0 : n → ℝ) 0 k = 0 := by
        intro k
        rw [Matrix.controlTrajectory_zero_control, Matrix.mulVec_zero]
      refine ⟨fun j ↦ ?_, fun j ↦ ?_, ?_⟩
      · exact zero_mem_tightenedInputSet_of_mem_M h0D h0U j.1
      · rw [hext0, htraj0]
        exact zero_mem_tightenedStateSet_of_mem_M h0D hM1 h0X_M (j.1 + 1)
      · rw [hext0, htraj0]
    obtain ⟨p, G, h, _, h_poly_iff⟩ :=
      drmpcFeasibleSet_eq_fst_image_matrixPolyhedron A B hX hU ⟨0, h0D⟩ hD_cpt K N
    have h0_poly : (0 : n ⊕ (Fin N × m) → ℝ) ∈ Matrix.matrixPolyhedron G h := by
      rw [h_poly_iff]
      exact ⟨h0X, hfeas0⟩
    obtain ⟨C, hC_pos, hC⟩ := exists_matrixPolyhedron_fst_linear_selection G h h0_poly
    let opA (k : ℕ) : ℝ := ‖(A ^ k).mulVecLin.toContinuousLinearMap‖
    let opAB (k : ℕ) : ℝ := ‖(A ^ k * B).mulVecLin.toContinuousLinearMap‖
    let C_x : ℝ :=
      1 + ∑ j : Fin N, (opA j.1 + C * ∑ r ∈ Finset.range j.1, opAB (j.1 - 1 - r))
    have hCx_ge_one : 1 ≤ C_x := by
      have hsum_nonneg :
          0 ≤ ∑ j : Fin N, (opA j.1 + C * ∑ r ∈ Finset.range j.1, opAB (j.1 - 1 - r)) :=
        Finset.sum_nonneg fun j _ ↦
          add_nonneg (norm_nonneg _)
            (mul_nonneg hC_pos.le (Finset.sum_nonneg fun r _ ↦ norm_nonneg _))
      dsimp [C_x]
      linarith
    have hCx_pos : 0 < C_x := lt_of_lt_of_le zero_lt_one hCx_ge_one
    have hN_pos_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    let α₂ : ℝ → ℝ := fun r ↦ (N : ℝ) * ε₂ (C_x * r)
    have hα₂ : ODE.IsClassKInf α₂ :=
      (hℓ.2.1.comp (ODE.isClassKInf_mul_left hCx_pos)).const_mul hN_pos_real
    refine ⟨α₂, hα₂, fun x₀ hx₀ ↦ ?_⟩
    have hx₀X : x₀ ∈ 𝕏 := hx₀.1
    obtain ⟨u₀, hu₀⟩ := hx₀.2
    let u_vec₀ : Fin N × m → ℝ := fun q ↦ u₀ q.1 q.2
    have h_elim0 : Sum.elim x₀ u_vec₀ ∈ Matrix.matrixPolyhedron G h := by
      rw [h_poly_iff]
      exact ⟨hx₀X, hu₀⟩
    obtain ⟨u_vec, hu_poly, hu_norm⟩ := hC x₀ ⟨u_vec₀, h_elim0⟩
    let u : Fin N → m → ℝ := fun j r ↦ u_vec (j, r)
    have hu_feas : IsDRMPCFeasible A B 𝕏 𝕌 𝔻 K N x₀ u :=
      ((h_poly_iff (Sum.elim x₀ u_vec)).mp hu_poly).2
    have hu_j_norm : ∀ j : Fin N, ‖u j‖ ≤ C * ‖x₀‖ := by
      intro j
      have hj_le : ‖u j‖ ≤ ‖u_vec‖ := by
        rw [pi_norm_le_iff_of_nonneg (norm_nonneg u_vec)]
        intro r
        exact norm_le_pi_norm u_vec (j, r)
      exact hj_le.trans hu_norm
    have hval_le : drmpcValue A B 𝕏 𝕌 𝔻 K N ℓ x₀ ≤ drmpcObjective ℓ A B x₀ u :=
      csInf_le (bddBelow_drmpcObjective h0D hℓ hx₀X) ⟨u, hu_feas, rfl⟩
    have hterm_le : ∀ j ∈ (Finset.univ : Finset (Fin N)),
        ℓ (Matrix.controlTrajectory A B x₀ (extendInputZero u) j.1) (u j) ≤
          ε₂ (C_x * ‖x₀‖) := by
      intro j _
      have huj : u j ∈ 𝕌 := tightenedInputSet_antitone 𝕌 h0D K (Nat.zero_le j.1) (hu_feas.1 j)
      have hxj_mem : Matrix.controlTrajectory A B x₀ (extendInputZero u) j.1 ∈ 𝕏 := by
        rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
        · rw [hj0, Matrix.controlTrajectory_zero]
          exact hx₀X
        · have hprev := hu_feas.2.1 ⟨j.1 - 1, by omega⟩
          rw [Nat.sub_add_cancel hjpos] at hprev
          exact tightenedStateSet_antitone 𝕏 h0D A B K (Nat.zero_le j.1) hprev
      have hxj_norm :
          ‖Matrix.controlTrajectory A B x₀ (extendInputZero u) j.1‖ ≤ C_x * ‖x₀‖ := by
        rw [Matrix.controlTrajectory_eq_pow_add_sum]
        have hA_bound : ‖(A ^ j.1) *ᵥ x₀‖ ≤ opA j.1 * ‖x₀‖ :=
          (A ^ j.1).mulVecLin.toContinuousLinearMap.le_opNorm x₀
        have hsum_bound :
            ‖∑ r ∈ Finset.range j.1, (A ^ (j.1 - 1 - r) * B) *ᵥ extendInputZero u r‖ ≤
              (C * ∑ r ∈ Finset.range j.1, opAB (j.1 - 1 - r)) * ‖x₀‖ := by
          calc ‖∑ r ∈ Finset.range j.1, (A ^ (j.1 - 1 - r) * B) *ᵥ extendInputZero u r‖
              ≤ ∑ r ∈ Finset.range j.1, ‖(A ^ (j.1 - 1 - r) * B) *ᵥ extendInputZero u r‖ :=
                norm_sum_le _ _
            _ ≤ ∑ r ∈ Finset.range j.1, opAB (j.1 - 1 - r) * (C * ‖x₀‖) := by
                refine Finset.sum_le_sum fun r hr ↦ ?_
                have hrN : r < N := lt_trans (Finset.mem_range.mp hr) j.2
                rw [extendInputZero_of_lt u hrN]
                exact ((A ^ (j.1 - 1 - r) * B).mulVecLin.toContinuousLinearMap.le_opNorm
                  (u ⟨r, hrN⟩)).trans
                  (mul_le_mul_of_nonneg_left (hu_j_norm ⟨r, hrN⟩) (norm_nonneg _))
            _ = (C * ∑ r ∈ Finset.range j.1, opAB (j.1 - 1 - r)) * ‖x₀‖ := by
                rw [← Finset.sum_mul]
                ring
        have hcoeff_le :
            opA j.1 + C * ∑ r ∈ Finset.range j.1, opAB (j.1 - 1 - r) ≤ C_x := by
          have hsingle :
              opA j.1 + C * ∑ r ∈ Finset.range j.1, opAB (j.1 - 1 - r) ≤
                ∑ i : Fin N, (opA i.1 + C * ∑ r ∈ Finset.range i.1, opAB (i.1 - 1 - r)) :=
            Finset.single_le_sum
              (f := fun i : Fin N ↦ opA i.1 + C * ∑ r ∈ Finset.range i.1, opAB (i.1 - 1 - r))
              (fun i _ ↦ by dsimp [opA, opAB]; positivity)
              (Finset.mem_univ j)
          dsimp [C_x]
          linarith
        calc ‖(A ^ j.1) *ᵥ x₀ +
                ∑ r ∈ Finset.range j.1, (A ^ (j.1 - 1 - r) * B) *ᵥ extendInputZero u r‖
            ≤ ‖(A ^ j.1) *ᵥ x₀‖ +
                ‖∑ r ∈ Finset.range j.1, (A ^ (j.1 - 1 - r) * B) *ᵥ extendInputZero u r‖ :=
              norm_add_le _ _
          _ ≤ (opA j.1 + C * ∑ r ∈ Finset.range j.1, opAB (j.1 - 1 - r)) * ‖x₀‖ := by
              linarith
          _ ≤ C_x * ‖x₀‖ := mul_le_mul_of_nonneg_right hcoeff_le (norm_nonneg x₀)
      exact (hℓ.2.2 _ hxj_mem _ huj).2.trans
        (hℓ.2.1.isClassK.monotoneOn (norm_nonneg _)
          (mul_nonneg hCx_pos.le (norm_nonneg x₀)) hxj_norm)
    calc drmpcValue A B 𝕏 𝕌 𝔻 K N ℓ x₀
        ≤ drmpcObjective ℓ A B x₀ u := hval_le
      _ ≤ ∑ _j ∈ (Finset.univ : Finset (Fin N)), ε₂ (C_x * ‖x₀‖) := Finset.sum_le_sum hterm_le
      _ = α₂ ‖x₀‖ := by simp [α₂]
  · refine ⟨id, ODE.isClassKInf_id, fun x₀ hx₀ ↦ ?_⟩
    exfalso
    obtain ⟨_, u, _, hx_in, hx_term⟩ := hx₀
    have hlast := hx_in ⟨N - 1, by omega⟩
    rw [Nat.sub_add_cancel hN_pos, hx_term, tightenedStateSet_of_ge 𝕏 𝔻 A B K hM1 hMN] at hlast
    exact h0X_M hlast

end DRMPCValueBounds

/-! ### 2. One-step ISS-Lyapunov decrease and Theorem 17 -/

section DRMPCISSTheorem

private lemma abs_sub_le_of_uniformContinuousOn_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} (hS : Convex ℝ S) {f : E → ℝ}
    (hf : UniformContinuousOn f S) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ S, ∀ q ∈ S, dist q p ≤ R → |f q - f p| ≤ B := by
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.mp hf 1 zero_lt_one
  let R₀ : ℝ := max R 0
  let K_steps : ℕ := Nat.ceil (R₀ / δ) + 1
  have hK_pos : (0 : ℝ) < (K_steps : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  refine ⟨(K_steps : ℝ), hK_pos.le, fun p hp q hq hdist ↦ ?_⟩
  let z : ℕ → E := fun k ↦
    (1 - (k : ℝ) / (K_steps : ℝ)) • p + ((k : ℝ) / (K_steps : ℝ)) • q
  have hz_mem : ∀ k ≤ K_steps, z k ∈ S := by
    intro k hk
    have ht0 : 0 ≤ (k : ℝ) / (K_steps : ℝ) := div_nonneg (Nat.cast_nonneg k) hK_pos.le
    have ht1 : (k : ℝ) / (K_steps : ℝ) ≤ 1 :=
      (div_le_one hK_pos).mpr (Nat.cast_le.mpr hk)
    exact hS hp hq (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 _)
  have hz_step_dist : ∀ k < K_steps, dist (z (k + 1)) (z k) < δ := by
    intro k _
    have hdiff : z (k + 1) - z k = ((K_steps : ℝ)⁻¹) • (q - p) := by
      dsimp [z]
      rw [Nat.cast_succ]
      have : (K_steps : ℝ) ≠ 0 := hK_pos.ne'
      have h1 : (1 - ((k : ℝ) + 1) / (K_steps : ℝ)) - (1 - (k : ℝ) / (K_steps : ℝ)) =
          -((K_steps : ℝ)⁻¹) := by
        field_simp
        ring
      have h2 : ((k : ℝ) + 1) / (K_steps : ℝ) - (k : ℝ) / (K_steps : ℝ) =
          (K_steps : ℝ)⁻¹ := by
        field_simp
        ring
      rw [← sub_add_sub_comm, ← sub_smul, ← sub_smul, h1, h2, neg_smul, add_comm,
        ← sub_eq_add_neg, ← smul_sub]
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hK_pos), ← dist_eq_norm]
    have hR₀_lt : R₀ < (K_steps : ℝ) * δ := by
      have hceil : R₀ / δ ≤ (Nat.ceil (R₀ / δ) : ℝ) := Nat.le_ceil (R₀ / δ)
      have hlt : R₀ / δ < (K_steps : ℝ) := by
        dsimp [K_steps]
        rw [Nat.cast_succ]
        linarith
      exact (div_lt_iff₀ hδ).mp hlt
    have hdist_le : dist q p ≤ R₀ := hdist.trans (le_max_left R 0)
    calc (K_steps : ℝ)⁻¹ * dist q p
        ≤ (K_steps : ℝ)⁻¹ * R₀ := mul_le_mul_of_nonneg_left hdist_le (inv_nonneg.mpr hK_pos.le)
      _ < (K_steps : ℝ)⁻¹ * ((K_steps : ℝ) * δ) :=
        mul_lt_mul_of_pos_left hR₀_lt (inv_pos.mpr hK_pos)
      _ = δ := inv_mul_cancel_left₀ hK_pos.ne' δ
  let g : ℕ → ℝ := fun k ↦ f (z k)
  have hg0 : g 0 = f p := by simp [g, z]
  have hgK : g K_steps = f q := by simp [g, z, hK_pos.ne']
  have htele : f q - f p = ∑ k ∈ Finset.range K_steps, (g (k + 1) - g k) := by
    rw [← hgK, ← hg0, Finset.sum_range_sub g K_steps]
  calc |f q - f p|
      = |∑ k ∈ Finset.range K_steps, (g (k + 1) - g k)| := by rw [htele]
    _ ≤ ∑ k ∈ Finset.range K_steps, |g (k + 1) - g k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range K_steps, (1 : ℝ) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkK : k < K_steps := Finset.mem_range.mp hk
        have hclose := hunif (z (k + 1)) (hz_mem (k + 1) hkK) (z k) (hz_mem k hkK.le)
          (hz_step_dist k hkK)
        rw [Real.dist_eq] at hclose
        exact hclose.le
    _ = (K_steps : ℝ) := by simp

/-- **One-step ISS-Lyapunov decrease of the DRMPC value function $V_N$**:
when $\mathbb{X}$ and $\mathbb{U}$ are convex and $\ell$ is uniformly continuous on
$\mathbb{X} \times \mathbb{U}$, there exists a $\mathcal{K}$-function $\sigma$ such that
$V_N(A x_0 + B \kappa_N(x_0) + d_0) - V_N(x_0) \le -\varepsilon_1(\|x_0\|) + \sigma(\|d_0\|)$
for all $x_0 \in \mathcal{X}_N$ and $d_0 \in \mathbb{D}$. -/
theorem exists_isClassK_drmpcValue_step_le {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {𝕏 : Set (n → ℝ)} {𝕌 : Set (m → ℝ)}
    {𝔻 : Set (n → ℝ)} {M N : ℕ} {K : Fin M → Matrix m n ℝ}
    (hK : IsDeadbeatGainSeq A B M K) (hM1 : 1 ≤ M) (hMN : M ≤ N)
    (h0D : (0 : n → ℝ) ∈ 𝔻) (h0U : (0 : m → ℝ) ∈ tightenedInputSet 𝕌 𝔻 K M)
    (hX_conv : Convex ℝ 𝕏) (hU_conv : Convex ℝ 𝕌)
    {ℓ : (n → ℝ) → (m → ℝ) → ℝ} {ε₁ ε₂ : ℝ → ℝ}
    (hℓ : HasStageCostBounds 𝕏 𝕌 ℓ ε₁ ε₂)
    (hℓ_uc : UniformContinuousOn (Function.uncurry ℓ) (𝕏 ×ˢ 𝕌))
    {κ : (n → ℝ) → (m → ℝ)} (hκ : IsDRMPCFeedbackLaw A B 𝕏 𝕌 𝔻 K N ℓ κ) :
    ∃ σ : ℝ → ℝ, ODE.IsClassK σ ∧
      ∀ x₀ ∈ drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K N, ∀ d₀ ∈ 𝔻,
        drmpcValue A B 𝕏 𝕌 𝔻 K N ℓ (dtStep A B x₀ (κ x₀) d₀) -
          drmpcValue A B 𝕏 𝕌 𝔻 K N ℓ x₀ ≤ -ε₁ ‖x₀‖ + σ ‖d₀‖ := by
  let C_Phi : ℝ := 1 + ∑ i : Fin M, ‖(auxSensMatrix A B K i).mulVecLin.toContinuousLinearMap‖
  let C_K : ℝ := 1 + ∑ i : Fin M, ‖(K i).mulVecLin.toContinuousLinearMap‖
  have hCPhi_pos : 0 < C_Phi := by
    have : 0 ≤ ∑ i : Fin M, ‖(auxSensMatrix A B K i).mulVecLin.toContinuousLinearMap‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp [C_Phi]; linarith
  have hCK_pos : 0 < C_K := by
    have : 0 ≤ ∑ i : Fin M, ‖(K i).mulVecLin.toContinuousLinearMap‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp [C_K]; linarith
  let modSet : ℝ → Set ℝ := fun w ↦
    insert 0 {r : ℝ | ∃ (p q : (n → ℝ) × (m → ℝ)),
      p ∈ 𝕏 ×ˢ 𝕌 ∧ q ∈ 𝕏 ×ˢ 𝕌 ∧ ‖q.1 - p.1‖ ≤ C_Phi * w ∧ ‖q.2 - p.2‖ ≤ C_K * w ∧
      r = |ℓ q.1 q.2 - ℓ p.1 p.2|}
  let ω : ℝ → ℝ := fun w ↦ sSup (modSet w)
  have hXY_conv : Convex ℝ (𝕏 ×ˢ 𝕌) := hX_conv.prod hU_conv
  have hω_bdd : ∀ w, BddAbove (modSet w) := fun w ↦ by
    obtain ⟨B, hB0, hB⟩ := abs_sub_le_of_uniformContinuousOn_convex hXY_conv hℓ_uc
      (max C_Phi C_K * max w 0)
    refine ⟨B, ?_⟩
    rintro r (rfl | ⟨p, q, hp, hq, hx, hu, rfl⟩)
    · exact hB0
    · have hw0 : 0 ≤ w :=
        nonneg_of_mul_nonneg_right ((norm_nonneg (q.1 - p.1)).trans hx) hCPhi_pos
      have hdist : dist q p ≤ max C_Phi C_K * max w 0 := by
        rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
        refine max_le ?_ ?_
        · exact hx.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) hw0).trans
            (mul_le_mul_of_nonneg_left (le_max_left w 0) (by positivity)))
        · exact hu.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) hw0).trans
            (mul_le_mul_of_nonneg_left (le_max_left w 0) (by positivity)))
      exact hB p hp q hq hdist
  have hω_nonneg : ∀ w, 0 ≤ ω w := fun w ↦ le_csSup (hω_bdd w) (Set.mem_insert 0 _)
  have hω_mono : MonotoneOn ω (Set.Ici 0) := by
    intro w₁ _ w₂ _ hle
    refine csSup_le_csSup (hω_bdd w₂) ⟨0, Set.mem_insert 0 _⟩ ?_
    rintro r (rfl | ⟨p, q, hp, hq, hx, hu, rfl⟩)
    · exact Set.mem_insert 0 _
    · exact Or.inr ⟨p, q, hp, hq,
        hx.trans (mul_le_mul_of_nonneg_left hle hCPhi_pos.le),
        hu.trans (mul_le_mul_of_nonneg_left hle hCK_pos.le), rfl⟩
  have hω_tendsto : Filter.Tendsto ω (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.mp hℓ_uc (ε / 2) (half_pos hε)
    refine ⟨min (δ / C_Phi) (δ / C_K), lt_min (div_pos hδ hCPhi_pos) (div_pos hδ hCK_pos),
      fun w hw hdist ↦ ?_⟩
    have hw_pos : 0 < w := Set.mem_Ioi.mp hw
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hw_pos.le] at hdist
    have hw_Phi : C_Phi * w < δ :=
      (mul_lt_mul_of_pos_left (hdist.trans_le (min_le_left _ _)) hCPhi_pos).trans_eq
        (mul_div_cancel₀ δ hCPhi_pos.ne')
    have hw_K : C_K * w < δ :=
      (mul_lt_mul_of_pos_left (hdist.trans_le (min_le_right _ _)) hCK_pos).trans_eq
        (mul_div_cancel₀ δ hCK_pos.ne')
    have hω_le : ω w ≤ ε / 2 := by
      refine csSup_le ⟨0, Set.mem_insert 0 _⟩ ?_
      rintro r (rfl | ⟨p, q, hp, hq, hx, hu, rfl⟩)
      · exact (half_pos hε).le
      · have hdist_pq : dist q p < δ := by
          rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
          exact max_lt (hx.trans_lt hw_Phi) (hu.trans_lt hw_K)
        have hclose := hunif q hq p hp hdist_pq
        rw [Real.dist_eq] at hclose
        exact hclose.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hω_nonneg w)]
    linarith
  obtain ⟨ω_tilde, hω_tilde, hω_le_tilde⟩ :=
    exists_isClassKInf_ge_of_monotoneOn (fun w _ ↦ hω_nonneg w) hω_mono hω_tendsto
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  let σ : ℝ → ℝ := fun w ↦ (M : ℝ) * ω_tilde w + ε₂ (C_Phi * w)
  have hσ : ODE.IsClassK σ :=
    (hω_tilde.isClassK.const_mul hM_pos).add
      (hℓ.2.1.isClassK.comp (ODE.isClassK_mul_left hCPhi_pos))
  refine ⟨σ, hσ, fun x₀ hx₀ d₀ hd₀ ↦ ?_⟩
  obtain ⟨u_star, hopt, hκ_eq⟩ := hκ x₀ hx₀
  have hN_pos : 0 < N := by omega
  have hκx₀ : κ x₀ = u_star ⟨0, hN_pos⟩ := hκ_eq hN_pos
  let x₁ := dtStep A B x₀ (κ x₀) d₀
  let u₁ := shiftedDRMPCInput K u_star d₀
  have hstep_feas : x₁ ∈ 𝕏 ∧ IsDRMPCFeasible A B 𝕏 𝕌 𝔻 K N x₁ u₁ := by
    have hs := hopt.1.step hK hM1 hMN h0D h0U hd₀
    simpa [x₁, u₁, hκx₀] using hs
  have hV_x₁_le : drmpcValue A B 𝕏 𝕌 𝔻 K N ℓ x₁ ≤ drmpcObjective ℓ A B x₁ u₁ :=
    csInf_le (bddBelow_drmpcObjective h0D hℓ hstep_feas.1) ⟨u₁, hstep_feas.2, rfl⟩
  have hV_x₀_eq : drmpcObjective ℓ A B x₀ u_star = drmpcValue A B 𝕏 𝕌 𝔻 K N ℓ x₀ :=
    hopt.objective_eq_drmpcValue
  have h0U_all : (0 : m → ℝ) ∈ 𝕌 :=
    tightenedInputSet_antitone 𝕌 h0D K (Nat.zero_le M) h0U
  have h0X_all : (0 : n → ℝ) ∈ 𝕏 := by
    have hlast := hopt.1.2.1 ⟨N - 1, by omega⟩
    rw [Nat.sub_add_cancel hN_pos, hopt.1.2.2] at hlast
    exact tightenedStateSet_antitone 𝕏 h0D A B K (Nat.zero_le N) hlast
  have hℓ0 : ℓ 0 0 = 0 := hℓ.apply_zero_zero h0X_all h0U_all
  have hcost_id := drmpcObjective_shiftedDRMPCInput_add hK hM1 hMN hℓ0 hopt.1.2.2 d₀
  have hterm_diff :
      ∀ j ∈ (Finset.univ : Finset (Fin M)),
        ℓ (Matrix.controlTrajectory A B x₁ (extendInputZero u₁) j.1) (u₁ ⟨j.1, by omega⟩) -
          ℓ (Matrix.controlTrajectory A B x₀ (extendInputZero u_star) (j.1 + 1))
            (extendInputZero u_star (j.1 + 1)) ≤
          ω ‖d₀‖ + (if j.1 + 1 = N then ε₂ (C_Phi * ‖d₀‖) else 0) := by
    intro j _
    let p : (n → ℝ) × (m → ℝ) :=
      (Matrix.controlTrajectory A B x₀ (extendInputZero u_star) (j.1 + 1),
        extendInputZero u_star (j.1 + 1))
    let q : (n → ℝ) × (m → ℝ) :=
      (Matrix.controlTrajectory A B x₁ (extendInputZero u₁) j.1,
        u₁ ⟨j.1, by omega⟩)
    have hp_mem : p ∈ 𝕏 ×ˢ 𝕌 := by
      refine ⟨?_, ?_⟩
      · have hjN : j.1 < N := lt_of_lt_of_le j.2 hMN
        exact tightenedStateSet_antitone 𝕏 h0D A B K (Nat.zero_le (j.1 + 1))
          (hopt.1.2.1 ⟨j.1, hjN⟩)
      · dsimp [p]
        by_cases hj1N : j.1 + 1 < N
        · rw [extendInputZero_of_lt u_star hj1N]
          exact tightenedInputSet_antitone 𝕌 h0D K (Nat.zero_le _) (hopt.1.1 ⟨j.1 + 1, hj1N⟩)
        · rw [extendInputZero_of_ge u_star (by omega : N ≤ j.1 + 1)]
          exact h0U_all
    have hq_mem : q ∈ 𝕏 ×ˢ 𝕌 := by
      refine ⟨?_, ?_⟩
      · dsimp [q]
        rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
        · rw [hj0, Matrix.controlTrajectory_zero]
          exact hstep_feas.1
        · have hprev := hstep_feas.2.2.1 ⟨j.1 - 1, by omega⟩
          rw [Nat.sub_add_cancel hjpos] at hprev
          exact tightenedStateSet_antitone 𝕏 h0D A B K (Nat.zero_le j.1) hprev
      · exact tightenedInputSet_antitone 𝕌 h0D K (Nat.zero_le _)
          (hstep_feas.2.1 ⟨j.1, by omega⟩)
    have hdx : ‖q.1 - p.1‖ ≤ C_Phi * ‖d₀‖ := by
      dsimp [p, q, x₁, u₁]
      rw [hκx₀, controlTrajectory_shiftedDRMPCInput_eq hK hM1 hMN x₀ u_star d₀ (by omega : j.1 ≤ N)]
      rw [← Matrix.controlTrajectory_succ, add_sub_cancel_left]
      rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
      · simp only [hj0, ↓reduceDIte]
        have h1 : 1 ≤ C_Phi := by
          have hs := Finset.sum_nonneg
            (fun i (_ : i ∈ (Finset.univ : Finset (Fin M))) ↦
              norm_nonneg (auxSensMatrix A B K i).mulVecLin.toContinuousLinearMap)
          dsimp [C_Phi]; linarith
        nlinarith [norm_nonneg d₀]
      · have hj0' : ¬ (j.1 = 0) := Nat.ne_of_gt hjpos
        simp only [hj0', j.2, ↓reduceDIte]
        have hop :=
          (auxSensMatrix A B K ⟨j.1 - 1, by omega⟩).mulVecLin.toContinuousLinearMap.le_opNorm d₀
        have hle_sum :
            ‖(auxSensMatrix A B K ⟨j.1 - 1, by omega⟩).mulVecLin.toContinuousLinearMap‖ ≤
              C_Phi := by
          have hs := Finset.single_le_sum
            (fun i _ ↦ norm_nonneg (auxSensMatrix A B K i).mulVecLin.toContinuousLinearMap)
            (Finset.mem_univ (⟨j.1 - 1, by omega⟩ : Fin M))
          dsimp [C_Phi]; linarith
        exact hop.trans (mul_le_mul_of_nonneg_right hle_sum (norm_nonneg d₀))
    have hdu : ‖q.2 - p.2‖ ≤ C_K * ‖d₀‖ := by
      dsimp [p, q, u₁]
      rw [shiftedDRMPCInput_of_lt K u_star d₀ j.2, add_sub_cancel_left]
      have hop := (K ⟨j.1, j.2⟩).mulVecLin.toContinuousLinearMap.le_opNorm d₀
      have hle_sum : ‖(K ⟨j.1, j.2⟩).mulVecLin.toContinuousLinearMap‖ ≤ C_K := by
        have hs := Finset.single_le_sum
          (fun i _ ↦ norm_nonneg (K i).mulVecLin.toContinuousLinearMap)
          (Finset.mem_univ (⟨j.1, j.2⟩ : Fin M))
        dsimp [C_K]; linarith
      exact hop.trans (mul_le_mul_of_nonneg_right hle_sum (norm_nonneg d₀))
    have hdiff_le_ω : |ℓ q.1 q.2 - ℓ p.1 p.2| ≤ ω ‖d₀‖ :=
      le_csSup (hω_bdd ‖d₀‖) (Or.inr ⟨p, q, hp_mem, hq_mem, hdx, hdu, rfl⟩)
    have hnonneg_if : 0 ≤ (if j.1 + 1 = N then ε₂ (C_Phi * ‖d₀‖) else 0) := by
      split_ifs
      · exact hℓ.2.1.isClassK.nonneg (mul_nonneg hCPhi_pos.le (norm_nonneg d₀))
      · exact le_rfl
    exact (le_abs_self _).trans (hdiff_le_ω.trans (le_add_of_nonneg_right hnonneg_if))
  have hsum_diff :
      (∑ j : Fin M,
        ℓ (Matrix.controlTrajectory A B x₁ (extendInputZero u₁) j.1) (u₁ ⟨j.1, by omega⟩)) -
      (∑ j : Fin M,
        ℓ (Matrix.controlTrajectory A B x₀ (extendInputZero u_star) (j.1 + 1))
          (extendInputZero u_star (j.1 + 1))) ≤
      σ ‖d₀‖ := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ j : Fin M,
          (ℓ (Matrix.controlTrajectory A B x₁ (extendInputZero u₁) j.1) (u₁ ⟨j.1, by omega⟩) -
            ℓ (Matrix.controlTrajectory A B x₀ (extendInputZero u_star) (j.1 + 1))
              (extendInputZero u_star (j.1 + 1)))
        ≤ ∑ j : Fin M, (ω ‖d₀‖ + if j.1 + 1 = N then ε₂ (C_Phi * ‖d₀‖) else 0) :=
          Finset.sum_le_sum hterm_diff
      _ = (M : ℝ) * ω ‖d₀‖ +
            ∑ j : Fin M, (if j.1 + 1 = N then ε₂ (C_Phi * ‖d₀‖) else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ ≤ (M : ℝ) * ω_tilde ‖d₀‖ + ε₂ (C_Phi * ‖d₀‖) := by
          refine add_le_add
            (mul_le_mul_of_nonneg_left (hω_le_tilde ‖d₀‖ (norm_nonneg d₀)) hM_pos.le) ?_
          have hε₂_nn : 0 ≤ ε₂ (C_Phi * ‖d₀‖) :=
            hℓ.2.1.isClassK.nonneg (mul_nonneg hCPhi_pos.le (norm_nonneg d₀))
          by_cases hNM_eq : N = M
          · subst hNM_eq
            have hsingle :
                (∑ j : Fin N, if j.1 + 1 = N then ε₂ (C_Phi * ‖d₀‖) else 0) =
                  ε₂ (C_Phi * ‖d₀‖) := by
              rw [Finset.sum_eq_single ⟨N - 1, by omega⟩]
              · simp [Nat.sub_add_cancel hM1]
              · intro b _ hb
                have hne : b.1 + 1 ≠ N := by
                  intro heq; apply hb; ext; simp; omega
                simp [hne]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
            rw [hsingle]
          · have hlt : M < N := lt_of_le_of_ne hMN (Ne.symm hNM_eq)
            have hzero :
                (∑ j : Fin M, if j.1 + 1 = N then ε₂ (C_Phi * ‖d₀‖) else 0) = 0 := by
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              have hne : j.1 + 1 ≠ N := by have := j.2; omega
              simp [hne]
            rw [hzero]
            exact hε₂_nn
  have hu₀_in : u_star ⟨0, hN_pos⟩ ∈ 𝕌 := by
    simpa [tightenedInputSet_zero] using hopt.1.1 ⟨0, hN_pos⟩
  have hℓ_x₀ : ε₁ ‖x₀‖ ≤ ℓ x₀ (u_star ⟨0, hN_pos⟩) := (hℓ.2.2 x₀ hx₀.1 _ hu₀_in).1
  have hcost_id' :
      drmpcObjective ℓ A B x₁ u₁ + ℓ x₀ (u_star ⟨0, hN_pos⟩) +
        ∑ j : Fin M,
          ℓ (Matrix.controlTrajectory A B x₀ (extendInputZero u_star) (j.1 + 1))
            (extendInputZero u_star (j.1 + 1)) =
      drmpcObjective ℓ A B x₀ u_star +
        ∑ j : Fin M,
          ℓ (Matrix.controlTrajectory A B x₁ (extendInputZero u₁) j.1) (u₁ ⟨j.1, by omega⟩) := by
    simpa [x₁, u₁, hκx₀] using hcost_id
  linarith

/-- **Theorem 17 (`\label{The:Stability}`, input-to-state stability of DRMPC)**:
for convex polyhedra $\mathbb{X}$ and $\mathbb{U}$, compact disturbance set $\mathbb{D}$ with
$0 \in \mathbb{D}$, deadbeat gain sequence `K` of horizon $1 \le M \le N$ with
$0 \in \mathbb{U}_M$, and a stage cost $\ell$ satisfying Assumption 16 (`HasStageCostBounds`)
that is uniformly continuous on $\mathbb{X} \times \mathbb{U}$, the closed-loop system under
the DRMPC feedback law $\kappa_N$ (`IsDRMPCFeedbackLaw`) is input-to-state stable on
$\mathcal{X}_N$. -/
theorem isDiscreteISSOn_drmpc {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {𝕏 : Set (n → ℝ)} {𝕌 : Set (m → ℝ)}
    {𝔻 : Set (n → ℝ)} {M N : ℕ} {K : Fin M → Matrix m n ℝ}
    (hX : TauCeti.IsConvexPolyhedron 𝕏) (hU : TauCeti.IsConvexPolyhedron 𝕌)
    (hD_cpt : IsCompact 𝔻) (hK : IsDeadbeatGainSeq A B M K) (hM1 : 1 ≤ M) (hMN : M ≤ N)
    (h0D : (0 : n → ℝ) ∈ 𝔻) (h0U : (0 : m → ℝ) ∈ tightenedInputSet 𝕌 𝔻 K M)
    {ℓ : (n → ℝ) → (m → ℝ) → ℝ} {ε₁ ε₂ : ℝ → ℝ}
    (hℓ : HasStageCostBounds 𝕏 𝕌 ℓ ε₁ ε₂)
    (hℓ_uc : UniformContinuousOn (Function.uncurry ℓ) (𝕏 ×ˢ 𝕌))
    {κ : (n → ℝ) → (m → ℝ)} (hκ : IsDRMPCFeedbackLaw A B 𝕏 𝕌 𝔻 K N ℓ κ) :
    IsDiscreteISSOn A B κ 𝕏 𝕌 𝔻 (drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K N) := by
  have hrpi := isFeedbackRPISet_drmpcFeasibleSet hK hM1 hMN h0D h0U hκ
  obtain ⟨α₂, hα₂, hV_le⟩ :=
    exists_isClassKInf_drmpcValue_le hX hU hD_cpt hM1 hMN h0D h0U hℓ
  obtain ⟨σ, hσ, hV_step⟩ :=
    exists_isClassK_drmpcValue_step_le hK hM1 hMN h0D h0U hX.convex hU.convex hℓ hℓ_uc hκ
  exact isDiscreteISSOn_of_issLyapunov hrpi (drmpcValue A B 𝕏 𝕌 𝔻 K N ℓ)
    hℓ.1 hα₂ hℓ.1 hσ
    (fun x hx ↦ ⟨drmpcValue_ge_of_mem_drmpcFeasibleSet (by omega) h0D hℓ hx, hV_le x hx⟩)
    hV_step

/-- **Theorem 17 (`\label{The:Stability}`, polytope specialization)**:
when $\mathbb{X}$, $\mathbb{U}$, and $\mathbb{D}$ are convex polytopes (`Convex.IsPolytope`)
and $\ell$ is continuous on $\mathbb{X} \times \mathbb{U}$ satisfying Assumption 16
(`HasStageCostBounds`), the closed-loop DRMPC system is input-to-state stable on
$\mathcal{X}_N$. -/
theorem isDiscreteISSOn_drmpc_of_isPolytope {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {𝕏 : Set (n → ℝ)} {𝕌 : Set (m → ℝ)}
    {𝔻 : Set (n → ℝ)} {M N : ℕ} {K : Fin M → Matrix m n ℝ}
    (hX_poly : Convex.IsPolytope 𝕏) (hU_poly : Convex.IsPolytope 𝕌) (hD_poly : Convex.IsPolytope 𝔻)
    (hK : IsDeadbeatGainSeq A B M K) (hM1 : 1 ≤ M) (hMN : M ≤ N)
    (h0D : (0 : n → ℝ) ∈ 𝔻) (h0U : (0 : m → ℝ) ∈ tightenedInputSet 𝕌 𝔻 K M)
    {ℓ : (n → ℝ) → (m → ℝ) → ℝ} {ε₁ ε₂ : ℝ → ℝ}
    (hℓ : HasStageCostBounds 𝕏 𝕌 ℓ ε₁ ε₂)
    (hℓ_cont : ContinuousOn (Function.uncurry ℓ) (𝕏 ×ˢ 𝕌))
    {κ : (n → ℝ) → (m → ℝ)} (hκ : IsDRMPCFeedbackLaw A B 𝕏 𝕌 𝔻 K N ℓ κ) :
    IsDiscreteISSOn A B κ 𝕏 𝕌 𝔻 (drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K N) :=
  isDiscreteISSOn_drmpc (isConvexPolyhedron_of_isPolytope hX_poly)
    (isConvexPolyhedron_of_isPolytope hU_poly) hD_poly.isCompact hK hM1 hMN h0D h0U hℓ
    ((hX_poly.isCompact.prod hU_poly.isCompact).uniformContinuousOn_of_continuous hℓ_cont) hκ

end DRMPCISSTheorem

end Papers.arxiv_2510_01794
