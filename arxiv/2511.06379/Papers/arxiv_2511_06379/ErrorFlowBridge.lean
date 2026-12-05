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

public import Papers.arxiv_2511_06379.ErrorFlowGenerator
public import Papers.arxiv_2511_06379.MatrixBounds

/-!
# Error-to-Lyapunov Flow Conjugation, Generator Expansion, and Block-Matrix Bound

This module re-exports `ErrorFlowRegularity`, `ErrorFlowConjugation`, and `ErrorFlowGenerator`
(which together cover the sample-path flows, global regularity, coordinate conjugation, and
generator expansion in Steps 1–2 of `thm:pes-ms` in Weber, Strachan, and Ebenbauer,
`arXiv:2511.06379v1`) and proves Step 3 (`QuadraticBound`): Young's inequality upper bound on
`W7Term`, the symmetric block-matrix terms `M21ConstMatrix`, `M21VarMatrix`, `M21Matrix`,
`ROffMatrix`, `RMatrix`, and `RBoundMatrix`, and the quadratic generator upper bound
`multiPoissonJumpGenerator_lyapunov_norm_sq_le`.

## Main declarations

- Re-exported from `ErrorFlowRegularity`: `distGDFlow`, `distGDErrorFlow`, `lyapunovErrorFlow`,
  `errorToLyapunovCLE`, and global continuity, Lipschitz, and baseline bounds.
- Re-exported from `ErrorFlowConjugation`: `distGDErrorFlow_eq_sub_equilibrium`,
  `lyapunovErrorFlow_eq_equiv`, `norm_sq_distGDFlow_sub_equilibrium_le`, and
  `norm_sq_lyapunov_init_le`.
- Re-exported from `ErrorFlowGenerator`: `W1Term`–`W7Term`, $V(s) = \|s\|^2$ regularity and
  growth bounds, and `multiPoissonJumpGenerator_lyapunov_norm_sq_eq`.
- Proved in `QuadraticBound` here: `gammaPrime`, `gammaPrime_const_eq`, `W7Term_le`,
  `M21ConstMatrix`, `M21VarMatrix`, `M21Matrix`, `ROffMatrix`, `RMatrix`, `isHermitian_RMatrix`,
  `RBoundMatrix`, `isHermitian_RBoundMatrix`, `posSemidef_RMatrix_sub_RBoundMatrix`, and
  `multiPoissonJumpGenerator_lyapunov_norm_sq_le`.

## Source correspondence

`src/statements/thm.pes-ms.proof.tex` (`arXiv:2511.06379v1`):
- Step 3 (`eqn:infinitesimal-genarator:W7:upper-bound`, `eqn:M12_def`, `eqn:M22_def`,
  `eqn:gamma_prime_def`, `eqn:R2_def`).
- See `Papers/arxiv_2511_06379/README.md` (`## Formalization Notes`) regarding the symmetrized
  off-diagonal structure of `ROffMatrix` matching `W3Term`.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2511_06379

/-! ### Young Inequality on `W₇` and Symmetric Block-Matrix Bound (`thm:pes-ms`, Step 3) -/

section QuadraticBound

/-- Constant remainder term $\gamma' := \sum_{e=(j,i)} \rho_j^{-1} \|y^*_j\|^2$ from Young's
inequality on $W_7$ (`eqn:gamma_prime_def`). -/
def gammaPrime {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    (ρ : ι → ℝ) : ℝ :=
  ∑ e : CommEdge ι, (ρ e.1.1)⁻¹ *
    (qBlock (quadraticMinimizer Q q) e.1.1 ⬝ᵥ qBlock (quadraticMinimizer Q q) e.1.1)

theorem gammaPrime_def {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ) (ρ : ι → ℝ) :
    gammaPrime Q q ρ = ∑ e : CommEdge ι, (ρ e.1.1)⁻¹ *
      (qBlock (quadraticMinimizer Q q) e.1.1 ⬝ᵥ qBlock (quadraticMinimizer Q q) e.1.1) := by
  unfold gammaPrime; rfl

theorem gammaPrime_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    {ρ : ι → ℝ} (hρ : ∀ j, 0 ≤ ρ j) :
    0 ≤ gammaPrime Q q ρ := by
  rw [gammaPrime_def]
  refine Finset.sum_nonneg fun e _ ↦ mul_nonneg (inv_nonneg.mpr (hρ e.1.1)) ?_
  exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _

private def commEdgeEquivSigma {ι : Type*} : CommEdge ι ≃ (i : ι) × {j : ι // j ≠ i} where
  toFun e := ⟨e.1.2, ⟨e.1.1, e.2⟩⟩
  invFun p := ⟨(p.2.1, p.1), p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma sum_commEdge_eq_sum_sum_ite {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid α] (F : CommEdge ι → α) :
    ∑ e : CommEdge ι, F e = ∑ i : ι, ∑ j : ι, if hj : j = i then 0 else F ⟨(j, i), hj⟩ := by
  refine (Fintype.sum_equiv commEdgeEquivSigma _
    (fun p : (i : ι) × {j : ι // j ≠ i} ↦ F ⟨(p.2.1, p.1), p.2.2⟩) (fun _ ↦ rfl)).trans ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc ∑ j : {j : ι // j ≠ i}, F ⟨(j.1, i), j.2⟩
      = ∑ j ∈ (Finset.univ.filter (fun j : ι ↦ j ≠ i)).attach,
          F ⟨(j.1, i), (Finset.mem_filter.mp j.2).2⟩ :=
          Fintype.sum_equiv (Equiv.subtypeEquivRight fun j ↦ by simp) _ _ (fun _ ↦ rfl)
    _ = ∑ j ∈ Finset.univ.filter (fun j : ι ↦ j ≠ i),
          if hj : j = i then 0 else F ⟨(j, i), hj⟩ := by
          rw [← Finset.sum_attach (s := Finset.univ.filter (fun j : ι ↦ j ≠ i))
            (f := fun j ↦ if hj : j = i then 0 else F ⟨(j, i), hj⟩)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hne : j.1 ≠ i := (Finset.mem_filter.mp j.2).2
          simp [hne]
    _ = ∑ j : ι, if hj : j = i then 0 else F ⟨(j, i), hj⟩ := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : j = i <;> simp [hj]

/-- Exact simplification of `gammaPrime` for uniform weights `ρ = fun _ ↦ ρ₀`:
`γ' = (|ι| - 1) * ρ₀⁻¹ * (y* ⬝ᵥ y*)`. -/
theorem gammaPrime_const_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ) (ρ₀ : ℝ) :
    gammaPrime Q q (fun _ ↦ ρ₀) =
      ((Fintype.card ι - 1 : ℕ) : ℝ) * ρ₀⁻¹ *
        (quadraticMinimizer Q q ⬝ᵥ quadraticMinimizer Q q) := by
  rw [gammaPrime_def, ← Finset.mul_sum]
  let f : ι → ℝ := fun j ↦
    qBlock (quadraticMinimizer Q q) j ⬝ᵥ qBlock (quadraticMinimizer Q q) j
  have hsum_e : (∑ e : CommEdge ι, f e.1.1) = ((Fintype.card ι - 1 : ℕ) : ℝ) * ∑ j : ι, f j := by
    have heq : (∑ e : CommEdge ι, f e.1.1) = ∑ j : ι, ∑ i : ι, if j = i then 0 else f j := by
      rw [sum_commEdge_eq_sum_sum_ite (fun e ↦ f e.1.1), Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
        split_ifs <;> simp_all
    rw [heq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (∑ i : ι, if j = i then (0 : ℝ) else f j) = ∑ _i ∈ Finset.univ.erase j, f j := by
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ if j = i then (0 : ℝ) else f j)
        (Finset.mem_univ j), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_add]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.ne_of_mem_erase hi)
    rw [hj, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ]
  have hdot : (∑ j : ι, f j) = quadraticMinimizer Q q ⬝ᵥ quadraticMinimizer Q q := by
    rw [dotProduct, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by simp [qBlock_apply]
  rw [show (∑ e : CommEdge ι, qBlock (quadraticMinimizer Q q) e.1.1 ⬝ᵥ
    qBlock (quadraticMinimizer Q q) e.1.1) = ∑ e : CommEdge ι, f e.1.1 from rfl, hsum_e, hdot]
  ring

/-- Young's inequality upper bound on $W_7$ (`eqn:infinitesimal-genarator:W7:upper-bound`). -/
theorem W7Term_le {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    (a : CommEdge ι → ℝ → ℝ) {ρ : ι → ℝ} (hρ : ∀ j, 0 < ρ j)
    (t : ℝ) (s : DistGDState ι d) :
    W7Term Q q a t s ≤
      (∑ e : CommEdge ι, ρ e.1.1 * (a e t) ^ 2 * (copyPart s e ⬝ᵥ copyPart s e)) +
        gammaPrime Q q ρ := by
  rw [W7Term_def, gammaPrime_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  have hr : 0 < ρ e.1.1 := hρ e.1.1
  have hr_ne : ρ e.1.1 ≠ 0 := ne_of_gt hr
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hsq : 0 ≤ (ρ e.1.1)⁻¹ *
      (ρ e.1.1 * (a e t * copyPart s e k) + qBlock (quadraticMinimizer Q q) e.1.1 k) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hr.le) (sq_nonneg _)
  have hexp : (ρ e.1.1)⁻¹ *
      (ρ e.1.1 * (a e t * copyPart s e k) + qBlock (quadraticMinimizer Q q) e.1.1 k) ^ 2 =
      ρ e.1.1 * (a e t) ^ 2 * (copyPart s e k * copyPart s e k) +
        (ρ e.1.1)⁻¹ * (qBlock (quadraticMinimizer Q q) e.1.1 k *
          qBlock (quadraticMinimizer Q q) e.1.1 k) +
        2 * (a e t * (copyPart s e k * qBlock (quadraticMinimizer Q q) e.1.1 k)) := by
    field_simp [hr_ne]; ring
  linarith [hsq, hexp]

/-- Time-independent component of the off-diagonal coupling block $\mat{M}_{21}(t)$
(`eqn:M12_def`). -/
def M21ConstMatrix {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) :
    Matrix (CopyCoord ι d) (AgentCoord ι d) ℝ :=
  Matrix.of fun c p ↦ Q ⟨c.1.1.1, c.2⟩ p - if p.1 = c.1.1.2 then Q ⟨c.1.1.1, c.2⟩ p else 0

theorem M21ConstMatrix_def {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) :
    M21ConstMatrix Q =
      Matrix.of fun c p ↦
        Q ⟨c.1.1.1, c.2⟩ p - if p.1 = c.1.1.2 then Q ⟨c.1.1.1, c.2⟩ p else 0 := by
  unfold M21ConstMatrix; rfl

@[simp] theorem M21ConstMatrix_apply {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (c : CopyCoord ι d) (p : AgentCoord ι d) :
    M21ConstMatrix Q c p =
      Q ⟨c.1.1.1, c.2⟩ p - if p.1 = c.1.1.2 then Q ⟨c.1.1.1, c.2⟩ p else 0 := by
  unfold M21ConstMatrix; rfl

/-- Time-varying diagonal-block component of $\mat{M}_{21}(t)$ (`eqn:M12_def`). -/
def M21VarMatrix {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    (a : CommEdge ι → ℝ → ℝ) (t : ℝ) : Matrix (CopyCoord ι d) (AgentCoord ι d) ℝ :=
  Matrix.of fun c p ↦ if (⟨c.1.1.1, c.2⟩ : AgentCoord ι d) = p then a c.1 t else 0

theorem M21VarMatrix_def {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    (a : CommEdge ι → ℝ → ℝ) (t : ℝ) :
    M21VarMatrix (d := d) a t =
      Matrix.of fun c p ↦ if (⟨c.1.1.1, c.2⟩ : AgentCoord ι d) = p then a c.1 t else 0 := by
  unfold M21VarMatrix; rfl

@[simp] theorem M21VarMatrix_apply {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    (a : CommEdge ι → ℝ → ℝ) (t : ℝ) (c : CopyCoord ι d) (p : AgentCoord ι d) :
    M21VarMatrix (d := d) a t c p =
      if (⟨c.1.1.1, c.2⟩ : AgentCoord ι d) = p then a c.1 t else 0 := by
  unfold M21VarMatrix; rfl

/-- Off-diagonal coupling block $\mat{M}_{21}(t) = \mat{M}_{21,c} + \mat{M}_{21,v}(t)$
(`eqn:M12_def`). -/
def M21Matrix {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ)
    (a : CommEdge ι → ℝ → ℝ) (t : ℝ) : Matrix (CopyCoord ι d) (AgentCoord ι d) ℝ :=
  M21ConstMatrix Q + M21VarMatrix a t

theorem M21Matrix_def {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (a : CommEdge ι → ℝ → ℝ) (t : ℝ) :
    M21Matrix Q a t = M21ConstMatrix Q + M21VarMatrix a t := by unfold M21Matrix; rfl

@[simp] theorem M21Matrix_apply {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ)
    (a : CommEdge ι → ℝ → ℝ) (t : ℝ) (c : CopyCoord ι d) (p : AgentCoord ι d) :
    M21Matrix Q a t c p = M21ConstMatrix Q c p + M21VarMatrix a t c p := by
  unfold M21Matrix; rfl

/-- Symmetrized off-diagonal block $\mat{R}_{\mathrm{off}}$ matching $W_3$ in the quadratic
generator upper bound (`eqn:R2_def`). -/
def ROffMatrix {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) :
    Matrix (CopyCoord ι d) (CopyCoord ι d) ℝ :=
  Matrix.of fun c₁ c₂ ↦
    -((if c₂.1.1.2 = c₁.1.1.1 then Q ⟨c₁.1.1.1, c₁.2⟩ ⟨c₂.1.1.1, c₂.2⟩ else 0) +
      (if c₁.1.1.2 = c₂.1.1.1 then Q ⟨c₁.1.1.1, c₁.2⟩ ⟨c₂.1.1.1, c₂.2⟩ else 0))

theorem ROffMatrix_def {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) :
    ROffMatrix Q = Matrix.of fun c₁ c₂ ↦
      -((if c₂.1.1.2 = c₁.1.1.1 then Q ⟨c₁.1.1.1, c₁.2⟩ ⟨c₂.1.1.1, c₂.2⟩ else 0) +
        (if c₁.1.1.2 = c₂.1.1.1 then Q ⟨c₁.1.1.1, c₁.2⟩ ⟨c₂.1.1.1, c₂.2⟩ else 0)) := by
  unfold ROffMatrix; rfl

@[simp] theorem ROffMatrix_apply {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (c₁ c₂ : CopyCoord ι d) :
    ROffMatrix Q c₁ c₂ =
      -((if c₂.1.1.2 = c₁.1.1.1 then Q ⟨c₁.1.1.1, c₁.2⟩ ⟨c₂.1.1.1, c₂.2⟩ else 0) +
        (if c₁.1.1.2 = c₂.1.1.1 then Q ⟨c₁.1.1.1, c₁.2⟩ ⟨c₂.1.1.1, c₂.2⟩ else 0)) := by
  unfold ROffMatrix; rfl

/-- Symmetry of `ROffMatrix Q` when `Q` is real symmetric. -/
theorem isHermitian_ROffMatrix {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    {Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ} (hQ : Q.IsHermitian) :
    (ROffMatrix Q).IsHermitian := by
  ext ⟨e₁, l₁⟩ ⟨e₂, l₂⟩
  have hsym : Q ⟨e₂.1.1, l₂⟩ ⟨e₁.1.1, l₁⟩ = Q ⟨e₁.1.1, l₁⟩ ⟨e₂.1.1, l₂⟩ := by
    simpa using congrArg (fun M : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ ↦
      M ⟨e₁.1.1, l₁⟩ ⟨e₂.1.1, l₂⟩) hQ.eq
  simp only [Matrix.conjTranspose_apply, star_trivial, ROffMatrix_apply, hsym]
  ring

/-- Time-dependent symmetric matrix $\mat{R}(t)$ in $\mat{M}_{22}(t) = \mat{\Lambda} + \mat{R}(t)$
(`eqn:R2_def`). -/
def RMatrix {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (ρ : ι → ℝ)
    (a : CommEdge ι → ℝ → ℝ) (t : ℝ) : Matrix (CopyCoord ι d) (CopyCoord ι d) ℝ :=
  Matrix.diagonal (fun c : CopyCoord ι d ↦ -2 * a c.1 t - ρ c.1.1.1 * (a c.1 t) ^ 2) +
    ROffMatrix Q

theorem RMatrix_def {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (ρ : ι → ℝ)
    (a : CommEdge ι → ℝ → ℝ) (t : ℝ) :
    RMatrix Q ρ a t =
      Matrix.diagonal (fun c : CopyCoord ι d ↦ -2 * a c.1 t - ρ c.1.1.1 * (a c.1 t) ^ 2) +
        ROffMatrix Q := by unfold RMatrix; rfl

@[simp] theorem RMatrix_apply {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (ρ : ι → ℝ)
    (a : CommEdge ι → ℝ → ℝ) (t : ℝ) (c₁ c₂ : CopyCoord ι d) :
    RMatrix Q ρ a t c₁ c₂ =
      Matrix.diagonal (fun c : CopyCoord ι d ↦ -2 * a c.1 t - ρ c.1.1.1 * (a c.1 t) ^ 2) c₁ c₂ +
        ROffMatrix Q c₁ c₂ := by unfold RMatrix; rfl

/-- Symmetry of `RMatrix Q ρ a t` when `Q` is real symmetric. -/
theorem isHermitian_RMatrix {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    {Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ} (ρ : ι → ℝ)
    (a : CommEdge ι → ℝ → ℝ) (t : ℝ) (hQ : Q.IsHermitian) :
    (RMatrix Q ρ a t).IsHermitian := by
  rw [RMatrix_def]
  exact (Matrix.isHermitian_diagonal _).add (isHermitian_ROffMatrix hQ)

/-- Time-independent lower bound matrix $\mat{R}_c$ obtained from $\mat{R}(t)$ by replacing
$a_e(t)$ with its uniform bound $\bar{a}_e$ (Step 4 of `thm:pes-ms`). -/
def RBoundMatrix {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (ρ : ι → ℝ)
    (aBound : CommEdge ι → ℝ) : Matrix (CopyCoord ι d) (CopyCoord ι d) ℝ :=
  RMatrix Q ρ (fun e _ ↦ aBound e) 0

theorem RBoundMatrix_def {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (ρ : ι → ℝ)
    (aBound : CommEdge ι → ℝ) :
    RBoundMatrix Q ρ aBound = RMatrix Q ρ (fun e _ ↦ aBound e) 0 := by unfold RBoundMatrix; rfl

@[simp] theorem RBoundMatrix_apply {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (ρ : ι → ℝ)
    (aBound : CommEdge ι → ℝ) (c₁ c₂ : CopyCoord ι d) :
    RBoundMatrix Q ρ aBound c₁ c₂ = RMatrix Q ρ (fun e _ ↦ aBound e) 0 c₁ c₂ := by
  unfold RBoundMatrix; rfl

/-- Symmetry of `RBoundMatrix Q ρ aBound` when `Q` is real symmetric. -/
theorem isHermitian_RBoundMatrix {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    {Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ} (ρ : ι → ℝ)
    (aBound : CommEdge ι → ℝ) (hQ : Q.IsHermitian) :
    (RBoundMatrix Q ρ aBound).IsHermitian :=
  isHermitian_RMatrix ρ (fun e _ ↦ aBound e) 0 hQ

/-- Uniform Loewner lower bound $\mat{R}(t) \succeq \mat{R}_c$ whenever $|a_e(t)| \le \bar{a}_e$
and $\rho_j \ge 0$ (Step 4 of `thm:pes-ms`). -/
theorem posSemidef_RMatrix_sub_RBoundMatrix {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) {ρ : ι → ℝ} (hρ : ∀ j, 0 ≤ ρ j)
    (a : CommEdge ι → ℝ → ℝ) (aBound : CommEdge ι → ℝ) (t : ℝ)
    (ha : ∀ e, |a e t| ≤ aBound e) :
    (RMatrix Q ρ a t - RBoundMatrix Q ρ aBound).PosSemidef := by
  let diagDiff : CopyCoord ι d → ℝ := fun c ↦
    (-2 * a c.1 t - ρ c.1.1.1 * (a c.1 t) ^ 2) - (-2 * aBound c.1 - ρ c.1.1.1 * (aBound c.1) ^ 2)
  have hdiff : RMatrix Q ρ a t - RBoundMatrix Q ρ aBound = Matrix.diagonal diagDiff := by
    rw [RMatrix_def, RBoundMatrix_def, RMatrix_def]
    ext c₁ c₂
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply, diagDiff]
    split_ifs <;> ring
  let _ : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  rw [hdiff, Matrix.posSemidef_diagonal_iff]
  intro c
  have hle : |a c.1 t| ≤ aBound c.1 := ha c.1
  have hsq : (a c.1 t) ^ 2 ≤ (aBound c.1) ^ 2 := by
    rw [← sq_abs (a c.1 t)]
    exact (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hle)).mpr hle
  have hlin : a c.1 t ≤ aBound c.1 := (le_abs_self _).trans hle
  dsimp [diagDiff]
  nlinarith [hρ c.1.1.1]

/-- Quadratic-form generator upper bound (`thm:pes-ms`, Step 3):
$(\mathcal{L}V)(t, s) \le - s^\top \mat{M}(t) s + \gamma'$ where
$\mat{M}(t) = \mathrm{blockMatrix}(2Q, \mat{M}_{21}(t)^\top, \mat{R}(t), \lambda)$. -/
theorem multiPoissonJumpGenerator_lyapunov_norm_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℕ} {Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ} (hQ : Q.IsHermitian)
    (q : AgentCoord ι d → ℝ) (a : CommEdge ι → ℝ → ℝ) (lam : CommEdge ι → ℝ≥0)
    {ρ : ι → ℝ} (hρ : ∀ j, 0 < ρ j) (t : ℝ) (s : DistGDState ι d) :
    ProbabilityTheory.multiPoissonJumpGenerator (lyapunovDrift Q q a)
        (fun e ↦ lyapunovJump e) lam (fun s ↦ ‖s‖ ^ 2) t s ≤
      -(s.ofLp ⬝ᵥ (blockMatrix ((2 : ℝ) • Q) (M21Matrix Q a t)ᵀ (RMatrix Q ρ a t)
        (fun c ↦ (lam c.1 : ℝ))) *ᵥ s.ofLp) + gammaPrime Q q ρ := by
  rw [multiPoissonJumpGenerator_lyapunov_norm_sq_eq hQ]
  let x : AgentCoord ι d → ℝ := fun p ↦ primalPart s p.1 p.2
  let eVec : CopyCoord ι d → ℝ := fun c ↦ copyPart s c.1 c.2
  have hs_elim : s.ofLp = Sum.elim x eVec := by
    ext (⟨i, k⟩ | ⟨e, k⟩) <;> simp [x, eVec, ← primalPart_apply, ← copyPart_apply]
  have hblock : s.ofLp ⬝ᵥ (blockMatrix ((2 : ℝ) • Q) (M21Matrix Q a t)ᵀ (RMatrix Q ρ a t)
      (fun c ↦ (lam c.1 : ℝ))) *ᵥ s.ofLp =
      2 * (x ⬝ᵥ Q *ᵥ x) +
        2 * (eVec ⬝ᵥ M21ConstMatrix Q *ᵥ x) +
        2 * (eVec ⬝ᵥ M21VarMatrix a t *ᵥ x) +
        (eVec ⬝ᵥ Matrix.diagonal (fun c : CopyCoord ι d ↦ (lam c.1 : ℝ)) *ᵥ eVec) +
        (eVec ⬝ᵥ Matrix.diagonal (fun c : CopyCoord ι d ↦
          -2 * a c.1 t - ρ c.1.1.1 * (a c.1 t) ^ 2) *ᵥ eVec) +
        (eVec ⬝ᵥ ROffMatrix Q *ᵥ eVec) := by
    rw [hs_elim, blockMatrix_def, Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.transpose_transpose]
    have hcross : x ⬝ᵥ (M21Matrix Q a t)ᵀ *ᵥ eVec = eVec ⬝ᵥ M21Matrix Q a t *ᵥ x := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    rw [dotProduct_add, dotProduct_add, hcross, M21Matrix_def, Matrix.add_mulVec,
      dotProduct_add, RMatrix_def, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add,
      dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    ring
  have hm21_const : -(2 * (eVec ⬝ᵥ M21ConstMatrix Q *ᵥ x)) = 2 * W2Term Q s + 2 * W4Term Q s := by
    have hmul (e : CommEdge ι) (l : Fin (d e.1.1)) :
        (M21ConstMatrix Q *ᵥ x) ⟨e, l⟩ =
          (∑ k : ι, (QBlock Q e.1.1 k *ᵥ primalPart s k) l) -
            (QBlock Q e.1.1 e.1.2 *ᵥ primalPart s e.1.2) l := by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
      simp_rw [M21ConstMatrix_apply, sub_mul, Finset.sum_sub_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Matrix.mulVec, dotProduct, QBlock_apply, x]
      · rw [Finset.sum_eq_single e.1.2]
        · simp only [↓reduceIte, Matrix.mulVec, dotProduct, QBlock_apply, x]
        · intro k _ hne
          exact Finset.sum_eq_zero fun r _ ↦ by
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_mul]
        · intro hk; exact absurd (Finset.mem_univ e.1.2) hk
    have hdot : eVec ⬝ᵥ M21ConstMatrix Q *ᵥ x = -W4Term Q s - W2Term Q s := by
      rw [dotProduct, Fintype.sum_sigma, W4Term_def, W2Term_def, neg_neg,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp only [dotProduct, eVec, hmul, mul_sub, Finset.sum_sub_distrib, Finset.sum_apply]
    rw [hdot]; ring
  have hm21_var : -(2 * (eVec ⬝ᵥ M21VarMatrix a t *ᵥ x)) = 2 * W5Term a t s := by
    have hmul (e : CommEdge ι) (l : Fin (d e.1.1)) :
        (M21VarMatrix a t *ᵥ x) ⟨e, l⟩ = a e t * primalPart s e.1.1 l := by
      rw [Matrix.mulVec, dotProduct]
      simp only [M21VarMatrix_apply, ite_mul, zero_mul, x]
      rw [Finset.sum_eq_single (⟨e.1.1, l⟩ : AgentCoord ι d)]
      · simp
      · intro p _ hne; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hne)]
      · intro hp; exact absurd (Finset.mem_univ _) hp
    have hdot : eVec ⬝ᵥ M21VarMatrix a t *ᵥ x = -W5Term a t s := by
      rw [dotProduct, Fintype.sum_sigma, W5Term_def, neg_neg]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp only [dotProduct, Finset.mul_sum, eVec, hmul]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hdot]; ring
  have hdiag :
      -(eVec ⬝ᵥ Matrix.diagonal (fun c : CopyCoord ι d ↦ (lam c.1 : ℝ)) *ᵥ eVec +
          eVec ⬝ᵥ Matrix.diagonal (fun c : CopyCoord ι d ↦
            -2 * a c.1 t - ρ c.1.1.1 * (a c.1 t) ^ 2) *ᵥ eVec) =
        W6Term a lam t s +
          ∑ e : CommEdge ι, ρ e.1.1 * (a e t) ^ 2 * (copyPart s e ⬝ᵥ copyPart s e) := by
    rw [dotProduct, dotProduct, Fintype.sum_sigma, Fintype.sum_sigma, W6Term_def]
    simp only [Matrix.mulVec_diagonal, eVec]
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [dotProduct, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hroff : -(eVec ⬝ᵥ ROffMatrix Q *ᵥ eVec) = W3Term Q s := by
    have hform : eVec ⬝ᵥ ROffMatrix Q *ᵥ eVec =
        -(∑ e₁ : CommEdge ι, ∑ e₂ : CommEdge ι,
            if e₂.1.2 = e₁.1.1 then copyPart s e₁ ⬝ᵥ (QBlock Q e₁.1.1 e₂.1.1 *ᵥ copyPart s e₂)
            else 0) -
          (∑ e₁ : CommEdge ι, ∑ e₂ : CommEdge ι,
            if e₁.1.2 = e₂.1.1 then copyPart s e₁ ⬝ᵥ (QBlock Q e₁.1.1 e₂.1.1 *ᵥ copyPart s e₂)
            else 0) := by
      rw [dotProduct, Fintype.sum_sigma]
      simp only [Matrix.mulVec, dotProduct, ROffMatrix_apply, neg_add, add_mul, mul_add,
        neg_mul, mul_neg, Finset.mul_sum, Fintype.sum_sigma, Finset.sum_add_distrib,
        Finset.sum_neg_distrib, eVec]
      rw [sub_eq_add_neg]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
        split_ifs with h
        · simp only [QBlock_apply]
        · simp
      · congr 1
        refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
        split_ifs with h
        · simp only [QBlock_apply]
        · simp
    have hswap : (∑ e₁ : CommEdge ι, ∑ e₂ : CommEdge ι,
          if e₁.1.2 = e₂.1.1 then copyPart s e₁ ⬝ᵥ (QBlock Q e₁.1.1 e₂.1.1 *ᵥ copyPart s e₂)
          else 0) =
        ∑ e₁ : CommEdge ι, ∑ e₂ : CommEdge ι,
          if e₂.1.2 = e₁.1.1 then copyPart s e₁ ⬝ᵥ (QBlock Q e₁.1.1 e₂.1.1 *ᵥ copyPart s e₂)
          else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e₂ _ ↦ Finset.sum_congr rfl fun e₁ _ ↦ ?_
      split_ifs with h
      · simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, QBlock_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l₂ _ ↦ Finset.sum_congr rfl fun l₁ _ ↦ ?_
        have hsym : Q ⟨e₁.1.1, l₁⟩ ⟨e₂.1.1, l₂⟩ = Q ⟨e₂.1.1, l₂⟩ ⟨e₁.1.1, l₁⟩ := by
          simpa using congrArg (fun M : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ ↦
            M ⟨e₂.1.1, l₂⟩ ⟨e₁.1.1, l₁⟩) hQ.eq
        rw [hsym]; ring
      · rfl
    rw [hform, hswap, W3Term_def]; ring
  have hw7 := W7Term_le Q q a hρ t s
  have hw1 : -(2 * (x ⬝ᵥ Q *ᵥ x)) = W1Term Q s := by rw [W1Term_def]; ring
  linarith [hblock, hm21_const, hm21_var, hdiag, hroff, hw7, hw1]

end QuadraticBound

end Papers.arxiv_2511_06379
