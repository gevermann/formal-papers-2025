module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Di Hou, Tianyun Tang, Kim-Chuan Toh, "A
   Low-rank Augmented Lagrangian Method for Polyhedral-SDP and Moment-SOS Relaxations of
   Polynomial Optimization", arXiv:2512.06359 (v1), https://arxiv.org/abs/2512.06359, DOI:
   https://doi.org/10.1007/s10107-026-02395-5. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06359.Defs
public import Papers.arxiv_2512_06359.ConicReformulation
public import Papers.arxiv_2512_06359.SlackReformulation
public import Papers.arxiv_2512_06359.MomentSOS
public import PaperLib.Optimization.SumOfSquares.FlatTruncation

/-!
# Inequality-Constrained Moment-SOS and Squared-Slack Polyhedral-SDP Equivalence (Theorem 2)

This module formalizes Section 2.2.3 (`\eqref{eq-POPI}`–`\eqref{eq-SDP1-square-reduced}`,
Theorem 2, Figure 2d) of Di Hou, Tianyun Tang, and Kim-Chuan Toh, *A Low-rank Augmented Lagrangian
Method for Polyhedral-SDP and Moment-SOS Relaxations of Polynomial Optimization*
(`arXiv:2512.06359v1`), inside `Papers.arxiv_2512_06359` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Inequality moment-SOS relaxation `(SOS_i)` (`\eqref{eq-SDPI}`)**: `sosIneqFeasibleSet`,
  `sosIneqOptVal`, and `sosIneqOptVal_le_ineqPopOptVal`.
- **Squared-slack moment lifting (`\eqref{eq-SDP1-square}`)**: `SqSlackMomIndex`, `sqSlackMomExp`,
  `boundedConsistencySubspace`, `sqSlackConsistencySubspace`, block extractors `sqSlackBlock11` /
  `sqSlackDiagBlock22`, equality map `sqSlackLinOp`
  (`sqSlackLinOp_eq_zero_iff_momentLocalizingSymm`), and `sqSlackBlkDiag`.
- **Theorem 2 (`\label{eq-SDP1-square-reduced}`, `main.tex:958-976`)**:
  `thm_sdp_sq_slack_equiv_part1`, `thm_sdp_sq_slack_equiv_part2`, `thm_sdp_sq_slack_equiv`, and
  concrete joint non-vacuity `nonvacuity_sosIneq_and_sdpSqSlack`.
-/

public section

namespace Papers.arxiv_2512_06359

open scoped Matrix
open Optimization.SumOfSquares

/-! ### Subsection 2.2.3: Inequality-Constrained Problem and Theorem 2 -/

/-- Feasible set of the $\tau$th-order moment-SOS relaxation `(SOS_i)` (`\eqref{eq-SDPI}`) for
`h : Fin p → MvPolynomial (Fin n) ℝ`. -/
def sosIneqFeasibleSet {n p : ℕ} (τ : ℕ) (h : Fin p → MvPolynomial (Fin n) ℝ) :
    Set (Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ))) :=
  {X | inner ℝ (normMatrix Finset.univ (Finset.mem_univ (leadExp n τ))) X = 1 ∧
    (∀ j : Fin p, momentLocalizingSymm (h j) X ∈ ProperCone.psdCone _) ∧
    X ∈ ProperCone.psdCone _ ∧ X ∈ consistencySubspace Finset.univ}

@[simp] theorem mem_sosIneqFeasibleSet_iff {n p : ℕ} {τ : ℕ}
    {h : Fin p → MvPolynomial (Fin n) ℝ}
    {X : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ))} :
    X ∈ sosIneqFeasibleSet τ h ↔
      inner ℝ (normMatrix Finset.univ (Finset.mem_univ (leadExp n τ))) X = 1 ∧
        (∀ j : Fin p, momentLocalizingSymm (h j) X ∈ ProperCone.psdCone _) ∧
        X ∈ ProperCone.psdCone _ ∧ X ∈ consistencySubspace Finset.univ := Iff.rfl

/-- Optimal value $\zeta^{(1)}$ of the $\tau$th-order moment-SOS relaxation `(SOS_i)`
(`\eqref{eq-SDPI}`). -/
noncomputable def sosIneqOptVal {n p : ℕ} (τ : ℕ)
    (Q0 : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ)))
    (h : Fin p → MvPolynomial (Fin n) ℝ) : EReal :=
  infObjVal (fun X ↦ inner ℝ Q0 X) (sosIneqFeasibleSet τ h)

/-- Lower bound $\zeta^{(1)} \le \zeta_{\mathrm{pop}}$ of `(SOS_i)` against the inequality POP
optimal value on $\mathbb{R}^n$ whenever `Q0` represents $\bar{f}_0$ and
$\tilde{d}_{h_j} \le \tau$. -/
theorem sosIneqOptVal_le_ineqPopOptVal {n p : ℕ} (τ : ℕ)
    {f₀ : MvPolynomial (Fin n) ℝ}
    {Q0 : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ))}
    {h : Fin p → MvPolynomial (Fin n) ℝ}
    (hdeg : ∀ j : Fin p, polyHalfDegree (h j) ≤ τ)
    (hQ0 : ∀ x, MvPolynomial.eval x (homogenizePoly (2 * τ) f₀) =
      inner ℝ Q0 (liftedMonomialMatrix Finset.univ x)) :
    sosIneqOptVal τ Q0 h ≤ ineqPopOptVal Set.univ f₀ h := by
  rw [ineqPopOptVal_def]; dsimp [sosIneqOptVal]; rw [le_infObjVal_iff]
  intro w hw
  let X := liftedMonomialMatrix (Finset.univ : Finset (HomogExp n τ)) (Fin.cons 1 w)
  have hXmem : X ∈ sosIneqFeasibleSet τ h :=
    ⟨by rw [inner_normMatrix_liftedMonomialMatrix]; simp,
     fun j ↦ momentLocalizingSymm_liftedMonomialMatrix_mem_psdCone τ (hdeg j)
       ((mem_ineqPopFeasibleSet_iff.mp hw).2 j),
     liftedMonomialMatrix_mem_psdCone _ _, liftedMonomialMatrix_mem_consistencySubspace _ _⟩
  have hobj : inner ℝ Q0 X = MvPolynomial.eval w f₀ := by
    rw [← hQ0 (Fin.cons 1 w), eval_cons_one_homogenizePoly]
  rw [← hobj, infObjVal_def]; exact sInf_le ⟨X, hXmem, rfl⟩

/-- Extended monomial index type $\bar{\mathcal{A}}$ for $v^{\bar{\mathcal{A}}}(w, s) =
([w]_\tau;\; s_1 [w]_{\tau - \tilde{d}_{h_1}};\; \dots;\; s_p [w]_{\tau - \tilde{d}_{h_p}})$. -/
abbrev SqSlackMomIndex (n τ : ℕ) {p : ℕ} (h : Fin p → MvPolynomial (Fin n) ℝ) : Type :=
  (Finset.univ : Finset (HomogExp n τ)) ⊕
    (Σ j : Fin p, BoundedDegreeIndex (Fin n) (τ - polyHalfDegree (h j)))

/-- Multi-index `(w_exp, s_exp)` associated with `u : SqSlackMomIndex n τ h`: `.inl α` carries
`(α_w, 0)` and `.inr ⟨j, β⟩` carries `(β, e_j)`. -/
noncomputable def sqSlackMomExp {n τ p : ℕ} {h : Fin p → MvPolynomial (Fin n) ℝ} :
    SqSlackMomIndex n τ h → (Fin n →₀ ℕ) × (Fin p →₀ ℕ)
  | .inl α => ((homogUnivBoundedEquiv n τ α).1, 0)
  | .inr ⟨j, β⟩ => (β.1, Finsupp.single j 1)

@[simp] theorem sqSlackMomExp_inl {n τ p : ℕ} {h : Fin p → MvPolynomial (Fin n) ℝ}
    (α : (Finset.univ : Finset (HomogExp n τ))) :
    sqSlackMomExp (h := h) (.inl α) = ((homogUnivBoundedEquiv n τ α).1, 0) := by
  dsimp [sqSlackMomExp]

@[simp] theorem sqSlackMomExp_inr {n τ p : ℕ} {h : Fin p → MvPolynomial (Fin n) ℝ} (j : Fin p)
    (β : BoundedDegreeIndex (Fin n) (τ - polyHalfDegree (h j))) :
    sqSlackMomExp (h := h) (.inr ⟨j, β⟩) = (β.1, Finsupp.single j 1) := by
  dsimp [sqSlackMomExp]

/-- Monomial consistency subspace $\mathcal{L}^{\mathcal{A}_j}$ on degree-`d` moment matrices. -/
def boundedConsistencySubspace (n d : ℕ) :
    Submodule ℝ (Matrix.SymmFrobenius (BoundedDegreeIndex (Fin n) d)) where
  carrier := {M | ∀ β₁ β₂ γ₁ γ₂ : BoundedDegreeIndex (Fin n) d,
    β₁.1 + β₂.1 = γ₁.1 + γ₂.1 → M.toMatrix β₁ β₂ = M.toMatrix γ₁ γ₂}
  add_mem' {M N} hM hN β₁ β₂ γ₁ γ₂ heq := by
    simp only [Set.mem_ofPred_eq, map_add, Matrix.add_apply] at hM hN ⊢
    rw [hM β₁ β₂ γ₁ γ₂ heq, hN β₁ β₂ γ₁ γ₂ heq]
  zero_mem' _ _ _ _ _ := rfl
  smul_mem' c {M} hM β₁ β₂ γ₁ γ₂ heq := by
    simp only [Set.mem_ofPred_eq, map_smul, Matrix.smul_apply, smul_eq_mul] at hM ⊢
    rw [hM β₁ β₂ γ₁ γ₂ heq]

@[simp] theorem mem_boundedConsistencySubspace_iff {n d : ℕ}
    {M : Matrix.SymmFrobenius (BoundedDegreeIndex (Fin n) d)} :
    M ∈ boundedConsistencySubspace n d ↔
      ∀ β₁ β₂ γ₁ γ₂ : BoundedDegreeIndex (Fin n) d,
        β₁.1 + β₂.1 = γ₁.1 + γ₂.1 → M.toMatrix β₁ β₂ = M.toMatrix γ₁ γ₂ := Iff.rfl

theorem momentLocalizingSymm_mem_boundedConsistencySubspace {n τ : ℕ}
    (h : MvPolynomial (Fin n) ℝ)
    (X : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ))) :
    momentLocalizingSymm h X ∈ boundedConsistencySubspace n (τ - polyHalfDegree h) := by
  intro β₁ β₂ γ₁ γ₂ heq; simp only [toMatrix_momentLocalizingSymm_apply, heq]

/-- Extended monomial consistency subspace $\mathcal{L}^{\bar{\mathcal{A}}}$ on
`Matrix.SymmFrobenius (SqSlackMomIndex n τ h)`. -/
def sqSlackConsistencySubspace (n τ : ℕ) {p : ℕ} (h : Fin p → MvPolynomial (Fin n) ℝ) :
    Submodule ℝ (Matrix.SymmFrobenius (SqSlackMomIndex n τ h)) where
  carrier := {Y | ∀ u v u' v' : SqSlackMomIndex n τ h,
    sqSlackMomExp u + sqSlackMomExp v = sqSlackMomExp u' + sqSlackMomExp v' →
      Y.toMatrix u v = Y.toMatrix u' v'}
  add_mem' {Y Z} hY hZ u v u' v' heq := by
    simp only [Set.mem_ofPred_eq, map_add, Matrix.add_apply] at hY hZ ⊢
    rw [hY u v u' v' heq, hZ u v u' v' heq]
  zero_mem' _ _ _ _ _ := rfl
  smul_mem' c {Y} hY u v u' v' heq := by
    simp only [Set.mem_ofPred_eq, map_smul, Matrix.smul_apply, smul_eq_mul] at hY ⊢
    rw [hY u v u' v' heq]

@[simp] theorem mem_sqSlackConsistencySubspace_iff {n τ p : ℕ}
    {h : Fin p → MvPolynomial (Fin n) ℝ} {Y : Matrix.SymmFrobenius (SqSlackMomIndex n τ h)} :
    Y ∈ sqSlackConsistencySubspace n τ h ↔
      ∀ u v u' v' : SqSlackMomIndex n τ h,
        sqSlackMomExp u + sqSlackMomExp v = sqSlackMomExp u' + sqSlackMomExp v' →
          Y.toMatrix u v = Y.toMatrix u' v' := Iff.rfl

/-- Principal `(1, 1)` block $Y^{11}$ corresponding to `[w]_\tau [w]_\tau^\top`. -/
def sqSlackBlock11 {n τ p : ℕ} {h : Fin p → MvPolynomial (Fin n) ℝ}
    (Y : Matrix.SymmFrobenius (SqSlackMomIndex n τ h)) :
    Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ)) :=
  Matrix.SymmFrobenius.ofIsSymm (Y.toMatrix.submatrix Sum.inl Sum.inl)
    (Y.isSymm_toMatrix.submatrix Sum.inl)

@[simp] theorem toMatrix_sqSlackBlock11_apply {n τ p : ℕ} {h : Fin p → MvPolynomial (Fin n) ℝ}
    (Y : Matrix.SymmFrobenius (SqSlackMomIndex n τ h))
    (α β : (Finset.univ : Finset (HomogExp n τ))) :
    (sqSlackBlock11 Y).toMatrix α β = Y.toMatrix (.inl α) (.inl β) := by
  dsimp [sqSlackBlock11]

/-- Principal `(j, j)` diagonal block $Y^{22}_j$ corresponding to
$s_j^2 [w]_{\tau - \tilde{d}_{h_j}} [w]_{\tau - \tilde{d}_{h_j}}^\top$. -/
def sqSlackDiagBlock22 {n τ p : ℕ} {h : Fin p → MvPolynomial (Fin n) ℝ}
    (Y : Matrix.SymmFrobenius (SqSlackMomIndex n τ h)) (j : Fin p) :
    Matrix.SymmFrobenius (BoundedDegreeIndex (Fin n) (τ - polyHalfDegree (h j))) :=
  Matrix.SymmFrobenius.ofIsSymm
    (Y.toMatrix.submatrix (fun β ↦ .inr ⟨j, β⟩) (fun β ↦ .inr ⟨j, β⟩))
    (Y.isSymm_toMatrix.submatrix (fun β ↦ .inr ⟨j, β⟩))

@[simp] theorem toMatrix_sqSlackDiagBlock22_apply {n τ p : ℕ}
    {h : Fin p → MvPolynomial (Fin n) ℝ} (Y : Matrix.SymmFrobenius (SqSlackMomIndex n τ h))
    (j : Fin p) (β₁ β₂ : BoundedDegreeIndex (Fin n) (τ - polyHalfDegree (h j))) :
    (sqSlackDiagBlock22 Y j).toMatrix β₁ β₂ = Y.toMatrix (.inr ⟨j, β₁⟩) (.inr ⟨j, β₂⟩) := by
  dsimp [sqSlackDiagBlock22]

theorem sqSlackBlock11_mem_psdCone {n τ p : ℕ} {h : Fin p → MvPolynomial (Fin n) ℝ}
    {Y : Matrix.SymmFrobenius (SqSlackMomIndex n τ h)} (hY : Y ∈ ProperCone.psdCone _) :
    sqSlackBlock11 Y ∈ ProperCone.psdCone _ :=
  ProperCone.mem_psdCone_iff.mpr ((ProperCone.mem_psdCone_iff.mp hY).submatrix Sum.inl)

theorem sqSlackDiagBlock22_mem_psdCone {n τ p : ℕ} {h : Fin p → MvPolynomial (Fin n) ℝ}
    {Y : Matrix.SymmFrobenius (SqSlackMomIndex n τ h)}
    (hY : Y ∈ ProperCone.psdCone _) (j : Fin p) :
    sqSlackDiagBlock22 Y j ∈ ProperCone.psdCone _ :=
  ProperCone.mem_psdCone_iff.mpr ((ProperCone.mem_psdCone_iff.mp hY).submatrix _)

theorem sqSlackBlock11_mem_consistencySubspace {n τ p : ℕ} {h : Fin p → MvPolynomial (Fin n) ℝ}
    {Y : Matrix.SymmFrobenius (SqSlackMomIndex n τ h)}
    (hY : Y ∈ sqSlackConsistencySubspace n τ h) :
    sqSlackBlock11 Y ∈ consistencySubspace Finset.univ := by
  rw [mem_consistencySubspace_iff]; intro α β γ δ heq
  rw [toMatrix_sqSlackBlock11_apply, toMatrix_sqSlackBlock11_apply]
  refine mem_sqSlackConsistencySubspace_iff.mp hY (.inl α) (.inl β) (.inl γ) (.inl δ)
    (Prod.ext (Finsupp.ext fun i ↦ ?_) (by simp))
  simpa only [sqSlackMomExp_inl, Prod.fst_add, Finsupp.add_apply, homogUnivBoundedEquiv_apply_val]
    using DFunLike.congr_fun heq i.succ

theorem sqSlackDiagBlock22_mem_boundedConsistencySubspace {n τ p : ℕ}
    {h : Fin p → MvPolynomial (Fin n) ℝ} {Y : Matrix.SymmFrobenius (SqSlackMomIndex n τ h)}
    (hY : Y ∈ sqSlackConsistencySubspace n τ h) (j : Fin p) :
    sqSlackDiagBlock22 Y j ∈ boundedConsistencySubspace n (τ - polyHalfDegree (h j)) := by
  intro β₁ β₂ γ₁ γ₂ heq
  rw [toMatrix_sqSlackDiagBlock22_apply, toMatrix_sqSlackDiagBlock22_apply]
  refine mem_sqSlackConsistencySubspace_iff.mp hY
    (.inr ⟨j, β₁⟩) (.inr ⟨j, β₂⟩) (.inr ⟨j, γ₁⟩) (.inr ⟨j, γ₂⟩) ?_
  simp only [sqSlackMomExp_inr, Prod.mk_add_mk, heq]

/-- Linear equality map $\mathcal{H}_j(Y)$ (`\eqref{eq-SDP1-square}`) encoding
$(h_j(w) - s_j^2)[w]_{2(\tau - \tilde{d}_{h_j})} = 0$ entrywise on
`γ : BoundedDegreeIndex (Fin n) (2 * (τ - polyHalfDegree (h j)))`. -/
noncomputable def sqSlackLinOp {n τ p : ℕ} (h : Fin p → MvPolynomial (Fin n) ℝ)
    (Y : Matrix.SymmFrobenius (SqSlackMomIndex n τ h)) (j : Fin p)
    (γ : BoundedDegreeIndex (Fin n) (2 * (τ - polyHalfDegree (h j)))) : ℝ :=
  let sp := exists_boundedDegreeIndex_add_eq γ
  rieszMapOfConsistent (sqSlackBlock11 Y) (h j * MvPolynomial.monomial γ.1 1) -
    (sqSlackDiagBlock22 Y j).toMatrix sp.choose sp.choose_spec.choose

/-- When `sqSlackDiagBlock22 Y j` satisfies monomial consistency, $\mathcal{H}_j(Y) = 0$ is
equivalent to $\mathcal{M}_{h_j}(Y^{11}) = Y^{22}_j$. -/
theorem sqSlackLinOp_eq_zero_iff_momentLocalizingSymm {n τ p : ℕ}
    {h : Fin p → MvPolynomial (Fin n) ℝ} {Y : Matrix.SymmFrobenius (SqSlackMomIndex n τ h)}
    {j : Fin p}
    (hcons : sqSlackDiagBlock22 Y j ∈ boundedConsistencySubspace n (τ - polyHalfDegree (h j))) :
    sqSlackLinOp h Y j = 0 ↔ momentLocalizingSymm (h j) (sqSlackBlock11 Y) =
      sqSlackDiagBlock22 Y j := by
  refine ⟨fun h0 ↦ ?_, fun heq ↦ funext fun γ ↦ ?_⟩
  · ext β₁ β₂; rw [toMatrix_momentLocalizingSymm_apply]
    have hdeg : (β₁.1 + β₂.1).degree ≤ 2 * (τ - polyHalfDegree (h j)) := by
      rw [map_add]; have := β₁.2; have := β₂.2; omega
    let γ : BoundedDegreeIndex (Fin n) (2 * (τ - polyHalfDegree (h j))) := ⟨β₁.1 + β₂.1, hdeg⟩
    have hγ := congrFun h0 γ; dsimp only [sqSlackLinOp, Pi.zero_apply] at hγ
    rw [sub_eq_zero] at hγ
    exact hγ.trans (hcons _ _ β₁ β₂ (exists_boundedDegreeIndex_add_eq γ).choose_spec.choose_spec)
  · dsimp only [sqSlackLinOp, Pi.zero_apply]; rw [← heq, toMatrix_momentLocalizingSymm_apply,
      (exists_boundedDegreeIndex_add_eq γ).choose_spec.choose_spec, sub_self]

private noncomputable def sqSlackBlkMat {n τ p : ℕ} {h : Fin p → MvPolynomial (Fin n) ℝ}
    (X : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ)))
    (M : ∀ j : Fin p,
      Matrix.SymmFrobenius (BoundedDegreeIndex (Fin n) (τ - polyHalfDegree (h j)))) :
    Matrix (SqSlackMomIndex n τ h) (SqSlackMomIndex n τ h) ℝ :=
  Matrix.of fun u v ↦ match u, v with
    | .inl α, .inl β => X.toMatrix α β
    | .inr ⟨j, β₁⟩, .inr ⟨k, β₂⟩ =>
        if hjk : j = k then (M j).toMatrix β₁ (hjk ▸ β₂) else 0
    | _, _ => 0

private theorem isSymm_sqSlackBlkMat {n τ p : ℕ} {h : Fin p → MvPolynomial (Fin n) ℝ}
    (X : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ)))
    (M : ∀ j : Fin p,
      Matrix.SymmFrobenius (BoundedDegreeIndex (Fin n) (τ - polyHalfDegree (h j)))) :
    (sqSlackBlkMat X M).IsSymm := by
  ext (α | ⟨j, β₁⟩) (β | ⟨k, β₂⟩) <;>
    simp only [Matrix.transpose_apply, sqSlackBlkMat, Matrix.of_apply]
  · exact X.toMatrix_apply_comm β α
  · by_cases hjk : k = j
    · subst hjk; simp [(M _).toMatrix_apply_comm]
    · simp [hjk, Ne.symm hjk]

/-- Block-diagonal symmetric matrix $\mathrm{blkdiag}(X, M_1, \dots, M_p)$ in
`Matrix.SymmFrobenius (SqSlackMomIndex n τ h)`. -/
noncomputable def sqSlackBlkDiag {n τ p : ℕ} {h : Fin p → MvPolynomial (Fin n) ℝ}
    (X : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ)))
    (M : ∀ j : Fin p,
      Matrix.SymmFrobenius (BoundedDegreeIndex (Fin n) (τ - polyHalfDegree (h j)))) :
    Matrix.SymmFrobenius (SqSlackMomIndex n τ h) :=
  Matrix.SymmFrobenius.ofIsSymm (sqSlackBlkMat X M) (isSymm_sqSlackBlkMat X M)

private theorem toMatrix_sqSlackBlkDiag_apply {n τ p : ℕ} {h : Fin p → MvPolynomial (Fin n) ℝ}
    (X : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ)))
    (M : ∀ j : Fin p,
      Matrix.SymmFrobenius (BoundedDegreeIndex (Fin n) (τ - polyHalfDegree (h j))))
    (u v : SqSlackMomIndex n τ h) :
    (sqSlackBlkDiag X M).toMatrix u v = sqSlackBlkMat X M u v :=
  congrFun (congrFun (Matrix.SymmFrobenius.toMatrix_ofIsSymm _ _) u) v

@[simp] theorem toMatrix_sqSlackBlkDiag_inl_inl {n τ p : ℕ}
    {h : Fin p → MvPolynomial (Fin n) ℝ}
    (X : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ)))
    (M : ∀ j : Fin p,
      Matrix.SymmFrobenius (BoundedDegreeIndex (Fin n) (τ - polyHalfDegree (h j))))
    (α β : (Finset.univ : Finset (HomogExp n τ))) :
    (sqSlackBlkDiag X M).toMatrix (.inl α) (.inl β) = X.toMatrix α β :=
  toMatrix_sqSlackBlkDiag_apply X M (.inl α) (.inl β)

@[simp] theorem toMatrix_sqSlackBlkDiag_inr_inr {n τ p : ℕ}
    {h : Fin p → MvPolynomial (Fin n) ℝ}
    (X : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ)))
    (M : ∀ j : Fin p,
      Matrix.SymmFrobenius (BoundedDegreeIndex (Fin n) (τ - polyHalfDegree (h j))))
    (j : Fin p) (β₁ β₂ : BoundedDegreeIndex (Fin n) (τ - polyHalfDegree (h j))) :
    (sqSlackBlkDiag X M).toMatrix (.inr ⟨j, β₁⟩) (.inr ⟨j, β₂⟩) = (M j).toMatrix β₁ β₂ := by
  rw [toMatrix_sqSlackBlkDiag_apply]; dsimp [sqSlackBlkMat]; simp

@[simp] theorem toMatrix_sqSlackBlkDiag_inl_inr {n τ p : ℕ}
    {h : Fin p → MvPolynomial (Fin n) ℝ}
    (X : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ)))
    (M : ∀ j : Fin p,
      Matrix.SymmFrobenius (BoundedDegreeIndex (Fin n) (τ - polyHalfDegree (h j))))
    (α : (Finset.univ : Finset (HomogExp n τ))) (j : Fin p)
    (β : BoundedDegreeIndex (Fin n) (τ - polyHalfDegree (h j))) :
    (sqSlackBlkDiag X M).toMatrix (.inl α) (.inr ⟨j, β⟩) = 0 :=
  toMatrix_sqSlackBlkDiag_apply X M (.inl α) (.inr ⟨j, β⟩)

@[simp] theorem toMatrix_sqSlackBlkDiag_inr_inl {n τ p : ℕ}
    {h : Fin p → MvPolynomial (Fin n) ℝ}
    (X : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ)))
    (M : ∀ j : Fin p,
      Matrix.SymmFrobenius (BoundedDegreeIndex (Fin n) (τ - polyHalfDegree (h j))))
    (j : Fin p) (β : BoundedDegreeIndex (Fin n) (τ - polyHalfDegree (h j)))
    (α : (Finset.univ : Finset (HomogExp n τ))) :
    (sqSlackBlkDiag X M).toMatrix (.inr ⟨j, β⟩) (.inl α) = 0 :=
  toMatrix_sqSlackBlkDiag_apply X M (.inr ⟨j, β⟩) (.inl α)

private theorem toMatrix_sqSlackBlkDiag_inr_inr_of_ne {n τ p : ℕ}
    {h : Fin p → MvPolynomial (Fin n) ℝ}
    (X : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ)))
    (M : ∀ j : Fin p,
      Matrix.SymmFrobenius (BoundedDegreeIndex (Fin n) (τ - polyHalfDegree (h j))))
    {j k : Fin p} (hjk : j ≠ k)
    (β₁ : BoundedDegreeIndex (Fin n) (τ - polyHalfDegree (h j)))
    (β₂ : BoundedDegreeIndex (Fin n) (τ - polyHalfDegree (h k))) :
    (sqSlackBlkDiag X M).toMatrix (.inr ⟨j, β₁⟩) (.inr ⟨k, β₂⟩) = 0 := by
  rw [toMatrix_sqSlackBlkDiag_apply]; dsimp [sqSlackBlkMat]
  exact dite_eq_right_iff.mpr (fun h ↦ (hjk h).elim)

@[simp] theorem sqSlackBlock11_sqSlackBlkDiag {n τ p : ℕ} {h : Fin p → MvPolynomial (Fin n) ℝ}
    (X : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ)))
    (M : ∀ j : Fin p,
      Matrix.SymmFrobenius (BoundedDegreeIndex (Fin n) (τ - polyHalfDegree (h j)))) :
    sqSlackBlock11 (sqSlackBlkDiag X M) = X := by ext α β; simp

@[simp] theorem sqSlackDiagBlock22_sqSlackBlkDiag {n τ p : ℕ}
    {h : Fin p → MvPolynomial (Fin n) ℝ}
    (X : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ)))
    (M : ∀ j : Fin p,
      Matrix.SymmFrobenius (BoundedDegreeIndex (Fin n) (τ - polyHalfDegree (h j)))) (j : Fin p) :
    sqSlackDiagBlock22 (sqSlackBlkDiag X M) j = M j := by ext β₁ β₂; simp

theorem sqSlackBlkDiag_mem_psdCone_iff {n τ p : ℕ} {h : Fin p → MvPolynomial (Fin n) ℝ}
    (X : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ)))
    (M : ∀ j : Fin p,
      Matrix.SymmFrobenius (BoundedDegreeIndex (Fin n) (τ - polyHalfDegree (h j)))) :
    sqSlackBlkDiag X M ∈ ProperCone.psdCone _ ↔
      X ∈ ProperCone.psdCone _ ∧ ∀ j, M j ∈ ProperCone.psdCone _ := by
  refine ⟨fun hY ↦ ⟨by simpa using sqSlackBlock11_mem_psdCone hY,
    fun j ↦ by simpa using sqSlackDiagBlock22_mem_psdCone hY j⟩, fun ⟨hX, hM⟩ ↦ ?_⟩
  rw [ProperCone.mem_psdCone_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(sqSlackBlkDiag X M).isHermitian_toMatrix, fun v ↦ ?_⟩
  have hXpsd : 0 ≤ ∑ α, v (.inl α) * ∑ β, X.toMatrix α β * v (.inl β) := by
    simpa only [star_trivial, dotProduct, Matrix.mulVec] using
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp (ProperCone.mem_psdCone_iff.mp hX)).2
        (fun α ↦ v (.inl α))
  have hMpsd : ∀ j, 0 ≤ ∑ β₁, v (.inr ⟨j, β₁⟩) *
      ∑ β₂, (M j).toMatrix β₁ β₂ * v (.inr ⟨j, β₂⟩) := fun j ↦ by
    simpa only [star_trivial, dotProduct, Matrix.mulVec] using
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp (ProperCone.mem_psdCone_iff.mp (hM j))).2
        (fun β ↦ v (.inr ⟨j, β⟩))
  have hsplit : star v ⬝ᵥ (sqSlackBlkDiag X M).toMatrix *ᵥ v =
      (∑ α, v (.inl α) * ∑ β, X.toMatrix α β * v (.inl β)) +
        ∑ j, ∑ β₁, v (.inr ⟨j, β₁⟩) * ∑ β₂, (M j).toMatrix β₁ β₂ * v (.inr ⟨j, β₂⟩) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fintype.sum_sigma]
    congr 1
    · exact Finset.sum_congr rfl fun α _ ↦ by
        simp [toMatrix_sqSlackBlkDiag_inl_inr, toMatrix_sqSlackBlkDiag_inl_inl]
    · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun β₁ _ ↦ ?_
      rw [Finset.sum_eq_zero (fun _ _ ↦ by simp), zero_add, Finset.sum_eq_single j]
      · simp
      · exact fun k _ hkj ↦ Finset.sum_eq_zero fun _ _ ↦ by
          rw [toMatrix_sqSlackBlkDiag_inr_inr_of_ne X M hkj.symm, zero_mul]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
  rw [hsplit]; exact add_nonneg hXpsd (Finset.sum_nonneg fun j _ ↦ hMpsd j)

theorem sqSlackBlkDiag_mem_sqSlackConsistencySubspace_iff {n τ p : ℕ}
    {h : Fin p → MvPolynomial (Fin n) ℝ}
    (X : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ)))
    (M : ∀ j : Fin p,
      Matrix.SymmFrobenius (BoundedDegreeIndex (Fin n) (τ - polyHalfDegree (h j)))) :
    sqSlackBlkDiag X M ∈ sqSlackConsistencySubspace n τ h ↔
      X ∈ consistencySubspace Finset.univ ∧
        ∀ j, M j ∈ boundedConsistencySubspace n (τ - polyHalfDegree (h j)) := by
  refine ⟨fun hY ↦ ⟨by simpa using sqSlackBlock11_mem_consistencySubspace hY,
    fun j ↦ by simpa using sqSlackDiagBlock22_mem_boundedConsistencySubspace hY j⟩,
    fun ⟨hX, hM⟩ u v u' v' heq ↦ ?_⟩
  have hdeg := congrArg (fun z : (Fin n →₀ ℕ) × (Fin p →₀ ℕ) ↦ z.2.degree) heq
  have hs : ∀ u : SqSlackMomIndex n τ h, (sqSlackMomExp u).2.degree = match u with
      | .inl _ => 0 | .inr _ => 1 := by rintro (α | ⟨j, β⟩) <;> simp [sqSlackMomExp]
  simp only [Prod.snd_add, map_add, hs] at hdeg
  rcases u with α | ⟨j, β₁⟩ <;> rcases v with β | ⟨k, β₂⟩ <;>
    rcases u' with α' | ⟨j', γ₁⟩ <;> rcases v' with β' | ⟨k', γ₂⟩ <;> simp only at hdeg <;>
    try omega
  · exact mem_consistencySubspace_iff.mp hX α β α' β' (by
      have hf := congrArg Prod.fst heq; refine Finsupp.ext fun q ↦ Fin.cases ?_ (fun i ↦ ?_) q
      · have hα := fin_homog_sum_eq α.1; have hβ := fin_homog_sum_eq β.1
        have hα' := fin_homog_sum_eq α'.1; have hβ' := fin_homog_sum_eq β'.1
        have hsf := congrArg (fun f : Fin n →₀ ℕ ↦ ∑ i : Fin n, f i) hf
        simp only [Prod.fst_add, sqSlackMomExp_inl, Finsupp.add_apply, Finset.sum_add_distrib,
          homogUnivBoundedEquiv_apply_val] at hsf
        simp only [Finsupp.add_apply]; omega
      · simpa only [Prod.fst_add, sqSlackMomExp_inl, Finsupp.add_apply,
          homogUnivBoundedEquiv_apply_val] using DFunLike.congr_fun hf i)
  · simp only [toMatrix_sqSlackBlkDiag_inl_inr]
  · simp only [toMatrix_sqSlackBlkDiag_inl_inr, toMatrix_sqSlackBlkDiag_inr_inl]
  · simp only [toMatrix_sqSlackBlkDiag_inr_inl, toMatrix_sqSlackBlkDiag_inl_inr]
  · simp only [toMatrix_sqSlackBlkDiag_inr_inl]
  · have hsnd := congrArg Prod.snd heq; have hfst := congrArg Prod.fst heq
    simp only [Prod.snd_add, Prod.fst_add, sqSlackMomExp_inr] at hsnd hfst
    have hsingle : ∀ a b c d : Fin p,
        Finsupp.single a 1 + Finsupp.single b 1 = Finsupp.single c 1 + Finsupp.single d 1 →
          a = b → a = c ∧ a = d := fun a b c d he h0 ↦ by
      subst h0; have hv := DFunLike.congr_fun he a
      rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same] at hv
      have hc : ∀ x y : Fin p, 1 + 1 = Finsupp.single x 1 a + Finsupp.single y 1 a →
          a = x := fun x y hxy ↦ by
        by_contra hne
        have hy : (Finsupp.single y 1 : Fin p →₀ ℕ) a ≤ 1 := by by_cases ha : y = a <;> simp [ha]
        have hx : (Finsupp.single x 1 : Fin p →₀ ℕ) a = 0 := by simp [Ne.symm hne]
        rw [hx, zero_add] at hxy; omega
      exact ⟨hc c d hv, hc d c (add_comm (Finsupp.single c 1 a) _ ▸ hv)⟩
    by_cases hjk : j = k
    · obtain ⟨rfl, rfl⟩ := hsingle j k j' k' hsnd hjk; subst hjk
      simp only [toMatrix_sqSlackBlkDiag_inr_inr]; exact hM j β₁ β₂ γ₁ γ₂ hfst
    · have hj'k' : j' ≠ k' := fun h0 ↦ by
        obtain ⟨h1, h2⟩ := hsingle j' k' j k hsnd.symm h0; exact hjk (h1.symm.trans h2)
      rw [toMatrix_sqSlackBlkDiag_inr_inr_of_ne X M hjk,
        toMatrix_sqSlackBlkDiag_inr_inr_of_ne X M hj'k']

/-- Feasible set of `(SDP_i^{sq})` (`\eqref{eq-SDP1-square}`). -/
noncomputable def sdpSqSlackFeasibleSet {n p : ℕ} (τ : ℕ) (h : Fin p → MvPolynomial (Fin n) ℝ) :
    Set (Matrix.SymmFrobenius (SqSlackMomIndex n τ h)) :=
  {Y | inner ℝ (normMatrix Finset.univ (Finset.mem_univ (leadExp n τ))) (sqSlackBlock11 Y) = 1 ∧
    (∀ j : Fin p, sqSlackLinOp h Y j = 0) ∧
    Y ∈ ProperCone.psdCone _ ∧ Y ∈ sqSlackConsistencySubspace n τ h}

/-- Optimal value $\zeta^{(2)}$ of `(SDP_i^{sq})` (`\eqref{eq-SDP1-square}`). -/
noncomputable def sdpSqSlackOptVal {n p : ℕ} (τ : ℕ)
    (Q0 : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ)))
    (h : Fin p → MvPolynomial (Fin n) ℝ) : EReal :=
  infObjVal (fun Y ↦ inner ℝ Q0 (sqSlackBlock11 Y)) (sdpSqSlackFeasibleSet τ h)

/-- Feasible set of the reduced block formulation `\eqref{eq-SDP1-square-reduced}` over pairs
`(Y11, Y22)`. -/
def sdpSqSlackReducedFeasibleSet {n p : ℕ} (τ : ℕ) (h : Fin p → MvPolynomial (Fin n) ℝ) :
    Set (Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ)) ×
      (∀ j : Fin p, Matrix.SymmFrobenius (BoundedDegreeIndex (Fin n)
        (τ - polyHalfDegree (h j))))) :=
  {pY | inner ℝ (normMatrix Finset.univ (Finset.mem_univ (leadExp n τ))) pY.1 = 1 ∧
    (∀ j : Fin p, momentLocalizingSymm (h j) pY.1 = pY.2 j) ∧
    pY.1 ∈ ProperCone.psdCone _ ∧ pY.1 ∈ consistencySubspace Finset.univ ∧
    (∀ j : Fin p, pY.2 j ∈ ProperCone.psdCone _ ∧
      pY.2 j ∈ boundedConsistencySubspace n (τ - polyHalfDegree (h j)))}

/-- Optimal value of the reduced block formulation `\eqref{eq-SDP1-square-reduced}`. -/
noncomputable def sdpSqSlackReducedOptVal {n p : ℕ} (τ : ℕ)
    (Q0 : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ)))
    (h : Fin p → MvPolynomial (Fin n) ℝ) : EReal :=
  infObjVal (fun pY ↦ inner ℝ Q0 pY.1) (sdpSqSlackReducedFeasibleSet τ h)

private theorem sqSlackBlkDiag_mem_sdpSqSlackFeasibleSet {n p : ℕ} {τ : ℕ}
    {h : Fin p → MvPolynomial (Fin n) ℝ}
    {Y11 : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ))}
    {Y22 : ∀ j : Fin p,
      Matrix.SymmFrobenius (BoundedDegreeIndex (Fin n) (τ - polyHalfDegree (h j)))}
    (hnorm : inner ℝ (normMatrix Finset.univ (Finset.mem_univ (leadExp n τ))) Y11 = 1)
    (hM : ∀ j, momentLocalizingSymm (h j) Y11 = Y22 j)
    (h11psd : Y11 ∈ ProperCone.psdCone _) (h11cons : Y11 ∈ consistencySubspace Finset.univ)
    (h22 : ∀ j, Y22 j ∈ ProperCone.psdCone _ ∧
      Y22 j ∈ boundedConsistencySubspace n (τ - polyHalfDegree (h j))) :
    sqSlackBlkDiag Y11 Y22 ∈ sdpSqSlackFeasibleSet τ h := by
  have hYcons := (sqSlackBlkDiag_mem_sqSlackConsistencySubspace_iff Y11 Y22).mpr
    ⟨h11cons, fun j ↦ (h22 j).2⟩
  refine ⟨by simpa using hnorm, fun j ↦ (sqSlackLinOp_eq_zero_iff_momentLocalizingSymm
      (sqSlackDiagBlock22_mem_boundedConsistencySubspace hYcons j)).mpr (by simp [hM j]),
    (sqSlackBlkDiag_mem_psdCone_iff Y11 Y22).mpr ⟨h11psd, fun j ↦ (h22 j).1⟩, hYcons⟩

/-- **Theorem 2, Part (1) (`main.tex:958-960`)**: The inequality-constrained moment-SOS
relaxation `(SOS_i)` and `(SDP_i^{sq})` have equal optimal values $\zeta^{(1)} = \zeta^{(2)}$. -/
theorem thm_sdp_sq_slack_equiv_part1 {n p : ℕ} (τ : ℕ)
    (Q0 : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ)))
    (h : Fin p → MvPolynomial (Fin n) ℝ) :
    sosIneqOptVal τ Q0 h = sdpSqSlackOptVal τ Q0 h := by
  refine le_antisymm ?_ ?_
  · dsimp [sosIneqOptVal, sdpSqSlackOptVal]; rw [le_infObjVal_iff]
    rintro Y ⟨hnorm, hH, hYpsd, hYcons⟩
    rw [infObjVal_def]; refine sInf_le ⟨sqSlackBlock11 Y, ⟨hnorm, fun j ↦ ?_,
      sqSlackBlock11_mem_psdCone hYpsd, sqSlackBlock11_mem_consistencySubspace hYcons⟩, rfl⟩
    rw [(sqSlackLinOp_eq_zero_iff_momentLocalizingSymm
      (sqSlackDiagBlock22_mem_boundedConsistencySubspace hYcons j)).mp (hH j)]
    exact sqSlackDiagBlock22_mem_psdCone hYpsd j
  · dsimp [sdpSqSlackOptVal, sosIneqOptVal]; rw [le_infObjVal_iff]
    rintro X ⟨hnorm, hMpsd, hXpsd, hXcons⟩; rw [infObjVal_def]
    exact sInf_le ⟨sqSlackBlkDiag X (fun j ↦ momentLocalizingSymm (h j) X),
      sqSlackBlkDiag_mem_sdpSqSlackFeasibleSet hnorm (fun _ ↦ rfl) hXpsd hXcons
        (fun j ↦ ⟨hMpsd j, momentLocalizingSymm_mem_boundedConsistencySubspace (h j) X⟩),
      by simp⟩

/-- **Theorem 2, Part (2) (`main.tex:961-976`)**: `(SDP_i^{sq})` is equivalent to the reduced
block problem `\eqref{eq-SDP1-square-reduced}` obtained by dropping $Y^{12}, Y^{21}$ and
off-diagonal blocks $Y^{22}_{jk}$ ($j \neq k$). -/
theorem thm_sdp_sq_slack_equiv_part2 {n p : ℕ} (τ : ℕ)
    (Q0 : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ)))
    (h : Fin p → MvPolynomial (Fin n) ℝ) :
    sdpSqSlackOptVal τ Q0 h = sdpSqSlackReducedOptVal τ Q0 h := by
  refine le_antisymm ?_ ?_
  · dsimp [sdpSqSlackOptVal, sdpSqSlackReducedOptVal]; rw [le_infObjVal_iff]
    rintro ⟨Y11, Y22⟩ ⟨hnorm, hM, h11psd, h11cons, h22⟩; rw [infObjVal_def]
    exact sInf_le ⟨sqSlackBlkDiag Y11 Y22,
      sqSlackBlkDiag_mem_sdpSqSlackFeasibleSet hnorm hM h11psd h11cons h22, by simp⟩
  · dsimp [sdpSqSlackReducedOptVal, sdpSqSlackOptVal]; rw [le_infObjVal_iff]
    rintro Y ⟨hnorm, hH, hYpsd, hYcons⟩; rw [infObjVal_def]
    exact sInf_le ⟨(sqSlackBlock11 Y, fun j ↦ sqSlackDiagBlock22 Y j),
      ⟨hnorm, fun j ↦ (sqSlackLinOp_eq_zero_iff_momentLocalizingSymm
        (sqSlackDiagBlock22_mem_boundedConsistencySubspace hYcons j)).mp (hH j),
       sqSlackBlock11_mem_psdCone hYpsd, sqSlackBlock11_mem_consistencySubspace hYcons,
       fun j ↦ ⟨sqSlackDiagBlock22_mem_psdCone hYpsd j,
         sqSlackDiagBlock22_mem_boundedConsistencySubspace hYcons j⟩⟩, rfl⟩

/-- **Theorem 2 (`main.tex:958-976`)**: Combined three-way equivalence between `(SOS_i)`,
`(SDP_i^{sq})`, and the reduced block formulation `\eqref{eq-SDP1-square-reduced}`. -/
theorem thm_sdp_sq_slack_equiv {n p : ℕ} (τ : ℕ)
    (Q0 : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ)))
    (h : Fin p → MvPolynomial (Fin n) ℝ) :
    sosIneqOptVal τ Q0 h = sdpSqSlackOptVal τ Q0 h ∧
      sdpSqSlackOptVal τ Q0 h = sdpSqSlackReducedOptVal τ Q0 h :=
  ⟨thm_sdp_sq_slack_equiv_part1 τ Q0 h, thm_sdp_sq_slack_equiv_part2 τ Q0 h⟩

/-- Concrete non-vacuity witness on `n = 1, p = 1, τ = 1` with $h_0(w) = 1 - w_0^2$ and $w = 0$:
simultaneously feasible for `ineqPopFeasibleSet`, `(SOS_i)`, `(SDP_i^{sq})`, and
`\eqref{eq-SDP1-square-reduced}`. -/
theorem nonvacuity_sosIneq_and_sdpSqSlack :
    let h : Fin 1 → MvPolynomial (Fin 1) ℝ := ![1 - MvPolynomial.X 0 ^ 2]
    let w : Fin 1 → ℝ := ![0]
    let X := liftedMonomialMatrix (Finset.univ : Finset (HomogExp 1 1)) (Fin.cons 1 w)
    let M : ∀ j : Fin 1,
        Matrix.SymmFrobenius (BoundedDegreeIndex (Fin 1) (1 - polyHalfDegree (h j))) :=
      fun j ↦ momentLocalizingSymm (h j) X
    w ∈ ineqPopFeasibleSet Set.univ h ∧
      X ∈ sosIneqFeasibleSet 1 h ∧
      sqSlackBlkDiag X M ∈ sdpSqSlackFeasibleSet 1 h ∧
      (X, M) ∈ sdpSqSlackReducedFeasibleSet 1 h := by
  intro h w X M
  have hw : w ∈ ineqPopFeasibleSet Set.univ h := mem_ineqPopFeasibleSet_iff.mpr ⟨Set.mem_univ w,
    fun j ↦ by fin_cases j; simp [h, w]⟩
  have hdeg : ∀ j : Fin 1, polyHalfDegree (h j) ≤ 1 := fun j ↦ by
    fin_cases j; rw [polyHalfDegree_le_iff]; dsimp [h]; rw [sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    rw [show -((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ^ 2) =
      (-1 : ℝ) • ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ^ 2) by simp]
    exact (MvPolynomial.totalDegree_smul_le _ _).trans
      ((MvPolynomial.totalDegree_pow _ 2).trans (by simp))
  have hX : X ∈ sosIneqFeasibleSet 1 h :=
    ⟨by rw [inner_normMatrix_liftedMonomialMatrix]; simp,
     fun j ↦ momentLocalizingSymm_liftedMonomialMatrix_mem_psdCone 1 (hdeg j)
       ((mem_ineqPopFeasibleSet_iff.mp hw).2 j),
     liftedMonomialMatrix_mem_psdCone _ _, liftedMonomialMatrix_mem_consistencySubspace _ _⟩
  exact ⟨hw, hX, sqSlackBlkDiag_mem_sdpSqSlackFeasibleSet hX.1 (fun _ ↦ rfl) hX.2.2.1 hX.2.2.2
    (fun j ↦ ⟨hX.2.1 j, momentLocalizingSymm_mem_boundedConsistencySubspace (h j) X⟩),
    ⟨hX.1, fun _ ↦ rfl, hX.2.2.1, hX.2.2.2, fun j ↦
      ⟨hX.2.1 j, momentLocalizingSymm_mem_boundedConsistencySubspace (h j) X⟩⟩⟩

end Papers.arxiv_2512_06359
