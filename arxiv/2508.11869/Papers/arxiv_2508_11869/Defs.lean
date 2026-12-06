module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinxin Xiong, Xi Gao, Linxin Yang, Jiang
   Xue, Xiaodong Luo, Akang Wang, "Solving Quadratic Programs via Deep Unrolled Douglas-Rachford
   Splitting", arXiv:2508.11869v1, https://arxiv.org/abs/2508.11869. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.ConicQuadraticProgram

/-!
# Shared Definitions and State Carriers (`arXiv:2508.11869v1`)

Core definitions, state structures, and algorithm recurrences for `Papers.arxiv_2508_11869`,
instantiating canonical carriers from `PaperLib.Optimization.Conic.ConicQuadraticProgram`.
-/

public section

open Matrix Set
open scoped InnerProductSpace

namespace Papers.arxiv_2508_11869

/-- Quadratic objective $\frac{1}{2} x^\top P x + c^\top x$ of (`eq:qcp`). -/
@[nolint defsWithUnderscore]
noncomputable abbrev qpObjective {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (c x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Optimization.conicQpObj P c x

/-- Primal feasibility $A x + s = b, \ s \in \mathcal{K}$ for (`eq:qcp`). -/
@[nolint defsWithUnderscore]
abbrev IsConicQPFeasible {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (s : EuclideanSpace ℝ (Fin m)) : Prop :=
  Optimization.IsConicQPFeasible (ProperCone.nonnegOrthant (Fin m)) A b x s

theorem isConicQPFeasible_def {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (s : EuclideanSpace ℝ (Fin m)) :
    IsConicQPFeasible A b x s =
      Optimization.IsConicQPFeasible (ProperCone.nonnegOrthant (Fin m)) A b x s := rfl

/-- Global primal optimality for (`eq:qcp`). -/
@[nolint defsWithUnderscore]
noncomputable abbrev IsConicQPPrimalOpt {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (s : EuclideanSpace ℝ (Fin m)) : Prop :=
  Optimization.IsConicQPPrimalOpt (ProperCone.nonnegOrthant (Fin m)) P c A b x s

/-- KKT optimality conditions (`main.tex:199-205`) for (`eq:qcp`). -/
@[nolint defsWithUnderscore]
noncomputable abbrev IsConicQPKKT {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (s y : EuclideanSpace ℝ (Fin m)) : Prop :=
  Optimization.IsConicQPKKT (ProperCone.nonnegOrthant (Fin m)) P c A b x s y

theorem isConicQPKKT_def {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (s y : EuclideanSpace ℝ (Fin m)) :
    IsConicQPKKT P c A b x s y =
      Optimization.IsConicQPKKT (ProperCone.nonnegOrthant (Fin m)) P c A b x s y := rfl

/-- Product cone $\mathcal{C} = \mathbb{R}^n \times \mathcal{K}^*$ (`main.tex:223`). -/
@[nolint defsWithUnderscore]
noncomputable abbrev kktCone (n m : ℕ) : Set (EuclideanSpace ℝ (Fin n ⊕ Fin m)) :=
  Optimization.kktProductCone (ι := Fin n) (ProperCone.nonnegOrthant (Fin m))

theorem kktCone_def (n m : ℕ) :
    kktCone n m =
      Optimization.kktProductCone (ι := Fin n) (ProperCone.nonnegOrthant (Fin m)) := rfl

/-- Componentwise projection $\Pi_{\mathcal{C}}(x, y) = (x, \max(0, y))$ (`main.tex:359-362`). -/
@[nolint defsWithUnderscore]
noncomputable abbrev projKktCone {n m : ℕ} (u : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    EuclideanSpace ℝ (Fin n ⊕ Fin m) :=
  Optimization.projKktNonnegCone u

/-- Primal block $x \in \mathbb{R}^n$ extracted from $u = (x, y) \in \mathbb{R}^{n+m}$. -/
@[expose, nolint defsWithUnderscore] noncomputable def kktPrimal {n m : ℕ}
    (u : EuclideanSpace ℝ (Fin n ⊕ Fin m)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ u (Sum.inl i))

/-- Dual block $y \in \mathbb{R}^m$ extracted from $u = (x, y) \in \mathbb{R}^{n+m}$. -/
@[expose, nolint defsWithUnderscore] noncomputable def kktDual {n m : ℕ}
    (u : EuclideanSpace ℝ (Fin n ⊕ Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun j ↦ u (Sum.inr j))

/-- Join $(x, y) \in \mathbb{R}^n \times \mathbb{R}^m$ into $\mathbb{R}^{n+m}$. -/
@[expose, nolint defsWithUnderscore] noncomputable def kktJoin {n m : ℕ}
    (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n ⊕ Fin m) :=
  WithLp.toLp 2 (Sum.elim x.ofLp y.ofLp)

@[simp] theorem kktPrimal_apply {n m : ℕ} (u : EuclideanSpace ℝ (Fin n ⊕ Fin m)) (i : Fin n) :
    kktPrimal u i = u (Sum.inl i) := rfl

@[simp] theorem kktDual_apply {n m : ℕ} (u : EuclideanSpace ℝ (Fin n ⊕ Fin m)) (j : Fin m) :
    kktDual u j = u (Sum.inr j) := rfl

@[simp] theorem kktJoin_apply_inl {n m : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (i : Fin n) : kktJoin x y (Sum.inl i) = x i := rfl

@[simp] theorem kktJoin_apply_inr {n m : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (j : Fin m) : kktJoin x y (Sum.inr j) = y j := rfl

@[simp] theorem kktPrimal_kktJoin {n m : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) : kktPrimal (kktJoin x y) = x := by ext i; rfl

@[simp] theorem kktDual_kktJoin {n m : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) : kktDual (kktJoin x y) = y := by ext j; rfl

@[simp] theorem kktJoin_kktPrimal_kktDual {n m : ℕ}
    (u : EuclideanSpace ℝ (Fin n ⊕ Fin m)) : kktJoin (kktPrimal u) (kktDual u) = u := by
  ext idx; cases idx <;> rfl

/-- Block KKT matrix $M = \begin{bmatrix} P & A^\top \\ -A & 0 \end{bmatrix}$ (`main.tex:215`). -/
@[nolint defsWithUnderscore]
abbrev kktMatrix {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Optimization.kktSaddleMatrix P A

/-- Saddle-point continuous linear operator $u \mapsto M u$. -/
@[nolint defsWithUnderscore]
noncomputable abbrev kktLinOp {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n ⊕ Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin m) :=
  Optimization.kktSaddleOp P A

/-- Right-hand-side vector $q = \begin{bmatrix} c \\ b \end{bmatrix}$ (`main.tex:219`). -/
@[nolint defsWithUnderscore]
noncomputable abbrev kktVec {n m : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n ⊕ Fin m) :=
  kktJoin c b

/-- Linear operator $I + M$ on $\mathbb{R}^{n+m}$. -/
@[nolint defsWithUnderscore]
noncomputable abbrev idAddKktLinOp {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n ⊕ Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin m) :=
  Optimization.idAddKktSaddleOp P A

/-- Resolvent inverse $(I + M)^{-1}$ on $\mathbb{R}^{n+m}$ (`main.tex:243, 308`). -/
@[nolint defsWithUnderscore]
noncomputable abbrev invIdAddKktLinOp {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n ⊕ Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin m) :=
  Optimization.invIdAddKktSaddleOp P A

/-- Iteration state $(\tilde{u}^k, u^k, w^k)$ of Algorithm 1 (`alg:dr`, `main.tex:237-250`). -/
@[ext] structure DRState (n m : ℕ) where
  /-- Intermediate linear-solve iterate $\tilde{u}^k$. -/
  uTilde : EuclideanSpace ℝ (Fin n ⊕ Fin m)
  /-- Projected conic iterate $u^k$. -/
  u : EuclideanSpace ℝ (Fin n ⊕ Fin m)
  /-- Reflected shadow iterate $w^k$. -/
  w : EuclideanSpace ℝ (Fin n ⊕ Fin m)

attribute [nolint defsWithUnderscore] DRState.uTilde DRState.u DRState.w

/-- Initial state $w^0 = 0, \tilde{u}^0 = 0, u^0 = 0$ (`main.tex:241`). -/
@[expose, nolint defsWithUnderscore] noncomputable def drInitState (n m : ℕ) : DRState n m where
  uTilde := 0
  u := 0
  w := 0

@[simp] theorem drInitState_uTilde (n m : ℕ) : (drInitState n m).uTilde = 0 := rfl
@[simp] theorem drInitState_u (n m : ℕ) : (drInitState n m).u = 0 := rfl
@[simp] theorem drInitState_w (n m : ℕ) : (drInitState n m).w = 0 := rfl

/-- Single iteration of Algorithm 1 (`alg:dr`, `main.tex:243-245`). -/
@[expose, nolint defsWithUnderscore] noncomputable def drStep {n m : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (st : DRState n m) : DRState n m :=
  let uTilde' := invIdAddKktLinOp P A (st.w - kktVec c b)
  let u' := projKktCone (2 • uTilde' - st.w)
  ⟨uTilde', u', st.w + (u' - uTilde')⟩

theorem drStep_apply {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (st : DRState n m) :
    drStep P A c b st =
      let uTilde' := invIdAddKktLinOp P A (st.w - kktVec c b)
      let u' := projKktCone (2 • uTilde' - st.w)
      ⟨uTilde', u', st.w + (u' - uTilde')⟩ := rfl

@[simp] theorem drStep_uTilde {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (st : DRState n m) :
    (drStep P A c b st).uTilde = invIdAddKktLinOp P A (st.w - kktVec c b) := rfl

@[simp] theorem drStep_u {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (st : DRState n m) :
    (drStep P A c b st).u =
      projKktCone (2 • invIdAddKktLinOp P A (st.w - kktVec c b) - st.w) := rfl

@[simp] theorem drStep_w {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (st : DRState n m) :
    (drStep P A c b st).w =
      st.w + (projKktCone (2 • invIdAddKktLinOp P A (st.w - kktVec c b) - st.w) -
        invIdAddKktLinOp P A (st.w - kktVec c b)) := rfl

/-- Sequence of states generated by Algorithm 1 (`alg:dr`). -/
@[expose, nolint defsWithUnderscore] noncomputable def drSeq {n m : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (k : ℕ) : DRState n m :=
  (drStep P A c b)^[k] (drInitState n m)

@[simp] theorem drSeq_zero {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) : drSeq P A c b 0 = drInitState n m := rfl

@[simp] theorem drSeq_succ {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    drSeq P A c b (k + 1) = drStep P A c b (drSeq P A c b k) := by
  simp only [drSeq, Function.iterate_succ_apply']

/-- Least-squares objective $f_w(\tilde{u}) = \frac{1}{2}\|(I + M)\tilde{u} - (w - q)\|^2$. -/
@[expose, nolint defsWithUnderscore] noncomputable def leastSquaresObj {n m : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (w uTilde : EuclideanSpace ℝ (Fin n ⊕ Fin m)) : ℝ :=
  (1 / 2 : ℝ) * ‖idAddKktLinOp P A uTilde - (w - kktVec c b)‖ ^ 2

/-- Evaluation formula for `leastSquaresObj`. -/
theorem leastSquaresObj_apply {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (w uTilde : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    leastSquaresObj P A c b w uTilde =
      (1 / 2 : ℝ) * ‖idAddKktLinOp P A uTilde - (w - kktVec c b)‖ ^ 2 := rfl

/-- Exact gradient $\nabla f_w(\tilde{u}) = (I + M)^\top ((I + M)\tilde{u} - (w - q))$. -/
@[expose, nolint defsWithUnderscore] noncomputable def leastSquaresGrad {n m : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (w uTilde : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    EuclideanSpace ℝ (Fin n ⊕ Fin m) :=
  Matrix.toEuclideanLin (1 + (kktMatrix P A)ᵀ)
    (idAddKktLinOp P A uTilde - (w - kktVec c b))

/-- Evaluation formula for `leastSquaresGrad`. -/
theorem leastSquaresGrad_apply {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (w uTilde : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    leastSquaresGrad P A c b w uTilde =
      Matrix.toEuclideanLin (1 + (kktMatrix P A)ᵀ)
        (idAddKktLinOp P A uTilde - (w - kktVec c b)) := rfl

/-- Iteration state $(\tilde{u}^k, u^k, w^k)$ of Algorithm 2
(`alg:replaced`, `main.tex:279-297`). -/
@[ext] structure DRGDState (n m : ℕ) where
  /-- Intermediate least-squares gradient-step iterate $\tilde{u}^k$. -/
  uTilde : EuclideanSpace ℝ (Fin n ⊕ Fin m)
  /-- Projected conic iterate $u^k$. -/
  u : EuclideanSpace ℝ (Fin n ⊕ Fin m)
  /-- Reflected shadow iterate $w^k$. -/
  w : EuclideanSpace ℝ (Fin n ⊕ Fin m)

attribute [nolint defsWithUnderscore] DRGDState.uTilde DRGDState.u DRGDState.w

/-- Initial state $w^0 = 0, \tilde{u}^0 = 0, u^0 = 0$ of Algorithm 2 (`main.tex:283`). -/
@[expose, nolint defsWithUnderscore] noncomputable def drgdInitState (n m : ℕ) : DRGDState n m where
  uTilde := 0
  u := 0
  w := 0

@[simp] theorem drgdInitState_uTilde (n m : ℕ) : (drgdInitState n m).uTilde = 0 := rfl
@[simp] theorem drgdInitState_u (n m : ℕ) : (drgdInitState n m).u = 0 := rfl
@[simp] theorem drgdInitState_w (n m : ℕ) : (drgdInitState n m).w = 0 := rfl

/-- Initial state $\tilde{u}^0 = 0, u^0 = \Pi_{\mathcal{C}}(-q), w^0 = q + u^0$ of Algorithm 3. -/
@[expose, nolint defsWithUnderscore] noncomputable def drgdNetInitState {n m : ℕ}
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m)) : DRGDState n m where
  uTilde := 0
  u := projKktCone (-kktVec c b)
  w := kktVec c b + projKktCone (-kktVec c b)

@[simp] theorem drgdNetInitState_uTilde {n m : ℕ}
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m)) :
    (drgdNetInitState c b).uTilde = 0 := rfl

@[simp] theorem drgdNetInitState_u {n m : ℕ}
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m)) :
    (drgdNetInitState c b).u = projKktCone (-kktVec c b) := rfl

@[simp] theorem drgdNetInitState_w {n m : ℕ}
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m)) :
    (drgdNetInitState c b).w = kktVec c b + projKktCone (-kktVec c b) := rfl

/-- Single iteration of Algorithm 2 (`alg:replaced`, `main.tex:286-290`). -/
@[expose, nolint defsWithUnderscore] noncomputable def drgdStep {n m : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (η : ℝ) (st : DRGDState n m) : DRGDState n m :=
  let uTilde' := st.uTilde - η • leastSquaresGrad P A c b st.w st.uTilde
  let u' := projKktCone (2 • uTilde' - st.w)
  ⟨uTilde', u', st.w + (u' - uTilde')⟩

/-- Evaluation formula for `drgdStep`. -/
theorem drgdStep_apply {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (η : ℝ) (st : DRGDState n m) :
    drgdStep P A c b η st =
      let uTilde' := st.uTilde - η • leastSquaresGrad P A c b st.w st.uTilde
      let u' := projKktCone (2 • uTilde' - st.w)
      ⟨uTilde', u', st.w + (u' - uTilde')⟩ := rfl

@[simp] theorem drgdStep_uTilde {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (η : ℝ) (st : DRGDState n m) :
    (drgdStep P A c b η st).uTilde =
      st.uTilde - η • leastSquaresGrad P A c b st.w st.uTilde := rfl

@[simp] theorem drgdStep_u {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (η : ℝ) (st : DRGDState n m) :
    (drgdStep P A c b η st).u =
      projKktCone (2 • (st.uTilde - η • leastSquaresGrad P A c b st.w st.uTilde) - st.w) := rfl

@[simp] theorem drgdStep_w {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (η : ℝ) (st : DRGDState n m) :
    (drgdStep P A c b η st).w =
      st.w + (projKktCone (2 • (st.uTilde - η • leastSquaresGrad P A c b st.w st.uTilde) - st.w) -
        (st.uTilde - η • leastSquaresGrad P A c b st.w st.uTilde)) := rfl

/-- Sequence of Algorithm 2 states from an arbitrary initial state `st₀`. -/
@[expose, nolint defsWithUnderscore] noncomputable def drgdSeqFrom {n m : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (η : ℕ → ℝ) (st₀ : DRGDState n m) : ℕ → DRGDState n m
  | 0 => st₀
  | k + 1 => drgdStep P A c b (η k) (drgdSeqFrom P A c b η st₀ k)

@[simp] theorem drgdSeqFrom_zero {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (η : ℕ → ℝ) (st₀ : DRGDState n m) :
    drgdSeqFrom P A c b η st₀ 0 = st₀ := rfl

@[simp] theorem drgdSeqFrom_succ {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (η : ℕ → ℝ) (st₀ : DRGDState n m) (k : ℕ) :
    drgdSeqFrom P A c b η st₀ (k + 1) =
      drgdStep P A c b (η k) (drgdSeqFrom P A c b η st₀ k) := rfl

/-- Sequence of Algorithm 2 states from zero initial state (`drgdInitState`). -/
@[expose, nolint defsWithUnderscore] noncomputable def drgdSeq {n m : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (η : ℕ → ℝ) : ℕ → DRGDState n m :=
  drgdSeqFrom P A c b η (drgdInitState n m)

@[simp] theorem drgdSeq_zero {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (η : ℕ → ℝ) :
    drgdSeq P A c b η 0 = drgdInitState n m := rfl

@[simp] theorem drgdSeq_succ {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (η : ℕ → ℝ) (k : ℕ) :
    drgdSeq P A c b η (k + 1) = drgdStep P A c b (η k) (drgdSeq P A c b η k) := rfl

/-- Affine gradient-step map $\Phi_k(w)$ (`main.tex:786`). -/
@[expose, nolint defsWithUnderscore] noncomputable def drgdPhi {n m : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (η : ℝ)
    (uTildePrev w : EuclideanSpace ℝ (Fin n ⊕ Fin m)) : EuclideanSpace ℝ (Fin n ⊕ Fin m) :=
  uTildePrev - η • leastSquaresGrad P A c b w uTildePrev

/-- Evaluation formula for `drgdPhi`. -/
theorem drgdPhi_apply {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (η : ℝ)
    (uTildePrev w : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    drgdPhi P A c b η uTildePrev w =
      uTildePrev - η • leastSquaresGrad P A c b w uTildePrev := rfl

/-- Iteration operator $T_k(w) = \frac{1}{2}(w + C_{N_{\mathcal{C}}}(2\Phi_k(w) - w))$. -/
@[expose, nolint defsWithUnderscore] noncomputable def drgdStepOp {n m : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (η : ℝ)
    (uTildePrev w : EuclideanSpace ℝ (Fin n ⊕ Fin m)) : EuclideanSpace ℝ (Fin n ⊕ Fin m) :=
  (1 / 2 : ℝ) •
    (w + MonotoneOperator.cayleyOp (VariationalAnalysis.convexNormalCone (kktCone n m)) 1
      (2 • drgdPhi P A c b η uTildePrev w - w))

/-- Evaluation formula for `drgdStepOp`. -/
theorem drgdStepOp_apply {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (η : ℝ)
    (uTildePrev w : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    drgdStepOp P A c b η uTildePrev w =
      (1 / 2 : ℝ) •
        (w + MonotoneOperator.cayleyOp (VariationalAnalysis.convexNormalCone (kktCone n m)) 1
          (2 • drgdPhi P A c b η uTildePrev w - w)) := rfl

end Papers.arxiv_2508_11869

end
