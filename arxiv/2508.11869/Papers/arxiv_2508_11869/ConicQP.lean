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

public import Papers.arxiv_2508_11869.Defs

/-!
# Convex Quadratic Programs, KKT Conditions, and Monotone Inclusion Reformulation

Formalization of Sections 3.1, 3.2, and 4.2 (Equations (`eq:qcp`) and (`eq:inclusion`)) of
Xiong et al., *Solving Quadratic Programs via Deep Unrolled Douglas-Rachford Splitting*
(`arXiv:2508.11869v1`), built on `Papers.arxiv_2508_11869.Defs` and
`PaperLib.Optimization.Conic.ConicQuadraticProgram`:

1. **Standard conic quadratic programs (`eq:qcp`)**: primal feasibility, optimality, nonnegative
   orthant self-duality $\mathcal{K}^* = \mathcal{K}$ via `ProperCone.isSelfDual_nonnegOrthant`,
   KKT optimality conditions, and equivalence between primal optimality and KKT conditions for
   positive semidefinite $P$.
2. **Monotone inclusion reformulation (`eq:inclusion`)**: the skew-symmetric-plus-PSD
   operator $M = \begin{bmatrix} P & A^\top \\ -A & 0 \end{bmatrix}$,
   $q = \begin{bmatrix} c \\ b \end{bmatrix}$, product cone
   $\mathcal{C} = \mathbb{R}^n \times \mathcal{K}^*$, explicit componentwise projection
   $\Pi_{\mathcal{C}}(x, y) = (x, \max(0, y))$, monotonicity of $M$, invertibility and
   singular-value lower bound $\|(I + M)u\| \ge \|u\|$, and exact equivalence between
   $0 \in M u + q + N_{\mathcal{C}}(u)$ and the KKT system.

## Main declarations

- `Papers.arxiv_2508_11869.dualCone_nonnegOrthant`, `qpObjective_def`, `qpObjective_eq_optQpObj`,
  `isConicQPKKT_iff`, `isConicQPFeasible_iff_optIsQPFeasible`, `isConicQPKKT_iff_optIsQPKKT`,
  `isConicQPPrimalOpt_iff_exists_kkt`.
- `Papers.arxiv_2508_11869.mem_kktCone_iff`, `nonempty_kktCone`, `isClosed_kktCone`,
  `convex_kktCone`, `projKktCone_apply_inl`, `projKktCone_apply_inr`, `projKktCone_mem`,
  `resolvent_normalCone_kktCone`, `nearestPointProj_kktCone`, `continuous_projKktCone`,
  `kktMatrix_def`, `kktLinOp_def`, `kktVec_def`, `kktVec_apply_inl`, `kktVec_apply_inr`,
  `kktLinOp_apply_inl`, `kktLinOp_apply_inr`, `inner_kktLinOp_self_eq`, `inner_kktLinOp_nonneg`,
  `isMaximalMonotone_kktLinOp`, `isMaximalMonotone_kktAffineOp`, `idAddKktLinOp_def`,
  `idAddKktLinOp_apply`, `norm_le_norm_id_add_kktLinOp`, `injective_id_add_kktLinOp`,
  `bijective_id_add_kktLinOp`, `id_add_kktLinOp_invIdAddKktLinOp`,
  `invIdAddKktLinOp_id_add_kktLinOp`, `norm_invIdAddKktLinOp_le`,
  `mem_kktInclusion_iff_isConicQPKKT`, `exists_kktInclusion_iff_isConicQPPrimalOpt`.

## Source correspondence

- `main.tex`, Section 3.1 (`\label{eq:qcp}`, lines 187–195).
- `main.tex`, Section 3.2 (`\label{eq:inclusion}`, lines 198–236).
- `main.tex`, Section 4.2 (`\Pi_{\mathcal{C}}`, lines 359–362).
-/

public section

open Matrix Set
open scoped InnerProductSpace

namespace Papers.arxiv_2508_11869

/-! ### Conic Quadratic Programs and Self-Dual Nonnegative Orthant -/

section ConicQPDefs

/-- Self-duality of the nonnegative orthant: $(\mathbb{R}_+^m)^* = \mathbb{R}_+^m$
(`main.tex:202-207`), via `ProperCone.isSelfDual_nonnegOrthant`. -/
theorem dualCone_nonnegOrthant (m : ℕ) :
    ProperCone.innerDual
        (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))) =
      ProperCone.nonnegOrthant (Fin m) :=
  (ProperCone.isSelfDual_nonnegOrthant (Fin m)).innerDual_eq

/-- Definitional unfolding of `qpObjective`. -/
theorem qpObjective_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (c x : EuclideanSpace ℝ (Fin n)) :
    qpObjective P c x = (1 / 2 : ℝ) * ⟪x, Matrix.toEuclideanLin P x⟫_ℝ + ⟪c, x⟫_ℝ :=
  Optimization.conicQpObj_def P c x

private lemma euclidean_inner_eq_dotProduct {ι : Type*} [Fintype ι]
    (u v : EuclideanSpace ℝ ι) : ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma toEuclideanLin_ofLp {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) :
    (Matrix.toEuclideanLin M x).ofLp = M *ᵥ x.ofLp := rfl

/-- Bridge between `qpObjective` and `Optimization.qpObj`. -/
theorem qpObjective_eq_optQpObj {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (c x : EuclideanSpace ℝ (Fin n)) :
    qpObjective P c x = Optimization.qpObj P c.ofLp x.ofLp := by
  rw [qpObjective_def, Optimization.qpObj_def, euclidean_inner_eq_dotProduct,
    euclidean_inner_eq_dotProduct, toEuclideanLin_ofLp, add_comm]

/-- Definitional unfolding of `IsConicQPKKT`. -/
theorem isConicQPKKT_iff {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (s y : EuclideanSpace ℝ (Fin m)) :
    IsConicQPKKT P c A b x s y ↔
      Matrix.toEuclideanLin A x + s = b ∧
        Matrix.toEuclideanLin P x + Matrix.toEuclideanLin Aᵀ y + c = 0 ∧
        s ∈ ProperCone.nonnegOrthant (Fin m) ∧
        y ∈ ProperCone.innerDual
          (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))) ∧
        ⟪s, y⟫_ℝ = 0 := by
  rw [isConicQPKKT_def, Optimization.isConicQPKKT_iff, Optimization.isConicQPFeasible_iff,
    add_right_comm (Matrix.toEuclideanLin P x) c (Matrix.toEuclideanLin Aᵀ y)]
  tauto

/-- Equivalence between `IsConicQPFeasible` and `Optimization.IsQPFeasible` with `s = b - A x`. -/
theorem isConicQPFeasible_iff_optIsQPFeasible {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    (∃ s, IsConicQPFeasible A b x s) ↔ Optimization.IsQPFeasible A b.ofLp x.ofLp := by
  simp only [Optimization.isConicQPFeasible_iff,
    ProperCone.mem_nonnegOrthant_iff, Optimization.isQPFeasible_iff]
  refine ⟨fun ⟨s, heq, hs⟩ j ↦ ?_, fun h ↦ ⟨b - Matrix.toEuclideanLin A x, add_sub_cancel _ _,
    fun j ↦ sub_nonneg.mpr (h j)⟩⟩
  have hj : (A *ᵥ x.ofLp) j + s j = b.ofLp j := congr_fun (congrArg WithLp.ofLp heq) j
  linarith [hs j]

/-- Bridge between `IsConicQPKKT` and `Optimization.IsQPKKT`. -/
theorem isConicQPKKT_iff_optIsQPKKT {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (s y : EuclideanSpace ℝ (Fin m)) :
    IsConicQPKKT P c A b x s y ↔
      s = b - Matrix.toEuclideanLin A x ∧
        Optimization.IsQPKKT P c.ofLp A b.ofLp x.ofLp y.ofLp := by
  have hstat_iff : Matrix.toEuclideanLin P x + Matrix.toEuclideanLin Aᵀ y + c = 0 ↔
      c.ofLp + P *ᵥ x.ofLp + Aᵀ *ᵥ y.ofLp = 0 := by
    simp only [WithLp.ext_iff, funext_iff, WithLp.ofLp_add, WithLp.ofLp_zero, Pi.add_apply,
      Pi.zero_apply, toEuclideanLin_ofLp]
    exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [isConicQPKKT_iff, dualCone_nonnegOrthant, ProperCone.mem_nonnegOrthant_iff,
    ProperCone.mem_nonnegOrthant_iff, Optimization.isQPKKT_iff, Optimization.isQPFeasible_iff]
  constructor
  · rintro ⟨heq, hstat, hs, hy, horth⟩
    obtain rfl : s = b - Matrix.toEuclideanLin A x := eq_sub_of_add_eq' heq
    refine ⟨rfl, fun j ↦ sub_nonneg.mp (hs j), hy, fun j ↦ ?_, hstat_iff.mp hstat⟩
    have hsum : ∑ i : Fin m, (b - Matrix.toEuclideanLin A x) i * y i = 0 := by
      simpa [euclidean_inner_eq_dotProduct, dotProduct] using horth
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hs i) (hy i)).mp hsum j (Finset.mem_univ j)
    simp only [WithLp.ofLp_sub, Pi.sub_apply, toEuclideanLin_ofLp] at h0
    linarith
  · rintro ⟨rfl, hfeas, hy, hcomp, hstat⟩
    refine ⟨add_sub_cancel _ _, hstat_iff.mpr hstat, fun j ↦ sub_nonneg.mpr (hfeas j), hy, ?_⟩
    rw [euclidean_inner_eq_dotProduct, dotProduct]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [WithLp.ofLp_sub, Pi.sub_apply, toEuclideanLin_ofLp]
    linarith [hcomp j]

/-- Exact KKT characterization of global primal optimality for convex conic QPs (`eq:qcp`)
when `P.PosSemidef`. -/
theorem isConicQPPrimalOpt_iff_exists_kkt {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    (∃ s, IsConicQPPrimalOpt P c A b x s) ↔ ∃ s y, IsConicQPKKT P c A b x s y :=
  exists_congr fun s ↦ Optimization.isConicQPPrimalOpt_nonnegOrthant_iff_exists_kkt hP c A b x s

end ConicQPDefs

/-! ### Monotone Inclusion Reformulation (`eq:inclusion`) and Block Operator Properties -/

section MonotoneInclusion

/-- Membership characterization for `kktCone`. -/
theorem mem_kktCone_iff {n m : ℕ} {u : EuclideanSpace ℝ (Fin n ⊕ Fin m)} :
    u ∈ kktCone n m ↔ ∀ j, 0 ≤ u (Sum.inr j) := by
  rw [kktCone_def, Optimization.mem_kktProductCone_iff, dualCone_nonnegOrthant,
    ProperCone.mem_nonnegOrthant_iff]

/-- `kktCone n m` is nonempty (contains `0`). -/
theorem nonempty_kktCone (n m : ℕ) : (kktCone n m).Nonempty :=
  Optimization.nonempty_kktProductCone (ProperCone.nonnegOrthant (Fin m))

/-- `kktCone n m` is closed. -/
theorem isClosed_kktCone (n m : ℕ) : IsClosed (kktCone n m) :=
  Optimization.isClosed_kktProductCone (ProperCone.nonnegOrthant (Fin m))

/-- `kktCone n m` is convex. -/
theorem convex_kktCone (n m : ℕ) : Convex ℝ (kktCone n m) :=
  Optimization.convex_kktProductCone (ProperCone.nonnegOrthant (Fin m))

/-- Evaluation of `projKktCone` on primal indices (`Sum.inl i`). -/
theorem projKktCone_apply_inl {n m : ℕ} (u : EuclideanSpace ℝ (Fin n ⊕ Fin m)) (i : Fin n) :
    projKktCone u (Sum.inl i) = u (Sum.inl i) :=
  Optimization.projKktNonnegCone_apply_inl u i

/-- Evaluation of `projKktCone` on dual indices (`Sum.inr j`). -/
theorem projKktCone_apply_inr {n m : ℕ} (u : EuclideanSpace ℝ (Fin n ⊕ Fin m)) (j : Fin m) :
    projKktCone u (Sum.inr j) = max 0 (u (Sum.inr j)) :=
  Optimization.projKktNonnegCone_apply_inr u j

/-- `projKktCone u` always lies in `kktCone n m`. -/
theorem projKktCone_mem {n m : ℕ} (u : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    projKktCone u ∈ kktCone n m :=
  Optimization.projKktNonnegCone_mem u

/-- Exact identification of the resolvent $(I + N_{\mathcal{C}})^{-1}$ with componentwise
ReLU projection `projKktCone` (`main.tex:359-362` & Lemma `lem:proj`). -/
theorem resolvent_normalCone_kktCone {n m : ℕ} (u : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    MonotoneOperator.resolvent (VariationalAnalysis.convexNormalCone (kktCone n m)) 1 u =
      projKktCone u := by
  rw [← Optimization.nearestPointProj_eq_resolvent_convexNormalCone
    (nonempty_kktCone n m) (isClosed_kktCone n m) (convex_kktCone n m) u]
  exact Optimization.nearestPointProj_kktProductCone_nonnegOrthant u

/-- Exact identification of `Metric.nearestPointProj (kktCone n m)` with componentwise
ReLU projection `projKktCone` (`main.tex:359-362`). -/
theorem nearestPointProj_kktCone {n m : ℕ} (u : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    Metric.nearestPointProj (kktCone n m) u = projKktCone u :=
  Optimization.nearestPointProj_kktProductCone_nonnegOrthant u

/-- Continuity of the componentwise KKT cone projection `projKktCone`. -/
theorem continuous_projKktCone (n m : ℕ) :
    Continuous (projKktCone (n := n) (m := m)) :=
  Optimization.continuous_projKktNonnegCone

/-- Definitional unfolding of `kktMatrix`. -/
theorem kktMatrix_def {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    kktMatrix P A = Matrix.fromBlocks P Aᵀ (-A) 0 :=
  Optimization.kktSaddleMatrix_def P A

/-- Definitional unfolding of `kktLinOp`. -/
theorem kktLinOp_def {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    kktLinOp P A = (Matrix.toEuclideanLin (kktMatrix P A)).toContinuousLinearMap :=
  Optimization.kktSaddleOp_def P A

/-- Definitional unfolding of `kktVec`. -/
theorem kktVec_def {n m : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) :
    kktVec c b = kktJoin c b := rfl

theorem kktVec_apply_inl {n m : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    kktVec c b (Sum.inl i) = c i := rfl

theorem kktVec_apply_inr {n m : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    kktVec c b (Sum.inr j) = b j := rfl

/-- Block action of `kktLinOp P A` on primal coordinates (`Sum.inl i`). -/
theorem kktLinOp_apply_inl {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (u : EuclideanSpace ℝ (Fin n ⊕ Fin m)) (i : Fin n) :
    kktLinOp P A u (Sum.inl i) =
      (Matrix.toEuclideanLin P (kktPrimal u)) i + (Matrix.toEuclideanLin Aᵀ (kktDual u)) i :=
  Optimization.kktSaddleOp_apply_inl P A u i

/-- Block action of `kktLinOp P A` on dual coordinates (`Sum.inr j`). -/
theorem kktLinOp_apply_inr {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (u : EuclideanSpace ℝ (Fin n ⊕ Fin m)) (j : Fin m) :
    kktLinOp P A u (Sum.inr j) = -(Matrix.toEuclideanLin A (kktPrimal u)) j :=
  Optimization.kktSaddleOp_apply_inr P A u j

/-- Inner-product decomposition $\langle u, M u \rangle = \langle x, P x \rangle$ (`main.tex:226`):
the skew-symmetric off-diagonal blocks cancel identically. -/
theorem inner_kktLinOp_self_eq {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (u : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    ⟪u, kktLinOp P A u⟫_ℝ = ⟪kktPrimal u, Matrix.toEuclideanLin P (kktPrimal u)⟫_ℝ :=
  Optimization.inner_kktSaddleOp_self_eq P A u

/-- Monotonicity of $M$ (`main.tex:226`): when $P \succeq 0$, $\langle u, M u \rangle \ge 0$
for all $u \in \mathbb{R}^{n+m}$. -/
theorem inner_kktLinOp_nonneg {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    0 ≤ ⟪u, kktLinOp P A u⟫_ℝ :=
  Optimization.inner_kktSaddleOp_nonneg hP A u

/-- Maximal monotonicity of the single-valued linear operator $u \mapsto M u$ when $P \succeq 0$. -/
theorem isMaximalMonotone_kktLinOp {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) :
    MonotoneOperator.IsMaximalMonotone
      (MonotoneOperator.ofFun (fun u ↦ kktLinOp P A u)) :=
  Optimization.isMaximalMonotone_kktSaddleOp hP A

/-- Maximal monotonicity of the affine operator $F(u) = M u + q$ when $P \succeq 0$. -/
theorem isMaximalMonotone_kktAffineOp {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    MonotoneOperator.IsMaximalMonotone
      (MonotoneOperator.shiftValOp (MonotoneOperator.ofFun (fun u ↦ kktLinOp P A u)) q) :=
  (isMaximalMonotone_kktLinOp hP A).shiftValOp q

/-- Definitional unfolding of `idAddKktLinOp`. -/
theorem idAddKktLinOp_def {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    idAddKktLinOp P A =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n ⊕ Fin m)) + kktLinOp P A :=
  Optimization.idAddKktSaddleOp_def P A

/-- Evaluation of `idAddKktLinOp P A u`. -/
theorem idAddKktLinOp_apply {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (u : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    idAddKktLinOp P A u = u + kktLinOp P A u :=
  Optimization.idAddKktSaddleOp_apply P A u

/-- Singular-value / norm lower bound $\|(I + M)u\| \ge \|u\|$ (`main.tex:253` & `962`)
for $P \succeq 0$. -/
theorem norm_le_norm_id_add_kktLinOp {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    ‖u‖ ≤ ‖idAddKktLinOp P A u‖ :=
  Optimization.norm_le_norm_idAddKktSaddleOp hP A u

/-- Injectivity of $I + M$ when $P \succeq 0$. -/
theorem injective_id_add_kktLinOp {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) :
    Function.Injective (idAddKktLinOp P A) :=
  Optimization.injective_idAddKktSaddleOp hP A

/-- Bijectivity of $I + M$ on the finite-dimensional space $\mathbb{R}^{n+m}$ (`main.tex:253`). -/
theorem bijective_id_add_kktLinOp {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) :
    Function.Bijective (idAddKktLinOp P A) :=
  Optimization.bijective_idAddKktSaddleOp hP A

theorem id_add_kktLinOp_invIdAddKktLinOp {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    idAddKktLinOp P A (invIdAddKktLinOp P A v) = v := by
  rw [idAddKktLinOp_apply]
  exact Optimization.id_add_kktSaddleOp_invIdAddKktSaddleOp hP A v

theorem invIdAddKktLinOp_id_add_kktLinOp {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    invIdAddKktLinOp P A (idAddKktLinOp P A u) = u := by
  rw [idAddKktLinOp_apply]
  exact Optimization.invIdAddKktSaddleOp_id_add_kktSaddleOp hP A u

/-- Operator norm bound $\|(I + M)^{-1} v\| \le \|v\|$ (`main.tex:998`). -/
theorem norm_invIdAddKktLinOp_le {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    ‖invIdAddKktLinOp P A v‖ ≤ ‖v‖ :=
  Optimization.norm_invIdAddKktSaddleOp_le hP A v

/-- Exact equivalence (`main.tex:228-236`) between the monotone inclusion
$0 \in M u + q + N_{\mathcal{C}}(u)$ (`eq:inclusion`) and the KKT conditions for (`eq:qcp`). -/
theorem mem_kktInclusion_iff_isConicQPKKT {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    -(kktLinOp P A u + kktVec c b) ∈ Optimization.normalCone (kktCone n m) u ↔
      IsConicQPKKT P c A b (kktPrimal u)
        (b - Matrix.toEuclideanLin A (kktPrimal u)) (kktDual u) :=
  Optimization.mem_normalCone_kktProductCone_iff_isConicQPKKT
    (ProperCone.nonnegOrthant (Fin m)) P c A b u

/-- Equivalence (`main.tex:236`) between solvability of the monotone inclusion (`eq:inclusion`)
at primal point `x` and global primal optimality for (`eq:qcp`) when $P \succeq 0$. -/
theorem exists_kktInclusion_iff_isConicQPPrimalOpt {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    (∃ y : EuclideanSpace ℝ (Fin m),
      -(kktLinOp P A (kktJoin x y) + kktVec c b) ∈
        Optimization.normalCone (kktCone n m) (kktJoin x y)) ↔
      ∃ s : EuclideanSpace ℝ (Fin m), IsConicQPPrimalOpt P c A b x s := by
  rw [isConicQPPrimalOpt_iff_exists_kkt hP c A b x]
  simp only [mem_kktInclusion_iff_isConicQPKKT, kktPrimal_kktJoin, kktDual_kktJoin]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨b - Matrix.toEuclideanLin A x, y, hy⟩, fun ⟨s, y, h⟩ ↦ ?_⟩
  obtain rfl : s = b - Matrix.toEuclideanLin A x := eq_sub_of_add_eq' h.1.1
  exact ⟨y, h⟩

end MonotoneInclusion

end Papers.arxiv_2508_11869

end
