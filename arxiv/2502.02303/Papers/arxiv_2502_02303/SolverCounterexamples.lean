module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Onisk, Malena Sabaté Landman,
   "Iterative Refinement and Flexible Iteratively Reweighed Solvers for Linear Inverse Problems
   with Sparse Solutions", arXiv:2502.02303v1, https://arxiv.org/abs/2502.02303. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02303.ConvergenceTheory

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Solver-Level Counterexamples for Section 5 (`arXiv:2502.02303v1`)

Formalization under standard Lean axioms of the direct `irFgmresRun` / `irFgmresStep`
counterexamples documenting the Section 5 indexing, literal-$T(x)$, and $\lambda = 0$ source
discrepancies
in Onisk and Sabaté Landman (`arXiv:2502.02303v1`):

1. **Step-1 weight initialization $W_1 = I$ (`exists_step1_irnTrueSmoothedObj_increase_fin_one`)**:
   explicit `Fin 1` instance ($A = L = 1, b = [1], \lambda = 1, p = 1, \tau = 1/10, x_0 = 0$)
   where step $k = 1$ with `irFgmresInit` (`W_1 = 1`) increases `irnTrueSmoothedObj`
   ($J(x_1) > J(x_0)$), explaining why Propositions 5.1, 5.2, and 5.4 hold for $\{x_k\}_{k \ge 1}$.
2. **Direct $\lambda = 0$ restarted solver realization**: `restartedZeroLamSeq_eq_irFgmres` and
   `isIRFGMRESTrajectory_restartedZeroLamSeq` directly tying the `SubspaceAnalysis` $\lambda = 0$
   unboundedness witness to concrete `irFgmresRun` (`restart = fun _ ↦ true`) iterations.
3. **Direct 2-step unrestarted IR-FGMRES witness for literal $T(x)$ increase**:
   `exists_irFgmresStep_two_irnLiteralT_increase` showing literal eq. (27) $T(x)$ increases along
   two valid Flexible Arnoldi steps while `irnTrueSmoothedObj` strictly decreases.

## Main declarations

- `Papers.«arxiv-2502.02303».exists_step1_irnTrueSmoothedObj_increase_fin_one`.
- `Papers.«arxiv-2502.02303».restartedZeroLamSeq_eq_irFgmres`,
  `Papers.«arxiv-2502.02303».isIRFGMRESTrajectory_restartedZeroLamSeq`,
  `Papers.«arxiv-2502.02303».exists_irFgmresStep_two_irnLiteralT_increase`.

## Source correspondence

- `main_final.tex`, Section `\label{sec:theory}`
  (Propositions 5.1, 5.3, 5.4, Corollary 5.2).

-/

@[expose] public section

open Filter Matrix Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2502_02303

/-! ### 1. Step-1 initialization W_1 = I counterexample & Section 5 solver realizations -/

section Step1AndSection5Counterexamples

private lemma pinv_one_col_eq {m' : Type*} [Fintype m']
    (u : EuclideanSpace ℝ m') (r : EuclideanSpace ℝ m') (hu : u ≠ 0) :
    let U : Matrix m' (Fin 1) ℝ := Matrix.of fun i _ ↦ u.ofLp i
    U.pinv *ᵥ r.ofLp = fun _ ↦ ⟪u, r⟫_ℝ / ‖u‖ ^ 2 := by
  classical
  intro U
  let c : ℝ := ⟪u, r⟫_ℝ / ‖u‖ ^ 2
  have hu_sq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hLS : U.IsLeastSquaresSol r (WithLp.toLp 2 (fun _ : Fin 1 ↦ c)) := by
    intro y
    have hU_apply : ∀ w : EuclideanSpace ℝ (Fin 1), U.toEuclideanLin w = w.ofLp 0 • u := by
      intro w; apply WithLp.ofLp_injective 2; ext i
      simp [U, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [hU_apply, hU_apply]
    have hres_s : ∀ s : ℝ, ‖s • u - r‖ ^ 2 =
        ‖r‖ ^ 2 - 2 * s * ⟪u, r⟫_ℝ + s ^ 2 * ‖u‖ ^ 2 := fun s ↦ by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left]
      ring
    rw [hres_s, hres_s]
    have hdiff :
        (‖r‖ ^ 2 - 2 * y.ofLp 0 * ⟪u, r⟫_ℝ + y.ofLp 0 ^ 2 * ‖u‖ ^ 2) -
          (‖r‖ ^ 2 - 2 * c * ⟪u, r⟫_ℝ + c ^ 2 * ‖u‖ ^ 2) =
        ‖u‖ ^ 2 * (y.ofLp 0 - c) ^ 2 := by
      dsimp [c]; field_simp [hu_sq_pos.ne']; ring
    linarith [mul_nonneg hu_sq_pos.le (sq_nonneg (y.ofLp 0 - c))]
  have hinj : Function.Injective U.toEuclideanLin := by
    intro y₁ y₂ hy
    have hy0 : (y₁.ofLp 0 - y₂.ofLp 0) • u = 0 := by
      have hsub := congrArg WithLp.ofLp (sub_eq_zero.mpr hy)
      apply WithLp.ofLp_injective 2; ext i
      have hi := congr_fun hsub i
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_one, Fin.isValue, WithLp.ofLp_sub, Pi.sub_apply, U, Matrix.of_apply,
        WithLp.ofLp_zero, Pi.zero_apply] at hi
      change (y₁.ofLp 0 - y₂.ofLp 0) * u.ofLp i = 0
      linarith
    have hcoeff : y₁.ofLp 0 - y₂.ofLp 0 = 0 := (smul_eq_zero.mp hy0).resolve_right hu
    apply WithLp.ofLp_injective 2; ext j; fin_cases j; exact sub_eq_zero.mp hcoeff
  have heq_img := Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp hLS
  have hpinv_img := Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp
    (Matrix.isLeastSquaresSol_pinv U r)
  have hpinv_apply : U.toEuclideanLin (U.pinv.toEuclideanLin r) = U.toEuclideanLin
      (WithLp.toLp 2 fun _ : Fin 1 ↦ c) :=
    hpinv_img.trans heq_img.symm
  exact congrArg WithLp.ofLp (hinj hpinv_apply)

/-- **Step-1 weight initialization $W_1 = I$ counterexample**: on `Fin 1` with $A = L = 1$,
$b = [1]$, $\lambda = p = 1$, $\tau = 1/10$, and $x_0 = 0$, running step $1$ of `irFgmresRun`
(with `irFgmresInit` setting $W_1 = I$) yields $x_1 = [1/2]$, for which
`irnTrueSmoothedObj` strictly **increases** from $x_0$ ($6/5$) to $x_1$ ($> 5/4$), whereas
Proposition 5.1's monotonicity holds from $x_1$ onward (`{x_k}_{k ≥ 1}`). -/
theorem exists_step1_irnTrueSmoothedObj_increase_fin_one :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let L : Matrix (Fin 1) (Fin 1) ℝ := 1
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let x₀ : EuclideanSpace ℝ (Fin 1) := 0
    let lam : ℝ := 1
    let p : ℝ := 1
    let tau : ℝ := 1 / 10
    let run := irFgmresRun A L b x₀ lam p tau (fun _ ↦ false)
    (run 0).2.W = 1 ∧ (run 0).2.x = 0 ∧
      (run 1).2.x = WithLp.toLp 2 ![1 / 2] ∧
      irnTrueSmoothedObj A b L lam p tau (run 0).2.x <
        irnTrueSmoothedObj A b L lam p tau (run 1).2.x := by
  intro A L b x₀ lam p tau run
  let x₁_exp : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
  have hrun1_eq : run 1 = ⟨1, irFgmresStep A b L lam p tau (irFgmresInit A b 0)⟩ := rfl
  have hZ1_top : LinearMap.range (run 1).2.Z.toEuclideanLin = ⊤ := by
    rw [hrun1_eq, eq_top_iff]
    intro v _
    have hv0 : stepFAZ (irFgmresInit A b 0).V ((irFgmresInit A b 0).W * L)
        (Nat.succ_pos 0) = WithLp.toLp 2 ![1] := by
      rw [stepFAZ_def]
      have hW0 : (irFgmresInit A b 0).W = 1 := rfl
      have hW : (irFgmresInit A b 0).W * L = 1 := by rw [hW0, Matrix.one_mul]
      rw [hW, inv_one, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
      apply WithLp.ofLp_injective 2; ext i; fin_cases i
      have hb_norm : ‖b‖ = 1 := by
        have hsq : ‖b‖ ^ 2 = 1 := by simp [EuclideanSpace.norm_sq_eq, b]
        nlinarith [norm_nonneg b]
      change ((initUnitCol (b - A.toEuclideanLin 0)) 0 0) = 1
      rw [initUnitCol_def, Matrix.of_apply]
      simp [A, b, hb_norm]
    refine ⟨WithLp.toLp 2 ![v.ofLp 0], ?_⟩
    apply WithLp.ofLp_injective 2; ext i; fin_cases i
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
      Fin.sum_univ_one]
    change appendCol (irFgmresInit A b 0).Z
      (stepFAZ (irFgmresInit A b 0).V ((irFgmresInit A b 0).W * L) (Nat.succ_pos 0)) 0
      (Fin.last 0) * v.ofLp 0 = v.ofLp 0
    rw [appendCol_apply_last, hv0]
    simp
  have hx1_eq : (run 1).2.x = x₁_exp := by
    have hmem : (irFgmresInit A b 0).x ∈ LinearMap.range (run 1).2.Z.toEuclideanLin :=
      hZ1_top ▸ Submodule.mem_top
    have hmin := isLeast_irnWeightedObj_range_of_mem_range A b (1 : Matrix (Fin 1) (Fin 1) ℝ) L
      (run 1).2.Z (by norm_num : (0 : ℝ) ≤ lam) hmem
    have hx_min_all : ∀ y : EuclideanSpace ℝ (Fin 1),
        irnWeightedObj A b 1 L lam (run 1).2.x ≤ irnWeightedObj A b 1 L lam y :=
      fun y ↦ hmin.2 y (hZ1_top ▸ Submodule.mem_top)
    have hker1 : LinearMap.ker A.toEuclideanLin ⊓
        LinearMap.ker ((1 : Matrix (Fin 1) (Fin 1) ℝ) * L).toEuclideanLin = ⊥ := by
      simp [A, Matrix.toEuclideanLin]
    obtain ⟨_, -, huniq⟩ :=
      existsUnique_isMin_irnWeightedObj A b 1 L (lam := lam) (Or.inl ⟨by norm_num, hker1⟩)
    have h_exp_min : ∀ y : EuclideanSpace ℝ (Fin 1),
        irnWeightedObj A b 1 L lam x₁_exp ≤ irnWeightedObj A b 1 L lam y := fun y ↦ by
      rw [irnWeightedObj_def, irnWeightedObj_def]
      have hsq : ∀ u : EuclideanSpace ℝ (Fin 1),
          ‖A.toEuclideanLin u - b‖ ^ 2 +
              lam * ‖((1 : Matrix (Fin 1) (Fin 1) ℝ) * L).toEuclideanLin u‖ ^ 2 =
            (u.ofLp 0 - 1) ^ 2 + (u.ofLp 0) ^ 2 := fun u ↦ by
        simp [A, L, b, lam, Matrix.toEuclideanLin, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs,
          sq_abs]
      rw [hsq x₁_exp, hsq y]
      dsimp [x₁_exp]; nlinarith [sq_nonneg (y.ofLp 0 - 1 / 2)]
    exact (huniq (run 1).2.x hx_min_all).trans (huniq x₁_exp h_exp_min).symm
  have hJ0 : irnTrueSmoothedObj A b L lam p tau (run 0).2.x = 6 / 5 := by
    change irnTrueSmoothedObj A b L lam p tau 0 = 6 / 5
    rw [irnTrueSmoothedObj_def]
    have hsqrt : ((0 : ℝ) ^ 2 + tau ^ 2) ^ (p / 2) = 1 / 10 := by
      rw [show (0 : ℝ) ^ 2 + tau ^ 2 = (1 / 10 : ℝ) ^ 2 by dsimp [tau]; norm_num]
      have hp2 : p / 2 = (1 : ℝ) / 2 := rfl
      rw [hp2, ← Real.rpow_two, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hbn : ‖b‖ ^ 2 = 1 := by simp [b, EuclideanSpace.norm_sq_eq]
    rw [Fin.sum_univ_one, map_zero, zero_sub, norm_neg, WithLp.ofLp_zero,
      Pi.zero_apply, hsqrt, hbn]
    dsimp [lam]; norm_num
  have hJ1_gt : (5 / 4 : ℝ) < irnTrueSmoothedObj A b L lam p tau (run 1).2.x := by
    rw [hx1_eq, irnTrueSmoothedObj_def]
    have hnorm_res : ‖A.toEuclideanLin x₁_exp - b‖ ^ 2 = 1 / 4 := by
      simp [A, b, x₁_exp, Matrix.toEuclideanLin, EuclideanSpace.norm_sq_eq,
        Real.norm_eq_abs, sq_abs]
      norm_num
    have hsqrt_gt : (1 / 2 : ℝ) < ((1 / 2 : ℝ) ^ 2 + tau ^ 2) ^ (p / 2) := by
      have hp2 : p / 2 = (1 : ℝ) / 2 := rfl
      have h1 : (1 / 2 : ℝ) = ((1 / 2 : ℝ) ^ 2) ^ (p / 2) := by
        rw [hp2, ← Real.rpow_two, ← Real.rpow_mul (by norm_num)]
        norm_num
      have hp_pos : 0 < p / 2 := by rw [hp2]; norm_num
      have hlt : (1 / 2 : ℝ) ^ 2 < (1 / 2 : ℝ) ^ 2 + tau ^ 2 :=
        lt_add_of_pos_right _ (by dsimp [tau]; positivity)
      conv_lhs => rw [h1]
      exact Real.rpow_lt_rpow (sq_nonneg _) hlt hp_pos
    have hLx : L.toEuclideanLin x₁_exp 0 = 1 / 2 := by
      simp [L, x₁_exp, Matrix.toEuclideanLin]
    rw [hnorm_res, Fin.sum_univ_one, hLx]
    dsimp [lam]
    linarith
  exact ⟨rfl, rfl, hx1_eq, by linarith⟩

private lemma irFgmres_zero_lam_one_step_eq
    (A : Matrix (Fin 3) (Fin 3) ℝ) (b : EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (W : Matrix (Fin 3) (Fin 3) ℝ)
    (hAz_ne : A.toEuclideanLin (W⁻¹.toEuclideanLin (‖b - A.toEuclideanLin x‖⁻¹ •
      (b - A.toEuclideanLin x))) ≠ 0) :
    let r := b - A.toEuclideanLin x
    let z := W⁻¹.toEuclideanLin (‖r‖⁻¹ • r)
    let st : IRFGMRESState (Fin 3) 0 :=
      { Z := 0, H := 0, V := initUnitCol r, W := W, x := x }
    (irFgmresStep A b 1 0 1 1 st).x =
      x + (⟪A.toEuclideanLin z, r⟫_ℝ / ‖A.toEuclideanLin z‖ ^ 2) • z := by
  classical
  intro r z st
  have hz_eq : stepFAZ st.V (st.W * 1) (Nat.succ_pos 0) = z := by
    apply WithLp.ofLp_injective 2; ext i
    change ((W * 1)⁻¹ *ᵥ (st.V.col 0)) i = (W⁻¹ *ᵥ (‖r‖⁻¹ • r).ofLp) i
    have hcol : st.V.col 0 = (‖r‖⁻¹ • r).ofLp := by ext j; rfl
    rw [Matrix.mul_one, hcol]
  let Z' := appendCol st.Z (stepFAZ st.V (st.W * 1) (Nat.succ_pos 0))
  have hZ'_eq : Z' = Matrix.of fun i _ ↦ z.ofLp i := by
    ext i j; fin_cases j
    change appendCol (0 : Matrix (Fin 3) (Fin 0) ℝ) (stepFAZ st.V (st.W * 1) (Nat.succ_pos 0)) i
      (Fin.last 0) = z.ofLp i
    rw [appendCol_apply_last, hz_eq]
  let u : EuclideanSpace ℝ (Fin 3) := A.toEuclideanLin z
  let U : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ u.ofLp i
  let M : Matrix (Fin 3 ⊕ Fin 3) (Fin 1) ℝ := Matrix.fromRows U 0
  let rhs : EuclideanSpace ℝ (Fin 3 ⊕ Fin 3) :=
    WithLp.toLp 2 (Sum.elim r.ofLp (fun _ : Fin 3 ↦ (0 : ℝ)))
  have hsubMat : irnSubspaceMatrix A W 1 Z' 0 = M := by
    ext idx j; fin_cases j
    cases idx with
    | inl i =>
      change (A * Z') i 0 = u.ofLp i
      rw [hZ'_eq, Matrix.mul_apply]
      change ∑ k : Fin 3, A i k * z.ofLp k = (A *ᵥ z.ofLp) i
      simp [Matrix.mulVec, dotProduct]
    | inr i =>
      rw [irnSubspaceMatrix_def]
      simp [M]
  have hsubRhs : irnRefinementRhs r W 1 x 0 = rhs := by
    apply WithLp.ofLp_injective 2; ext idx
    rw [irnRefinementRhs_def]
    cases idx <;> simp [rhs]
  have hpinv_fromRows :
      M.pinv *ᵥ rhs.ofLp = U.pinv *ᵥ r.ofLp := by
    have hLS : M.IsLeastSquaresSol rhs (WithLp.toLp 2 (U.pinv *ᵥ r.ofLp)) := by
      intro y
      have hM_norm : ∀ w : EuclideanSpace ℝ (Fin 1),
          ‖M.toEuclideanLin w - rhs‖ = ‖U.toEuclideanLin w - r‖ := fun w ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
        have h0 : ∑ j : Fin 3, ‖(M.toEuclideanLin w - rhs).ofLp (Sum.inr j)‖ ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp [M, rhs, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
        rw [h0, add_zero]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [M, rhs, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [hM_norm, hM_norm]
      exact Matrix.isLeastSquaresSol_pinv U r y
    have hinj : Function.Injective M.toEuclideanLin := by
      intro y₁ y₂ hy
      have hyU : U.toEuclideanLin (y₁ - y₂) = 0 := by
        apply WithLp.ofLp_injective 2; ext i
        have hi := congr_fun (congrArg WithLp.ofLp (sub_eq_zero.mpr hy)) (Sum.inl i)
        simpa only [M, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          WithLp.ofLp_sub, Pi.sub_apply, Matrix.fromRows_apply_inl, WithLp.ofLp_zero,
          Pi.zero_apply, Fin.sum_univ_one, Fin.isValue, mul_sub] using hi
      have hy0 : (y₁.ofLp 0 - y₂.ofLp 0) • u = 0 := by
        apply WithLp.ofLp_injective 2; ext i
        have hi := congr_fun (congrArg WithLp.ofLp hyU) i
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_one, Fin.isValue, WithLp.ofLp_sub, Pi.sub_apply, U, Matrix.of_apply,
          WithLp.ofLp_zero, Pi.zero_apply] at hi
        change (y₁.ofLp 0 - y₂.ofLp 0) * u.ofLp i = 0
        linarith
      have hcoeff : y₁.ofLp 0 - y₂.ofLp 0 = 0 := (smul_eq_zero.mp hy0).resolve_right hAz_ne
      apply WithLp.ofLp_injective 2; ext j; fin_cases j; exact sub_eq_zero.mp hcoeff
    have heq_img := Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp hLS
    have hpinv_img := Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp
      (Matrix.isLeastSquaresSol_pinv M rhs)
    have hpinv_apply : M.toEuclideanLin (M.pinv.toEuclideanLin rhs) =
        M.toEuclideanLin (WithLp.toLp 2 (U.pinv *ᵥ r.ofLp)) :=
      hpinv_img.trans heq_img.symm
    exact congrArg WithLp.ofLp (hinj hpinv_apply)
  have hcoeff : irnSubspaceUpdateCoeff A r W 1 x Z' 0 =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ ⟪u, r⟫_ℝ / ‖u‖ ^ 2) := by
    rw [irnSubspaceUpdateCoeff_def, hsubMat, hsubRhs, hpinv_fromRows,
      pinv_one_col_eq u r hAz_ne]
  change x + Z'.toEuclideanLin (irnSubspaceUpdateCoeff A r W 1 x Z' 0) = _
  rw [hcoeff]
  congr 1
  apply WithLp.ofLp_injective 2; ext i
  rw [hZ'_eq]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm, u]

/-- **Solver realization of `restartedZeroLamSeq` via `irFgmresRun` (`restart = fun _ ↦ true`)**:
for $A = \mathrm{diag}(2, 1, 0)$, $b = (1, 1, 1)$, $L = I_3$, $\lambda = 0$, $p = \tau = 1$, every
step of `restartedZeroLamSeq` matches the concrete 1-step-restarted `irFgmresRun` state sequence,
and `{restartedZeroLamSeq (k + 1)}` is a concrete `IsIRFGMRESTrajectory`. -/
theorem restartedZeroLamSeq_eq_irFgmres (k : ℕ) :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 1, 0]
    let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
    let run := irFgmresRun A 1 b 0 0 1 1 (fun _ ↦ true)
    (run k).2.x = restartedZeroLamSeq k ∧
      (k = 0 → (run 0).2.W = 1 ∧
        restartedZeroLamSeq 1 = (irFgmresStep A b 1 0 1 1 (irFgmresInit A b 0)).x) := by
  intro A b run
  have hW0_eq : irnSmoothWeightMatrix 1 1 (0 : EuclideanSpace ℝ (Fin 3)) =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    rw [irnSmoothWeightMatrix_def, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, Matrix.one_apply_eq]
      change irnSmoothWeightEntry (1 : ℝ) 1 0 = 1
      rw [irnSmoothWeightEntry_def]
      have hexp : ((1 : ℝ) - 2) / 4 = -((1 : ℝ) / 4) := by norm_num
      simp [hexp]
    · simp [hij, Matrix.one_apply_ne]
  have hstep_k : ∀ m : ℕ,
      let x := restartedZeroLamSeq m
      let st : IRFGMRESState (Fin 3) 0 :=
        { Z := 0, H := 0, V := initUnitCol (b - A.toEuclideanLin x),
          W := irnSmoothWeightMatrix 1 1 x, x := x }
      restartedZeroLamSeq (m + 1) = (irFgmresStep A b 1 0 1 1 st).x := by
    intro m x st
    obtain ⟨_, hr0_ne, _, _⟩ := restartedZeroLamSeq_invariant m
    let r : EuclideanSpace ℝ (Fin 3) := b - A.toEuclideanLin x
    have hr2 : r.ofLp 2 = 1 := by
      change b.ofLp 2 - (A *ᵥ x.ofLp) 2 = 1; simp [A, b, Matrix.mulVec_diagonal]
    have hr_ne : r ≠ 0 := fun h0 ↦
      one_ne_zero (hr2.symm.trans (congr_fun (congr_arg WithLp.ofLp h0) 2))
    let W : Matrix (Fin 3) (Fin 3) ℝ := irnSmoothWeightMatrix 1 1 x
    let z : EuclideanSpace ℝ (Fin 3) := W⁻¹.toEuclideanLin (‖r‖⁻¹ • r)
    have hAz_ne : A.toEuclideanLin z ≠ 0 := by
      intro h0
      have h0' := congr_fun (congr_arg WithLp.ofLp h0) 0
      have hr0_eq : r.ofLp 0 = 1 - 2 * x.ofLp 0 := by
        change b.ofLp 0 - (A *ᵥ x.ofLp) 0 = _; simp [A, b, Matrix.mulVec_diagonal]
      have hz0 : z.ofLp 0 = ‖r‖⁻¹ * ((x.ofLp 0) ^ 2 + 1) ^ (4⁻¹ : ℝ) * (1 - 2 * x.ofLp 0) := by
        change (W⁻¹ *ᵥ (‖r‖⁻¹ • r).ofLp) 0 = _
        dsimp [W]; rw [inv_irnSmoothWeightMatrix_one_one x, Matrix.mulVec_diagonal]
        change ((x.ofLp 0) ^ 2 + 1) ^ (4⁻¹ : ℝ) * (‖r‖⁻¹ * r.ofLp 0) = _; rw [hr0_eq]; ring
      have hAz0 : (A.toEuclideanLin z).ofLp 0 = 2 * z.ofLp 0 := by
        change (A *ᵥ z.ofLp) 0 = 2 * z.ofLp 0; simp [A, Matrix.mulVec_diagonal]
      rw [hAz0, hz0] at h0'
      have hpos4 : ((x.ofLp 0) ^ 2 + 1) ^ (4⁻¹ : ℝ) ≠ 0 :=
        (Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one) _).ne'
      exact mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero
        (inv_ne_zero (norm_ne_zero_iff.mpr hr_ne)) hpos4) hr0_ne) h0'
    rw [restartedZeroLamSeq_succ]; change restartedZeroLamStep x = _
    rw [irFgmres_zero_lam_one_step_eq A b x W hAz_ne]; rfl
  have hrun_eq : ∀ m : ℕ,
      (run m).2.x = restartedZeroLamSeq m ∧
        (run m).2.W = irnSmoothWeightMatrix 1 1 (restartedZeroLamSeq m) := by
    intro m
    induction m with
    | zero =>
      refine ⟨rfl, ?_⟩
      change (1 : Matrix (Fin 3) (Fin 3) ℝ) = irnSmoothWeightMatrix 1 1 0
      exact hW0_eq.symm
    | succ m ih =>
      rcases ih with ⟨ihx, ihW⟩
      dsimp only [run]
      rw [irFgmresRun_succ_of_restart A 1 b 0 0 1 1 (fun _ ↦ true) rfl]
      have hst_eq : irFgmresRestart A b (run m).2 =
          { Z := 0, H := 0, V := initUnitCol (b - A.toEuclideanLin (restartedZeroLamSeq m)),
            W := irnSmoothWeightMatrix 1 1 (restartedZeroLamSeq m),
            x := restartedZeroLamSeq m } := by
        have hdef : irFgmresRestart A b (run m).2 =
            { Z := 0, H := 0, V := initUnitCol (b - A.toEuclideanLin (run m).2.x),
              W := (run m).2.W, x := (run m).2.x } := rfl
        rw [hdef, ihx, ihW]
      have hx' : (irFgmresStep A b 1 0 1 1 (irFgmresRestart A b (run m).2)).x =
          restartedZeroLamSeq (m + 1) := by
        rw [hst_eq]; exact (hstep_k m).symm
      refine ⟨hx', ?_⟩
      change irnSmoothWeightMatrix 1 1
        ((1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin
          (irFgmresStep A b 1 0 1 1 (irFgmresRestart A b (run m).2)).x) = _
      rw [hx']; simp [Matrix.toEuclideanLin]
  refine ⟨(hrun_eq k).1, ?_⟩
  rintro rfl
  refine ⟨rfl, ?_⟩
  have hx1 := (hrun_eq 1).1
  dsimp only [run] at hx1
  rw [irFgmresRun_succ_of_restart A 1 b 0 0 1 1 (fun _ ↦ true) rfl] at hx1
  have hrst0 : irFgmresRestart A b (run 0).2 = irFgmresInit A b 0 := rfl
  rw [hrst0] at hx1
  exact hx1.symm

/-- `fun k ↦ restartedZeroLamSeq (k + 1)` is a concrete `IsIRFGMRESTrajectory` at $\lambda = 0$,
directly tying the $\lambda = 0$ divergence counterexample to `irFgmresRun`. -/
theorem isIRFGMRESTrajectory_restartedZeroLamSeq :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 1, 0]
    let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
    IsIRFGMRESTrajectory A b 1 0 1 1 (fun k ↦ restartedZeroLamSeq (k + 1)) := by
  intro A b
  refine ⟨0, fun _ ↦ true, fun k ↦ ?_⟩
  exact (restartedZeroLamSeq_eq_irFgmres (k + 1)).1.symm

private lemma exists_irFgmresStep_two_helpers_sq_rpow {r : ℝ} (hr : 0 < r) :
    (r ^ 2) ^ (((1 : ℝ) - 2) / 2) = r⁻¹ := by
  calc (r ^ 2) ^ (((1 : ℝ) - 2) / 2)
      = (r ^ (2 : ℝ)) ^ (-1 / 2 : ℝ) := by rw [Real.rpow_two]; norm_num
    _ = r ^ ((2 : ℝ) * (-1 / 2)) := (Real.rpow_mul hr.le _ _).symm
    _ = r ^ (-1 : ℝ) := by norm_num
    _ = r⁻¹ := Real.rpow_neg_one r

/-- **Direct 2-step unrestarted IR-FGMRES witness for literal $T(x)$ increase**: on `Fin 3` with
$A = \begin{bmatrix} 4/5 & 0 & 3/5 \\ 3/5 & 0 & -4/5 \\ 0 & 1 & 0 \end{bmatrix}$,
$b = [21/20, 0, 0]^\top$, $L = I_3$, $\lambda = 13/20$, $p = 1$, $\tau = 3/10$, running two
unrestarted `irFgmresStep`s from `irFgmresInit A b 0` produces `st₁.x = [28/55, 0, 0]` and
`st₂.x = [2/5, 0, 0]` with no breakdown, so `irnTrueSmoothedObj` decreases while `irnLiteralT`
strictly increases by `106 / 15125`. -/
theorem exists_irFgmresStep_two_irnLiteralT_increase :
    let A : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![4 / 5, 0, 3 / 5], ![3 / 5, 0, -4 / 5], ![0, 1, 0]]
    let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![21 / 20, 0, 0]
    let L : Matrix (Fin 3) (Fin 3) ℝ := 1
    let lam : ℝ := 13 / 20
    let p : ℝ := 1
    let tau : ℝ := 3 / 10
    let sts := irFgmresUnrestartedState A L b 0 lam p tau
    (sts 1).x = WithLp.toLp 2 ![28 / 55, 0, 0] ∧
      (sts 2).x = WithLp.toLp 2 ![2 / 5, 0, 0] ∧
      irnTrueSmoothedObj A b L lam p tau (sts 2).x <
        irnTrueSmoothedObj A b L lam p tau (sts 1).x ∧
      irnLiteralT A b L lam p tau (sts 2).x - irnLiteralT A b L lam p tau (sts 1).x = 106 / 15125 ∧
      irnLiteralT A b L lam p tau (sts 1).x < irnLiteralT A b L lam p tau (sts 2).x := by
  classical
  intro A b L lam p tau sts
  let st₀ := sts 0
  let st₁ := sts 1
  let st₂ := sts 2
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  have htau_ne : tau ≠ 0 := by dsimp [tau]; norm_num
  have hlam_pos : 0 < lam := by dsimp [lam]; norm_num
  have hb_norm : ‖b‖ = 21 / 20 := by
    have hsq : ‖b‖ ^ 2 = (21 / 20 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [b]
    nlinarith [norm_nonneg b]
  have hr₀_eq : b - A.toEuclideanLin (0 : EuclideanSpace ℝ (Fin 3)) = b := by simp
  have hv₀_eq : WithLp.toLp 2 (st₀.V.col 0) = e₀ := by
    apply WithLp.ofLp_injective 2; ext i
    change ((initUnitCol (b - A.toEuclideanLin 0)) i 0) = e₀.ofLp i
    rw [initUnitCol_def, Matrix.of_apply, hr₀_eq, hb_norm]
    fin_cases i <;> simp [b, e₀, EuclideanSpace.single]
  have hz₁_eq : stepFAZ st₀.V (st₀.W * 1) (Nat.succ_pos 0) = e₀ := by
    rw [stepFAZ_def]
    have hW0 : st₀.W = 1 := rfl
    rw [hW0, Matrix.one_mul, inv_one, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
    exact hv₀_eq
  have hZ₁_eq : st₁.Z = Matrix.of fun i _ ↦ e₀.ofLp i := by
    ext i j; fin_cases j
    change (appendCol st₀.Z (stepFAZ st₀.V (st₀.W * 1) (Nat.succ_pos 0))) i (Fin.last 0) = _
    rw [appendCol_apply_last, hz₁_eq]; rfl
  have hAtA : Aᵀ * A = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hkerA : LinearMap.ker A.toEuclideanLin = ⊥ := by
    rw [eq_bot_iff]; intro y hy
    have h0 : (Aᵀ * A).toEuclideanLin y = 0 := by
      calc (Aᵀ * A).toEuclideanLin y = Aᵀ.toEuclideanLin (A.toEuclideanLin y) := by
            simp [Matrix.toEuclideanLin]
        _ = 0 := by rw [hy, map_zero]
    simpa [hAtA, Matrix.toEuclideanLin] using h0
  have hx₁_val : st₁.x = WithLp.toLp 2 ![28 / 55, 0, 0] := by
    let S₁ := LinearMap.range st₁.Z.toEuclideanLin
    have hx₀_in : (0 : EuclideanSpace ℝ (Fin 3)) ∈ S₁ := Submodule.zero_mem _
    have hmin_st1 := (isLeast_irnWeightedObj_range_of_mem_range A b st₀.W L st₁.Z hlam_pos.le
      hx₀_in).2
    have hmem_st1 : st₁.x ∈ S₁ :=
      (isLeast_irnWeightedObj_range_of_mem_range A b st₀.W L st₁.Z hlam_pos.le hx₀_in).1
    have hS₁_eq : S₁ = Submodule.span ℝ {e₀} := by
      apply le_antisymm
      · rintro _ ⟨c, rfl⟩
        refine Submodule.mem_span_singleton.mpr ⟨c.ofLp 0, ?_⟩
        apply WithLp.ofLp_injective 2; ext i
        rw [hZ₁_eq]
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
      · rw [Submodule.span_singleton_le_iff_mem]
        refine ⟨EuclideanSpace.single 0 1, ?_⟩
        apply WithLp.ofLp_injective 2; ext i
        rw [hZ₁_eq]
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    let x₁_exp : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![28 / 55, 0, 0]
    have hx₁_in_S : x₁_exp ∈ S₁ := by
      rw [hS₁_eq]; refine Submodule.mem_span_singleton.mpr ⟨28 / 55, ?_⟩
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [x₁_exp, e₀, EuclideanSpace.single]
    have hx₁_min : ∀ y ∈ S₁,
        irnWeightedObj A b st₀.W L lam x₁_exp ≤ irnWeightedObj A b st₀.W L lam y := by
      intro y hy
      rw [hS₁_eq] at hy
      rcases Submodule.mem_span_singleton.mp hy with ⟨t, rfl⟩
      have hres : ∀ u : EuclideanSpace ℝ (Fin 3), u.ofLp 1 = 0 → u.ofLp 2 = 0 →
          ‖A.toEuclideanLin u - b‖ ^ 2 = (u.ofLp 0) ^ 2 - (42 / 25) * u.ofLp 0 + (21 / 20) ^ 2 := by
        intro u hu1 hu2
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        have hc0 : (A.toEuclideanLin u - b).ofLp 0 = (4 / 5) * u.ofLp 0 - 21 / 20 := by
          change (A *ᵥ u.ofLp) 0 - b.ofLp 0 = _
          simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hu1, hu2]
        have hc1 : (A.toEuclideanLin u - b).ofLp 1 = (3 / 5) * u.ofLp 0 := by
          change (A *ᵥ u.ofLp) 1 - b.ofLp 1 = _
          simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hu1, hu2]
        have hc2 : (A.toEuclideanLin u - b).ofLp 2 = 0 := by
          change (A *ᵥ u.ofLp) 2 - b.ofLp 2 = 0
          simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hu1]
        rw [hc0, hc1, hc2, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
          sq_abs]; ring
      have hW0 : st₀.W = 1 := rfl
      rw [irnWeightedObj_def, irnWeightedObj_def, hW0, Matrix.one_mul,
        hres x₁_exp rfl rfl, hres (t • e₀) (by simp [e₀, EuclideanSpace.single])
          (by simp [e₀, EuclideanSpace.single])]
      have hL1 :
          ‖(1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin x₁_exp‖ ^ 2 = (28 / 55 : ℝ) ^ 2 := by
        simp [Matrix.toEuclideanLin, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, x₁_exp]
      have hL2 : ‖(1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin (t • e₀)‖ ^ 2 = t ^ 2 := by
        simp [Matrix.toEuclideanLin, EuclideanSpace.norm_sq_eq, e₀, EuclideanSpace.single]
      have he00 : e₀.ofLp 0 = 1 := by simp [e₀, EuclideanSpace.single]
      have hte0 : (t • e₀).ofLp 0 = t := by simp [he00]
      rw [hL1, hL2, hte0]
      dsimp [x₁_exp, lam]; nlinarith [sq_nonneg (t - 28 / 55)]
    obtain ⟨_, -, huniq⟩ := existsUnique_isMinOn_irnWeightedObj_submodule A b st₀.W L
      (Or.inr ⟨hlam_pos.le, hkerA⟩) S₁
    exact (huniq st₁.x ⟨hmem_st1, hmin_st1⟩).trans (huniq x₁_exp ⟨hx₁_in_S, hx₁_min⟩).symm
  have hAz₁ : A.toEuclideanLin e₀ = WithLp.toLp 2 ![4 / 5, 3 / 5, 0] := by
    apply WithLp.ofLp_injective 2; ext i
    change (A *ᵥ e₀.ofLp) i = _
    fin_cases i <;>
      simp [A, e₀, EuclideanSpace.single, Matrix.mulVec, dotProduct]
  have hres₁ : stepFARes A st₀.V (st₀.W * 1) (Nat.succ_pos 0) =
      WithLp.toLp 2 ![0, 3 / 5, 0] := by
    rw [stepFARes_def, InnerProductSpace.mgsFinalRes_eq_sub_sum]
    have hmgs0 : InnerProductSpace.mgsCoeff ℝ (fun _ : Fin 1 ↦ WithLp.toLp 2 (st₀.V.col 0))
        (A.toEuclideanLin (stepFAZ st₀.V (st₀.W * 1) (Nat.succ_pos 0))) 0 = 4 / 5 := by
      rw [InnerProductSpace.mgsCoeff_def]
      have h0 : (0 : Fin 1).castSucc = 0 := rfl
      rw [h0, InnerProductSpace.mgsRes_zero, hv₀_eq, hz₁_eq, hAz₁, PiLp.inner_apply,
        Fin.sum_univ_three]
      simp [e₀, EuclideanSpace.single]
    rw [Fin.sum_univ_one]
    change A.toEuclideanLin (stepFAZ st₀.V (st₀.W * 1) (Nat.succ_pos 0)) -
      InnerProductSpace.mgsCoeff ℝ (fun _ : Fin 1 ↦ WithLp.toLp 2 (st₀.V.col 0))
        (A.toEuclideanLin (stepFAZ st₀.V (st₀.W * 1) (Nat.succ_pos 0))) 0 •
        WithLp.toLp 2 (st₀.V.col 0) = _
    rw [hmgs0, hz₁_eq, hAz₁, hv₀_eq]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [e₀, EuclideanSpace.single]
  have hv₁_eq : stepFAV A st₀.V (st₀.W * 1) (Nat.succ_pos 0) = e₁ := by
    rw [stepFAV_def, hres₁]
    have hnorm : ‖(WithLp.toLp 2 ![0, (3 / 5 : ℝ), 0] : EuclideanSpace ℝ (Fin 3))‖ = 3 / 5 := by
      have hsq : ‖(WithLp.toLp 2 ![0, (3 / 5 : ℝ), 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
          (3 / 5 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp
      nlinarith [norm_nonneg (WithLp.toLp 2 ![0, (3 / 5 : ℝ), 0] : EuclideanSpace ℝ (Fin 3))]
    rw [hnorm]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [e₁, EuclideanSpace.single]
  have hw2_0 : irnSmoothWeightEntry p tau (L.toEuclideanLin st₁.x 0) ^ 2 = 22 / 13 := by
    rw [irnSmoothWeightEntry_sq p htau_ne, hx₁_val,
      (by simp [L, Matrix.toEuclideanLin] :
        L.toEuclideanLin (WithLp.toLp 2 ![28 / 55, (0 : ℝ), 0]) 0 = 28 / 55),
      (by dsimp [tau]; norm_num : (28 / 55 : ℝ) ^ 2 + tau ^ 2 = (13 / 22 : ℝ) ^ 2)]
    dsimp [p]; rw [exists_irFgmresStep_two_helpers_sq_rpow (by norm_num : (0 : ℝ) < 13 / 22)]
    norm_num
  have hw2_zero : irnSmoothWeightEntry p tau 0 ^ 2 = 10 / 3 := by
    rw [irnSmoothWeightEntry_sq p htau_ne,
      (by dsimp [tau]; norm_num : (0 : ℝ) ^ 2 + tau ^ 2 = (3 / 10 : ℝ) ^ 2)]
    dsimp [p]; rw [exists_irFgmresStep_two_helpers_sq_rpow (by norm_num : (0 : ℝ) < 3 / 10)]
    norm_num
  have hW1_inv : (st₁.W * 1)⁻¹ = Matrix.diagonal fun i : Fin 3 ↦
      (irnSmoothWeightEntry p tau (L.toEuclideanLin st₁.x i))⁻¹ := by
    rw [Matrix.mul_one]
    change (irnSmoothWeightMatrix p tau (L.toEuclideanLin st₁.x))⁻¹ = _
    rw [inv_irnSmoothWeightMatrix p htau_ne]
    congr 1; ext i; exact (irnSmoothWeightEntry_inv p htau_ne _).symm
  have hz₂_dir : ∃ α : ℝ, α ≠ 0 ∧ stepFAZ st₁.V (st₁.W * 1) (Nat.succ_pos 1) = α • e₁ := by
    let α := (irnSmoothWeightEntry p tau 0)⁻¹
    have hα : α ≠ 0 := by
      have hne : irnSmoothWeightEntry p tau 0 ≠ 0 := by
        intro h0
        have hsq : irnSmoothWeightEntry p tau 0 ^ 2 = 0 := by rw [h0, zero_pow two_ne_zero]
        rw [hw2_zero] at hsq; norm_num at hsq
      exact inv_ne_zero hne
    refine ⟨α, hα, ?_⟩
    rw [stepFAZ_def, hW1_inv]
    apply WithLp.ofLp_injective 2; ext i
    change ((Matrix.diagonal fun j : Fin 3 ↦
      (irnSmoothWeightEntry p tau (L.toEuclideanLin st₁.x j))⁻¹) *ᵥ
      (appendCol st₀.V (stepFAV A st₀.V (st₀.W * 1) (Nat.succ_pos 0))).col 1) i =
      (α • e₁).ofLp i
    rw [Matrix.mulVec_diagonal]
    have hcol1 : (appendCol st₀.V (stepFAV A st₀.V (st₀.W * 1) (Nat.succ_pos 0))).col 1 =
        e₁.ofLp := by
      ext j
      change (appendCol st₀.V (stepFAV A st₀.V (st₀.W * 1) (Nat.succ_pos 0))) j (Fin.last 1) =
        e₁.ofLp j
      rw [appendCol_apply_last, hv₁_eq]
    rw [hcol1]
    have hx1_1 : L.toEuclideanLin st₁.x 1 = 0 := by
      rw [hx₁_val]; simp [L, Matrix.toEuclideanLin]
    fin_cases i <;> simp [e₁, EuclideanSpace.single, α, hx1_1]
  have hx₂_val : st₂.x = WithLp.toLp 2 ![2 / 5, 0, 0] := by
    obtain ⟨α, hα, hz₂_eq⟩ := hz₂_dir
    let S₂ := LinearMap.range st₂.Z.toEuclideanLin
    have hS₂_eq : S₂ = Submodule.span ℝ {e₀, e₁} := by
      have hZ₂_col0 : ∀ i : Fin 3, st₂.Z i 0 = e₀.ofLp i := fun i ↦ by
        change appendCol st₁.Z _ i (0 : Fin 1).castSucc = e₀.ofLp i
        rw [appendCol_apply_castSucc, hZ₁_eq, Matrix.of_apply]
      have hZ₂_col1 : ∀ i : Fin 3, st₂.Z i 1 = α * e₁.ofLp i := fun i ↦ by
        change appendCol st₁.Z (stepFAZ st₁.V (st₁.W * 1) (Nat.succ_pos 1)) i (Fin.last 1) = _
        rw [appendCol_apply_last, hz₂_eq]; rfl
      apply le_antisymm
      · rintro _ ⟨c, rfl⟩
        refine Submodule.mem_span_pair.mpr ⟨c.ofLp 0, α * c.ofLp 1, ?_⟩
        apply WithLp.ofLp_injective 2; ext i
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
          Matrix.mulVec, dotProduct, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [Fin.sum_univ_two, hZ₂_col0 i, hZ₂_col1 i]
        ring
      · rw [Submodule.span_le]
        rintro v (rfl | rfl)
        · refine ⟨EuclideanSpace.single 0 1, ?_⟩
          apply WithLp.ofLp_injective 2; ext i
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, hZ₂_col0]
        · refine ⟨EuclideanSpace.single 1 α⁻¹, ?_⟩
          apply WithLp.ofLp_injective 2; ext i
          simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
            Matrix.mulVec, dotProduct]
          rw [Fin.sum_univ_two, hZ₂_col0 i, hZ₂_col1 i]
          fin_cases i <;> simp [e₁, EuclideanSpace.single, mul_inv_cancel₀ hα]
    have hx₁_in_S₂ : st₁.x ∈ S₂ := by
      rw [hS₂_eq, hx₁_val]
      refine Submodule.mem_span_pair.mpr ⟨28 / 55, 0, ?_⟩
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
        simp [e₀, e₁, EuclideanSpace.single]
    have hmin_st2 := (isLeast_irnWeightedObj_range_of_mem_range A b st₁.W L st₂.Z hlam_pos.le
      hx₁_in_S₂).2
    have hmem_st2 : st₂.x ∈ S₂ :=
      (isLeast_irnWeightedObj_range_of_mem_range A b st₁.W L st₂.Z hlam_pos.le hx₁_in_S₂).1
    let x₂_exp : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2 / 5, 0, 0]
    have hx₂_in_S₂ : x₂_exp ∈ S₂ := by
      rw [hS₂_eq]; refine Submodule.mem_span_pair.mpr ⟨2 / 5, 0, ?_⟩
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
        simp [x₂_exp, e₀, e₁, EuclideanSpace.single]
    have hx₂_min : ∀ y ∈ S₂,
        irnWeightedObj A b st₁.W L lam x₂_exp ≤ irnWeightedObj A b st₁.W L lam y := by
      intro y hy
      rw [hS₂_eq] at hy
      rcases Submodule.mem_span_pair.mp hy with ⟨c₀, c₁, rfl⟩
      have hres2 : ∀ u : EuclideanSpace ℝ (Fin 3), u.ofLp 2 = 0 →
          ‖A.toEuclideanLin u - b‖ ^ 2 =
            (u.ofLp 0) ^ 2 - (42 / 25) * u.ofLp 0 + (21 / 20) ^ 2 + (u.ofLp 1) ^ 2 := by
        intro u hu2
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        have hc0 : (A.toEuclideanLin u - b).ofLp 0 = (4 / 5) * u.ofLp 0 - 21 / 20 := by
          change (A *ᵥ u.ofLp) 0 - b.ofLp 0 = _
          simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hu2]
        have hc1 : (A.toEuclideanLin u - b).ofLp 1 = (3 / 5) * u.ofLp 0 := by
          change (A *ᵥ u.ofLp) 1 - b.ofLp 1 = _
          simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hu2]
        have hc2 : (A.toEuclideanLin u - b).ofLp 2 = u.ofLp 1 := by
          change (A *ᵥ u.ofLp) 2 - b.ofLp 2 = _
          simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        rw [hc0, hc1, hc2, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs, sq_abs]; ring
      have hW1_eq : st₁.W = irnSmoothWeightMatrix p tau (L.toEuclideanLin st₁.x) := rfl
      have hW1_eval : ∀ z : EuclideanSpace ℝ (Fin 3), z.ofLp 2 = 0 →
          ‖(st₁.W * L).toEuclideanLin z‖ ^ 2 =
            (22 / 13) * (z.ofLp 0) ^ 2 + (10 / 3) * (z.ofLp 1) ^ 2 := by
        intro z hz2; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        have hx1_1' : st₁.x.ofLp 1 = 0 := by rw [hx₁_val]; rfl
        have h0 : (st₁.W * L).toEuclideanLin z 0 =
            irnSmoothWeightEntry p tau (L.toEuclideanLin st₁.x 0) * z.ofLp 0 := by
          simp [hW1_eq, L, irnSmoothWeightMatrix_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
            Matrix.mulVec_diagonal]
        have h1 : (st₁.W * L).toEuclideanLin z 1 = irnSmoothWeightEntry p tau 0 * z.ofLp 1 := by
          simp [hW1_eq, L, irnSmoothWeightMatrix_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
            Matrix.mulVec_diagonal, hx1_1']
        have h2 : (st₁.W * L).toEuclideanLin z 2 = 0 := by
          simp [hW1_eq, L, hz2, irnSmoothWeightMatrix_def, Matrix.toEuclideanLin,
            Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
        rw [h0, h1, h2, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs, sq_abs, mul_pow, mul_pow, hw2_0, hw2_zero]; ring
      rw [irnWeightedObj_def, irnWeightedObj_def,
        hres2 x₂_exp rfl, hres2 (c₀ • e₀ + c₁ • e₁) (by simp [e₀, e₁, EuclideanSpace.single]),
        hW1_eval x₂_exp rfl, hW1_eval (c₀ • e₀ + c₁ • e₁)
          (by simp [e₀, e₁, EuclideanSpace.single])]
      have hc0_eval : (c₀ • e₀ + c₁ • e₁).ofLp 0 = c₀ := by
        simp [e₀, e₁, EuclideanSpace.single]
      have hc1_eval : (c₀ • e₀ + c₁ • e₁).ofLp 1 = c₁ := by
        simp [e₀, e₁, EuclideanSpace.single]
      rw [hc0_eval, hc1_eval]
      dsimp [x₂_exp, lam]; nlinarith [sq_nonneg (c₀ - 2 / 5), sq_nonneg c₁]
    obtain ⟨_, -, huniq⟩ := existsUnique_isMinOn_irnWeightedObj_submodule A b st₁.W L
      (Or.inr ⟨hlam_pos.le, hkerA⟩) S₂
    exact (huniq st₂.x ⟨hmem_st2, hmin_st2⟩).trans (huniq x₂_exp ⟨hx₂_in_S₂, hx₂_min⟩).symm
  have hres_eval : ∀ u : EuclideanSpace ℝ (Fin 3), u.ofLp 1 = 0 → u.ofLp 2 = 0 →
      ‖A.toEuclideanLin u - b‖ ^ 2 =
        (u.ofLp 0) ^ 2 - (42 / 25) * u.ofLp 0 + (21 / 20) ^ 2 := by
    intro u hu1 hu2; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have hc0 : (A.toEuclideanLin u - b).ofLp 0 = (4 / 5) * u.ofLp 0 - 21 / 20 := by
      change (A *ᵥ u.ofLp) 0 - b.ofLp 0 = _
      simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hu1, hu2]
    have hc1 : (A.toEuclideanLin u - b).ofLp 1 = (3 / 5) * u.ofLp 0 := by
      change (A *ᵥ u.ofLp) 1 - b.ofLp 1 = _
      simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hu1, hu2]
    have hc2 : (A.toEuclideanLin u - b).ofLp 2 = 0 := by
      change (A *ᵥ u.ofLp) 2 - b.ofLp 2 = 0
      simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hu1]
    rw [hc0, hc1, hc2, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      sq_abs]; ring
  have hJ_lt : irnTrueSmoothedObj A b L lam p tau st₂.x <
      irnTrueSmoothedObj A b L lam p tau st₁.x := by
    have hsqrt_rpow : ∀ {r : ℝ}, 0 < r → (r ^ 2) ^ (p / 2) = r := fun {r} hr ↦ by
      dsimp [p]
      calc (r ^ 2) ^ ((1 : ℝ) / 2) = (r ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by rw [Real.rpow_two]
        _ = r ^ ((2 : ℝ) * (1 / 2)) := (Real.rpow_mul hr.le _ _).symm
        _ = r := by norm_num
    rw [hx₁_val, hx₂_val, irnTrueSmoothedObj_def, irnTrueSmoothedObj_def,
      hres_eval _ rfl rfl, hres_eval _ rfl rfl, Fin.sum_univ_three, Fin.sum_univ_three,
      (by simp [L, Matrix.toEuclideanLin] :
        L.toEuclideanLin (WithLp.toLp 2 ![28 / 55, (0 : ℝ), 0]) = WithLp.toLp 2 ![28 / 55, 0, 0]),
      (by simp [L, Matrix.toEuclideanLin] :
        L.toEuclideanLin (WithLp.toLp 2 ![2 / 5, (0 : ℝ), 0]) = WithLp.toLp 2 ![2 / 5, 0, 0])]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    rw [show (28 / 55 : ℝ) ^ 2 + tau ^ 2 = (13 / 22 : ℝ) ^ 2 by dsimp [tau]; norm_num,
      show (2 / 5 : ℝ) ^ 2 + tau ^ 2 = (1 / 2 : ℝ) ^ 2 by dsimp [tau]; norm_num,
      show (0 : ℝ) + tau ^ 2 = (3 / 10 : ℝ) ^ 2 by dsimp [tau]; norm_num,
      hsqrt_rpow (by norm_num), hsqrt_rpow (by norm_num), hsqrt_rpow (by norm_num)]
    dsimp [lam, p]; norm_num
  have hT_eval : ∀ (u : EuclideanSpace ℝ (Fin 3)) {r : ℝ}, 0 < r →
      (u.ofLp 0) ^ 2 + tau ^ 2 = r ^ 2 → u.ofLp 1 = 0 → u.ofLp 2 = 0 →
      irnLiteralT A b L lam p tau u =
        (u.ofLp 0) ^ 2 - (42 / 25) * u.ofLp 0 + (21 / 20) ^ 2 + lam * (r⁻¹ * (u.ofLp 0) ^ 2) := by
    intro u r hr hpyth hu1 hu2
    rw [irnLiteralT_eq_sum A b L lam p htau_ne u, hres_eval u hu1 hu2, Fin.sum_univ_three,
      (by simp [L, Matrix.toEuclideanLin] : L.toEuclideanLin u = u), hpyth, hu1, hu2]
    dsimp [p]; rw [exists_irFgmresStep_two_helpers_sq_rpow hr]; ring
  have hT_x1 := hT_eval st₁.x (by norm_num : (0 : ℝ) < 13 / 22)
    (by rw [hx₁_val]; dsimp [tau]; norm_num) (by rw [hx₁_val]; rfl) (by rw [hx₁_val]; rfl)
  have hT_x2 := hT_eval st₂.x (by norm_num : (0 : ℝ) < 1 / 2)
    (by rw [hx₂_val]; dsimp [tau]; norm_num) (by rw [hx₂_val]; rfl) (by rw [hx₂_val]; rfl)
  refine ⟨hx₁_val, hx₂_val, hJ_lt, ?_, ?_⟩ <;>
    (rw [hT_x2, hT_x1, hx₁_val, hx₂_val]; dsimp [lam]; norm_num)

end Step1AndSection5Counterexamples

end Papers.arxiv_2502_02303
