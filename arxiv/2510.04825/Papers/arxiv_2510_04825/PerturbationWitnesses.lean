module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eleanor Jones and Yuji Nakatsukasa, "SubApSnap: Solving parameter-dependent linear systems with a
snapshot and subsampling", arXiv:2510.04825v1 (submitted 2025-10-06, announced 2025-10-07),
https://arxiv.org/abs/2510.04825v1. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2510_04825.ParameterPerturbation

/-!
# Joint-Satisfiability Witness and `cor:maincor` Line-933 Counterexample

Concrete finite-dimensional witness and counterexample accompanying Section 5.2
(`\label{sec:ptheory}`) of Jones and Nakatsukasa (`arXiv:2510.04825`, published `2025-10-06`):

1. **Joint-satisfiability witness (`paramPerturbation_witness_fin_three`)**:
   concrete `3 × 2` (`n = 3, r = 2, s = 2`) system inhabiting all hypotheses of `thm_first_bound`
   and `cor_maincor_global` with non-constant `A(p) = (1 + p / 20) • 1`, strict subsampling
   `s = 2 < 3 = n`, and nonzero exact residual `‖B(p_*) c_opt - b_*‖₂ = 1 > 0`.
2. **Line-933 counterexample (`cor_maincor_line933_counterexample_fin_two`)**:
   concrete `2 × 2` (`n = 2, r = 1, s = 1`) system on `Ω = [0, 7/8]` demonstrating that
   replacing the global minimum `min_i σ_min(S U(p_i))` by the literal line-933 expression
   `min_i σ_min(S U(p_{i\star}))` (`main.tex:933`, where `p_{i\star}` is fixed independently of
   `i`) renders eq. `(5.6)` false even when every matrix `A(p)` is invertible and every
   `S * A(p) * Q_X` has full column rank across all of `Ω`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2510_04825`:

- `paramPerturbation_witness_fin_three`
- `cor_maincor_line933_counterexample_fin_two`

## Source correspondence

- `main.tex` (`arXiv:2510.04825`, published `2025-10-06`):
  - Theorem `\label{thm:First_bound}` & Corollary `\label{cor:maincor}` joint non-vacuity:
    `paramPerturbation_witness_fin_three`.
  - Corollary `\label{cor:maincor}` eq. `(5.6)` (`main.tex:933` literal guard):
    `cor_maincor_line933_counterexample_fin_two`.
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2510_04825

/-- Concrete `3 × 2` (`n = 3, r = 2, s = 2`) joint-satisfiability witness inhabiting all hypotheses
of `thm_first_bound` and `cor_maincor_global` with non-constant `A(p) = (1 + p / 20) • 1`,
strict subsampling `s = 2 < 3 = n`, and nonzero exact residual `‖B(p_*) c_opt - b_*‖₂ = 1 > 0`. -/
theorem paramPerturbation_witness_fin_three :
    let idx : Fin 2 → Fin 3 := Fin.castSucc
    let S : Matrix (Fin 2) (Fin 3) ℝ := rowSelectionMatrix idx
    let Q_X : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
    let Ω : Set ℝ := Set.Icc 0 1
    let A : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun p ↦ (1 + p / 20) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    let snap : Fin 2 → ℝ := ![0, 1]
    let pStar : ℝ := 1 / 2
    let bStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 2, 1]
    Q_X.IsUnitaryCols ∧ IsSubsamplingMatrix S ∧ pStar ∈ Ω ∧
      (∀ i : Fin 2, snap i ∈ Ω) ∧
      (∀ x ∈ Ω, ∀ y ∈ Ω, ‖A x - A y‖ ≤ (1 / 20 : ℝ) * dist x y) ∧
      (∀ p ∈ Ω, ∃ i : Fin 2, dist p (snap i) ≤ (1 / 2 : ℝ)) ∧
      (∀ i : Fin 2, 0 < (A (snap i) * Q_X).minSingularValue) ∧
      (3 / Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (A (snap i) * Q_X).minSingularValue)) *
        ((1 / 20 : ℝ) * (1 / 2 : ℝ)) <
      Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ (S * (A (snap i) * Q_X).thinPolarFactor).minSingularValue) ∧
      ∃ cOpt cHat : EuclideanSpace ℝ (Fin 2),
        (A pStar * Q_X).IsLeastSquaresSol bStar cOpt ∧
        (S * (A pStar * Q_X)).IsLeastSquaresSol (S.toEuclideanLin bStar) cHat ∧
        0 < ‖(A pStar * Q_X).toEuclideanLin cOpt - bStar‖ ∧
        ‖(A pStar * Q_X).toEuclideanLin cHat - bStar‖ /
          ‖(A pStar * Q_X).toEuclideanLin cOpt - bStar‖ ≤ 1 := by
  let idx : Fin 2 → Fin 3 := Fin.castSucc
  let S : Matrix (Fin 2) (Fin 3) ℝ := rowSelectionMatrix idx
  let Q_X : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
  let Ω : Set ℝ := Set.Icc 0 1
  let A : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun p ↦ (1 + p / 20) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  let snap : Fin 2 → ℝ := ![0, 1]
  let pStar : ℝ := 1 / 2
  let bStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 2, 1]
  have hQ : Q_X.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q_X, Matrix.mul_apply, Fin.sum_univ_three]
  have hS : IsSubsamplingMatrix S :=
    isSubsamplingMatrix_rowSelectionMatrix (Fin.castSucc_injective 2)
  have hS_orth : (S * Q_X).IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S, idx, Q_X, Matrix.mul_apply]
  have hSU_one (p : ℝ) (hp : 0 < 1 + p / 20) :
      (A p * Q_X).thinPolarFactor = Q_X ∧ (A p * Q_X).minSingularValue = 1 + p / 20 := by
    have hfac : A p * Q_X = Q_X * ((1 + p / 20) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
      simp [A, Matrix.smul_mul, Matrix.mul_smul]
    have hH_pd : ((1 + p / 20) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := Matrix.PosDef.one.smul hp
    have hUeq : (A p * Q_X).thinPolarFactor = Q_X :=
      (Matrix.eq_thinPolarFactor_of_eq_mul hQ hH_pd hfac).symm
    have hσ_1 : ((1 + p / 20) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).minSingularValue = 1 + p / 20 := by
      let M : Matrix (Fin 2) (Fin 2) ℝ := (1 + p / 20) • 1
      have hnorm : ∀ x : EuclideanSpace ℝ (Fin 2), ‖M.toEuclideanLin x‖ = (1 + p / 20) * ‖x‖ := by
        intro x
        have hMx : M.toEuclideanLin x = (1 + p / 20) • x := WithLp.ofLp_injective 2 (by simp [M])
        rw [hMx, norm_smul, Real.norm_eq_abs, abs_of_pos hp]
      refine le_antisymm ?_ (le_minSingularValue_of_forall_mul_norm_le M fun x ↦ (hnorm x).ge)
      have hle := M.minSingularValue_le_opNorm
      have hMnorm : ‖M‖ ≤ 1 + p / 20 := by
        rw [Matrix.l2_opNorm_def]
        exact ContinuousLinearMap.opNorm_le_bound _ hp.le fun x ↦ (hnorm x).le
      exact hle.trans hMnorm
    refine ⟨hUeq, ?_⟩
    rw [hfac, hQ.minSingularValue_mul, hσ_1]
  have hpStar : pStar ∈ Ω := by simp [Ω, pStar]; norm_num
  have hsnap : ∀ i : Fin 2, snap i ∈ Ω := fun i ↦ by fin_cases i <;> simp [Ω, snap]
  have hLip : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖A x - A y‖ ≤ (1 / 20 : ℝ) * dist x y := fun x _ y _ ↦ by
    have hdiff : A x - A y = ((x - y) / 20) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      simp only [A, ← sub_smul]
      congr 1
      ring
    rw [hdiff, norm_smul, Real.norm_eq_abs, Real.dist_eq]
    have h1 : ‖(1 : Matrix (Fin 3) (Fin 3) ℝ)‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_def]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
    calc |(x - y) / 20| * ‖(1 : Matrix (Fin 3) (Fin 3) ℝ)‖
        ≤ ((1 / 20 : ℝ) * |x - y|) * 1 := by
          rw [abs_div, show |(20 : ℝ)| = 20 by norm_num]
          exact mul_le_mul (by linarith) h1 (norm_nonneg _) (by positivity)
      _ = (1 / 20 : ℝ) * |x - y| := mul_one _
  have hcover : ∀ p ∈ Ω, ∃ i : Fin 2, dist p (snap i) ≤ (1 / 2 : ℝ) := fun p hp ↦ by
    rcases le_total p (1 / 2) with hle | hge
    · refine ⟨0, ?_⟩
      simp only [Real.dist_eq, snap, Matrix.cons_val_zero, sub_zero, abs_of_nonneg hp.1]
      exact hle
    · refine ⟨1, ?_⟩
      rw [Real.dist_eq, abs_le]
      exact ⟨by simp [snap]; linarith, by simp [snap]; linarith [hp.2]⟩
  have hσ0 : 0 < 1 + snap 0 / 20 := by simp [snap]
  have hσ1 : 0 < 1 + snap 1 / 20 := by simp [snap]; norm_num
  have hσ_all : ∀ i : Fin 2, 0 < (A (snap i) * Q_X).minSingularValue := fun i ↦ by
    fin_cases i <;> dsimp
    · rw [(hSU_one (snap 0) hσ0).2]; exact hσ0
    · rw [(hSU_one (snap 1) hσ1).2]; exact hσ1
  have hBmin_ge : 1 ≤ Finset.univ.inf' Finset.univ_nonempty
      (fun i : Fin 2 ↦ (A (snap i) * Q_X).minSingularValue) := by
    refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
    fin_cases i
    · dsimp; rw [(hSU_one (snap 0) hσ0).2]; simp [snap]
    · dsimp; rw [(hSU_one (snap 1) hσ1).2]; simp [snap]
  have hSUmin_eq : Finset.univ.inf' Finset.univ_nonempty
      (fun i : Fin 2 ↦ (S * (A (snap i) * Q_X).thinPolarFactor).minSingularValue) = 1 := by
    have hpt (i : Fin 2) :
        (S * (A (snap i) * Q_X).thinPolarFactor).minSingularValue = 1 := by
      have hpos : 0 < 1 + snap i / 20 := by fin_cases i <;> [exact hσ0; exact hσ1]
      rw [(hSU_one (snap i) hpos).1, isUnitaryCols_minSingularValue_eq_one hS_orth]
    refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ (hpt i).ge)
    exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans (hpt 0).le
  have hcond :
      (3 / Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (A (snap i) * Q_X).minSingularValue)) *
        ((1 / 20 : ℝ) * (1 / 2 : ℝ)) <
      Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ (S * (A (snap i) * Q_X).thinPolarFactor).minSingularValue) := by
    rw [hSUmin_eq]
    have hdiv : 3 / Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ (A (snap i) * Q_X).minSingularValue) ≤ 3 :=
      div_le_self (by norm_num) hBmin_ge
    nlinarith
  let cOpt : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2
      (fun j : Fin 2 ↦ if j = 0 then (1 : ℝ) / (1 + pStar / 20) else 2 / (1 + pStar / 20))
  have hApQ : A pStar * Q_X = (1 + pStar / 20) • Q_X := by
    simp [A, Matrix.smul_mul, Matrix.one_mul]
  have hB_opt_vec : (A pStar * Q_X).toEuclideanLin cOpt = WithLp.toLp 2 ![1, 2, 0] :=
    WithLp.ofLp_injective 2 <| by
      change (A pStar * Q_X) *ᵥ cOpt.ofLp = ![1, 2, 0]
      rw [hApQ, Matrix.smul_mulVec]
      ext i
      fin_cases i <;>
        simp [Q_X, cOpt, Matrix.mulVec, dotProduct, Fin.sum_univ_two, pStar] <;> norm_num
  have hcOpt : (A pStar * Q_X).IsLeastSquaresSol bStar cOpt := by
    rw [Matrix.isLeastSquaresSol_iff_normal_mulVec, ← Matrix.mulVec_mulVec]
    have hvec : (A pStar * Q_X) *ᵥ cOpt.ofLp = ![1, 2, 0] :=
      congrArg WithLp.ofLp hB_opt_vec
    rw [hvec, hApQ, Matrix.conjTranspose_smul, Matrix.smul_mulVec, Matrix.smul_mulVec]
    congr 1
    ext j
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    fin_cases j <;> simp [Q_X, bStar]
  have hSB_hat_vec : (S * (A pStar * Q_X)).toEuclideanLin cOpt = S.toEuclideanLin bStar :=
    WithLp.ofLp_injective 2 <| by
      change (S * (A pStar * Q_X)) *ᵥ cOpt.ofLp = S *ᵥ bStar.ofLp
      rw [← Matrix.mulVec_mulVec]
      have hvec : (A pStar * Q_X) *ᵥ cOpt.ofLp = ![1, 2, 0] :=
        congrArg WithLp.ofLp hB_opt_vec
      rw [hvec]
      ext i
      fin_cases i <;> simp [S, idx, bStar]
  have hcHat : (S * (A pStar * Q_X)).IsLeastSquaresSol (S.toEuclideanLin bStar) cOpt :=
    Matrix.isLeastSquaresSol_of_toEuclideanLin_eq hSB_hat_vec
  have hnorm_opt : ‖(A pStar * Q_X).toEuclideanLin cOpt - bStar‖ = 1 := by
    have hdiff : (A pStar * Q_X).toEuclideanLin cOpt - bStar = WithLp.toLp 2 ![0, 0, -1] := by
      rw [hB_opt_vec]
      exact WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> simp [bStar])
    rw [hdiff, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    norm_num
  refine ⟨hQ, hS, hpStar, hsnap, hLip, hcover, hσ_all, hcond, cOpt, cOpt, hcOpt, hcHat,
    by rw [hnorm_opt]; exact zero_lt_one, by rw [div_self (by rw [hnorm_opt]; exact one_ne_zero)]⟩

/-- **Counterexample for the literal `p_{i*}` condition on the global Lipschitz bound**: in
`M_{2×2}(ℝ)` with `r = 1`, `s = 1 < 2 = n`, `Ω = [0, 7/8]`, `9` equispaced snapshots
`snap i = (7 / 64) * i` (`h = 7 / 128`), `Q_X = [1; 0]`, `S = [1, 0]`,
`A(p) = [[1 - p, -p], [p, 1 - p]]` (`L = 3/2`), `p_* = 0`, `i_* = 0`, and `b_* = [0, 1]`,
every matrix `A(p)` is invertible and every `S * A(p) * Q_X` has full column rank across all of
`Ω` (`0 < σ_SU_min`), the literal `p_{i*}` guard `C_hat * δ_hat < min_i σ_min(S U(p_{i*}))` holds,
yet the right-hand denominator `σ_SU_min - C_hat * δ_hat` is strictly negative while the residual
ratio equals `1`. -/
theorem cor_maincor_line933_counterexample_fin_two :
    let idx : Fin 1 → Fin 2 := fun _ ↦ 0
    let S : Matrix (Fin 1) (Fin 2) ℝ := rowSelectionMatrix idx
    let Q_X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let Ω : Set ℝ := Set.Icc 0 (7 / 8)
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun p ↦
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 1 - p else -p) else (if j = 0 then p else 1 - p)
    let snap : Fin 9 → ℝ := fun i ↦ (7 / 64 : ℝ) * (i : ℝ)
    let L : ℝ := 3 / 2
    let h : ℝ := 7 / 128
    let pStar : ℝ := 0
    let iStar : Fin 9 := 0
    let bStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let cOpt : EuclideanSpace ℝ (Fin 1) := 0
    let cHat : EuclideanSpace ℝ (Fin 1) := 0
    let σBMin := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (A (snap i) * Q_X).minSingularValue)
    let σSUMin := Finset.univ.inf' Finset.univ_nonempty
      (fun i ↦ (S * (A (snap i) * Q_X).thinPolarFactor).minSingularValue)
    let CHat := 3 / σBMin
    let δHat := L * h
    Q_X.IsUnitaryCols ∧ IsSubsamplingMatrix S ∧ pStar ∈ Ω ∧
      (∀ i : Fin 9, snap i ∈ Ω) ∧
      (∀ p ∈ Ω, IsUnit (A p) ∧ 0 < (S * (A p * Q_X)).minSingularValue) ∧
      (∀ x ∈ Ω, ∀ y ∈ Ω, ‖A x - A y‖ ≤ L * dist x y) ∧
      (∀ p ∈ Ω, ∃ i : Fin 9, dist p (snap i) ≤ h) ∧
      (∀ i : Fin 9, 0 < (A (snap i) * Q_X).minSingularValue) ∧
      (∀ i : Fin 9, dist pStar (snap iStar) ≤ dist pStar (snap i)) ∧
      CHat * δHat < Finset.univ.inf' Finset.univ_nonempty
        (fun _ : Fin 9 ↦ (S * (A (snap iStar) * Q_X).thinPolarFactor).minSingularValue) ∧
      (A pStar * Q_X).IsLeastSquaresSol bStar cOpt ∧
      (S * (A pStar * Q_X)).IsLeastSquaresSol (S.toEuclideanLin bStar) cHat ∧
      0 < ‖(A pStar * Q_X).toEuclideanLin cOpt - bStar‖ ∧
      0 < σSUMin ∧
      ¬ (‖(A pStar * Q_X).toEuclideanLin cHat - bStar‖ /
          ‖(A pStar * Q_X).toEuclideanLin cOpt - bStar‖ ≤
        1 / (σSUMin - CHat * δHat)) := by
  let idx : Fin 1 → Fin 2 := fun _ ↦ 0
  let S : Matrix (Fin 1) (Fin 2) ℝ := rowSelectionMatrix idx
  let Q_X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let Ω : Set ℝ := Set.Icc 0 (7 / 8)
  let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun p ↦
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 - p else -p) else (if j = 0 then p else 1 - p)
  let snap : Fin 9 → ℝ := fun i ↦ (7 / 64 : ℝ) * (i : ℝ)
  let L : ℝ := 3 / 2
  let h : ℝ := 7 / 128
  let pStar : ℝ := 0
  let iStar : Fin 9 := 0
  let bStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let cOpt : EuclideanSpace ℝ (Fin 1) := 0
  let cHat : EuclideanSpace ℝ (Fin 1) := 0
  have hQ : Q_X.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]
    ext i j
    fin_cases i; fin_cases j; simp [Q_X, Matrix.mul_apply]
  have hS : IsSubsamplingMatrix S :=
    isSubsamplingMatrix_rowSelectionMatrix (fun a b _ ↦ Subsingleton.elim a b)
  have hpStar : pStar ∈ Ω := ⟨le_rfl, by norm_num⟩
  have hsnap : ∀ i : Fin 9, snap i ∈ Ω := fun i ↦ by
    have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    have hi8 : (i : ℝ) ≤ 8 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    exact ⟨by dsimp [snap]; nlinarith, by dsimp [snap]; nlinarith⟩
  have hLip : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖A x - A y‖ ≤ L * dist x y := fun x _ y _ ↦ by
    let D : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then -1 else if j = 0 then 1 else -1
    have hdiff : A x - A y = (x - y) • D := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, D]; ring
    have hDnorm : ‖D‖ ≤ L := by
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num [L]) fun v ↦ ?_
      change ‖D.toEuclideanLin v‖ ≤ L * ‖v‖
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num [L]) (norm_nonneg v))).mp ?_
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      have h0 : (D.toEuclideanLin v) 0 = -v 0 - v 1 := by
        simp [D, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]; ring
      have h1 : (D.toEuclideanLin v) 1 = v 0 - v 1 := by
        simp [D, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]; ring
      rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs, sq_abs, sq_abs]
      dsimp [L]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    rw [hdiff, norm_smul, Real.norm_eq_abs, Real.dist_eq]
    calc |x - y| * ‖D‖ ≤ |x - y| * L := mul_le_mul_of_nonneg_left hDnorm (abs_nonneg _)
      _ = L * |x - y| := mul_comm _ _
  have hcover : ∀ p ∈ Ω, ∃ i : Fin 9, dist p (snap i) ≤ h := fun p hp ↦ by
    let m : ℕ := Nat.floor ((64 / 7 : ℝ) * p + 1 / 2)
    have hpos : 0 ≤ (64 / 7 : ℝ) * p + 1 / 2 := by linarith [hp.1]
    by_cases hm : m ≤ 8
    · refine ⟨⟨m, Nat.lt_succ_of_le hm⟩, ?_⟩
      have hm1 : (m : ℝ) ≤ (64 / 7 : ℝ) * p + 1 / 2 := Nat.floor_le hpos
      have hm2 : (64 / 7 : ℝ) * p + 1 / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [Real.dist_eq, abs_le]
      exact ⟨by dsimp [snap, h]; linarith, by dsimp [snap, h]; linarith⟩
    · have h8_lt : 8 < m := Nat.lt_of_not_ge hm
      have h9_le : (9 : ℝ) ≤ (64 / 7 : ℝ) * p + 1 / 2 := by
        have h9 : (9 : ℕ) ≤ m := h8_lt
        exact (by exact_mod_cast h9 : (9 : ℝ) ≤ m).trans (Nat.floor_le hpos)
      refine ⟨⟨8, by omega⟩, ?_⟩
      rw [Real.dist_eq, abs_le]
      exact ⟨by dsimp [snap, h]; linarith [hp.2], by dsimp [snap, h]; linarith [hp.2]⟩
  have hσ_lower (p : ℝ) : Real.sqrt (1 / 2) ≤ (A p * Q_X).minSingularValue := by
    refine le_minSingularValue_of_forall_mul_norm_le (A p * Q_X) fun x ↦ ?_
    refine (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x)) (norm_nonneg _)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_one]
    have h0 : ((A p * Q_X).toEuclideanLin x) 0 = (1 - p) * x 0 := by
      simp [A, Q_X, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    have h1 : ((A p * Q_X).toEuclideanLin x) 1 = p * x 0 := by
      simp [A, Q_X, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq_abs]
    nlinarith [sq_nonneg (2 * p - 1), sq_nonneg (x 0)]
  have hstanding : ∀ p ∈ Ω, IsUnit (A p) ∧ 0 < (S * (A p * Q_X)).minSingularValue := by
    intro p hp
    have hp8 : p ≤ 7 / 8 := hp.2
    have hdet : (A p).det ≠ 0 := by
      rw [Matrix.det_fin_two]
      have h00 : A p 0 0 = 1 - p := rfl
      have h01 : A p 0 1 = -p := rfl
      have h10 : A p 1 0 = p := rfl
      have h11 : A p 1 1 = 1 - p := rfl
      rw [h00, h01, h10, h11]
      nlinarith [sq_nonneg (2 * p - 1)]
    have hS_pos : 0 < (S * (A p * Q_X)).minSingularValue := by
      refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 8)
        (le_minSingularValue_of_forall_mul_norm_le (S * (A p * Q_X)) fun x ↦ ?_)
      have h0 : ((S * (A p * Q_X)).toEuclideanLin x) 0 = (1 - p) * x 0 := by
        simp [S, idx, A, Q_X, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_one, Fin.sum_univ_one,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, h0,
        abs_abs, abs_abs, abs_mul, abs_of_nonneg (show 0 ≤ 1 - p by linarith)]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    exact ⟨(Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit, hS_pos⟩
  have hσ_all : ∀ i : Fin 9, 0 < (A (snap i) * Q_X).minSingularValue := fun i ↦
    (Real.sqrt_pos.mpr (by norm_num)).trans_le (hσ_lower (snap i))
  have hBmin_ge : Real.sqrt (1 / 2) ≤
      Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 9 ↦ (A (snap i) * Q_X).minSingularValue) :=
    Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ hσ_lower (snap i)
  have hSU_val (i : Fin 9) :
      0 < (S * (A (snap i) * Q_X).thinPolarFactor).minSingularValue ∧
      (S * (A (snap i) * Q_X).thinPolarFactor).minSingularValue =
        (1 - snap i) / (A (snap i) * Q_X).minSingularValue := by
    let B : Matrix (Fin 2) (Fin 1) ℝ := A (snap i) * Q_X
    let rB : ℝ := Real.sqrt ((1 - snap i) ^ 2 + (snap i) ^ 2)
    have hrB_pos : 0 < rB := by
      refine Real.sqrt_pos.mpr ?_
      have hs : 0 ≤ (snap i) ^ 2 := sq_nonneg _
      have hs1_pos : 0 < 1 - snap i := by linarith [(hsnap i).2]
      have hs1 : 0 < (1 - snap i) ^ 2 := sq_pos_of_pos hs1_pos
      linarith
    let U0 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun a _ ↦
      if a = 0 then (1 - snap i) / rB else snap i / rB
    let H0 : Matrix (Fin 1) (Fin 1) ℝ := rB • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    have hU0_orth : U0.IsUnitaryCols := by
      rw [Matrix.isUnitaryCols_iff]
      ext a b
      fin_cases a; fin_cases b
      simp only [U0, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Fin.sum_univ_two, Fin.isValue, star_trivial, ↓reduceIte, Matrix.one_apply]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [h10, ↓reduceIte]
      have hsq : (1 - snap i) ^ 2 + snap i ^ 2 = rB ^ 2 := (Real.sq_sqrt (by positivity)).symm
      field_simp [hrB_pos.ne']
      exact hsq
    have hH0_pd : H0.PosDef := Matrix.PosDef.one.smul hrB_pos
    have hBUH : B = U0 * H0 := by
      ext a b
      fin_cases b
      fin_cases a <;>
        simp [B, U0, H0, A, Q_X, Matrix.mul_apply, div_mul_cancel₀ _ hrB_pos.ne']
    have hUeq : B.thinPolarFactor = U0 :=
      (Matrix.eq_thinPolarFactor_of_eq_mul hU0_orth hH0_pd hBUH).symm
    have hBσ : B.minSingularValue = rB := by
      have hH0_σ : H0.minSingularValue = rB := by
        have hnorm : ∀ x : EuclideanSpace ℝ (Fin 1), ‖H0.toEuclideanLin x‖ = rB * ‖x‖ := fun x ↦ by
          have hx : H0.toEuclideanLin x = rB • x := WithLp.ofLp_injective 2 (by simp [H0])
          rw [hx, norm_smul, Real.norm_eq_abs, abs_of_pos hrB_pos]
        refine le_antisymm ?_ (le_minSingularValue_of_forall_mul_norm_le H0 fun x ↦ (hnorm x).ge)
        exact H0.minSingularValue_le_opNorm.trans (by
          rw [Matrix.l2_opNorm_def]
          exact ContinuousLinearMap.opNorm_le_bound _ hrB_pos.le fun x ↦ (hnorm x).le)
      rw [hBUH, hU0_orth.minSingularValue_mul, hH0_σ]
    have hSU_σ : (S * B.thinPolarFactor).minSingularValue = (1 - snap i) / rB := by
      rw [hUeq]
      have hs1_nn : 0 ≤ (1 - snap i) / rB := div_nonneg (by linarith [(hsnap i).2]) hrB_pos.le
      have hnorm : ∀ x : EuclideanSpace ℝ (Fin 1),
          ‖(S * U0).toEuclideanLin x‖ = ((1 - snap i) / rB) * ‖x‖ := fun x ↦ by
        have h0 : ((S * U0).toEuclideanLin x) 0 = ((1 - snap i) / rB) * x 0 := by
          simp [S, idx, U0, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_one, Fin.sum_univ_one,
          Real.norm_eq_abs, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, h0,
          abs_abs, abs_abs, abs_mul, abs_of_nonneg hs1_nn]
      refine le_antisymm ?_
        (le_minSingularValue_of_forall_mul_norm_le (S * U0) fun x ↦ (hnorm x).ge)
      exact (S * U0).minSingularValue_le_opNorm.trans (by
        rw [Matrix.l2_opNorm_def]
        exact ContinuousLinearMap.opNorm_le_bound _ hs1_nn fun x ↦ (hnorm x).le)
    have hs1_pos : 0 < 1 - snap i := by linarith [(hsnap i).2]
    exact ⟨hSU_σ ▸ div_pos hs1_pos hrB_pos, by rw [hSU_σ, hBσ]⟩
  have hA0 : A (snap 0) * Q_X = Q_X := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Q_X, snap, Matrix.mul_apply]
  have hU0 : (A (snap 0) * Q_X).thinPolarFactor = Q_X := by
    rw [hA0]
    exact (Matrix.eq_thinPolarFactor_of_eq_mul hQ Matrix.PosDef.one (Matrix.mul_one Q_X).symm).symm
  have hSU0_orth : (S * (A (snap 0) * Q_X).thinPolarFactor).IsUnitaryCols := by
    rw [hU0, Matrix.isUnitaryCols_iff]
    ext i j
    fin_cases i; fin_cases j; simp [S, idx, Q_X, Matrix.mul_apply]
  have hSU0_one : (S * (A (snap 0) * Q_X).thinPolarFactor).minSingularValue = 1 :=
    isUnitaryCols_minSingularValue_eq_one hSU0_orth
  have hSUmin_pos : 0 < Finset.univ.inf' Finset.univ_nonempty
      (fun i : Fin 9 ↦ (S * (A (snap i) * Q_X).thinPolarFactor).minSingularValue) :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ (hSU_val i).1
  have hB8_val : (A (snap 8) * Q_X).minSingularValue = Real.sqrt (50 / 64) := by
    let B := A (snap 8) * Q_X
    have hnorm : ∀ x : EuclideanSpace ℝ (Fin 1),
        ‖B.toEuclideanLin x‖ = Real.sqrt (50 / 64) * ‖x‖ := fun x ↦ by
      have h0 : (B.toEuclideanLin x) 0 = (1 / 8) * x 0 := by
        simp [B, A, Q_X, snap, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
        norm_num
      have h1 : (B.toEuclideanLin x) 1 = (7 / 8) * x 0 := by
        simp [B, A, Q_X, snap, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
        norm_num
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, h0, h1, EuclideanSpace.norm_eq,
        Fin.sum_univ_one, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.sqrt_sq_eq_abs, abs_abs, sq_abs, sq_abs, ← Real.sqrt_sq (abs_nonneg (x 0)),
        ← Real.sqrt_mul (by norm_num)]
      congr 1
      rw [sq_abs]
      ring
    refine le_antisymm ?_ (le_minSingularValue_of_forall_mul_norm_le B fun x ↦ (hnorm x).ge)
    exact B.minSingularValue_le_opNorm.trans (by
      rw [Matrix.l2_opNorm_def]
      exact ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ (hnorm x).le)
  have hCHat_lt :
      (3 / Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin 9 ↦ (A (snap i) * Q_X).minSingularValue)) * (L * h) < 1 := by
    have hsqrt_gt : (2 / 3 : ℝ) < Real.sqrt (1 / 2) := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hB_gt : (2 / 3 : ℝ) < Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin 9 ↦ (A (snap i) * Q_X).minSingularValue) :=
      hsqrt_gt.trans_le hBmin_ge
    have hC_lt : 3 / Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin 9 ↦ (A (snap i) * Q_X).minSingularValue) < 9 / 2 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    have hδ_val : L * h = 21 / 256 := by norm_num [L, h]
    rw [hδ_val]
    nlinarith
  have hcOpt : (A pStar * Q_X).IsLeastSquaresSol bStar cOpt := by
    rw [Matrix.isLeastSquaresSol_iff_normal_mulVec]
    ext i
    fin_cases i
    simp [cOpt, A, Q_X, bStar, pStar, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  have hcHat : (S * (A pStar * Q_X)).IsLeastSquaresSol (S.toEuclideanLin bStar) cHat := by
    rw [Matrix.isLeastSquaresSol_iff_normal_mulVec]
    ext i
    fin_cases i
    simp [cHat, S, idx, A, Q_X, bStar, pStar, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  have hnorm_opt : ‖(A pStar * Q_X).toEuclideanLin cOpt - bStar‖ = 1 := by
    have hneg : (A pStar * Q_X).toEuclideanLin cOpt - bStar = -bStar := by
      simp [cOpt]
    rw [hneg, norm_neg, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [bStar]
  have hcond_933 :
      (3 / Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin 9 ↦ (A (snap i) * Q_X).minSingularValue)) * (L * h) <
      Finset.univ.inf' Finset.univ_nonempty
        (fun _ : Fin 9 ↦ (S * (A (snap iStar) * Q_X).thinPolarFactor).minSingularValue) := by
    rw [Finset.inf'_const]
    change _ < (S * (A (snap 0) * Q_X).thinPolarFactor).minSingularValue
    rwa [hSU0_one]
  have hnot : ¬ (‖(A pStar * Q_X).toEuclideanLin cHat - bStar‖ /
      ‖(A pStar * Q_X).toEuclideanLin cOpt - bStar‖ ≤
      1 / (Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin 9 ↦ (S * (A (snap i) * Q_X).thinPolarFactor).minSingularValue) -
      (3 / Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin 9 ↦ (A (snap i) * Q_X).minSingularValue)) * (L * h))) := by
    have hBpos : 0 < Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin 9 ↦ (A (snap i) * Q_X).minSingularValue) :=
      (Real.sqrt_pos.mpr (by norm_num)).trans_le hBmin_ge
    have hC_ge3 : 3 ≤ 3 / Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin 9 ↦ (A (snap i) * Q_X).minSingularValue) :=
      (le_div_iff₀ hBpos).mpr (by
        have hle := Finset.inf'_le (fun i : Fin 9 ↦ (A (snap i) * Q_X).minSingularValue)
          (Finset.mem_univ (0 : Fin 9))
        rw [hA0, isUnitaryCols_minSingularValue_eq_one hQ] at hle
        linarith)
    have hδ_val : L * h = 21 / 256 := by norm_num [L, h]
    have hCHat_ge : (63 / 256 : ℝ) ≤ (3 / Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin 9 ↦ (A (snap i) * Q_X).minSingularValue)) * (L * h) := by
      rw [hδ_val]
      nlinarith
    have hSUmin_le : Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin 9 ↦ (S * (A (snap i) * Q_X).thinPolarFactor).minSingularValue) ≤
        (1 / 8) / Real.sqrt (50 / 64) := by
      have hle := Finset.inf'_le
        (fun i : Fin 9 ↦ (S * (A (snap i) * Q_X).thinPolarFactor).minSingularValue)
        (Finset.mem_univ (8 : Fin 9))
      rw [(hSU_val 8).2, hB8_val, show (1 - snap 8 : ℝ) = 1 / 8 by norm_num [snap]] at hle
      exact hle
    have hB8_sqrt_gt : (7 / 10 : ℝ) < Real.sqrt (50 / 64) := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hSU8_lt : (1 / 8 : ℝ) / Real.sqrt (50 / 64) < 63 / 256 := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    have hdenom_neg : Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin 9 ↦ (S * (A (snap i) * Q_X).thinPolarFactor).minSingularValue) -
      (3 / Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin 9 ↦ (A (snap i) * Q_X).minSingularValue)) * (L * h) < 0 := by
      linarith
    rw [hnorm_opt, div_one]
    have hrhs_neg : 1 / (Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin 9 ↦ (S * (A (snap i) * Q_X).thinPolarFactor).minSingularValue) -
      (3 / Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin 9 ↦ (A (snap i) * Q_X).minSingularValue)) * (L * h)) < 0 :=
      div_neg_of_pos_of_neg zero_lt_one hdenom_neg
    exact not_le_of_gt (hrhs_neg.trans zero_lt_one)
  refine ⟨hQ, hS, hpStar, hsnap, hstanding, hLip, hcover, hσ_all,
    fun i ↦ by dsimp [pStar, iStar, snap]; simp [Real.dist_eq],
    hcond_933, hcOpt, hcHat, by rw [hnorm_opt]; exact zero_lt_one, hSUmin_pos, hnot⟩

end Papers.arxiv_2510_04825
