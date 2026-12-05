module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shenghan Mei, Ziqin He, Yidan Mei, Xin Mao,
   Anqi Dong, Ren Wang, Can Chen, "Data-driven model order reduction for T-Product-Based
   dynamical systems", arXiv:2504.14721 (v1), https://arxiv.org/abs/2504.14721. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Monoid
public import Papers.arxiv_2504_14721.BalancedTruncation

/-!
# Pernebo–Silverman Controllability and Observability Preservation for Truncated T-BT

This module formalizes the Pernebo–Silverman preservation theorem for truncated T-Balanced
Truncation under strict frequency-wise Hankel singular-value separation and constructs explicit
counterexamples when retained and truncated Hankel singular values coincide (`manuscript.tex:384`
of `arXiv:2504.14721v1`) under standard Lean axioms.

## Main declarations

1. **Pernebo–Silverman preservation under strict Hankel singular-value gap**:
   `isTPDSControllable_tbtReduce_trunc_of_gap`, `isTPDSObservable_tbtReduce_trunc_of_gap`.
2. **Equal-Hankel-singular-value counterexamples**:
   `exists_tbtReduce_trunc_not_controllable_of_equal_hsv`,
   `exists_tbtReduce_trunc_not_observable_of_equal_hsv`.

## Source correspondence

- Section III-A, T-BT controllability/observability preservation claim (`manuscript.tex:384`):
  `isTPDSControllable_tbtReduce_trunc_of_gap`, `isTPDSObservable_tbtReduce_trunc_of_gap`,
  `exists_tbtReduce_trunc_not_controllable_of_equal_hsv`,
  `exists_tbtReduce_trunc_not_observable_of_equal_hsv`.

## Formalization notes

- At `manuscript.tex:384` of `arXiv:2504.14721v1`, the text claims unconditionally that T-BT
  preserves controllability and observability. For full-order balancing (`r = n`), this holds
  unconditionally (`SimilarityBalancing.lean`); for truncated T-BT (`r < n`), preservation holds
  under strict frequency-wise separation `\sigma_{r+j}^{(i)} < \sigma_l^{(i)}` between retained
  and truncated Hankel singular values (`isTPDSControllable_tbtReduce_trunc_of_gap`,
  `isTPDSObservable_tbtReduce_trunc_of_gap`), whereas when retained and truncated Hankel singular
  values coincide, truncated T-BT can destroy controllability or observability
  (`exists_tbtReduce_trunc_not_controllable_of_equal_hsv`,
  `exists_tbtReduce_trunc_not_observable_of_equal_hsv`).
-/

public section

open scoped BigOperators Matrix ComplexOrder

namespace Papers.arxiv_2504_14721

/-! ### 1. Pernebo–Silverman preservation under strict Hankel singular-value gap -/

private lemma diagonal_submatrix_finSumFinEquiv' {r k : ℕ} (σ : Fin (r + k) → ℝ) :
    (Matrix.diagonal fun i ↦ (σ i : ℂ)).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (Matrix.diagonal fun i : Fin r ↦ (σ (Fin.castAdd k i) : ℂ)) 0 0
        (Matrix.diagonal fun j : Fin k ↦ (σ (Fin.natAdd r j) : ℂ)) := by
  ext (i | i) (j | j) <;> simp [Matrix.diagonal_apply, Fin.ext_iff] <;> omega

private lemma submatrix_ctrl_lyap {n r k : ℕ} (P A : Matrix (Fin n) (Fin n) ℂ)
    (e : Fin r ⊕ Fin k ≃ Fin n) :
    (P - A * P * Aᴴ).submatrix e e =
      P.submatrix e e - (A.submatrix e e) * (P.submatrix e e) * (A.submatrix e e)ᴴ := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul]
  rw [← e.sum_comp]
  refine congrArg (P (e i) (e j) - ·) (Finset.sum_congr rfl fun a _ ↦ ?_)
  rw [← e.sum_comp]

private lemma submatrix_obs_lyap {n r k : ℕ} (P A : Matrix (Fin n) (Fin n) ℂ)
    (e : Fin r ⊕ Fin k ≃ Fin n) :
    (P - Aᴴ * P * A).submatrix e e =
      P.submatrix e e - (A.submatrix e e)ᴴ * (P.submatrix e e) * (A.submatrix e e) := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul]
  rw [← e.sum_comp]
  refine congrArg (P (e i) (e j) - ·) (Finset.sum_congr rfl fun a _ ↦ ?_)
  rw [← e.sum_comp]

private lemma star_dotProduct_mulVec_re_eq' {ι : Type*} [Fintype ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (x : ι → ℂ) :
    ((star x ⬝ᵥ (H *ᵥ x)).re : ℂ) = star x ⬝ᵥ (H *ᵥ x) := by
  have hcomm := hH.star_dotProduct_mulVec_comm x x
  rw [Complex.star_def, Complex.conj_eq_iff_im] at hcomm
  exact Complex.ext rfl hcomm.symm

private lemma realFourierBlock_tPow {n s : ℕ} [NeZero s]
    (A : Tensor3 n n s ℝ) (t : ℕ) (idx : Fin s) :
    realFourierBlock (tPow A t) idx = (realFourierBlock A idx) ^ t := by
  induction t with
  | zero => rw [tPow_zero, realFourierBlock_tId, pow_zero]
  | succ t ih => rw [tPow_succ, realFourierBlock_tProd, ih, pow_succ]

private lemma tendsto_sum_finset {ι α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (s : Finset ι) (f : ι → ℕ → α) (a : ι → α)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun t : ℕ ↦ ∑ i ∈ s, f i t) Filter.atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_realFourierBlock_pow_zero {n m l s : ℕ} [NeZero s]
    {sys : TPDS n m l s ℝ} (hStab : IsTPDSSchurStable sys) (idx : Fin s) (i j : Fin n) :
    Filter.Tendsto (fun t : ℕ ↦ ((realFourierBlock sys.A idx) ^ t) i j)
      Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun t : ℕ ↦ (bcirc sys.A) ^ t) Filter.atTop (nhds 0) :=
    Matrix.isSchurStable_iff.mp (isTPDSSchurStable_iff.mp hStab)
  have hentry : ∀ d : Fin s,
      Filter.Tendsto (fun t : ℕ ↦ tPow sys.A t d i j) Filter.atTop (nhds 0) := by
    intro d
    have h0 : Filter.Tendsto (fun t : ℕ ↦ ((bcirc sys.A) ^ t) (d, i) (0, j))
        Filter.atTop (nhds 0) :=
      (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hpow) (d, i))) (0, j)
    refine h0.congr fun t ↦ ?_
    rw [← bcirc_tPow sys.A t, bcirc_col_zero]
  have hsum :
      Filter.Tendsto
        (fun t : ℕ ↦
          ∑ d : Fin s,
            Complex.exp (2 * Real.pi * Complex.I * (idx : ℂ) * (d : ℂ) / (s : ℂ)) *
              Complex.ofReal (tPow sys.A t d i j))
        Filter.atTop (nhds 0) := by
    have hts := tendsto_sum_finset (Finset.univ : Finset (Fin s))
      (fun d (t : ℕ) ↦ Complex.exp (2 * Real.pi * Complex.I * (idx : ℂ) * (d : ℂ) / (s : ℂ)) *
        Complex.ofReal (tPow sys.A t d i j))
      (fun _ ↦ 0) fun d _ ↦ by
        have hc := (Complex.continuous_ofReal.tendsto 0).comp (hentry d)
        simpa only [Function.comp_def, Complex.ofReal_zero, mul_zero] using
          tendsto_const_nhds.mul hc
    simpa only [Finset.sum_const_zero] using hts
  refine hsum.congr fun t ↦ ?_
  rw [← realFourierBlock_tPow, realFourierBlock_def, fourierBlock_apply]
  simp only [mapTensor3_apply]

private lemma star_dotProduct_diagonal_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (x : ι → ℂ) :
    (star x ⬝ᵥ (Matrix.diagonal (fun i ↦ (w i : ℂ)) *ᵥ x)).re =
      ∑ i : ι, w i * ‖x i‖ ^ 2 := by
  simp only [Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hnorm : star (x i) * ((w i : ℂ) * x i) = ((w i * ‖x i‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_left_comm, Complex.star_def, Complex.conj_mul']
    push_cast; ring
  rw [hnorm, Complex.ofReal_re]

private lemma posDef_topLeft_ctrl_of_gap {r k m : ℕ}
    (A : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ)
    (B : Matrix (Fin r ⊕ Fin k) (Fin m) ℂ)
    (W : Matrix (Fin r) (Fin r) ℂ)
    (σ₁ : Fin r → ℝ) (σ₂ : Fin k → ℝ)
    (hW_herm : W.IsHermitian)
    (hW_lyap : W - A.toBlocks₁₁ * W * A.toBlocks₁₁ᴴ =
      Matrix.of (fun i j ↦ B (Sum.inl i) j) *
        (Matrix.of fun i j ↦ B (Sum.inl i) j)ᴴ)
    (hCtrl : Matrix.fromBlocks (Matrix.diagonal fun i ↦ (σ₁ i : ℂ)) 0 0
          (Matrix.diagonal fun j ↦ (σ₂ j : ℂ)) -
        A * Matrix.fromBlocks (Matrix.diagonal fun i ↦ (σ₁ i : ℂ)) 0 0
          (Matrix.diagonal fun j ↦ (σ₂ j : ℂ)) * Aᴴ =
      B * Bᴴ)
    (hObs : (Matrix.fromBlocks (Matrix.diagonal fun i ↦ (σ₁ i : ℂ)) 0 0
          (Matrix.diagonal fun j ↦ (σ₂ j : ℂ)) -
        Aᴴ * Matrix.fromBlocks (Matrix.diagonal fun i ↦ (σ₁ i : ℂ)) 0 0
          (Matrix.diagonal fun j ↦ (σ₂ j : ℂ)) * A).PosSemidef)
    (hA₁₁_pow : ∀ i j : Fin r,
      Filter.Tendsto (fun t : ℕ ↦ ((A.toBlocks₁₁ᴴ) ^ t) i j) Filter.atTop (nhds 0))
    (hσ₁ : ∀ i : Fin r, 0 < σ₁ i) (hσ₂ : ∀ j : Fin k, 0 < σ₂ j)
    (hGap : ∀ (i : Fin r) (j : Fin k), σ₂ j < σ₁ i) :
    W.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hW_herm, fun v hv ↦ ?_⟩
  rw [← star_dotProduct_mulVec_re_eq' hW_herm v, Complex.zero_lt_real]
  by_contra hle
  push Not at hle
  let A₁₁ : Matrix (Fin r) (Fin r) ℂ := A.toBlocks₁₁
  let B₁ : Matrix (Fin r) (Fin m) ℂ := Matrix.of fun i j ↦ B (Sum.inl i) j
  let P₁ : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i ↦ (σ₁ i : ℂ)
  let P₂ : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal fun j ↦ (σ₂ j : ℂ)
  let P : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ := Matrix.fromBlocks P₁ 0 0 P₂
  let vm : ℕ → Fin r → ℂ := fun t ↦ (A₁₁ᴴ ^ t) *ᵥ v
  let q : (Fin r → ℂ) → ℝ := fun w ↦ (star w ⬝ᵥ (W *ᵥ w)).re
  have hvm_zero : vm 0 = v := by simp [vm]
  have hvm_succ : ∀ t : ℕ, vm (t + 1) = A₁₁ᴴ *ᵥ vm t := fun t ↦ by
    simp only [vm, pow_succ', ← Matrix.mulVec_mulVec]
  have hvm_tendsto : ∀ i : Fin r,
      Filter.Tendsto (fun t : ℕ ↦ vm t i) Filter.atTop (nhds 0) := fun i ↦ by
    have hts := tendsto_sum_finset (Finset.univ : Finset (Fin r))
      (fun j (t : ℕ) ↦ (A₁₁ᴴ ^ t) i j * v j) (fun _ ↦ 0) fun j _ ↦ by
        simpa only [zero_mul] using (hA₁₁_pow i j).mul_const (v j)
    simpa only [vm, Matrix.mulVec, dotProduct, Finset.sum_const_zero] using hts
  have hq_tendsto : Filter.Tendsto (fun t : ℕ ↦ q (vm t)) Filter.atTop (nhds 0) := by
    have hdot :
        Filter.Tendsto (fun t : ℕ ↦ star (vm t) ⬝ᵥ (W *ᵥ vm t)) Filter.atTop (nhds 0) := by
      have hts := tendsto_sum_finset (Finset.univ : Finset (Fin r))
        (fun i (t : ℕ) ↦ star (vm t i) * ∑ j : Fin r, W i j * vm t j) (fun _ ↦ 0) fun i _ ↦ by
          have hW_row :
              Filter.Tendsto (fun t : ℕ ↦ ∑ j : Fin r, W i j * vm t j) Filter.atTop (nhds 0) := by
            have hts2 := tendsto_sum_finset (Finset.univ : Finset (Fin r))
              (fun j (t : ℕ) ↦ W i j * vm t j) (fun _ ↦ 0) fun j _ ↦ by
                simpa only [mul_zero] using tendsto_const_nhds.mul (hvm_tendsto j)
            simpa only [Finset.sum_const_zero] using hts2
          have hs := (continuous_star.tendsto 0).comp (hvm_tendsto i)
          simpa only [Function.comp_def, star_zero, zero_mul] using hs.mul hW_row
      simpa only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.sum_const_zero] using hts
    simpa only [q, Function.comp_def, Complex.zero_re] using
      (Complex.continuous_re.tendsto 0).comp hdot
  have hq_step : ∀ w : Fin r → ℂ,
      q w - q (A₁₁ᴴ *ᵥ w) = ∑ c : Fin m, ‖(B₁ᴴ *ᵥ w) c‖ ^ 2 := by
    intro w
    have hconjA :
        star w ⬝ᵥ ((A₁₁ * W * A₁₁ᴴ) *ᵥ w) = star (A₁₁ᴴ *ᵥ w) ⬝ᵥ (W *ᵥ (A₁₁ᴴ *ᵥ w)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec]
      have hs : star w ᵥ* A₁₁ = star (A₁₁ᴴ *ᵥ w) := by
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      rw [hs]
    have hB1 :
        star w ⬝ᵥ ((B₁ * B₁ᴴ) *ᵥ w) = ((∑ c : Fin m, ‖(B₁ᴴ *ᵥ w) c‖ ^ 2 : ℝ) : ℂ) := by
      have hs : star w ᵥ* B₁ = star (B₁ᴴ *ᵥ w) := by
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hs]
      simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Complex.star_def, Complex.conj_mul']
      push_cast; rfl
    have hlyap := congrArg (fun M : Matrix (Fin r) (Fin r) ℂ ↦ (star w ⬝ᵥ (M *ᵥ w)).re) hW_lyap
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, hconjA, hB1, Complex.ofReal_re] at hlyap
    exact hlyap
  have hanti : Antitone (fun t ↦ q (vm t)) :=
    antitone_nat_of_succ_le fun t ↦ by
      have hs := hq_step (vm t)
      rw [← hvm_succ t] at hs
      have hnn : 0 ≤ q (vm t) - q (vm (t + 1)) := by
        rw [hs]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
  have hq_zero : ∀ t : ℕ, q (vm t) = 0 := fun t ↦ by
    have hge : 0 ≤ q (vm t) :=
      le_of_tendsto hq_tendsto (Filter.eventually_atTop.mpr ⟨t, fun s hs ↦ hanti hs⟩)
    have hle_t : q (vm t) ≤ 0 := (hanti (Nat.zero_le t)).trans (by simpa [hvm_zero] using hle)
    linarith
  have hB₁_vm : ∀ t : ℕ, B₁ᴴ *ᵥ vm t = 0 := fun t ↦ by
    have hs := hq_step (vm t)
    rw [← hvm_succ t, hq_zero t, hq_zero (t + 1), sub_self] at hs
    ext c
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hs.symm c (Finset.mem_univ c)))
  let vhat : ℕ → Fin r ⊕ Fin k → ℂ := fun t ↦ Sum.elim (vm t) 0
  let u : ℕ → Fin k → ℂ := fun t ↦ A.toBlocks₁₂ᴴ *ᵥ vm t
  let what : ℕ → Fin r ⊕ Fin k → ℂ := fun t ↦ P *ᵥ (Aᴴ *ᵥ vhat t)
  have hB_vhat : ∀ t : ℕ, Bᴴ *ᵥ vhat t = 0 := fun t ↦ by
    ext c
    have hc := congrFun (hB₁_vm t) c
    simpa [B₁, vhat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.conjTranspose_apply]
      using hc
  have hA_vhat : ∀ t : ℕ, Aᴴ *ᵥ vhat t = Sum.elim (vm (t + 1)) (u t) := fun t ↦ by
    ext (i | j)
    · rw [Sum.elim_inl, hvm_succ t]
      simp [A₁₁, vhat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.conjTranspose_apply,
        Matrix.toBlocks₁₁]
    · simp [u, vhat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.conjTranspose_apply,
        Matrix.toBlocks₁₂]
  have hwhat_eq : ∀ t : ℕ, what t = Sum.elim (P₁ *ᵥ vm (t + 1)) (P₂ *ᵥ u t) := fun t ↦ by
    simp only [what, hA_vhat t, P, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add]
    rfl
  have hA_what : ∀ t : ℕ, A *ᵥ what t = P *ᵥ vhat t := fun t ↦ by
    have hmv := congrArg (· *ᵥ vhat t) hCtrl
    rw [Matrix.sub_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hB_vhat t, Matrix.mulVec_zero, sub_eq_zero] at hmv
    exact hmv.symm
  let E1 : (Fin r → ℂ) → ℝ := fun x ↦ ∑ i : Fin r, σ₁ i * ‖x i‖ ^ 2
  let E2 : (Fin k → ℂ) → ℝ := fun y ↦ ∑ j : Fin k, σ₂ j * ‖y j‖ ^ 2
  let E3 : (Fin r → ℂ) → ℝ := fun x ↦ ∑ i : Fin r, σ₁ i ^ 3 * ‖x i‖ ^ 2
  let E4 : (Fin k → ℂ) → ℝ := fun y ↦ ∑ j : Fin k, σ₂ j ^ 3 * ‖y j‖ ^ 2
  have hquad_P : ∀ (x : Fin r → ℂ) (y : Fin k → ℂ),
      (star (Sum.elim x y) ⬝ᵥ (P *ᵥ Sum.elim x y)).re = E1 x + E2 y := fun x y ↦ by
    have hmul : P *ᵥ Sum.elim x y = Sum.elim (P₁ *ᵥ x) (P₂ *ᵥ y) := by
      simp [P, Matrix.fromBlocks_mulVec]
    rw [hmul]
    have hdot :
        star (Sum.elim x y) ⬝ᵥ Sum.elim (P₁ *ᵥ x) (P₂ *ᵥ y) =
          star x ⬝ᵥ (P₁ *ᵥ x) + star y ⬝ᵥ (P₂ *ᵥ y) := by
      simp [dotProduct, Fintype.sum_sum_type]
    rw [hdot, Complex.add_re, star_dotProduct_diagonal_mulVec, star_dotProduct_diagonal_mulVec]
  have hE1_diag : ∀ x : Fin r → ℂ, E1 (P₁ *ᵥ x) = E3 x := fun x ↦ by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [P₁, Matrix.mulVec_diagonal, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hσ₁ i).le, mul_pow]
    ring
  have hE2_diag : ∀ y : Fin k → ℂ, E2 (P₂ *ᵥ y) = E4 y := fun y ↦ by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [P₂, Matrix.mulVec_diagonal, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hσ₂ j).le, mul_pow]
    ring
  have hE1_step : ∀ t : ℕ, E1 (vm t) - E1 (vm (t + 1)) = E2 (u t) := fun t ↦ by
    have hmv := congrArg (fun M : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ ↦
      (star (vhat t) ⬝ᵥ (M *ᵥ vhat t)).re) hCtrl
    have h1 : (star (vhat t) ⬝ᵥ (P *ᵥ vhat t)).re = E1 (vm t) := by
      have h0 : E2 0 = 0 := by simp [E2]
      simpa only [vhat, h0, add_zero] using hquad_P (vm t) 0
    have h2 : (star (vhat t) ⬝ᵥ ((A * P * Aᴴ) *ᵥ vhat t)).re = E1 (vm (t + 1)) + E2 (u t) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec]
      have hs : star (vhat t) ᵥ* A = star (Aᴴ *ᵥ vhat t) := by
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      rw [hs, hA_vhat t]
      exact hquad_P (vm (t + 1)) (u t)
    have h3 : (star (vhat t) ⬝ᵥ ((B * Bᴴ) *ᵥ vhat t)).re = 0 := by
      rw [← Matrix.mulVec_mulVec, hB_vhat t, Matrix.mulVec_zero, dotProduct_zero, Complex.zero_re]
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, h1, h2, h3] at hmv
    linarith
  have hE3_step : ∀ t : ℕ, E3 (vm t) - E3 (vm (t + 1)) ≤ E4 (u t) := fun t ↦ by
    have hpsd := hObs.re_dotProduct_nonneg (what t)
    have h1 : (star (what t) ⬝ᵥ (P *ᵥ what t)).re = E3 (vm (t + 1)) + E4 (u t) := by
      rw [hwhat_eq t, hquad_P, hE1_diag, hE2_diag]
    have h2 : (star (what t) ⬝ᵥ ((Aᴴ * P * A) *ᵥ what t)).re = E3 (vm t) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, hA_what t]
      have hPv : P *ᵥ vhat t = Sum.elim (P₁ *ᵥ vm t) 0 := by
        simp [vhat, P, Matrix.fromBlocks_mulVec]
      rw [hPv]
      have h0 : E2 0 = 0 := by simp [E2]
      simpa only [hE1_diag, h0, add_zero] using hquad_P (P₁ *ᵥ vm t) 0
    change 0 ≤ RCLike.re (star (what t) ⬝ᵥ ((P - Aᴴ * P * A) *ᵥ what t)) at hpsd
    rw [Matrix.sub_mulVec, dotProduct_sub, map_sub] at hpsd
    change 0 ≤ (star (what t) ⬝ᵥ (P *ᵥ what t)).re -
      (star (what t) ⬝ᵥ ((Aᴴ * P * A) *ᵥ what t)).re at hpsd
    rw [h1, h2] at hpsd
    linarith
  have hE1_sum : ∀ M : ℕ, ∑ t ∈ Finset.range M, E2 (u t) ≤ E1 v := fun M ↦ by
    have htel : ∑ t ∈ Finset.range M, (E1 (vm t) - E1 (vm (t + 1))) = E1 (vm 0) - E1 (vm M) :=
      Finset.sum_range_sub' (fun t ↦ E1 (vm t)) M
    have hnn : 0 ≤ E1 (vm M) := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hσ₁ i).le (sq_nonneg _)
    calc ∑ t ∈ Finset.range M, E2 (u t)
        = ∑ t ∈ Finset.range M, (E1 (vm t) - E1 (vm (t + 1))) :=
          Finset.sum_congr rfl fun t _ ↦ (hE1_step t).symm
      _ = E1 v - E1 (vm M) := by rw [htel, hvm_zero]
      _ ≤ E1 v := sub_le_self _ hnn
  have hE3_sum : ∀ M : ℕ, E3 v - E3 (vm M) ≤ ∑ t ∈ Finset.range M, E4 (u t) := fun M ↦ by
    have htel : ∑ t ∈ Finset.range M, (E3 (vm t) - E3 (vm (t + 1))) = E3 (vm 0) - E3 (vm M) :=
      Finset.sum_range_sub' (fun t ↦ E3 (vm t)) M
    rw [hvm_zero] at htel
    rw [← htel]
    exact Finset.sum_le_sum fun t _ ↦ hE3_step t
  have hE3_tendsto : Filter.Tendsto (fun t : ℕ ↦ E3 (vm t)) Filter.atTop (nhds 0) := by
    have hts := tendsto_sum_finset (Finset.univ : Finset (Fin r))
      (fun i (t : ℕ) ↦ σ₁ i ^ 3 * ‖vm t i‖ ^ 2) (fun _ ↦ 0) fun i _ ↦ by
        have hnorm : Filter.Tendsto (fun t : ℕ ↦ ‖vm t i‖) Filter.atTop (nhds 0) :=
          tendsto_zero_iff_norm_tendsto_zero.mp (hvm_tendsto i)
        simpa only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
          tendsto_const_nhds.mul (hnorm.pow 2)
    simpa only [E3, Finset.sum_const_zero] using hts
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  have hE1_pos : 0 < E1 v :=
    Finset.sum_pos' (fun i _ ↦ mul_nonneg (hσ₁ i).le (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hσ₁ i₀) (sq_pos_of_pos (norm_pos_iff.mpr hi₀))⟩
  have hE3_pos : 0 < E3 v :=
    Finset.sum_pos' (fun i _ ↦ mul_nonneg (pow_nonneg (hσ₁ i).le 3) (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀,
        mul_pos (pow_pos (hσ₁ i₀) 3) (sq_pos_of_pos (norm_pos_iff.mpr hi₀))⟩
  by_cases hk : k = 0
  · subst hk
    have hE4_zero : ∀ y : Fin 0 → ℂ, E4 y = 0 := fun y ↦ by simp [E4]
    have hbd : ∀ M : ℕ, E3 v ≤ E3 (vm M) := fun M ↦ by
      have hs := hE3_sum M
      simp only [hE4_zero, Finset.sum_const_zero] at hs
      linarith
    have hle0 : E3 v ≤ 0 := ge_of_tendsto' hE3_tendsto hbd
    linarith
  · have hne_r : (Finset.univ : Finset (Fin r)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
    have hne_k : (Finset.univ : Finset (Fin k)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hk⟩, Finset.mem_univ _⟩
    let σ₁_min : ℝ := Finset.univ.inf' hne_r σ₁
    let σ₂_max : ℝ := Finset.univ.sup' hne_k σ₂
    have hσ₂_pos : 0 < σ₂_max :=
      (hσ₂ ⟨0, Nat.pos_of_ne_zero hk⟩).trans_le (Finset.le_sup' σ₂ (Finset.mem_univ _))
    have hgap_min : σ₂_max < σ₁_min :=
      (Finset.sup'_lt_iff hne_k).mpr fun j _ ↦
        (Finset.lt_inf'_iff hne_r).mpr fun i _ ↦ hGap i j
    have hσ₁_pos : 0 < σ₁_min := hσ₂_pos.trans hgap_min
    have hE1_E3 : σ₁_min ^ 2 * E1 v ≤ E3 v := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hle_i : σ₁_min ≤ σ₁ i := Finset.inf'_le σ₁ (Finset.mem_univ i)
      have hsq : σ₁_min ^ 2 ≤ σ₁ i ^ 2 := by nlinarith
      have hnn : 0 ≤ σ₁ i * ‖v i‖ ^ 2 := mul_nonneg (hσ₁ i).le (sq_nonneg _)
      calc σ₁_min ^ 2 * (σ₁ i * ‖v i‖ ^ 2)
          ≤ σ₁ i ^ 2 * (σ₁ i * ‖v i‖ ^ 2) := mul_le_mul_of_nonneg_right hsq hnn
        _ = σ₁ i ^ 3 * ‖v i‖ ^ 2 := by ring
    have hE4_E2 : ∀ y : Fin k → ℂ, E4 y ≤ σ₂_max ^ 2 * E2 y := fun y ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hle_j : σ₂ j ≤ σ₂_max := Finset.le_sup' σ₂ (Finset.mem_univ j)
      have hsq : σ₂ j ^ 2 ≤ σ₂_max ^ 2 := by nlinarith [hσ₂ j]
      have hnn : 0 ≤ σ₂ j * ‖y j‖ ^ 2 := mul_nonneg (hσ₂ j).le (sq_nonneg _)
      calc σ₂ j ^ 3 * ‖y j‖ ^ 2
          = σ₂ j ^ 2 * (σ₂ j * ‖y j‖ ^ 2) := by ring
        _ ≤ σ₂_max ^ 2 * (σ₂ j * ‖y j‖ ^ 2) := mul_le_mul_of_nonneg_right hsq hnn
    have hM_bd : ∀ M : ℕ, σ₁_min ^ 2 * E1 v - E3 (vm M) ≤ σ₂_max ^ 2 * E1 v := fun M ↦
      calc σ₁_min ^ 2 * E1 v - E3 (vm M)
          ≤ E3 v - E3 (vm M) := sub_le_sub_right hE1_E3 _
        _ ≤ ∑ t ∈ Finset.range M, E4 (u t) := hE3_sum M
        _ ≤ ∑ t ∈ Finset.range M, σ₂_max ^ 2 * E2 (u t) :=
            Finset.sum_le_sum fun t _ ↦ hE4_E2 (u t)
        _ = σ₂_max ^ 2 * ∑ t ∈ Finset.range M, E2 (u t) := (Finset.mul_sum _ _ _).symm
        _ ≤ σ₂_max ^ 2 * E1 v := mul_le_mul_of_nonneg_left (hE1_sum M) (sq_nonneg _)
    have hlim_lhs : Filter.Tendsto (fun M : ℕ ↦ σ₁_min ^ 2 * E1 v - E3 (vm M))
        Filter.atTop (nhds (σ₁_min ^ 2 * E1 v)) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hE3_tendsto
    have hlim_le : σ₁_min ^ 2 * E1 v ≤ σ₂_max ^ 2 * E1 v :=
      le_of_tendsto' (f := fun M : ℕ ↦ σ₁_min ^ 2 * E1 v - E3 (vm M)) hlim_lhs hM_bd
    have hsq_lt : σ₂_max ^ 2 < σ₁_min ^ 2 := by nlinarith
    nlinarith

/-- **Pernebo–Silverman controllability preservation for truncated T-BT**: if the retained
Fourier Hankel singular values in each frequency block are strictly separated from the truncated
ones (`\sigma_{r+j}^{(i)} < \sigma_l^{(i)}`), then truncated T-BT preserves controllability. -/
theorem isTPDSControllable_tbtReduce_trunc_of_gap {r k m l p q s : ℕ} [NeZero s]
    {sys : TPDS (r + k) m l s ℝ} (hStab : IsTPDSSchurStable sys)
    {Zc : Tensor3 (r + k) p s ℝ} {Zo : Tensor3 (r + k) q s ℝ}
    (hZc : ctrlGramian sys = tProd Zc (tTranspose Zc))
    (hZo : obsGramian sys = tProd Zo (tTranspose Zo))
    {U : Tensor3 q (r + k) s ℝ} {S : Tensor3 (r + k) (r + k) s ℝ}
    {V : Tensor3 p (r + k) s ℝ}
    (hTSVD : IsTruncatedTSVD (hankelFromFactors Zc Zo) U S V)
    {σ : Fin s → Fin (r + k) → ℝ}
    (hS : ∀ idx : Fin s, realFourierBlock S idx = Matrix.diagonal fun i ↦ (σ idx i : ℂ))
    (hσ : ∀ (idx : Fin s) (i : Fin (r + k)), 0 < σ idx i)
    (hGap : ∀ (idx : Fin s) (i : Fin r) (j : Fin k),
      σ idx (Fin.natAdd r j) < σ idx (Fin.castAdd k i)) :
    IsTPDSControllable
      (tbtReduce sys
        (tbtTransformP Zc (submatrixTensor id (Fin.castAdd k) V)
          (submatrixTensor (Fin.castAdd k) (Fin.castAdd k) S))
        (tbtTransformQ Zo (submatrixTensor id (Fin.castAdd k) U)
          (submatrixTensor (Fin.castAdd k) (Fin.castAdd k) S))) := by
  have hS_re : ∀ (idx : Fin s) (i : Fin (r + k)), (realFourierBlock S idx i i).im = 0 := by
    intro idx i; rw [hS idx]; simp
  have hS_pos : ∀ (idx : Fin s) (i : Fin (r + k)), 0 < (realFourierBlock S idx i i).re := by
    intro idx i; rw [hS idx]; simpa using hσ idx i
  let sys_bal := tbtFullBalanceTransform sys Zc Zo U S V
  let sys_red := tpdsPrefix r (Nat.le_add_right r k) sys_bal
  have hred_eq :
      tbtReduce sys
          (tbtTransformP Zc (submatrixTensor id (Fin.castAdd k) V)
            (submatrixTensor (Fin.castAdd k) (Fin.castAdd k) S))
          (tbtTransformQ Zo (submatrixTensor id (Fin.castAdd k) U)
            (submatrixTensor (Fin.castAdd k) (Fin.castAdd k) S)) =
        sys_red :=
    tbtReduce_trunc_eq_tpdsPrefix_full sys Zc Zo U S V hS
  have hsys_bal : sys_bal = tbtReduce sys (tbtTransformP Zc V S) (tbtTransformQ Zo U S) :=
    tbtFullBalanceTransform_def sys Zc Zo U S V
  have hStab_bal : IsTPDSSchurStable sys_bal := by
    rw [hsys_bal]
    exact (isTPDSSchurStable_tbtReduce_full sys hTSVD hS_re hS_pos).mpr hStab
  have hStab_red : IsTPDSSchurStable sys_red := by
    rw [← hred_eq]
    exact isTPDSSchurStable_tbtReduce_trunc hStab hZo hTSVD hS hσ
  have hWc_bal : ctrlGramian sys_bal = S := by
    rw [hsys_bal]
    exact ctrlGramian_tbtReduce_full hStab.hasSummableCtrlGramian hZc hTSVD hS_re hS_pos
  have hWo_bal : obsGramian sys_bal = S := by
    rw [hsys_bal]
    exact obsGramian_tbtReduce_full hStab.hasSummableObsGramian hZo hTSVD hS_re hS_pos
  rw [hred_eq, isTPDSControllable_iff_posDef_realFourierBlock]
  refine ⟨hStab_red.hasSummableCtrlGramian, fun idx ↦ ?_⟩
  let A_blk : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ :=
    (realFourierBlock sys_bal.A idx).submatrix finSumFinEquiv finSumFinEquiv
  let B_blk : Matrix (Fin r ⊕ Fin k) (Fin m) ℂ :=
    (realFourierBlock sys_bal.B idx).submatrix finSumFinEquiv id
  let C_blk : Matrix (Fin l) (Fin r ⊕ Fin k) ℂ :=
    (realFourierBlock sys_bal.C idx).submatrix id finSumFinEquiv
  let σ₁ : Fin r → ℝ := fun i ↦ σ idx (Fin.castAdd k i)
  let σ₂ : Fin k → ℝ := fun j ↦ σ idx (Fin.natAdd r j)
  let P_blk : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ :=
    Matrix.fromBlocks (Matrix.diagonal fun i ↦ (σ₁ i : ℂ)) 0 0
      (Matrix.diagonal fun j ↦ (σ₂ j : ℂ))
  have hA_sub : A_blk.toBlocks₁₁ = realFourierBlock sys_red.A idx := by
    have hcast : (Fin.castLE (Nat.le_add_right r k) : Fin r → Fin (r + k)) = Fin.castAdd k := by
      ext i; rfl
    rw [show sys_red = tpdsPrefix r (Nat.le_add_right r k) sys_bal from rfl,
      realFourierBlock_tpdsPrefix_A, hcast]
    ext i j; rfl
  have hB_sub : (Matrix.of fun i j ↦ B_blk (Sum.inl i) j) = realFourierBlock sys_red.B idx := by
    have hcast : (Fin.castLE (Nat.le_add_right r k) : Fin r → Fin (r + k)) = Fin.castAdd k := by
      ext i; rfl
    rw [show sys_red = tpdsPrefix r (Nat.le_add_right r k) sys_bal from rfl,
      realFourierBlock_tpdsPrefix_B, hcast]
    ext i j; rfl
  have hW_herm : (realFourierBlock (ctrlGramian sys_red) idx).IsHermitian :=
    isHermitian_realFourierBlock_of_isTSymm (isTSymm_ctrlGramian sys_red) idx
  have hW_lyap :
      realFourierBlock (ctrlGramian sys_red) idx -
        A_blk.toBlocks₁₁ * realFourierBlock (ctrlGramian sys_red) idx * A_blk.toBlocks₁₁ᴴ =
      (Matrix.of fun i j ↦ B_blk (Sum.inl i) j) *
        (Matrix.of fun i j ↦ B_blk (Sum.inl i) j)ᴴ := by
    rw [hA_sub, hB_sub]
    exact (realFourierBlock_ctrlGramian_lyapunov hStab_red.hasSummableCtrlGramian).1 idx
  have hCtrl_blk : P_blk - A_blk * P_blk * A_blkᴴ = B_blk * B_blkᴴ := by
    have hL := (realFourierBlock_ctrlGramian_lyapunov hStab_bal.hasSummableCtrlGramian).1 idx
    rw [hWc_bal, hS idx] at hL
    have hsub := congrArg (fun M ↦ M.submatrix finSumFinEquiv finSumFinEquiv) hL
    rw [submatrix_ctrl_lyap, diagonal_submatrix_finSumFinEquiv'] at hsub
    have hRHS :
        (realFourierBlock sys_bal.B idx * (realFourierBlock sys_bal.B idx)ᴴ).submatrix
            finSumFinEquiv finSumFinEquiv =
          B_blk * B_blkᴴ := by
      ext i j
      simp [B_blk, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    change P_blk - A_blk * P_blk * A_blkᴴ =
        (realFourierBlock sys_bal.B idx * (realFourierBlock sys_bal.B idx)ᴴ).submatrix
          finSumFinEquiv finSumFinEquiv at hsub
    exact hsub.trans hRHS
  have hObs_blk : (P_blk - A_blkᴴ * P_blk * A_blk).PosSemidef := by
    have hL := (realFourierBlock_obsGramian_lyapunov hStab_bal.hasSummableObsGramian).1 idx
    rw [hWo_bal, hS idx, Matrix.neg_mul] at hL
    have hsub := congrArg (-·) hL
    simp only [neg_sub, neg_neg] at hsub
    have hL' :
        Matrix.diagonal (fun i ↦ (σ idx i : ℂ)) -
          (realFourierBlock sys_bal.A idx)ᴴ * Matrix.diagonal (fun i ↦ (σ idx i : ℂ)) *
            realFourierBlock sys_bal.A idx =
          (realFourierBlock sys_bal.C idx)ᴴ * realFourierBlock sys_bal.C idx := hsub
    have hblk := congrArg (fun M ↦ M.submatrix finSumFinEquiv finSumFinEquiv) hL'
    rw [submatrix_obs_lyap, diagonal_submatrix_finSumFinEquiv'] at hblk
    have hRHS :
        ((realFourierBlock sys_bal.C idx)ᴴ * realFourierBlock sys_bal.C idx).submatrix
            finSumFinEquiv finSumFinEquiv =
          C_blkᴴ * C_blk := by
      ext i j
      simp [C_blk, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    change P_blk - A_blkᴴ * P_blk * A_blk =
        ((realFourierBlock sys_bal.C idx)ᴴ * realFourierBlock sys_bal.C idx).submatrix
          finSumFinEquiv finSumFinEquiv at hblk
    rw [hblk.trans hRHS]
    exact Matrix.posSemidef_conjTranspose_mul_self C_blk
  have hpow : ∀ i j : Fin r,
      Filter.Tendsto (fun t : ℕ ↦ ((A_blk.toBlocks₁₁ᴴ) ^ t) i j) Filter.atTop (nhds 0) := by
    intro i j
    rw [hA_sub]
    have h0 := tendsto_realFourierBlock_pow_zero hStab_red idx j i
    have hs : Filter.Tendsto (fun t : ℕ ↦ star (((realFourierBlock sys_red.A idx) ^ t) j i))
        Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, star_zero] using (continuous_star.tendsto 0).comp h0
    refine hs.congr fun t ↦ ?_
    rw [← Matrix.conjTranspose_pow, Matrix.conjTranspose_apply]
  exact posDef_topLeft_ctrl_of_gap A_blk B_blk (realFourierBlock (ctrlGramian sys_red) idx)
    σ₁ σ₂ hW_herm hW_lyap hCtrl_blk hObs_blk hpow
    (fun i ↦ hσ idx _) (fun j ↦ hσ idx _) (fun i j ↦ hGap idx i j)

/-- **Pernebo–Silverman observability preservation for truncated T-BT**: if the retained
Fourier Hankel singular values in each frequency block are strictly separated from the truncated
ones (`\sigma_{r+j}^{(i)} < \sigma_l^{(i)}`), then truncated T-BT preserves observability. -/
theorem isTPDSObservable_tbtReduce_trunc_of_gap {r k m l p q s : ℕ} [NeZero s]
    {sys : TPDS (r + k) m l s ℝ} (hStab : IsTPDSSchurStable sys)
    {Zc : Tensor3 (r + k) p s ℝ} {Zo : Tensor3 (r + k) q s ℝ}
    (hZc : ctrlGramian sys = tProd Zc (tTranspose Zc))
    (hZo : obsGramian sys = tProd Zo (tTranspose Zo))
    {U : Tensor3 q (r + k) s ℝ} {S : Tensor3 (r + k) (r + k) s ℝ}
    {V : Tensor3 p (r + k) s ℝ}
    (hTSVD : IsTruncatedTSVD (hankelFromFactors Zc Zo) U S V)
    {σ : Fin s → Fin (r + k) → ℝ}
    (hS : ∀ idx : Fin s, realFourierBlock S idx = Matrix.diagonal fun i ↦ (σ idx i : ℂ))
    (hσ : ∀ (idx : Fin s) (i : Fin (r + k)), 0 < σ idx i)
    (hGap : ∀ (idx : Fin s) (i : Fin r) (j : Fin k),
      σ idx (Fin.natAdd r j) < σ idx (Fin.castAdd k i)) :
    IsTPDSObservable
      (tbtReduce sys
        (tbtTransformP Zc (submatrixTensor id (Fin.castAdd k) V)
          (submatrixTensor (Fin.castAdd k) (Fin.castAdd k) S))
        (tbtTransformQ Zo (submatrixTensor id (Fin.castAdd k) U)
          (submatrixTensor (Fin.castAdd k) (Fin.castAdd k) S))) := by
  have hS_re : ∀ (idx : Fin s) (i : Fin (r + k)), (realFourierBlock S idx i i).im = 0 := by
    intro idx i; rw [hS idx]; simp
  have hS_pos : ∀ (idx : Fin s) (i : Fin (r + k)), 0 < (realFourierBlock S idx i i).re := by
    intro idx i; rw [hS idx]; simpa using hσ idx i
  let sys_bal := tbtFullBalanceTransform sys Zc Zo U S V
  let sys_red := tpdsPrefix r (Nat.le_add_right r k) sys_bal
  have hred_eq :
      tbtReduce sys
          (tbtTransformP Zc (submatrixTensor id (Fin.castAdd k) V)
            (submatrixTensor (Fin.castAdd k) (Fin.castAdd k) S))
          (tbtTransformQ Zo (submatrixTensor id (Fin.castAdd k) U)
            (submatrixTensor (Fin.castAdd k) (Fin.castAdd k) S)) =
        sys_red :=
    tbtReduce_trunc_eq_tpdsPrefix_full sys Zc Zo U S V hS
  have hsys_bal : sys_bal = tbtReduce sys (tbtTransformP Zc V S) (tbtTransformQ Zo U S) :=
    tbtFullBalanceTransform_def sys Zc Zo U S V
  have hStab_bal : IsTPDSSchurStable sys_bal := by
    rw [hsys_bal]
    exact (isTPDSSchurStable_tbtReduce_full sys hTSVD hS_re hS_pos).mpr hStab
  have hStab_red : IsTPDSSchurStable sys_red := by
    rw [← hred_eq]
    exact isTPDSSchurStable_tbtReduce_trunc hStab hZo hTSVD hS hσ
  have hWc_bal : ctrlGramian sys_bal = S := by
    rw [hsys_bal]
    exact ctrlGramian_tbtReduce_full hStab.hasSummableCtrlGramian hZc hTSVD hS_re hS_pos
  have hWo_bal : obsGramian sys_bal = S := by
    rw [hsys_bal]
    exact obsGramian_tbtReduce_full hStab.hasSummableObsGramian hZo hTSVD hS_re hS_pos
  rw [hred_eq, isTPDSObservable_iff_posDef_realFourierBlock]
  refine ⟨hStab_red.hasSummableObsGramian, fun idx ↦ ?_⟩
  let A_blk : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ :=
    (realFourierBlock sys_bal.A idx).submatrix finSumFinEquiv finSumFinEquiv
  let B_blk : Matrix (Fin r ⊕ Fin k) (Fin m) ℂ :=
    (realFourierBlock sys_bal.B idx).submatrix finSumFinEquiv id
  let C_blk : Matrix (Fin l) (Fin r ⊕ Fin k) ℂ :=
    (realFourierBlock sys_bal.C idx).submatrix id finSumFinEquiv
  let σ₁ : Fin r → ℝ := fun i ↦ σ idx (Fin.castAdd k i)
  let σ₂ : Fin k → ℝ := fun j ↦ σ idx (Fin.natAdd r j)
  let P_blk : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ :=
    Matrix.fromBlocks (Matrix.diagonal fun i ↦ (σ₁ i : ℂ)) 0 0
      (Matrix.diagonal fun j ↦ (σ₂ j : ℂ))
  have hA_sub : A_blk.toBlocks₁₁ = realFourierBlock sys_red.A idx := by
    have hcast : (Fin.castLE (Nat.le_add_right r k) : Fin r → Fin (r + k)) = Fin.castAdd k := by
      ext i; rfl
    rw [show sys_red = tpdsPrefix r (Nat.le_add_right r k) sys_bal from rfl,
      realFourierBlock_tpdsPrefix_A, hcast]
    ext i j; rfl
  have hC_sub : (Matrix.of fun i j ↦ C_blk i (Sum.inl j)) = realFourierBlock sys_red.C idx := by
    have hcast : (Fin.castLE (Nat.le_add_right r k) : Fin r → Fin (r + k)) = Fin.castAdd k := by
      ext i; rfl
    rw [show sys_red = tpdsPrefix r (Nat.le_add_right r k) sys_bal from rfl,
      realFourierBlock_tpdsPrefix_C, hcast]
    ext i j; rfl
  have hW_herm : (realFourierBlock (obsGramian sys_red) idx).IsHermitian :=
    isHermitian_realFourierBlock_of_isTSymm (isTSymm_obsGramian sys_red) idx
  have hW_lyap :
      realFourierBlock (obsGramian sys_red) idx -
        (A_blkᴴ).toBlocks₁₁ * realFourierBlock (obsGramian sys_red) idx * (A_blkᴴ).toBlocks₁₁ᴴ =
      (Matrix.of fun i j ↦ C_blkᴴ (Sum.inl i) j) *
        (Matrix.of fun i j ↦ C_blkᴴ (Sum.inl i) j)ᴴ := by
    have hA1 : (A_blkᴴ).toBlocks₁₁ = (realFourierBlock sys_red.A idx)ᴴ := by
      rw [← hA_sub]; rfl
    have hC1 : (Matrix.of fun i j ↦ C_blkᴴ (Sum.inl i) j) =
        (realFourierBlock sys_red.C idx)ᴴ := by
      rw [← hC_sub]; rfl
    rw [hA1, Matrix.conjTranspose_conjTranspose, hC1, Matrix.conjTranspose_conjTranspose]
    have hL := (realFourierBlock_obsGramian_lyapunov hStab_red.hasSummableObsGramian).1 idx
    rw [Matrix.neg_mul] at hL
    have hs := congrArg (-·) hL
    simpa only [neg_sub, neg_neg] using hs
  have hCtrl_blk : P_blk - A_blkᴴ * P_blk * (A_blkᴴ)ᴴ = C_blkᴴ * (C_blkᴴ)ᴴ := by
    have hL := (realFourierBlock_obsGramian_lyapunov hStab_bal.hasSummableObsGramian).1 idx
    rw [hWo_bal, hS idx, Matrix.neg_mul] at hL
    have hs := congrArg (-·) hL
    simp only [neg_sub, neg_neg] at hs
    have hblk := congrArg (fun M ↦ M.submatrix finSumFinEquiv finSumFinEquiv) hs
    rw [submatrix_obs_lyap, diagonal_submatrix_finSumFinEquiv'] at hblk
    have hRHS :
        ((realFourierBlock sys_bal.C idx)ᴴ * realFourierBlock sys_bal.C idx).submatrix
            finSumFinEquiv finSumFinEquiv =
          C_blkᴴ * (C_blkᴴ)ᴴ := by
      ext i j
      simp [C_blk, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    simpa only [Matrix.conjTranspose_conjTranspose] using hblk.trans hRHS
  have hObs_blk : (P_blk - (A_blkᴴ)ᴴ * P_blk * A_blkᴴ).PosSemidef := by
    have hL := (realFourierBlock_ctrlGramian_lyapunov hStab_bal.hasSummableCtrlGramian).1 idx
    rw [hWc_bal, hS idx] at hL
    have hblk := congrArg (fun M ↦ M.submatrix finSumFinEquiv finSumFinEquiv) hL
    rw [submatrix_ctrl_lyap, diagonal_submatrix_finSumFinEquiv'] at hblk
    have hRHS :
        (realFourierBlock sys_bal.B idx * (realFourierBlock sys_bal.B idx)ᴴ).submatrix
            finSumFinEquiv finSumFinEquiv =
          B_blk * B_blkᴴ := by
      ext i j
      simp [B_blk, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hEq : P_blk - (A_blkᴴ)ᴴ * P_blk * A_blkᴴ = B_blk * B_blkᴴ := by
      simpa only [Matrix.conjTranspose_conjTranspose] using hblk.trans hRHS
    rw [hEq]
    exact Matrix.posSemidef_self_mul_conjTranspose B_blk
  have hpow : ∀ i j : Fin r,
      Filter.Tendsto (fun t : ℕ ↦ (((A_blkᴴ).toBlocks₁₁ᴴ) ^ t) i j) Filter.atTop (nhds 0) := by
    intro i j
    have hA1 : (A_blkᴴ).toBlocks₁₁ᴴ = realFourierBlock sys_red.A idx := by
      rw [← hA_sub]
      ext a b
      simp [Matrix.toBlocks₁₁, Matrix.conjTranspose_apply]
    rw [hA1]
    exact tendsto_realFourierBlock_pow_zero hStab_red idx i j
  exact posDef_topLeft_ctrl_of_gap A_blkᴴ C_blkᴴ (realFourierBlock (obsGramian sys_red) idx)
    σ₁ σ₂ hW_herm hW_lyap hCtrl_blk hObs_blk hpow
    (fun i ↦ hσ idx _) (fun j ↦ hσ idx _) (fun i j ↦ hGap idx i j)

/-! ### 2. Equal-Hankel-singular-value counterexamples -/

private noncomputable def witnessCtrlFailTPDS : TPDS (1 + 1) 1 1 1 ℝ where
  A := fun _ ↦ !![0, 1; 0, 0]
  B := fun _ ↦ !![0; 1]
  C := fun _ ↦ !![1, 0]

private noncomputable def witnessObsFailTPDS : TPDS (1 + 1) 1 1 1 ℝ where
  A := fun _ ↦ !![0, 0; 1, 0]
  B := fun _ ↦ !![1; 0]
  C := fun _ ↦ !![0, 1]

private lemma isTPDSSchurStable_of_tPow_two_zero {m l : ℕ} (sys : TPDS (1 + 1) m l 1 ℝ)
    (hA2 : tPow sys.A 2 = 0) : IsTPDSSchurStable sys := by
  rw [isTPDSSchurStable_iff, Matrix.isSchurStable_iff]
  refine tendsto_atTop_of_eventually_const (i₀ := 2) fun t ht ↦ ?_
  have hpow : (bcirc sys.A) ^ 2 = 0 := by
    rw [← bcirc_tPow, hA2, bcirc_zero]
  rw [show t = 2 + (t - 2) by omega, pow_add, hpow, Matrix.zero_mul]

private lemma tsvd_tId_two :
    let I2 : Tensor3 (1 + 1) (1 + 1) 1 ℝ := tId (1 + 1) 1
    IsTSVD (hankelFromFactors I2 I2) I2 I2 I2 := by
  dsimp only
  refine ⟨isTOrthogonal_tId, isTOrthogonal_tId, ?_, ?_⟩
  · intro d i j hij
    fin_cases d
    simp [tId_apply_zero, Fin.ne_of_val_ne hij]
  · simp [hankelFromFactors_def]

private lemma realFourierBlock_tId_diag_one (idx : Fin 1) :
    realFourierBlock (tId (1 + 1) 1 : Tensor3 (1 + 1) (1 + 1) 1 ℝ) idx =
      Matrix.diagonal fun _ : Fin (1 + 1) ↦ ((1 : ℝ) : ℂ) := by
  rw [realFourierBlock_tId]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma tbtFullBalanceTransform_tId_two {m l : ℕ} (sys : TPDS (1 + 1) m l 1 ℝ) :
    let I2 : Tensor3 (1 + 1) (1 + 1) 1 ℝ := tId (1 + 1) 1
    tbtFullBalanceTransform sys I2 I2 I2 I2 I2 = sys := by
  dsimp only
  rw [tbtFullBalanceTransform_def, tbtTransformP_def, tbtTransformQ_def]
  have hSinv :
      realFDiagInvSqrt (tId (1 + 1) 1 : Tensor3 (1 + 1) (1 + 1) 1 ℝ) = tId (1 + 1) 1 := by
    refine eq_of_realFourierBlock_eq fun idx ↦ ?_
    rw [realFourierBlock_realFDiagInvSqrt, realFourierBlock_tId]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hSinv]
  have hId : tProd (tId (1 + 1) 1 : Tensor3 (1 + 1) (1 + 1) 1 ℝ) (tId (1 + 1) 1) = tId (1 + 1) 1 :=
    tId_tProd _
  rw [hId]
  rcases sys with ⟨A, B, C⟩
  have hA : tProd (tProd (tTranspose (tId (1 + 1) 1 : Tensor3 (1 + 1) (1 + 1) 1 ℝ)) A)
      (tId (1 + 1) 1) = A := by
    rw [tTranspose_tId, tId_tProd, tProd_tId]
  have hB : tProd (tTranspose (tId (1 + 1) 1 : Tensor3 (1 + 1) (1 + 1) 1 ℝ)) B = B := by
    rw [tTranspose_tId, tId_tProd]
  have hC : tProd C (tId (1 + 1) 1) = C := tProd_tId C
  rw [tbtReduce_def, hId, hA, hB, hC]

private lemma ctrlGramian_eq_add_of_tPow_two_zero {n m l : ℕ} (sys : TPDS n m l 1 ℝ)
    (hA2 : tPow sys.A 2 = 0) :
    ctrlGramian sys = ctrlGramianTerm sys 0 + ctrlGramianTerm sys 1 := by
  have hge : ∀ t : ℕ, 2 ≤ t → tPow sys.A t = 0 := fun t ht ↦ by
    rw [show t = 2 + (t - 2) by omega, tPow_add, hA2, zero_tProd]
  ext d i j
  rw [ctrlGramian_apply, tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro t ht
    have ht2 : 2 ≤ t := by simp only [Finset.mem_range] at ht; omega
    simp only [ctrlGramianTerm_def, hge t ht2, zero_tProd, Pi.zero_apply, Matrix.zero_apply]

private lemma obsGramian_eq_add_of_tPow_two_zero {n m l : ℕ} (sys : TPDS n m l 1 ℝ)
    (hA2 : tPow sys.A 2 = 0) :
    obsGramian sys = obsGramianTerm sys 0 + obsGramianTerm sys 1 := by
  have hge : ∀ t : ℕ, 2 ≤ t → tPow sys.A t = 0 := fun t ht ↦ by
    rw [show t = 2 + (t - 2) by omega, tPow_add, hA2, zero_tProd]
  ext d i j
  rw [obsGramian_apply, tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro t ht
    have ht2 : 2 ≤ t := by simp only [Finset.mem_range] at ht; omega
    simp only [obsGramianTerm_def, hge t ht2, tProd_zero, Pi.zero_apply, Matrix.zero_apply]

private lemma tTranspose_fin1_apply {n m : ℕ} {R : Type*} (X : Tensor3 n m 1 R)
    (i : Fin m) (j : Fin n) : tTranspose X 0 i j = X 0 j i := by
  rw [tTranspose_apply]
  rfl

/-- **Counterexample to truncated T-BT controllability without singular-value separation**:
there exists a Schur-stable, controllable, and observable real TPDS
(`n = 2`, `r = k = m = l = s = 1`) whose balanced Hankel singular values coincide
(`\sigma_0 = \sigma_1 = 1`), such that truncating to `r = 1` produces a reduced TPDS that is not
controllable. -/
theorem exists_tbtReduce_trunc_not_controllable_of_equal_hsv :
    ∃ (sys : TPDS (1 + 1) 1 1 1 ℝ) (Zc Zo U S V : Tensor3 (1 + 1) (1 + 1) 1 ℝ)
      (σ : Fin 1 → Fin (1 + 1) → ℝ),
      IsTPDSSchurStable sys ∧
      IsTPDSControllable sys ∧
      IsTPDSObservable sys ∧
      ctrlGramian sys = tProd Zc (tTranspose Zc) ∧
      obsGramian sys = tProd Zo (tTranspose Zo) ∧
      IsTSVD (hankelFromFactors Zc Zo) U S V ∧
      (∀ (idx : Fin 1) (i : Fin (1 + 1)), 0 < σ idx i) ∧
      (∀ idx : Fin 1, Antitone (σ idx)) ∧
      (∀ idx : Fin 1, realFourierBlock S idx = Matrix.diagonal fun i ↦ (σ idx i : ℂ)) ∧
      ¬ IsTPDSControllable
          (tbtReduce sys
            (tbtTransformP Zc (submatrixTensor id (Fin.castAdd 1) V)
              (submatrixTensor (Fin.castAdd 1) (Fin.castAdd 1) S))
            (tbtTransformQ Zo (submatrixTensor id (Fin.castAdd 1) U)
              (submatrixTensor (Fin.castAdd 1) (Fin.castAdd 1) S))) := by
  let I2 : Tensor3 (1 + 1) (1 + 1) 1 ℝ := tId (1 + 1) 1
  let σ : Fin 1 → Fin (1 + 1) → ℝ := fun _ _ ↦ 1
  have hA2 : tPow witnessCtrlFailTPDS.A 2 = 0 := by
    ext d i j; fin_cases d; fin_cases i <;> fin_cases j <;>
      simp [tPow_succ, tProd_frontalSlice, witnessCtrlFailTPDS]
  have hStab : IsTPDSSchurStable witnessCtrlFailTPDS :=
    isTPDSSchurStable_of_tPow_two_zero witnessCtrlFailTPDS hA2
  have hCtrlEq : ctrlGramian witnessCtrlFailTPDS = tProd I2 (tTranspose I2) := by
    rw [tTranspose_tId, tProd_tId, ctrlGramian_eq_add_of_tPow_two_zero witnessCtrlFailTPDS hA2]
    ext d i j
    fin_cases d
    simp only [Pi.add_apply, Matrix.add_apply, ctrlGramianTerm_def, tPow_zero, tPow_one,
      tId_tProd, tProd_tId, tProd_frontalSlice, Finset.univ_unique, Fin.default_eq_zero,
      Fin.isValue, Finset.sum_singleton, sub_self, Matrix.mul_apply, tTranspose_fin1_apply, I2]
    fin_cases i <;> fin_cases j <;> simp [witnessCtrlFailTPDS, tId_apply_zero]
  have hObsEq : obsGramian witnessCtrlFailTPDS = tProd I2 (tTranspose I2) := by
    rw [tTranspose_tId, tProd_tId, obsGramian_eq_add_of_tPow_two_zero witnessCtrlFailTPDS hA2]
    ext d i j
    fin_cases d
    simp only [Pi.add_apply, Matrix.add_apply, obsGramianTerm_def, tPow_zero, tPow_one, tId_tProd,
      tProd_tId, tProd_frontalSlice, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, sub_self, Matrix.mul_apply, tTranspose_fin1_apply, I2]
    fin_cases i <;> fin_cases j <;> simp [witnessCtrlFailTPDS, tId_apply_zero]
  have hCtrl : IsTPDSControllable witnessCtrlFailTPDS :=
    ⟨hStab.hasSummableCtrlGramian, by
      rw [hCtrlEq, tTranspose_tId, tProd_tId, bcirc_tId]; exact Matrix.PosDef.one⟩
  have hObs : IsTPDSObservable witnessCtrlFailTPDS :=
    ⟨hStab.hasSummableObsGramian, by
      rw [hObsEq, tTranspose_tId, tProd_tId, bcirc_tId]; exact Matrix.PosDef.one⟩
  refine ⟨witnessCtrlFailTPDS, I2, I2, I2, I2, I2, σ, hStab, hCtrl, hObs, hCtrlEq, hObsEq,
    tsvd_tId_two, (fun _ _ ↦ by simp [σ]), (fun _ _ _ _ ↦ le_rfl),
    realFourierBlock_tId_diag_one, ?_⟩
  rw [tbtReduce_trunc_eq_tpdsPrefix_full witnessCtrlFailTPDS I2 I2 I2 I2 I2
      realFourierBlock_tId_diag_one,
    tbtFullBalanceTransform_tId_two]
  intro hbad
  have hB0 : (tpdsPrefix 1 (Nat.le_add_right 1 1) witnessCtrlFailTPDS).B = 0 := by
    ext d i j; fin_cases d; fin_cases i; fin_cases j
    simp [tpdsPrefix_B, witnessCtrlFailTPDS]
  have hW0 : ctrlGramian (tpdsPrefix 1 (Nat.le_add_right 1 1) witnessCtrlFailTPDS) = 0 := by
    ext d i j
    have hterm : ∀ t : ℕ,
        ctrlGramianTerm (tpdsPrefix 1 (Nat.le_add_right 1 1) witnessCtrlFailTPDS) t d i j = 0 :=
      fun t ↦ by
        rw [ctrlGramianTerm_def, hB0, tProd_zero, zero_tProd]
        rfl
    simp [ctrlGramian_apply, hterm]
  have hne : (fun _ : Fin 1 × Fin 1 ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦ by
    simpa using congrFun h0 (0, 0)
  have hpos := hbad.2.re_dotProduct_pos hne
  rw [hW0, bcirc_zero, Matrix.zero_mulVec, dotProduct_zero] at hpos
  simp at hpos

/-- **Counterexample to truncated T-BT observability without singular-value separation**:
there exists a Schur-stable, controllable, and observable real TPDS
(`n = 2`, `r = k = m = l = s = 1`) whose balanced Hankel singular values coincide
(`\sigma_0 = \sigma_1 = 1`), such that truncating to `r = 1` produces a reduced TPDS that is not
observable. -/
theorem exists_tbtReduce_trunc_not_observable_of_equal_hsv :
    ∃ (sys : TPDS (1 + 1) 1 1 1 ℝ) (Zc Zo U S V : Tensor3 (1 + 1) (1 + 1) 1 ℝ)
      (σ : Fin 1 → Fin (1 + 1) → ℝ),
      IsTPDSSchurStable sys ∧
      IsTPDSControllable sys ∧
      IsTPDSObservable sys ∧
      ctrlGramian sys = tProd Zc (tTranspose Zc) ∧
      obsGramian sys = tProd Zo (tTranspose Zo) ∧
      IsTSVD (hankelFromFactors Zc Zo) U S V ∧
      (∀ (idx : Fin 1) (i : Fin (1 + 1)), 0 < σ idx i) ∧
      (∀ idx : Fin 1, Antitone (σ idx)) ∧
      (∀ idx : Fin 1, realFourierBlock S idx = Matrix.diagonal fun i ↦ (σ idx i : ℂ)) ∧
      ¬ IsTPDSObservable
          (tbtReduce sys
            (tbtTransformP Zc (submatrixTensor id (Fin.castAdd 1) V)
              (submatrixTensor (Fin.castAdd 1) (Fin.castAdd 1) S))
            (tbtTransformQ Zo (submatrixTensor id (Fin.castAdd 1) U)
              (submatrixTensor (Fin.castAdd 1) (Fin.castAdd 1) S))) := by
  let I2 : Tensor3 (1 + 1) (1 + 1) 1 ℝ := tId (1 + 1) 1
  let σ : Fin 1 → Fin (1 + 1) → ℝ := fun _ _ ↦ 1
  have hA2 : tPow witnessObsFailTPDS.A 2 = 0 := by
    ext d i j; fin_cases d; fin_cases i <;> fin_cases j <;>
      simp [tPow_succ, tProd_frontalSlice, witnessObsFailTPDS]
  have hStab : IsTPDSSchurStable witnessObsFailTPDS :=
    isTPDSSchurStable_of_tPow_two_zero witnessObsFailTPDS hA2
  have hCtrlEq : ctrlGramian witnessObsFailTPDS = tProd I2 (tTranspose I2) := by
    rw [tTranspose_tId, tProd_tId, ctrlGramian_eq_add_of_tPow_two_zero witnessObsFailTPDS hA2]
    ext d i j
    fin_cases d
    simp only [Pi.add_apply, Matrix.add_apply, ctrlGramianTerm_def, tPow_zero, tPow_one,
      tId_tProd, tProd_tId, tProd_frontalSlice, Finset.univ_unique, Fin.default_eq_zero,
      Fin.isValue, Finset.sum_singleton, sub_self, Matrix.mul_apply, tTranspose_fin1_apply, I2]
    fin_cases i <;> fin_cases j <;> simp [witnessObsFailTPDS, tId_apply_zero]
  have hObsEq : obsGramian witnessObsFailTPDS = tProd I2 (tTranspose I2) := by
    rw [tTranspose_tId, tProd_tId, obsGramian_eq_add_of_tPow_two_zero witnessObsFailTPDS hA2]
    ext d i j
    fin_cases d
    simp only [Pi.add_apply, Matrix.add_apply, obsGramianTerm_def, tPow_zero, tPow_one, tId_tProd,
      tProd_tId, tProd_frontalSlice, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, sub_self, Matrix.mul_apply, tTranspose_fin1_apply, I2]
    fin_cases i <;> fin_cases j <;> simp [witnessObsFailTPDS, tId_apply_zero]
  have hCtrl : IsTPDSControllable witnessObsFailTPDS :=
    ⟨hStab.hasSummableCtrlGramian, by
      rw [hCtrlEq, tTranspose_tId, tProd_tId, bcirc_tId]; exact Matrix.PosDef.one⟩
  have hObs : IsTPDSObservable witnessObsFailTPDS :=
    ⟨hStab.hasSummableObsGramian, by
      rw [hObsEq, tTranspose_tId, tProd_tId, bcirc_tId]; exact Matrix.PosDef.one⟩
  refine ⟨witnessObsFailTPDS, I2, I2, I2, I2, I2, σ, hStab, hCtrl, hObs, hCtrlEq, hObsEq,
    tsvd_tId_two, (fun _ _ ↦ by simp [σ]), (fun _ _ _ _ ↦ le_rfl),
    realFourierBlock_tId_diag_one, ?_⟩
  rw [tbtReduce_trunc_eq_tpdsPrefix_full witnessObsFailTPDS I2 I2 I2 I2 I2
      realFourierBlock_tId_diag_one,
    tbtFullBalanceTransform_tId_two]
  intro hbad
  have hC0 : (tpdsPrefix 1 (Nat.le_add_right 1 1) witnessObsFailTPDS).C = 0 := by
    ext d i j; fin_cases d; fin_cases i; fin_cases j
    simp [tpdsPrefix_C, witnessObsFailTPDS]
  have hW0 : obsGramian (tpdsPrefix 1 (Nat.le_add_right 1 1) witnessObsFailTPDS) = 0 := by
    ext d i j
    have hterm : ∀ t : ℕ,
        obsGramianTerm (tpdsPrefix 1 (Nat.le_add_right 1 1) witnessObsFailTPDS) t d i j = 0 :=
      fun t ↦ by
        rw [obsGramianTerm_def]
        have hCT : tTranspose (tpdsPrefix 1 (Nat.le_add_right 1 1) witnessObsFailTPDS).C = 0 := by
          rw [hC0, tTranspose_zero]
        rw [hCT, tProd_zero, zero_tProd]
        rfl
    simp [obsGramian_apply, hterm]
  have hne : (fun _ : Fin 1 × Fin 1 ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦ by
    simpa using congrFun h0 (0, 0)
  have hpos := hbad.2.re_dotProduct_pos hne
  rw [hW0, bcirc_zero, Matrix.zero_mulVec, dotProduct_zero] at hpos
  simp at hpos

end Papers.arxiv_2504_14721
