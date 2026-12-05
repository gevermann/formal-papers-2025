/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Fan, Ailing Yan, Xianchao Xiu, Wanquan
   Liu, "Robust sparse phase retrieval: statistical guarantee, optimality theory and convergent
   algorithm", arXiv:2505.23273, https://arxiv.org/abs/2505.23273, DOI:
   https://doi.org/10.1088/1361-6420/ae5e02. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_23273.Concentration
public import Papers.arxiv_2505_23273.LinearConvergenceRate

/-!
# Section 5.3 Errata Counterexamples, Remark 5 Spectral-Gap Analysis, and Joint Witness

This module formalizes the remaining components of Section 5.3 (`IP2025.tex`, lines 1371–1650):

1. **Section 5.3 Errata Counterexamples (`lines 1375, 1387–1390, 1410, 1491, 1521`)**:
   - `not_printed_real_hessian_eq_fderiv`: demonstrates that the printed real Hessian block
     $\frac{1}{n}(3\langle \mathbf{a}_i, \mathbf{x}^*\rangle^2 - b_i)\mathbf{a}_{i\Gamma^*}
     \mathbf{a}_{i\Gamma^*}^\top$ (`line 1387`) omits the outer factor $2$ present in the true
     second derivative `restrictedSmoothHessBlock`.
   - `not_printed_complex_spectral_gap_implies_posDef`: demonstrates that the printed complex block
     $\frac{1}{n}(2\mathbf{A}_i \tilde{\mathbf{x}}\tilde{\mathbf{x}}^\top \mathbf{A}_i +
     \frac{1}{n}(\langle \tilde{\mathbf{x}}, \mathbf{A}_i\tilde{\mathbf{x}}\rangle - b_i)
     \mathbf{A}_i)$ (`lines 1388–1390`) omits the outer factor $2$ and inserts a spurious
     $\frac{1}{n}$ on the second term, turning a negative-definite true Hessian into a positive
     one.
   - `not_printed_real_spectral_gap_without_outlier_term_implies_posDef`: demonstrates that
     omitting the outlier Jacobian sum $\sum_{i \notin \Gamma_1^{\alpha,\epsilon_1}} \frac{2\alpha}
     {n}\|\mathbf{B}_i\|_2$ (`lines 1375, 1491, 1521`) allows the printed spectral-gap condition
     to hold while the true Clarke Jacobian at $\mathbf{w}^*$ is negative definite.
2. **Remark 5 (`\label{r5}`, `lines 1611–1650`)**:
   - `realTrueHessianBlock_eq_signal_sub_noise`: signal-minus-noise decomposition
     $\mathbf{H}_i^{\mathrm{true}}(\mathbf{x}^\diamond) = \frac{4}{n}\langle \mathbf{a}_i,
     \mathbf{x}^\diamond\rangle^2 \mathbf{a}_{i\Gamma^\diamond}\mathbf{a}_{i\Gamma^\diamond}^\top
     - \frac{2}{n}\varepsilon_i \mathbf{a}_{i\Gamma^\diamond}\mathbf{a}_{i\Gamma^\diamond}^\top$
     (`lines 1613–1617`).
   - `remark5_spectral_gap_of_inlier_moment_bound`: establishes the repaired spectral-gap
     inequality at $\mathbf{x}^\diamond$ under `IsInlierMomentLowerBound` (`\label{cond-ai-c2}`)
     and proves its persistence on an open neighborhood of $\mathbf{x}^\diamond$
     (`lines 1618–1650`).
3. **Joint Intended-Domain Witness (`exists_joint_witness_linear_rate`)**:
   - Non-degenerate sparse signal $\mathbf{x}^* = (1, 0)^\top \in \mathbb{R}^2$ (`n = 4, p = 2`)
     with 3 inliers and 1 gross outlier $b_3 = 100$ jointly satisfying stationarity, non-degenerate
     support, the repaired spectral-gap inequality with explicit slack $\varepsilon_2 > 0$, and
     R-linear convergence of `mmSeq` to $\mathbf{x}^*$.

## Main declarations

* `Papers.«arxiv-2505.23273».printedRealSmoothHessBlock`
* `Papers.«arxiv-2505.23273».printedComplexSmoothHessBlock`
* `Papers.«arxiv-2505.23273».not_printed_real_hessian_eq_fderiv`
* `Papers.«arxiv-2505.23273».not_printed_complex_spectral_gap_implies_posDef`
* `Papers.«arxiv-2505.23273».not_printed_real_spectral_gap_without_outlier_term_implies_posDef`
* `Papers.«arxiv-2505.23273».realTrueHessianBlock_eq_signal_sub_noise`
* `Papers.«arxiv-2505.23273».remark5_spectral_gap_of_inlier_moment_bound`
* `Papers.«arxiv-2505.23273».exists_joint_witness_linear_rate`

## Source correspondence

Anchored to `IP2025.tex` (Section 5.3, lines 1375–1650):

* Lines 1375, 1387–1390, 1410, 1491, 1521: `printedRealSmoothHessBlock`,
  `printedComplexSmoothHessBlock`, `not_printed_real_hessian_eq_fderiv`,
  `not_printed_complex_spectral_gap_implies_posDef`,
  `not_printed_real_spectral_gap_without_outlier_term_implies_posDef`.
* Remark 5 (`\label{r5}`, lines 1611–1650): `realTrueHessianBlock_eq_signal_sub_noise`,
  `remark5_spectral_gap_of_inlier_moment_bound`.
-/

public section

open Filter MeasureTheory Set VariationalAnalysis
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal Topology Real

namespace Papers.arxiv_2505_23273

private lemma continuous_restrictedSmoothHessBlock {n m : ℕ}
    (B : Fin n → Matrix (Fin m) (Fin m) ℝ) (b : Fin n → ℝ) (i : Fin n) :
    Continuous (fun z : EuclideanSpace ℝ (Fin m) ↦ restrictedSmoothHessBlock n B b z i) := by
  refine continuous_pi fun r ↦ continuous_pi fun c ↦ ?_
  have hq : Continuous (fun z : EuclideanSpace ℝ (Fin m) ↦ z.ofLp ⬝ᵥ (B i *ᵥ z.ofLp) - b i) :=
    (contDiff_quadForm_sub (B i) (b i)).continuous
  have hmulr : Continuous (fun z : EuclideanSpace ℝ (Fin m) ↦ (B i *ᵥ z.ofLp) r) := by
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have hmulc : Continuous (fun z : EuclideanSpace ℝ (Fin m) ↦ (B i *ᵥ z.ofLp) c) := by
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  simp only [restrictedSmoothHessBlock_apply]
  fun_prop

private lemma minEigenvalue_eq_entry_of_card_one {m : ℕ} [Nonempty (Fin m)] (_hm : m = 1)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) (r₀ : Fin m) :
    hA.minEigenvalue = A r₀ r₀ := by
  have h_fin : ∀ r : Fin m, r = r₀ := fun r ↦ Fin.ext (by have := r.isLt; omega)
  obtain ⟨i₀, hi₀⟩ := hA.isLeast_range_eigenvalues_minEigenvalue.1
  set v : EuclideanSpace ℝ (Fin m) := hA.eigenvectorBasis i₀
  have hv_norm : ‖v‖ = 1 := hA.eigenvectorBasis.norm_eq_one i₀
  have hv_ne : v.ofLp r₀ ≠ 0 := by
    intro h0
    have hv0 : v = 0 := by
      ext r
      rw [h_fin r]
      exact h0
    rw [hv0, norm_zero] at hv_norm
    norm_num at hv_norm
  have hv_eig : (A *ᵥ v.ofLp) r₀ = hA.minEigenvalue * v.ofLp r₀ := by
    have he := congr_fun (hA.mulVec_eigenvectorBasis i₀) r₀
    simpa only [hi₀, Pi.smul_apply, smul_eq_mul] using he
  have hmul : (A *ᵥ v.ofLp) r₀ = A r₀ r₀ * v.ofLp r₀ := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_eq_single r₀ (fun r _ hr ↦ absurd (h_fin r) hr)
      (fun h ↦ absurd (Finset.mem_univ r₀) h)
  exact mul_right_cancel₀ hv_ne (hv_eig.symm.trans hmul)

/-! ### 1. Section 5.3 Errata Counterexamples -/

section Section53Errata

/-- Printed real smooth Hessian block
$\mathbf{H}_i^{\mathrm{printed}}(\mathbf{x}) = \frac{1}{n}(3\langle \mathbf{a}_i,
\mathbf{x}\rangle^2 - b_i)\mathbf{a}_{i\Gamma}\mathbf{a}_{i\Gamma}^\top$ (`IP2025.tex`,
line 1387, omitting the outer factor $2$). -/
@[expose] noncomputable def printedRealSmoothHessBlock (n : ℕ) {p : ℕ}
    (Γ : Finset (Fin p)) (a : Fin n → EuclideanSpace ℝ (Fin p)) (b : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (i : Fin n) : Matrix (Fin Γ.card) (Fin Γ.card) ℝ :=
  Matrix.of fun r c ↦
    (1 / (n : ℝ)) * (3 * ⟪a i, x⟫_ℝ ^ 2 - b i) *
      a i ((suppEquiv Γ).symm r).1 * a i ((suppEquiv Γ).symm c).1

/-- Printed complex smooth Hessian block
$\widetilde{\mathbf{H}}_i^{\mathrm{printed}}(\tilde{\mathbf{x}}) = \frac{1}{n}(2\mathbf{A}_i
\tilde{\mathbf{x}}\tilde{\mathbf{x}}^\top \mathbf{A}_i + \frac{1}{n}(\langle \tilde{\mathbf{x}},
\mathbf{A}_i\tilde{\mathbf{x}}\rangle - b_i)\mathbf{A}_i)$ (`lines 1388–1390`, omitting the outer
factor $2$ and inserting a spurious second factor $\frac{1}{n}$). -/
@[expose] noncomputable def printedComplexSmoothHessBlock (n : ℕ) {p : ℕ}
    (Γ : Finset (Fin p)) (a : Fin n → EuclideanSpace ℂ (Fin p)) (b : Fin n → ℝ)
    (x : EuclideanSpace ℂ (Fin p)) (i : Fin n) :
    Matrix (Fin (Γ.card + Γ.card)) (Fin (Γ.card + Γ.card)) ℝ :=
  let B := complexLiftSuppQuadMat Γ (a i)
  let w := complexLiftRestrictSupp Γ (complexToRealVec x)
  Matrix.of fun r c ↦
    (1 / (n : ℝ)) *
      (2 * (B *ᵥ w.ofLp) r * (B *ᵥ w.ofLp) c +
        (1 / (n : ℝ)) * (w.ofLp ⬝ᵥ (B *ᵥ w.ofLp) - b i) * B r c)

/-- **Erratum 1 (`IP2025.tex`, lines 1387 & 1410)**: in the smooth regime
$|\langle \mathbf{a}_i, \mathbf{x}\rangle^2 - b_i| < \alpha$, the printed formula
$\mathbf{H}_i^{\mathrm{printed}}$ omits the outer factor $2$ and therefore disagrees with the
true Fréchet derivative of $\nabla\psi_{1\Gamma}$ (`restrictedSmoothHessBlock`). -/
theorem not_printed_real_hessian_eq_fderiv :
    let a : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    let b : Fin 1 → ℝ := fun _ ↦ 0
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    let Γ : Finset (Fin 1) := signalSupport x
    let w : EuclideanSpace ℝ (Fin Γ.card) := realRestrictSupp Γ x
    let B_real : Fin 1 → Matrix (Fin Γ.card) (Fin Γ.card) ℝ :=
      fun i ↦ realSuppQuadMat Γ (a i)
    fderiv ℝ (restrictedLossGrad (2 : ℝ) B_real b) w ≠
      (euclideanCLMToMatrix Γ.card Γ.card).symm (printedRealSmoothHessBlock 1 Γ a b x 0) := by
  intro a b x Γ w B_real h_eq
  have hΓ_card : Γ.card = 1 := by
    have hΓ : Γ = Finset.univ := by
      ext j; fin_cases j; simp [Γ, x]
    simp [hΓ]
  have hw_quad : |w.ofLp ⬝ᵥ (B_real 0 *ᵥ w.ofLp) - b 0| < (2 : ℝ) := by
    simp only [dotProduct, Matrix.mulVec, B_real, realSuppQuadMat_apply, w,
      realRestrictSupp_apply, b, a]
    have hsum : ∀ (S : Finset (Fin Γ.card)) (f : Fin Γ.card → ℝ),
        S.card = 1 → (∀ r ∈ S, f r = 1) → ∑ r ∈ S, f r = 1 := by
      intro S f hcard hf
      obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.1 hcard
      subst hr₀
      simp [hf r₀ (Finset.mem_singleton_self r₀)]
    have hinner_sum : ∑ c : Fin Γ.card, (1 : ℝ) * 1 * (1 : ℝ) = 1 :=
      hsum Finset.univ (fun _ ↦ (1 : ℝ) * 1 * (1 : ℝ)) (by simpa using hΓ_card)
        fun c _ ↦ by norm_num
    have h1 : ∑ r : Fin Γ.card, (1 : ℝ) * (∑ c : Fin Γ.card, 1 * 1 * (1 : ℝ)) = 1 :=
      hsum Finset.univ (fun _ ↦ (1 : ℝ) * ∑ c : Fin Γ.card, 1 * 1 * (1 : ℝ))
        (by simpa using hΓ_card) fun r _ ↦ by rw [hinner_sum, mul_one]
    rw [h1]
    norm_num
  have hdiff_atom : DifferentiableAt ℝ (restrictedLossGradAtom (2 : ℝ) B_real b 0) w := by
    have hopen : IsOpen {z : EuclideanSpace ℝ (Fin Γ.card) |
        |z.ofLp ⬝ᵥ (B_real 0 *ᵥ z.ofLp) - b 0| < (2 : ℝ)} :=
      isOpen_lt (contDiff_quadForm_sub (B_real 0) (b 0)).continuous.abs continuous_const
    have hev : restrictedLossGradAtom (2 : ℝ) B_real b 0 =ᶠ[𝓝 w]
        fun z ↦ (2 / (1 : ℝ)) •
          ((z.ofLp ⬝ᵥ (B_real 0 *ᵥ z.ofLp) - b 0) •
            (euclideanCLMToMatrix Γ.card Γ.card).symm (B_real 0) z) := by
      filter_upwards [hopen.mem_nhds hw_quad] with z hz
      simp only [restrictedLossGradAtom_def, huberScoreDeriv_of_abs_le (le_of_lt hz), Nat.cast_one]
    have hsm : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin Γ.card) ↦ (2 / (1 : ℝ)) •
        ((z.ofLp ⬝ᵥ (B_real 0 *ᵥ z.ofLp) - b 0) •
          (euclideanCLMToMatrix Γ.card Γ.card).symm (B_real 0) z)) :=
      (((contDiff_quadForm_sub (B_real 0) (b 0)).smul
        ((euclideanCLMToMatrix Γ.card Γ.card).symm (B_real 0)).contDiff).const_smul _).of_le
        le_top
    exact (hsm.differentiable one_ne_zero w).congr_of_eventuallyEq hev
  have hclarke := (clarkeJacobian_restrictedLossGradAtom_subset (by norm_num : (0 : ℝ) < 2)
    (fun i ↦ isSymm_realSuppQuadMat Γ (a i)) b 0 w
    (fderiv_mem_clarkeJacobian hdiff_atom)).2.1 hw_quad
  have hfn_eq :
      restrictedLossGrad (2 : ℝ) B_real b = restrictedLossGradAtom (2 : ℝ) B_real b 0 := by
    funext z
    simp [restrictedLossGrad_def, restrictedLossGradAtom_def]
  rw [hfn_eq, hclarke] at h_eq
  have hmat := congrArg (euclideanCLMToMatrix Γ.card Γ.card) h_eq
  simp only [LinearEquiv.apply_symm_apply] at hmat
  let r₀ : Fin Γ.card := ⟨0, by omega⟩
  have h_fin_eq : ∀ r : Fin Γ.card, r = r₀ := fun r ↦
    Fin.ext (by have := r.isLt; omega)
  have hx_eq1 : ∀ r : Fin Γ.card, x.ofLp ((suppEquiv Γ).symm r).1 = 1 := fun _ ↦ rfl
  have hsum_card : ∀ f : Fin Γ.card → ℝ, (∀ r, f r = 1) → ∑ r : Fin Γ.card, f r = 1 :=
    fun f hf ↦ by
      rw [Finset.sum_eq_single r₀ (fun r _ hr ↦ absurd (h_fin_eq r) hr)
        (fun h ↦ absurd (Finset.mem_univ r₀) h)]
      exact hf r₀
  have hentry := congr_fun (congr_fun hmat r₀) r₀
  simp only [restrictedSmoothHessBlock_apply, printedRealSmoothHessBlock, Matrix.of_apply,
    Matrix.mulVec, dotProduct, realSuppQuadMat_apply, w, realRestrictSupp_apply,
    a, b, PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at hentry
  simp only [hx_eq1, mul_one, one_mul, Fin.sum_univ_one] at hentry
  have hs1 : ∑ r : Fin Γ.card, (1 : ℝ) = 1 := hsum_card _ fun _ ↦ rfl
  have hx0 : x.ofLp 0 = 1 := rfl
  rw [hs1, hx0, hΓ_card] at hentry
  norm_num at hentry

/-- **Erratum 2 (`IP2025.tex`, lines 1388–1390)**: on $\mathbb{C}^p$, the printed formula
$\widetilde{\mathbf{H}}_i^{\mathrm{printed}}$ omits the outer factor $2$ and inserts a spurious
second factor $\frac{1}{n}$ on the second summand; for $n = 2$, $p = 1$, $\mathbf{a}_i = (1)$,
$b_i = 4$, and $\mathbf{x}^* = (1)$, the printed sum has positive $(0, 0)$ entry $+1/2$ while the
true Hessian sum has negative $(0, 0)$ entry $-2$. -/
theorem not_printed_complex_spectral_gap_implies_posDef :
    let a : Fin 2 → EuclideanSpace ℂ (Fin 1) := fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℂ)
    let b : Fin 2 → ℝ := fun _ ↦ 4
    let x : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℂ)
    let Γ : Finset (Fin 1) := signalSupport x
    let B_com : Fin 2 → Matrix (Fin (Γ.card + Γ.card)) (Fin (Γ.card + Γ.card)) ℝ :=
      fun i ↦ complexLiftSuppQuadMat Γ (a i)
    let w : EuclideanSpace ℝ (Fin (Γ.card + Γ.card)) :=
      complexLiftRestrictSupp Γ (complexToRealVec x)
    have hne : Nonempty (Fin (Γ.card + Γ.card)) := by
      have hΓ : Γ.Nonempty := signalSupport_nonempty_iff.2 (by
        intro h0
        have := congr_fun (congrArg WithLp.ofLp h0) 0
        simp [x] at this)
      exact Fin.pos_iff_nonempty.1 (Nat.add_pos_left (Finset.card_pos.2 hΓ) _)
    0 < (∑ i : Fin 2, printedComplexSmoothHessBlock 2 Γ a b x i)
          ⟨0, Fin.pos_iff_nonempty.2 hne⟩
          ⟨0, Fin.pos_iff_nonempty.2 hne⟩ ∧
      (∑ i : Fin 2, restrictedSmoothHessBlock 2 B_com b w i)
          ⟨0, Fin.pos_iff_nonempty.2 hne⟩
          ⟨0, Fin.pos_iff_nonempty.2 hne⟩ < 0 := by
  intro a b x Γ B_com w hne
  have hΓ : Γ = Finset.univ := by
    ext j; fin_cases j; simp [Γ, x]
  have hΓ_card : Γ.card = 1 := by simp [hΓ]
  let r₀ : Fin Γ.card := ⟨0, by rw [hΓ_card]; exact Nat.one_pos⟩
  have h_fin_eq : ∀ r : Fin Γ.card, r = r₀ := fun r ↦
    Fin.ext (by have := r.isLt; omega)
  have hsum_add : ∀ f : Fin (Γ.card + Γ.card) → ℝ,
      ∑ c : Fin (Γ.card + Γ.card), f c =
        f (Fin.castAdd Γ.card r₀) + f (Fin.natAdd Γ.card r₀) := fun f ↦ by
    rw [Fin.sum_univ_add]
    congr 1 <;>
      exact Finset.sum_eq_single r₀ (fun r _ hr ↦ absurd (h_fin_eq r) hr)
        (fun h ↦ absurd (Finset.mem_univ r₀) h)
  have hwL : w.ofLp (Fin.castAdd Γ.card r₀) = 1 := by
    simp [w, complexLiftRestrictSupp_apply, complexToRealVec_castAdd, x]
  have hwR : w.ofLp (Fin.natAdd Γ.card r₀) = 0 := by
    simp [w, complexLiftRestrictSupp_apply, complexToRealVec_natAdd, x]
  have hB00 : ∀ i : Fin 2,
      B_com i (Fin.castAdd Γ.card r₀) (Fin.castAdd Γ.card r₀) = 1 := fun i ↦ by
    simp only [B_com, complexLiftSuppQuadMat_apply, Fin.addCases_left, complexLiftQuadMat_apply,
      a]
    simp
  have hmv0 : ∀ i : Fin 2, (B_com i *ᵥ w.ofLp) (Fin.castAdd Γ.card r₀) = 1 := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct]
    rw [hsum_add, hwL, hwR, hB00 i, mul_one, mul_zero, add_zero]
  have hquad0 : ∀ i : Fin 2, w.ofLp ⬝ᵥ (B_com i *ᵥ w.ofLp) = 1 := fun i ↦ by
    simp only [dotProduct]
    rw [hsum_add, hwL, hwR, hmv0 i, one_mul, zero_mul, add_zero]
  have h0_eq :
      (⟨0, Fin.pos_iff_nonempty.2 hne⟩ : Fin (Γ.card + Γ.card)) = Fin.castAdd Γ.card r₀ :=
    Fin.ext rfl
  rw [h0_eq]
  simp only [Fin.sum_univ_two, Matrix.add_apply, printedComplexSmoothHessBlock,
    restrictedSmoothHessBlock_apply, Matrix.of_apply, Nat.cast_ofNat]
  rw [show complexLiftSuppQuadMat Γ (a 0) = B_com 0 from rfl,
    show complexLiftRestrictSupp Γ (complexToRealVec x) = w from rfl]
  simp_rw [hmv0, hquad0, hB00]
  dsimp only [b]
  norm_num

/-- **Erratum 3 (`IP2025.tex`, lines 1375, 1491, 1521)**: omitting the outlier Jacobian sum
$\sum_{i \notin \Gamma_1^{\alpha,\epsilon_1}} \frac{2\alpha}{n}\|\mathbf{B}_i\|_2$ allows the
printed spectral-gap condition to hold ($2 \ge 3/16 + 1$) even when the true Clarke Jacobian of
$\nabla\psi_{\Upsilon^*}$ at $\mathbf{w}^*$ is negative definite ($-98 - 1/16 < 0$). -/
theorem not_printed_real_spectral_gap_without_outlier_term_implies_posDef :
    let B : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ :=
      ![Matrix.of fun _ _ ↦ (1 : ℝ), Matrix.of fun _ _ ↦ (100 : ℝ)]
    let b : Fin 2 → ℝ := ![1, 1000]
    let D : Fin 1 → (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) :=
      fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    let w_star : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    let Γ₁ : Finset (Fin 2) := Finset.univ.filter fun i : Fin 2 ↦
      |w_star.ofLp ⬝ᵥ (B i *ᵥ w_star.ofLp) - b i| ≤ (1 : ℝ) - (1 / 2 : ℝ)
    let Γ₂ : Finset (Fin 2) := Finset.univ.filter fun i : Fin 2 ↦
      abs (|w_star.ofLp ⬝ᵥ (B i *ᵥ w_star.ofLp) - b i| - (1 : ℝ)) < (1 / 2 : ℝ)
    have hB : ∀ i, (B i).IsSymm := fun i ↦ by
      fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;> rfl
    (isHermitian_sum_restrictedSmoothHessBlock hB b w_star Γ₁).minEigenvalue ≥
      3 * ∑ i ∈ Γ₂, ‖restrictedSmoothHessBlock 2 B b w_star i‖ +
        3 * (1 / 4 : ℝ) * ((1 / 4 : ℝ) * ‖D 0 w_star‖ ^ (-(3 : ℝ) / 2)) + 1 ∧
      ∃ M : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1),
        M ∈ clarkeJacobian (restrictedObjGrad (1 : ℝ) (1 / 4 : ℝ) B b D) w_star ∧
        ⟪M w_star, w_star⟫_ℝ < 0 := by
  intro B b D w_star Γ₁ Γ₂ hB
  have hq0 : w_star.ofLp ⬝ᵥ (B 0 *ᵥ w_star.ofLp) = 1 := by
    simp [B, w_star, dotProduct, Matrix.mulVec]
  have hq1 : w_star.ofLp ⬝ᵥ (B 1 *ᵥ w_star.ofLp) = 100 := by
    simp [B, w_star, dotProduct, Matrix.mulVec]
  have hb0 : b 0 = 1 := rfl
  have hb1 : b 1 = 1000 := rfl
  have hmv00 : (B 0 *ᵥ w_star.ofLp) 0 = 1 := by
    simp [B, w_star, Matrix.mulVec, dotProduct]
  have hB000 : B 0 0 0 = 1 := rfl
  have hB100 : B 1 0 0 = 100 := rfl
  have hΓ₁_eq : Γ₁ = {0} := by
    ext i
    rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) i with rfl | rfl <;>
      simp only [Γ₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    · exact iff_of_true (by rw [hq0, hb0]; norm_num) (by decide)
    · exact iff_of_false (by rw [hq1, hb1]; norm_num) (by decide)
  have hΓ₂_eq : Γ₂ = ∅ := by
    ext i
    rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) i with rfl | rfl <;>
      simp only [Γ₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_lt]
    · rw [hq0, hb0]; norm_num
    · rw [hq1, hb1]; norm_num
  have hH₁_00 : (∑ i ∈ Γ₁, restrictedSmoothHessBlock 2 B b w_star i) 0 0 = 2 := by
    rw [hΓ₁_eq, Finset.sum_singleton, restrictedSmoothHessBlock_apply, hq0, hb0, hmv00, hB000]
    norm_num
  have hmin_ge : 2 ≤ (isHermitian_sum_restrictedSmoothHessBlock hB b w_star Γ₁).minEigenvalue := by
    rw [minEigenvalue_eq_entry_of_card_one rfl _ 0, hH₁_00]
  have hDw : ‖D 0 w_star‖ = 1 := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]
    simp [D, w_star]
  refine ⟨?_, ?_⟩
  · rw [hΓ₂_eq, Finset.sum_empty, hDw, Real.one_rpow]
    linarith
  · have hstrict_reg : HasStrictFDerivAt
        (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 4 : ℝ) • restrictedRegGrad D z)
        ((1 / 4 : ℝ) • restrictedRegHessOp D w_star) w_star := by
      have hw0 : ∀ r : Fin 1, D r w_star ≠ 0 := fun r ↦ by
        fin_cases r
        intro h0
        have := congr_fun (congrArg WithLp.ofLp h0) 0
        simp [D, w_star] at this
      have hreg_cd : ContDiffAt ℝ 2 (restrictedRegGrad D) w_star := by
        have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 1) | z 0 ≠ 0} :=
          isOpen_ne.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
        have hev : restrictedRegGrad D =ᶠ[𝓝 w_star]
            fun z : EuclideanSpace ℝ (Fin 1) ↦
              ((1 / 2 : ℝ) * (|z 0| ^ 2) ^ (-(3 : ℝ) / 4) * z 0) • w_star := by
          filter_upwards [hopen.mem_nhds (by simp [w_star] : w_star 0 ≠ 0)] with z hz
          ext r
          have hr0 : r = 0 := Subsingleton.elim r 0
          subst hr0
          simp only [restrictedRegGrad_def, Fin.sum_univ_one, PiLp.smul_apply, smul_eq_mul,
            D, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, w_star]
          have hnz : ‖z‖ = |z 0| := by
            rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]
            simp [Real.sqrt_sq_eq_abs]
          have hnp : 0 < |z 0| := abs_pos.2 hz
          have hpow : (|z 0| ^ 2) ^ (-(3 : ℝ) / 4) = (|z 0| ^ ((3 : ℝ) / 2))⁻¹ := by
            have hneg : |z 0| ^ (-((3 : ℝ) / 2)) = (|z 0| ^ ((3 : ℝ) / 2))⁻¹ :=
              Real.rpow_neg hnp.le ((3 : ℝ) / 2)
            rw [← Real.rpow_natCast |z 0|, ← Real.rpow_mul hnp.le,
              show (2 : ℕ) * (-(3 : ℝ) / 4) = -((3 : ℝ) / 2) by norm_num, hneg]
          rw [hnz, hpow]
          simp only [mul_one]
          ring
        have hsmooth : ContDiffAt ℝ 2
            (fun z : EuclideanSpace ℝ (Fin 1) ↦
              ((1 / 2 : ℝ) * (|z 0| ^ 2) ^ (-(3 : ℝ) / 4) * z 0) • w_star) w_star := by
          have hsq_pos : 0 < |w_star 0| ^ 2 := by simp [w_star]
          have hsq_cd : ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin 1) ↦ |z 0| ^ 2) := by
            have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ |z 0| ^ 2) =
                fun z ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) z) ^ 2 :=
              funext fun z ↦ sq_abs (z 0)
            rw [heq]
            exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.pow 2
          have hrp : ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ (-(3 : ℝ) / 4)) (|w_star 0| ^ 2) :=
            Real.contDiffAt_rpow_const (n := 2) (Or.inl hsq_pos.ne')
          have hcomp : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin 1) ↦
              (1 / 2 : ℝ) * (|z 0| ^ 2) ^ (-(3 : ℝ) / 4) * z 0) w_star :=
            (contDiffAt_const.mul (hrp.comp w_star ((hsq_cd.of_le le_top).contDiffAt))).mul
              ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.of_le le_top).contDiffAt
          exact hcomp.smul contDiffAt_const
        exact hsmooth.congr_of_eventuallyEq hev
      exact (hreg_cd.hasStrictFDerivAt (hasFDerivAt_restrictedRegGrad D hw0)
        (by decide)).const_smul (1 / 4 : ℝ)
    have hopen0 : IsOpen {z : EuclideanSpace ℝ (Fin 1) |
        |z.ofLp ⬝ᵥ (B 0 *ᵥ z.ofLp) - b 0| < 1} :=
      isOpen_lt (contDiff_quadForm_sub (B 0) (b 0)).continuous.abs continuous_const
    have hopen1 : IsOpen {z : EuclideanSpace ℝ (Fin 1) |
        z.ofLp ⬝ᵥ (B 1 *ᵥ z.ofLp) - b 1 < -1} :=
      isOpen_lt (contDiff_quadForm_sub (B 1) (b 1)).continuous continuous_const
    have hmem0 : w_star ∈ {z : EuclideanSpace ℝ (Fin 1) |
        |z.ofLp ⬝ᵥ (B 0 *ᵥ z.ofLp) - b 0| < 1} := by
      simp [B, b, w_star, dotProduct, Matrix.mulVec]
    have hmem1 : w_star ∈ {z : EuclideanSpace ℝ (Fin 1) |
        z.ofLp ⬝ᵥ (B 1 *ᵥ z.ofLp) - b 1 < -1} := by
      change w_star.ofLp ⬝ᵥ (B 1 *ᵥ w_star.ofLp) - b 1 < -1
      rw [hq1, hb1]
      norm_num
    have hloss_cd : ContDiffAt ℝ 2 (restrictedLossGrad (1 : ℝ) B b) w_star := by
      have hev : restrictedLossGrad (1 : ℝ) B b =ᶠ[𝓝 w_star]
          fun z : EuclideanSpace ℝ (Fin 1) ↦
            (2 / (2 : ℝ)) •
              ((z.ofLp ⬝ᵥ (B 0 *ᵥ z.ofLp) - b 0) • (euclideanCLMToMatrix 1 1).symm (B 0) z +
                (-1 : ℝ) • (euclideanCLMToMatrix 1 1).symm (B 1) z) := by
        filter_upwards [hopen0.mem_nhds hmem0, hopen1.mem_nhds hmem1] with z hz0 hz1
        have hz1_neg : z.ofLp ⬝ᵥ (B 1 *ᵥ z.ofLp) - b 1 < 0 := by linarith
        have hz1_abs : (1 : ℝ) < |z.ofLp ⬝ᵥ (B 1 *ᵥ z.ofLp) - b 1| := by
          rw [abs_of_neg hz1_neg]; linarith
        simp only [restrictedLossGrad_def, Fin.sum_univ_two,
          huberScoreDeriv_of_abs_le (le_of_lt hz0),
          huberScoreDeriv_of_lt_abs_of_neg zero_le_one hz1_abs hz1_neg, Nat.cast_ofNat]
      have hsm : ContDiff ℝ ⊤
          (fun z : EuclideanSpace ℝ (Fin 1) ↦
            (2 / (2 : ℝ)) •
              ((z.ofLp ⬝ᵥ (B 0 *ᵥ z.ofLp) - b 0) • (euclideanCLMToMatrix 1 1).symm (B 0) z +
                (-1 : ℝ) • (euclideanCLMToMatrix 1 1).symm (B 1) z)) :=
        (((contDiff_quadForm_sub (B 0) (b 0)).smul
          ((euclideanCLMToMatrix 1 1).symm (B 0)).contDiff).add
          (((euclideanCLMToMatrix 1 1).symm (B 1)).contDiff.const_smul _)).const_smul _
      exact ((hsm.of_le le_top).contDiffAt).congr_of_eventuallyEq hev
    have hobj_strict : HasStrictFDerivAt
        (restrictedObjGrad (1 : ℝ) (1 / 4 : ℝ) B b D)
        (fderiv ℝ (restrictedLossGrad (1 : ℝ) B b) w_star +
          (1 / 4 : ℝ) • restrictedRegHessOp D w_star) w_star :=
      (hloss_cd.hasStrictFDerivAt_fderiv (by decide)).add hstrict_reg
    refine ⟨fderiv ℝ (restrictedLossGrad (1 : ℝ) B b) w_star +
        (1 / 4 : ℝ) • restrictedRegHessOp D w_star,
      by rw [hobj_strict.clarkeJacobian_eq_singleton]; exact mem_singleton _, ?_⟩
    have hloss_fd : fderiv ℝ (restrictedLossGrad (1 : ℝ) B b) w_star =
        (euclideanCLMToMatrix 1 1).symm (restrictedSmoothHessBlock 2 B b w_star 0) +
          (euclideanCLMToMatrix 1 1).symm (restrictedOutlierHessBlock 2 1 B b w_star 1) := by
      have hfd_eq : fderiv ℝ (restrictedLossGrad (1 : ℝ) B b) w_star =
          fderiv ℝ (fun z ↦ restrictedLossGradAtom 1 B b 0 z + restrictedLossGradAtom 1 B b 1 z)
            w_star := by
        congr 1
        funext z
        simp [restrictedLossGrad_def, restrictedLossGradAtom_def, Fin.sum_univ_two, smul_add]
      rw [hfd_eq]
      have h0_mem : |w_star.ofLp ⬝ᵥ (B 0 *ᵥ w_star.ofLp) - b 0| < 1 := hmem0
      have h1_mem : (1 : ℝ) < |w_star.ofLp ⬝ᵥ (B 1 *ᵥ w_star.ofLp) - b 1| := by
        rw [hq1, hb1]
        norm_num
      have hdiff0 : DifferentiableAt ℝ (restrictedLossGradAtom 1 B b 0) w_star := by
        have hev0 : restrictedLossGradAtom 1 B b 0 =ᶠ[𝓝 w_star]
            fun z ↦ (2 / (2 : ℝ)) •
              ((z.ofLp ⬝ᵥ (B 0 *ᵥ z.ofLp) - b 0) •
                (euclideanCLMToMatrix 1 1).symm (B 0) z) := by
          filter_upwards [hopen0.mem_nhds hmem0] with z hz0
          simp only [restrictedLossGradAtom_def, huberScoreDeriv_of_abs_le (le_of_lt hz0),
            Nat.cast_ofNat]
        have hsm0 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 1) ↦ (2 / (2 : ℝ)) •
            ((z.ofLp ⬝ᵥ (B 0 *ᵥ z.ofLp) - b 0) •
              (euclideanCLMToMatrix 1 1).symm (B 0) z)) :=
          (((contDiff_quadForm_sub (B 0) (b 0)).smul
            ((euclideanCLMToMatrix 1 1).symm (B 0)).contDiff).const_smul _).of_le le_top
        exact (hsm0.differentiable one_ne_zero w_star).congr_of_eventuallyEq hev0
      have hdiff1 : DifferentiableAt ℝ (restrictedLossGradAtom 1 B b 1) w_star := by
        have hev1 : restrictedLossGradAtom 1 B b 1 =ᶠ[𝓝 w_star]
            fun z ↦ (2 / (2 : ℝ)) •
              ((-1 : ℝ) • (euclideanCLMToMatrix 1 1).symm (B 1) z) := by
          filter_upwards [hopen1.mem_nhds hmem1] with z hz1
          have hz1_neg : z.ofLp ⬝ᵥ (B 1 *ᵥ z.ofLp) - b 1 < 0 := by linarith
          have hz1_abs : (1 : ℝ) < |z.ofLp ⬝ᵥ (B 1 *ᵥ z.ofLp) - b 1| := by
            rw [abs_of_neg hz1_neg]; linarith
          simp only [restrictedLossGradAtom_def,
            huberScoreDeriv_of_lt_abs_of_neg zero_le_one hz1_abs hz1_neg, Nat.cast_ofNat]
        have hsm1 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 1) ↦ (2 / (2 : ℝ)) •
            ((-1 : ℝ) • (euclideanCLMToMatrix 1 1).symm (B 1) z)) :=
          ((((euclideanCLMToMatrix 1 1).symm (B 1)).contDiff.const_smul _).const_smul _).of_le
            le_top
        exact (hsm1.differentiable one_ne_zero w_star).congr_of_eventuallyEq hev1
      have hd0 : HasFDerivAt (restrictedLossGradAtom 1 B b 0)
          ((euclideanCLMToMatrix 1 1).symm (restrictedSmoothHessBlock 2 B b w_star 0)) w_star := by
        have hcj := (clarkeJacobian_restrictedLossGradAtom_subset zero_lt_one hB b 0 w_star
          (fderiv_mem_clarkeJacobian hdiff0)).2.1 h0_mem
        rw [← hcj]
        exact hdiff0.hasFDerivAt
      have hd1 : HasFDerivAt (restrictedLossGradAtom 1 B b 1)
          ((euclideanCLMToMatrix 1 1).symm (restrictedOutlierHessBlock 2 1 B b w_star 1))
          w_star := by
        have hcj := (clarkeJacobian_restrictedLossGradAtom_subset zero_lt_one hB b 1 w_star
          (fderiv_mem_clarkeJacobian hdiff1)).2.2 h1_mem
        rw [← hcj]
        exact hdiff1.hasFDerivAt
      exact (hd0.add hd1).fderiv
    have hsm0 : (restrictedSmoothHessBlock 2 B b w_star 0 *ᵥ w_star.ofLp) 0 = 2 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, restrictedSmoothHessBlock_apply,
        hb0, hB000]
      simp only [w_star]
      norm_num
    have hout1 : (restrictedOutlierHessBlock 2 1 B b w_star 1 *ᵥ w_star.ofLp) 0 = -100 := by
      rw [restrictedOutlierHessBlock_def,
        huberScoreDeriv_of_lt_abs_of_neg zero_le_one (by rw [hq1, hb1]; norm_num)
          (by rw [hq1, hb1]; norm_num)]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.smul_apply, smul_eq_mul,
        hB100, w_star]
      norm_num
    have hww : ⟪w_star, w_star⟫_ℝ = 1 := by
      simp only [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, w_star]
      norm_num
    have hw_norm1 : ‖w_star‖ = 1 := by
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]
      simp [w_star]
    have hreg_inner : ⟪restrictedRegHessOp D w_star w_star, w_star⟫_ℝ = -(1 / 4 : ℝ) := by
      have hop : restrictedRegHessOp D w_star w_star = (-(1 / 4 : ℝ)) • w_star := by
        simp only [restrictedRegHessOp_def, Fin.sum_univ_one, sub_apply, smul_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
          innerSL_apply_apply, D, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
          hw_norm1, Real.one_rpow, mul_one, hww, smul_smul, ← sub_smul]
        norm_num
      rw [hop, inner_smul_left, RCLike.conj_to_real, hww]
      norm_num
    have hl0 : ⟪(euclideanCLMToMatrix 1 1).symm (restrictedSmoothHessBlock 2 B b w_star 0) w_star,
        w_star⟫_ℝ = 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial]
      simp only [ofLp_euclideanCLMToMatrix_symm_apply, hsm0]
      simp [w_star]
    have hl1 :
        ⟪(euclideanCLMToMatrix 1 1).symm (restrictedOutlierHessBlock 2 1 B b w_star 1) w_star,
          w_star⟫_ℝ = -100 := by
      rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial]
      simp only [ofLp_euclideanCLMToMatrix_symm_apply, hout1]
      simp [w_star]
    rw [hloss_fd, add_apply, add_apply, smul_apply, inner_add_left, inner_add_left,
      inner_smul_left, RCLike.conj_to_real, hreg_inner, hl0, hl1]
    norm_num

end Section53Errata

/-! ### 2. Remark 5 (`\label{r5}`): Signal-Minus-Noise Decomposition & Neighborhood Persistence -/

section Remark5

/-- **Remark 5 (`\label{r5}`, `IP2025.tex`, lines 1613–1617)**: when
$b_i = \langle \mathbf{a}_i, \mathbf{x}^\diamond \rangle^2 + \varepsilon_i$, the true smooth
Hessian block at $\mathbf{x}^\diamond$ restricted to $\Gamma^\diamond =
\mathrm{signalSupport}\;\mathbf{x}^\diamond$ decomposes into the positive semidefinite signal
block minus the noise block:
$\mathbf{H}_i^{\mathrm{true}}(\mathbf{x}^\diamond) =
\frac{4}{n}\langle \mathbf{a}_i, \mathbf{x}^\diamond\rangle^2 \mathbf{a}_{i\Gamma^\diamond}
\mathbf{a}_{i\Gamma^\diamond}^\top - \frac{2}{n}\varepsilon_i \mathbf{a}_{i\Gamma^\diamond}
\mathbf{a}_{i\Gamma^\diamond}^\top$. -/
theorem realTrueHessianBlock_eq_signal_sub_noise {n p : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin p)) (ε : Fin n → ℝ)
    (x_true : EuclideanSpace ℝ (Fin p)) (i : Fin n) :
    let Γ := signalSupport x_true
    let B_real : Fin n → Matrix (Fin Γ.card) (Fin Γ.card) ℝ :=
      fun k ↦ realSuppQuadMat Γ (a k)
    let b : Fin n → ℝ := fun k ↦ ⟪a k, x_true⟫_ℝ ^ 2 + ε k
    restrictedSmoothHessBlock n B_real b (realRestrictSupp Γ x_true) i =
      ((4 / (n : ℝ)) * ⟪a i, x_true⟫_ℝ ^ 2) • B_real i -
        ((2 / (n : ℝ)) * ε i) • B_real i := by
  intro Γ B_real b
  have hx_ext : realExtendSupp Γ (realRestrictSupp Γ x_true) = x_true :=
    realExtendSupp_realRestrictSupp_of_support_subset (Finset.Subset.refl Γ)
  ext r c
  simp only [restrictedSmoothHessBlock_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, B_real, realSuppQuadMat_apply]
  have hmv : ∀ k : Fin Γ.card,
      (realSuppQuadMat Γ (a i) *ᵥ (realRestrictSupp Γ x_true).ofLp) k =
        a i ((suppEquiv Γ).symm k).1 * ⟪a i, x_true⟫_ℝ := fun k ↦ by
    simp only [Matrix.mulVec, dotProduct, realSuppQuadMat_apply]
    have hinner : ⟪a i, x_true⟫_ℝ =
        ∑ m : Fin Γ.card, a i ((suppEquiv Γ).symm m).1 * realRestrictSupp Γ x_true m := by
      rw [← hx_ext, PiLp.inner_apply]
      have hsp := (Finset.sum_sdiff (Finset.subset_univ Γ)
        (f := fun j : Fin p ↦ ⟪a i j, realExtendSupp Γ (realRestrictSupp Γ x_true) j⟫_ℝ)).symm.trans
        (add_comm _ _)
      have hout : ∑ j ∈ Finset.univ \ Γ,
          ⟪a i j, realExtendSupp Γ (realRestrictSupp Γ x_true) j⟫_ℝ = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hnot : j ∉ Γ := (Finset.mem_sdiff.1 hj).2
        simp [realExtendSupp_apply, hnot]
      rw [hsp, hout, add_zero, ← Finset.sum_coe_sort Γ]
      refine Fintype.sum_equiv (suppEquiv Γ) _ _ fun x ↦ ?_
      simp [realExtendSupp_apply, realRestrictSupp_apply, x.2, RCLike.inner_apply, mul_comm]
    rw [hinner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  have hquad : (realRestrictSupp Γ x_true).ofLp ⬝ᵥ
      (realSuppQuadMat Γ (a i) *ᵥ (realRestrictSupp Γ x_true).ofLp) =
      ⟪a i, x_true⟫_ℝ ^ 2 := by
    simp only [dotProduct]
    simp_rw [hmv]
    have hinner : ⟪a i, x_true⟫_ℝ =
        ∑ m : Fin Γ.card, a i ((suppEquiv Γ).symm m).1 * realRestrictSupp Γ x_true m := by
      rw [← hx_ext, PiLp.inner_apply]
      have hsp := (Finset.sum_sdiff (Finset.subset_univ Γ)
        (f := fun j : Fin p ↦ ⟪a i j, realExtendSupp Γ (realRestrictSupp Γ x_true) j⟫_ℝ)).symm.trans
        (add_comm _ _)
      have hout : ∑ j ∈ Finset.univ \ Γ,
          ⟪a i j, realExtendSupp Γ (realRestrictSupp Γ x_true) j⟫_ℝ = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hnot : j ∉ Γ := (Finset.mem_sdiff.1 hj).2
        simp [realExtendSupp_apply, hnot]
      rw [hsp, hout, add_zero, ← Finset.sum_coe_sort Γ]
      refine Fintype.sum_equiv (suppEquiv Γ) _ _ fun x ↦ ?_
      simp [realExtendSupp_apply, realRestrictSupp_apply, x.2, RCLike.inner_apply, mul_comm]
    rw [hinner, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [hmv r, hmv c, hquad]
  dsimp only [b]
  ring

/-- **Remark 5 (`\label{r5}`, `IP2025.tex`, lines 1618–1650)**: under the inlier quadratic
moment lower bound `IsInlierMomentLowerBound a (inlierIndices α ρ₀ ε) C₂` (`\label{cond-ai-c2}`),
setting $\epsilon_1 = (1 - \rho_0)\alpha$ aligns $\Gamma_1^{\alpha,\epsilon_1}$ with the
inlier set $\mathcal{I}_0^{\mathrm{in}}$, ensures that the repaired spectral-gap inequality
holds at $\mathbf{x}^\diamond$, and guarantees by continuity and positive regularization slack
$\lambda > 0$ that the spectral-gap coercivity condition persists throughout an open neighborhood
$B(\mathbf{w}^\diamond, r)$ around $\mathbf{w}^\diamond = \mathbf{x}^\diamond_{\Gamma^\diamond}$. -/
theorem remark5_spectral_gap_of_inlier_moment_bound {n p : ℕ}
    {α lam ρ₀ C₂ : ℝ} (_hα : 0 < α) (hlam : 0 < lam)
    (_hρ₀_pos : 0 < ρ₀) (_hρ₀_lt : ρ₀ < 1)
    (a : Fin n → EuclideanSpace ℝ (Fin p)) (ε : Fin n → ℝ)
    {x_true : EuclideanSpace ℝ (Fin p)} (hx_ne : x_true ≠ 0)
    (hC₂ : IsInlierMomentLowerBound a (inlierIndices α ρ₀ ε) C₂)
    (hslack :
      let Γ := signalSupport x_true
      let B_real : Fin n → Matrix (Fin Γ.card) (Fin Γ.card) ℝ :=
        fun i ↦ realSuppQuadMat Γ (a i)
      let w_true := realRestrictSupp Γ x_true
      let I₀ := inlierIndices α ρ₀ ε
      let Γ₂ := Finset.univ.filter fun i : Fin n ↦
        abs (|ε i| - α) < (1 - ρ₀) * α
      have hne1 : Nonempty (Fin Γ.card) :=
        Fin.pos_iff_nonempty.1 (Finset.card_pos.2 (signalSupport_nonempty_iff.2 hx_ne))
      4 * C₂ * ‖x_true‖ ^ 2 ≥
        ‖∑ i ∈ I₀, ((2 / (n : ℝ)) * ε i) • B_real i‖ +
          3 * ∑ i ∈ Γ₂, ‖restrictedSmoothHessBlock n B_real
            (fun k ↦ ⟪a k, x_true⟫_ℝ ^ 2 + ε k) w_true i‖ +
          ∑ i ∈ Finset.univ \ I₀, (2 * α / (n : ℝ)) * ‖B_real i‖ +
          3 * lam * ((1 / 4 : ℝ) *
            Finset.sup' Finset.univ
              (Finset.univ_nonempty_iff.2 hne1)
              (fun r : Fin Γ.card ↦ ‖realSuppBlockProj Γ r w_true‖ ^ (-(3 : ℝ) / 2)))) :
    let Γ := signalSupport x_true
    let B_real : Fin n → Matrix (Fin Γ.card) (Fin Γ.card) ℝ :=
      fun i ↦ realSuppQuadMat Γ (a i)
    let b : Fin n → ℝ := fun k ↦ ⟪a k, x_true⟫_ℝ ^ 2 + ε k
    let w_true := realRestrictSupp Γ x_true
    let ε₁ := (1 - ρ₀) * α
    let Γ₁ := Finset.univ.filter fun i : Fin n ↦
      |w_true.ofLp ⬝ᵥ (B_real i *ᵥ w_true.ofLp) - b i| ≤ α - ε₁
    let Γ₂ := Finset.univ.filter fun i : Fin n ↦
      abs (|w_true.ofLp ⬝ᵥ (B_real i *ᵥ w_true.ofLp) - b i| - α) < ε₁
    have hne : Nonempty (Fin Γ.card) :=
      Fin.pos_iff_nonempty.1 (Finset.card_pos.2 (signalSupport_nonempty_iff.2 hx_ne))
    (isHermitian_sum_restrictedSmoothHessBlock
      (fun i ↦ isSymm_realSuppQuadMat Γ (a i)) b w_true Γ₁).minEigenvalue ≥
      3 * ∑ i ∈ Γ₂, ‖restrictedSmoothHessBlock n B_real b w_true i‖ +
        ∑ i ∈ Finset.univ \ Γ₁, (2 * α / (n : ℝ)) * ‖B_real i‖ +
        3 * lam * ((1 / 4 : ℝ) *
          Finset.sup' Finset.univ
            (Finset.univ_nonempty_iff.2 hne)
            (fun r : Fin Γ.card ↦ ‖realSuppBlockProj Γ r w_true‖ ^ (-(3 : ℝ) / 2))) ∧
    ∃ r_nbhd > (0 : ℝ), ∀ w ∈ Metric.ball w_true r_nbhd,
      (∀ r : Fin Γ.card, realSuppBlockProj Γ r w ≠ 0) ∧
      (isHermitian_sum_restrictedSmoothHessBlock
        (fun i ↦ isSymm_realSuppQuadMat Γ (a i)) b w Γ₁).minEigenvalue ≥
        ∑ i ∈ Γ₂, ‖restrictedSmoothHessBlock n B_real b w i‖ +
          ∑ i ∈ Finset.univ \ Γ₁, (2 * α / (n : ℝ)) * ‖B_real i‖ +
          lam * ((1 / 4 : ℝ) *
            Finset.sup' Finset.univ
              (Finset.univ_nonempty_iff.2 hne)
              (fun r : Fin Γ.card ↦ ‖realSuppBlockProj Γ r w‖ ^ (-(3 : ℝ) / 2))) +
          lam * ((1 / 4 : ℝ) *
            Finset.sup' Finset.univ
              (Finset.univ_nonempty_iff.2 hne)
              (fun r : Fin Γ.card ↦ ‖realSuppBlockProj Γ r w_true‖ ^ (-(3 : ℝ) / 2))) := by
  intro Γ B_real b w_true ε₁ Γ₁ Γ₂ hne
  have hx_ext : realExtendSupp Γ w_true = x_true :=
    realExtendSupp_realRestrictSupp_of_support_subset (Finset.Subset.refl Γ)
  have hres_eq : ∀ i : Fin n,
      w_true.ofLp ⬝ᵥ (B_real i *ᵥ w_true.ofLp) - b i = -ε i := fun i ↦ by
    have hq : w_true.ofLp ⬝ᵥ (B_real i *ᵥ w_true.ofLp) = ⟪a i, x_true⟫_ℝ ^ 2 := by
      dsimp only [B_real]
      rw [quadForm_realSuppQuadMat_eq, hx_ext, Real.norm_eq_abs, sq_abs]
    rw [hq]
    dsimp only [b]
    ring
  have hΓ₁_eq : Γ₁ = inlierIndices α ρ₀ ε := by
    ext i
    simp only [Γ₁, Finset.mem_filter, Finset.mem_univ, true_and, hres_eq, abs_neg,
      mem_inlierIndices]
    have hα_sub : α - ε₁ = ρ₀ * α := by dsimp only [ε₁]; ring
    rw [hα_sub]
  have hΓ₂_eq : Γ₂ = Finset.univ.filter fun i : Fin n ↦ abs (|ε i| - α) < (1 - ρ₀) * α := by
    ext i
    simp only [Γ₂, Finset.mem_filter, Finset.mem_univ, true_and, hres_eq, abs_neg, ε₁]
  let S_sig : Matrix (Fin Γ.card) (Fin Γ.card) ℝ :=
    ∑ i ∈ inlierIndices α ρ₀ ε, ((4 / (n : ℝ)) * ⟪a i, x_true⟫_ℝ ^ 2) • B_real i
  let S_noi : Matrix (Fin Γ.card) (Fin Γ.card) ℝ :=
    ∑ i ∈ inlierIndices α ρ₀ ε, ((2 / (n : ℝ)) * ε i) • B_real i
  have hS_sig_herm : S_sig.IsHermitian := by
    ext r c
    simp only [S_sig, Matrix.conjTranspose_apply, star_trivial,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, B_real, realSuppQuadMat_apply]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hS_noi_herm : S_noi.IsHermitian := by
    ext r c
    simp only [S_noi, Matrix.conjTranspose_apply, star_trivial,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, B_real, realSuppQuadMat_apply]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hH₁_eq : ∑ i ∈ Γ₁, restrictedSmoothHessBlock n B_real b w_true i = S_sig - S_noi := by
    rw [hΓ₁_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact realTrueHessianBlock_eq_signal_sub_noise a ε x_true i
  have hsig_lb : 4 * C₂ * ‖x_true‖ ^ 2 ≤ hS_sig_herm.minEigenvalue := by
    have hnn_n : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hquad_lb : ∀ w : EuclideanSpace ℝ (Fin Γ.card),
        4 * C₂ * ‖x_true‖ ^ 2 * ‖w‖ ^ 2 ≤ w.ofLp ⬝ᵥ (S_sig *ᵥ w.ofLp) := fun w ↦ by
      have hm := hC₂.2 x_true (realExtendSupp Γ w)
      have hzero : ‖realExtendSupp Γ w‖ = ‖w‖ := by
        have hz : realExtendSupp Γ 0 = 0 := by
          ext j; simp [realExtendSupp_apply]
        simpa only [hz, sub_zero] using norm_realExtendSupp_sub Γ w 0
      rw [hzero] at hm
      have hterm : ∀ i ∈ inlierIndices α ρ₀ ε,
          w.ofLp ⬝ᵥ ((((4 / (n : ℝ)) * ⟪a i, x_true⟫_ℝ ^ 2) • B_real i) *ᵥ w.ofLp) =
            4 * ((1 / (n : ℝ)) * (⟪x_true, a i⟫_ℝ * ⟪a i, realExtendSupp Γ w⟫_ℝ) ^ 2) :=
        fun i _ ↦ by
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        have hq : w.ofLp ⬝ᵥ (B_real i *ᵥ w.ofLp) = ⟪a i, realExtendSupp Γ w⟫_ℝ ^ 2 := by
          simpa only [B_real, Real.norm_eq_abs, sq_abs] using
            quadForm_realSuppQuadMat_eq Γ (a i) w
        rw [hq, real_inner_comm x_true (a i)]
        ring
      have hsum_eq : w.ofLp ⬝ᵥ (S_sig *ᵥ w.ofLp) =
          4 * ((1 / (n : ℝ)) * ∑ i ∈ inlierIndices α ρ₀ ε,
            (⟪x_true, a i⟫_ℝ * ⟪a i, realExtendSupp Γ w⟫_ℝ) ^ 2) := by
        simp only [S_sig, Matrix.sum_mulVec, dotProduct_sum]
        rw [Finset.sum_congr rfl hterm]
        simp_rw [← Finset.mul_sum]
      rw [hsum_eq]
      linarith
    obtain ⟨i₀, hi₀⟩ := hS_sig_herm.isLeast_range_eigenvalues_minEigenvalue.1
    set w₀ : EuclideanSpace ℝ (Fin Γ.card) := hS_sig_herm.eigenvectorBasis i₀
    have hw₀_norm : ‖w₀‖ = 1 := hS_sig_herm.eigenvectorBasis.norm_eq_one i₀
    have hw₀_eig : S_sig *ᵥ w₀.ofLp = hS_sig_herm.minEigenvalue • w₀.ofLp := by
      simpa only [hi₀] using hS_sig_herm.mulVec_eigenvectorBasis i₀
    have h1 := hquad_lb w₀
    rw [hw₀_norm, one_pow, mul_one] at h1
    have h2 : w₀.ofLp ⬝ᵥ (S_sig *ᵥ w₀.ofLp) = hS_sig_herm.minEigenvalue := by
      rw [hw₀_eig, dotProduct_smul, smul_eq_mul]
      have hww : w₀.ofLp ⬝ᵥ w₀.ofLp = 1 := by
        have hsq : ‖w₀‖ ^ 2 = 1 := by rw [hw₀_norm, one_pow]
        rw [PiLp.norm_sq_eq_of_L2] at hsq
        simp only [Real.norm_eq_abs, sq_abs] at hsq
        simpa only [dotProduct, ← sq] using hsq
      rw [hww, mul_one]
    linarith
  have hmin_true :
      (isHermitian_sum_restrictedSmoothHessBlock
        (fun i ↦ isSymm_realSuppQuadMat Γ (a i)) b w_true Γ₁).minEigenvalue ≥
      hS_sig_herm.minEigenvalue - ‖S_noi‖ := by
    have hH₁_diff_herm : (S_sig - S_noi).IsHermitian := hS_sig_herm.sub hS_noi_herm
    have hmin_congr :
        (isHermitian_sum_restrictedSmoothHessBlock
          (fun i ↦ isSymm_realSuppQuadMat Γ (a i)) b w_true Γ₁).minEigenvalue =
        hH₁_diff_herm.minEigenvalue :=
      Matrix.IsHermitian.minEigenvalue_congr hH₁_eq _ hH₁_diff_herm
    have hdiff := hH₁_diff_herm.abs_minEigenvalue_sub_le_l2_opNorm hS_sig_herm
    rw [sub_sub_cancel_left, norm_neg] at hdiff
    rw [hmin_congr]
    linarith [(abs_le.1 hdiff).1]
  have hgap_at_true :
      (isHermitian_sum_restrictedSmoothHessBlock
        (fun i ↦ isSymm_realSuppQuadMat Γ (a i)) b w_true Γ₁).minEigenvalue ≥
      3 * ∑ i ∈ Γ₂, ‖restrictedSmoothHessBlock n B_real b w_true i‖ +
        ∑ i ∈ Finset.univ \ Γ₁, (2 * α / (n : ℝ)) * ‖B_real i‖ +
        3 * lam * ((1 / 4 : ℝ) *
          Finset.sup' Finset.univ
            (Finset.univ_nonempty_iff.2 hne)
            (fun r : Fin Γ.card ↦ ‖realSuppBlockProj Γ r w_true‖ ^ (-(3 : ℝ) / 2))) := by
    dsimp only [S_noi] at hmin_true
    rw [hΓ₁_eq] at hmin_true
    rw [hΓ₁_eq, hΓ₂_eq]
    dsimp only [b]
    dsimp only at hslack
    linarith [hslack, hsig_lb, hmin_true]
  refine ⟨hgap_at_true, ?_⟩
  let lhs : EuclideanSpace ℝ (Fin Γ.card) → ℝ := fun w ↦
    (isHermitian_sum_restrictedSmoothHessBlock
      (fun i ↦ isSymm_realSuppQuadMat Γ (a i)) b w Γ₁).minEigenvalue
  let rhs : EuclideanSpace ℝ (Fin Γ.card) → ℝ := fun w ↦
    ∑ i ∈ Γ₂, ‖restrictedSmoothHessBlock n B_real b w i‖ +
      ∑ i ∈ Finset.univ \ Γ₁, (2 * α / (n : ℝ)) * ‖B_real i‖ +
      lam * ((1 / 4 : ℝ) *
        Finset.sup' Finset.univ
          (Finset.univ_nonempty_iff.2 hne)
          (fun r : Fin Γ.card ↦ ‖realSuppBlockProj Γ r w‖ ^ (-(3 : ℝ) / 2)))
  have hlhs_cont : ContinuousAt lhs w_true := by
    refine Metric.continuousAt_iff.2 fun η hη ↦ ?_
    have hH_cont : Continuous (fun w : EuclideanSpace ℝ (Fin Γ.card) ↦
        ∑ i ∈ Γ₁, restrictedSmoothHessBlock n B_real b w i) := by
      induction Γ₁ using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert i T hi ih =>
        simp_rw [Finset.sum_insert hi]
        exact (continuous_restrictedSmoothHessBlock B_real b i).add ih
    obtain ⟨δ', hδ', hball'⟩ := Metric.continuousAt_iff.1 hH_cont.continuousAt η hη
    refine ⟨δ', hδ', fun w hw ↦ ?_⟩
    rw [Real.dist_eq]
    have habs := (isHermitian_sum_restrictedSmoothHessBlock
      (fun i ↦ isSymm_realSuppQuadMat Γ (a i)) b w Γ₁).abs_minEigenvalue_sub_le_l2_opNorm
      (isHermitian_sum_restrictedSmoothHessBlock
        (fun i ↦ isSymm_realSuppQuadMat Γ (a i)) b w_true Γ₁)
    exact habs.trans_lt (by simpa [dist_eq_norm] using hball' hw)
  have hw_true_ne : ∀ r : Fin Γ.card, realSuppBlockProj Γ r w_true ≠ 0 := by
    intro r h0
    have hj : ((suppEquiv Γ).symm r).1 ∈ Γ := ((suppEquiv Γ).symm r).2
    have hxj : x_true ((suppEquiv Γ).symm r).1 ≠ 0 := mem_signalSupport.1 hj
    have hcoord : realSuppBlockProj Γ r w_true 0 = x_true ((suppEquiv Γ).symm r).1 := rfl
    rw [h0] at hcoord
    exact hxj hcoord.symm
  have hrhs_cont : ContinuousAt rhs w_true := by
    have h1 : Continuous (fun w : EuclideanSpace ℝ (Fin Γ.card) ↦
        ∑ i ∈ Γ₂, ‖restrictedSmoothHessBlock n B_real b w i‖) := by
      induction Γ₂ using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert i T hi ih =>
        simp_rw [Finset.sum_insert hi]
        exact (continuous_restrictedSmoothHessBlock B_real b i).norm.add ih
    have hsup_cont : ContinuousAt (fun w : EuclideanSpace ℝ (Fin Γ.card) ↦
        Finset.sup' Finset.univ
          (Finset.univ_nonempty_iff.2 hne)
          (fun r : Fin Γ.card ↦ ‖realSuppBlockProj Γ r w‖ ^ (-(3 : ℝ) / 2))) w_true := by
      have hi : ∀ r : Fin Γ.card, ContinuousAt
          (fun w : EuclideanSpace ℝ (Fin Γ.card) ↦
            ‖realSuppBlockProj Γ r w‖ ^ (-(3 : ℝ) / 2)) w_true := fun r ↦
        ContinuousAt.comp (g := fun t : ℝ ↦ t ^ (-(3 : ℝ) / 2))
          (f := fun w : EuclideanSpace ℝ (Fin Γ.card) ↦ ‖realSuppBlockProj Γ r w‖) (x := w_true)
          (Real.continuousAt_rpow_const ‖realSuppBlockProj Γ r w_true‖ _
            (Or.inl (norm_ne_zero_iff.2 (hw_true_ne r))))
          (realSuppBlockProj Γ r).continuous.norm.continuousAt
      suffices hgen : ∀ (S : Finset (Fin Γ.card)) (hS : S.Nonempty),
          ContinuousAt (fun w : EuclideanSpace ℝ (Fin Γ.card) ↦
            S.sup' hS (fun r : Fin Γ.card ↦ ‖realSuppBlockProj Γ r w‖ ^ (-(3 : ℝ) / 2))) w_true from
        hgen Finset.univ (Finset.univ_nonempty_iff.2 hne)
      intro S hS
      induction S using Finset.induction_on with
      | empty => exact False.elim (Finset.not_nonempty_empty hS)
      | @insert a T ha ih =>
        by_cases hT : T.Nonempty
        · simp_rw [Finset.sup'_insert hT]
          exact (hi a).sup (ih hT)
        · rw [Finset.not_nonempty_iff_eq_empty] at hT
          subst hT
          simpa using hi a
    dsimp only [rhs]
    exact (h1.continuousAt.add continuousAt_const).add
      (continuousAt_const.mul (continuousAt_const.mul hsup_cont))
  have hev_ne : ∀ᶠ w in 𝓝 w_true, ∀ r : Fin Γ.card, realSuppBlockProj Γ r w ≠ 0 := by
    have hopen : IsOpen {w : EuclideanSpace ℝ (Fin Γ.card) |
        ∀ r : Fin Γ.card, realSuppBlockProj Γ r w ≠ 0} := by
      have heq : {w : EuclideanSpace ℝ (Fin Γ.card) |
          ∀ r : Fin Γ.card, realSuppBlockProj Γ r w ≠ 0} =
          ⋂ r : Fin Γ.card, {w : EuclideanSpace ℝ (Fin Γ.card) | realSuppBlockProj Γ r w ≠ 0} := by
        ext w; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun r ↦
        isOpen_ne.preimage (realSuppBlockProj Γ r).continuous
    exact hopen.mem_nhds hw_true_ne
  let M_true : ℝ := Finset.sup' Finset.univ (Finset.univ_nonempty_iff.2 hne)
    (fun r : Fin Γ.card ↦ ‖realSuppBlockProj Γ r w_true‖ ^ (-(3 : ℝ) / 2))
  have hM_true_pos : 0 < M_true := by
    obtain ⟨r₀⟩ := hne
    have hr₀_pos : 0 < ‖realSuppBlockProj Γ r₀ w_true‖ ^ (-(3 : ℝ) / 2) :=
      Real.rpow_pos_of_pos (norm_pos_iff.2 (hw_true_ne r₀)) _
    exact lt_of_lt_of_le hr₀_pos (Finset.le_sup' (f := fun r : Fin Γ.card ↦
      ‖realSuppBlockProj Γ r w_true‖ ^ (-(3 : ℝ) / 2)) (Finset.mem_univ r₀))
  have hslack_true_pos : 0 < lam * ((1 / 4 : ℝ) * M_true) := by positivity
  have hev_gap : ∀ᶠ w in 𝓝 w_true, rhs w + lam * ((1 / 4 : ℝ) * M_true) ≤ lhs w := by
    have ht : Tendsto (fun w ↦ lhs w - rhs w) (𝓝 w_true) (𝓝 (lhs w_true - rhs w_true)) :=
      hlhs_cont.sub hrhs_cont
    have hsum_nn : 0 ≤ ∑ i ∈ Γ₂, ‖restrictedSmoothHessBlock n B_real b w_true i‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hgt : lam * ((1 / 4 : ℝ) * M_true) < lhs w_true - rhs w_true := by
      dsimp only [lhs, rhs, M_true] at hslack_true_pos ⊢
      have hreg_eq : ∀ x : ℝ, 3 * lam * ((1 / 4 : ℝ) * x) =
          lam * ((1 / 4 : ℝ) * x) + 2 * (lam * ((1 / 4 : ℝ) * x)) := fun _ ↦ by ring
      rw [hreg_eq] at hgap_at_true
      linarith [hgap_at_true, hslack_true_pos, hsum_nn]
    exact (ht.eventually (lt_mem_nhds hgt)).mono fun _ h ↦ by linarith
  obtain ⟨r_nbhd, hr_pos, hball⟩ := Metric.mem_nhds_iff.1 (hev_ne.and hev_gap)
  refine ⟨r_nbhd, hr_pos, fun w hw ↦ ?_⟩
  obtain ⟨hw_ne, hgap_w⟩ := hball hw
  exact ⟨hw_ne, by dsimp only [lhs, rhs, M_true] at hgap_w; linarith⟩

end Remark5

/-! ### 3. Non-Vacuous Joint Intended-Domain Witness for R-Linear Convergence -/

section JointWitness

/-- **Joint intended-domain witness for Theorem 5.6 (`\label{conv-who}`)**:
on `n = 4, p = 2` with sparse signal $\mathbf{x}^* = (1, 0)^\top$, 3 inliers ($b_0 = b_1 = b_2 =
13/12$) and 1 gross outlier ($b_3 = 100$), $\alpha = 1$, $\lambda = 1/4$, $\delta = 1/16$,
$\gamma = 1/8$, and $\beta = 1/2$, all hypotheses of `mmSeq_linear_rate_real` hold jointly
(stationarity, non-degenerate support, repaired spectral-gap inequality, and R-linear convergence
of `mmSeq` to $\mathbf{x}^*$). -/
theorem exists_joint_witness_linear_rate :
    let a : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 0],
        WithLp.toLp 2 ![0, 1]]
    let b : Fin 4 → ℝ := ![13 / 12, 13 / 12, 13 / 12, 100]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    ∃ C > (0 : ℝ), ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ,
      ‖mmSeq (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 4)
        (by norm_num : (0 : ℝ) < 1 / 16) (by norm_num : (0 : ℝ) < 1 / 8)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
        a b x₀ k - x₀‖ ≤ C * q ^ k := by
  intro a b x₀
  have ha0 : a 0 = WithLp.toLp 2 ![1, 0] := rfl
  have ha1 : a 1 = WithLp.toLp 2 ![1, 0] := rfl
  have ha2 : a 2 = WithLp.toLp 2 ![1, 0] := rfl
  have ha3 : a 3 = WithLp.toLp 2 ![0, 1] := rfl
  have hb0 : b 0 = 13 / 12 := rfl
  have hb1 : b 1 = 13 / 12 := rfl
  have hb2 : b 2 = 13 / 12 := rfl
  have hb3 : b 3 = 100 := rfl
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    have := congr_fun (congrArg WithLp.ofLp h0) 0
    simp [x₀] at this
  have hΓ_eq : signalSupport x₀ = {0} := by
    ext j
    fin_cases j <;> simp [x₀]
  have hgrad_x₀ : huberPRGrad (1 : ℝ) a b x₀ = WithLp.toLp 2 ![-(1 / 16 : ℝ), 0] := by
    have h0_eval : huberScoreDeriv (1 : ℝ) (‖(1 : ℝ) * 1 + 0 * 0‖ ^ 2 - 13 / 12) =
        -(1 / 12 : ℝ) := by
      rw [huberScoreDeriv_of_abs_le (by norm_num)]
      norm_num
    ext j
    rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) j with rfl | rfl
    · simp only [huberPRGrad_def, Fin.sum_univ_four, PiLp.smul_apply, PiLp.add_apply,
        smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
        ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3, x₀, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.ofReal_real_eq_id, id_eq, h0_eval]
      norm_num
    · simp only [huberPRGrad_def, Fin.sum_univ_four, PiLp.smul_apply, PiLp.add_apply,
        smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
        ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3, x₀, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.ofReal_real_eq_id, id_eq]
      norm_num
  have hhalf_fix : ∀ μ : ℝ, 0 < μ → μ ≤ 1 → halfThresh μ (1 + μ / 4) = 1 := by
    intro μ hμ0 hμ1
    have h1_mem : (1 : ℝ) ∈ halfThreshSet μ (1 + μ / 4) := by
      rw [← isGlobalMin_scalar_halfReg_iff hμ0]
      intro u
      simp only [Real.norm_eq_abs, sq_abs, abs_one, Real.sqrt_one]
      set s : ℝ := Real.sqrt |u|
      have hs0 : 0 ≤ s := Real.sqrt_nonneg _
      have hs_sq : s ^ 2 = |u| := Real.sq_sqrt (abs_nonneg u)
      have hpoly : (s ^ 2 - (1 + μ / 4)) ^ 2 + μ * s - ((1 - (1 + μ / 4)) ^ 2 + μ * 1) =
          (s - 1) ^ 2 * (s ^ 2 + 2 * s + (1 - μ / 2)) := by ring
      have hquad : 0 ≤ s ^ 2 + 2 * s + (1 - μ / 2) := by nlinarith
      have hge1 : (s ^ 2 - (1 + μ / 4)) ^ 2 + μ * s ≤ (u - (1 + μ / 4)) ^ 2 + μ * s := by
        rcases le_total 0 u with hu | hu
        · rw [hs_sq, abs_of_nonneg hu]
        · rw [hs_sq, abs_of_nonpos hu]
          have hdiff : (u - (1 + μ / 4)) ^ 2 - (-u - (1 + μ / 4)) ^ 2 =
              -4 * (1 + μ / 4) * u := by ring
          nlinarith
      have hge2 : (1 - (1 + μ / 4)) ^ 2 + μ * 1 ≤ (s ^ 2 - (1 + μ / 4)) ^ 2 + μ * s := by
        linarith [mul_nonneg (sq_nonneg (s - 1)) hquad]
      linarith
    have hsel_mem : halfThresh μ (1 + μ / 4) ∈ halfThreshSet μ (1 + μ / 4) :=
      halfThresh_mem_halfThreshSet μ (1 + μ / 4)
    have hcut : halfThreshCutoff μ < ‖(1 + μ / 4 : ℝ)‖ := by
      rw [Real.norm_eq_abs, abs_of_pos (by linarith), halfThreshCutoff_def]
      have hμ_pow : μ ^ (2 / 3 : ℝ) ≤ 1 := Real.rpow_le_one hμ0.le hμ1 (by norm_num)
      have h54 : (54 : ℝ) ^ (1 / 3 : ℝ) < 4 := by
        rw [← Real.rpow_lt_rpow_iff (by positivity) (by norm_num) (by norm_num : (0 : ℝ) < 3),
          ← Real.rpow_mul (by norm_num)]
        norm_num
      nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 54) (1 / 3 : ℝ)]
    rw [halfThreshSet_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (lt_asymm hcut h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hcut.ne' h)), mem_singleton_iff]
      at h1_mem hsel_mem
    exact hsel_mem.trans h1_mem.symm
  have hstep_fix : ∀ τ ∈ Set.Icc (0 : ℝ) (1 / 8), 0 < τ →
      mmStep (1 : ℝ) (1 / 4 : ℝ) τ a b x₀ = x₀ := by
    intro τ hτ hτ0
    rw [mmStep_def, hgrad_x₀]
    ext j
    rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) j with rfl | rfl
    · simp only [halfThreshVec_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        x₀, Matrix.cons_val_zero, RCLike.ofReal_real_eq_id, id_eq]
      have harg : (1 : ℝ) - 2 * τ * -(1 / 16 : ℝ) = 1 + (2 * (1 / 4 : ℝ) * τ) / 4 := by ring
      rw [harg]
      exact hhalf_fix (2 * (1 / 4 : ℝ) * τ) (by positivity) (by linarith [hτ.2])
    · simp only [halfThreshVec_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, x₀,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.ofReal_real_eq_id, id_eq, mul_zero,
        sub_zero, halfThresh_def, norm_zero, ite_eq_right_iff]
      intro hlt
      linarith [halfThreshCutoff_pos (by positivity : 0 < 2 * (1 / 4 : ℝ) * τ)]
  have hmm_const : ∀ k : ℕ,
      mmSeq (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 4)
        (by norm_num : (0 : ℝ) < 1 / 16) (by norm_num : (0 : ℝ) < 1 / 8)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
        a b x₀ k = x₀ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [mmSeq_succ, ih]
      have hτ_mem := mmStepSize_mem_Icc (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 4)
        (by norm_num : (0 : ℝ) < 1 / 16) (by norm_num : (0 : ℝ) < 1 / 8)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) a b x₀ k
      have hτ0 : 0 < mmStepSize (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 4)
          (by norm_num : (0 : ℝ) < 1 / 16) (by norm_num : (0 : ℝ) < 1 / 8)
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) a b x₀ k :=
        lt_of_lt_of_le (by positivity) hτ_mem.1
      exact hstep_fix _ ⟨hτ0.le, hτ_mem.2⟩ hτ0
  have hx_lim : Tendsto
      (mmSeq (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 4)
        (by norm_num : (0 : ℝ) < 1 / 16) (by norm_num : (0 : ℝ) < 1 / 8)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) a b x₀)
      atTop (nhds x₀) :=
    tendsto_const_nhds.congr fun k ↦ (hmm_const k).symm
  refine mmSeq_linear_rate_real (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) a b x₀ x₀ hx_lim (Or.inr ?_)
  refine ⟨1 / 2, by norm_num, by norm_num, fun _ ↦ ?_⟩
  let Γ := signalSupport x₀
  let B_real : Fin 4 → Matrix (Fin Γ.card) (Fin Γ.card) ℝ :=
    fun i ↦ realSuppQuadMat Γ (a i)
  let w_star := realRestrictSupp Γ x₀
  let Γ₁ := Finset.univ.filter fun i : Fin 4 ↦
    |w_star.ofLp ⬝ᵥ (B_real i *ᵥ w_star.ofLp) - b i| ≤ (1 : ℝ) - (1 / 2 : ℝ)
  let Γ₂ := Finset.univ.filter fun i : Fin 4 ↦
    abs (|w_star.ofLp ⬝ᵥ (B_real i *ᵥ w_star.ofLp) - b i| - (1 : ℝ)) < (1 / 2 : ℝ)
  have hΓ_card : Γ.card = 1 := by simp [Γ, hΓ_eq]
  have _inst_ne : Nonempty (Fin Γ.card) := Fin.pos_iff_nonempty.1 (by omega)
  let r₀ : Fin Γ.card := ⟨0, by omega⟩
  have hidx0 : ((suppEquiv Γ).symm r₀).1 = 0 := by
    have hm : ((suppEquiv Γ).symm r₀).1 ∈ ({0} : Finset (Fin 2)) :=
      hΓ_eq ▸ ((suppEquiv Γ).symm r₀).2
    exact Finset.mem_singleton.1 hm
  have hB0 : ∀ i : Fin 3, B_real i.castSucc = Matrix.of fun _ _ ↦ (1 : ℝ) := by
    intro i
    ext r c
    have hr : r = r₀ := Fin.ext (by have := r.isLt; omega)
    have hc : c = r₀ := Fin.ext (by have := c.isLt; omega)
    subst hr hc
    fin_cases i <;> simp [B_real, realSuppQuadMat_apply, a, hidx0]
  have hB3 : B_real 3 = 0 := by
    ext r c
    have hr : r = r₀ := Fin.ext (by have := r.isLt; omega)
    have hc : c = r₀ := Fin.ext (by have := c.isLt; omega)
    subst hr hc
    simp [B_real, realSuppQuadMat_apply, a, hidx0]
  have hw0 : w_star r₀ = 1 := by
    simp [w_star, realRestrictSupp_apply, x₀, hidx0]
  have hq_012 : ∀ i : Fin 3, w_star.ofLp ⬝ᵥ (B_real i.castSucc *ᵥ w_star.ofLp) = 1 := by
    intro i
    have hi := hB0 i
    simp only [dotProduct, Matrix.mulVec, hi, Matrix.of_apply]
    obtain ⟨u, hu⟩ := Finset.card_eq_one.1
      (by simpa using hΓ_card : (Finset.univ : Finset (Fin Γ.card)).card = 1)
    have hu_eq : u = r₀ := Fin.ext (by have := u.isLt; omega)
    subst hu_eq
    rw [hu]
    simp [hw0]
  have hq0 : w_star.ofLp ⬝ᵥ (B_real 0 *ᵥ w_star.ofLp) = 1 := hq_012 0
  have hq1 : w_star.ofLp ⬝ᵥ (B_real 1 *ᵥ w_star.ofLp) = 1 := hq_012 1
  have hq2 : w_star.ofLp ⬝ᵥ (B_real 2 *ᵥ w_star.ofLp) = 1 := hq_012 2
  have hq3 : w_star.ofLp ⬝ᵥ (B_real 3 *ᵥ w_star.ofLp) = 0 := by simp [hB3]
  have hmv_012 : ∀ i : Fin 3, (B_real i.castSucc *ᵥ w_star.ofLp) r₀ = 1 := by
    intro i
    have hi := hB0 i
    simp only [Matrix.mulVec, dotProduct, hi, Matrix.of_apply]
    obtain ⟨u, hu⟩ := Finset.card_eq_one.1
      (by simpa using hΓ_card : (Finset.univ : Finset (Fin Γ.card)).card = 1)
    have hu_eq : u = r₀ := Fin.ext (by have := u.isLt; omega)
    subst hu_eq
    rw [hu]
    simp [hw0]
  have hB00_012 : ∀ i : Fin 3, B_real i.castSucc r₀ r₀ = 1 := fun i ↦ by
    rw [hB0 i]
    rfl
  have hΓ₁_eq : Γ₁ = {0, 1, 2} := by
    ext i
    rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) i with
        rfl | rfl | rfl | rfl <;>
      simp only [Γ₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
    · exact iff_of_true (by rw [hq0, hb0]; norm_num) (by decide)
    · exact iff_of_true (by rw [hq1, hb1]; norm_num) (by decide)
    · exact iff_of_true (by rw [hq2, hb2]; norm_num) (by decide)
    · exact iff_of_false (by rw [hq3, hb3]; norm_num) (by decide)
  have hΓ₂_eq : Γ₂ = ∅ := by
    ext i
    rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) i with
        rfl | rfl | rfl | rfl <;>
      simp only [Γ₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_lt]
    · rw [hq0, hb0]; norm_num
    · rw [hq1, hb1]; norm_num
    · rw [hq2, hb2]; norm_num
    · rw [hq3, hb3]; norm_num
  have hdiff_eq : Finset.univ \ Γ₁ = {3} := by
    rw [hΓ₁_eq]
    ext i; fin_cases i <;> simp
  have hH₁_00 : (∑ i ∈ Γ₁, restrictedSmoothHessBlock 4 B_real b w_star i) r₀ r₀ = 23 / 8 := by
    have hm0 : (B_real 0 *ᵥ w_star.ofLp) r₀ = 1 := hmv_012 0
    have hm1 : (B_real 1 *ᵥ w_star.ofLp) r₀ = 1 := hmv_012 1
    have hm2 : (B_real 2 *ᵥ w_star.ofLp) r₀ = 1 := hmv_012 2
    have hB00 : B_real 0 r₀ r₀ = 1 := hB00_012 0
    have hB10 : B_real 1 r₀ r₀ = 1 := hB00_012 1
    have hB20 : B_real 2 r₀ r₀ = 1 := hB00_012 2
    rw [hΓ₁_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Matrix.add_apply, Matrix.add_apply, restrictedSmoothHessBlock_apply,
      restrictedSmoothHessBlock_apply, restrictedSmoothHessBlock_apply,
      hq0, hq1, hq2, hb0, hb1, hb2, hm0, hm1, hm2, hB00, hB10, hB20]
    norm_num
  have hmin_ge : 23 / 8 ≤ (isHermitian_sum_restrictedSmoothHessBlock
      (fun i ↦ isSymm_realSuppQuadMat Γ (a i)) b w_star Γ₁).minEigenvalue := by
    rw [minEigenvalue_eq_entry_of_card_one hΓ_card _ r₀, hH₁_00]
  have hsup_eq : Finset.sup' Finset.univ
      (Finset.univ_nonempty_iff.2 _inst_ne)
      (fun r : Fin Γ.card ↦ ‖realSuppBlockProj Γ r w_star‖ ^ (-(3 : ℝ) / 2)) = 1 := by
    have hnorm : ‖realSuppBlockProj Γ r₀ w_star‖ = 1 := by
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]
      simp [realSuppBlockProj_apply, hw0]
    refine le_antisymm (Finset.sup'_le _ _ fun r _ ↦ ?_) ?_
    · have hr : r = r₀ := Fin.ext (by have := r.isLt; omega)
      subst hr
      rw [hnorm, Real.one_rpow]
    · calc (1 : ℝ) = ‖realSuppBlockProj Γ r₀ w_star‖ ^ (-(3 : ℝ) / 2) := by
            rw [hnorm, Real.one_rpow]
        _ ≤ _ := Finset.le_sup' (fun r : Fin Γ.card ↦
            ‖realSuppBlockProj Γ r w_star‖ ^ (-(3 : ℝ) / 2)) (Finset.mem_univ r₀)
  change (isHermitian_sum_restrictedSmoothHessBlock
      (fun i ↦ isSymm_realSuppQuadMat Γ (a i)) b w_star Γ₁).minEigenvalue ≥
    3 * ∑ i ∈ Γ₂, ‖restrictedSmoothHessBlock 4 B_real b w_star i‖ +
      ∑ i ∈ Finset.univ \ Γ₁, (2 * (1 : ℝ) / (4 : ℝ)) * ‖B_real i‖ +
      3 * (1 / 4 : ℝ) * ((1 / 4 : ℝ) *
        Finset.sup' Finset.univ (Finset.univ_nonempty_iff.2 _inst_ne)
          (fun r : Fin Γ.card ↦ ‖realSuppBlockProj Γ r w_star‖ ^ (-(3 : ℝ) / 2)))
  rw [hΓ₂_eq, Finset.sum_empty, hdiff_eq, Finset.sum_singleton, hB3, norm_zero, hsup_eq]
  linarith

end JointWitness

end Papers.arxiv_2505_23273
