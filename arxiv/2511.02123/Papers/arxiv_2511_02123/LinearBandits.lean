module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuheng Li, Quanquan Gu, "Variance-Aware
   Feel-Good Thompson Sampling for Contextual Bandits", arXiv:2511.02123 (v1),
   https://arxiv.org/abs/2511.02123. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2511_02123.DecouplingCoefficient

import PaperLib.Analysis.Matrix.LogDet
import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Linear Contextual Bandits, Elliptical Potential Lemma, and Generalized Decoupling Bound

Formalization of the linear reward function class $\mathcal{F}_d^{\mathrm{lin}}$ (Section 3.1),
the weighted elliptical potential lemma (Lemma A.1), and the logarithmic upper bound on the
generalized decoupling coefficient for linear contextual bandits (Proposition 5.2, proved in
Appendix A.1) from Xuheng Li and Quanquan Gu,
*Variance-Aware Feel-Good Thompson Sampling for Contextual Bandits* (`arXiv:2511.02123v1`).

## Main declarations

* `Papers.arxiv_2511_02123.linRewardFn`, `Papers.arxiv_2511_02123.linRewardClass`: linear
  reward functions $f_\theta(x, a) = \langle \theta, \phi(x, a) \rangle$ on
  `EuclideanSpace ℝ (Fin d)` and the linear reward class $\mathcal{F}_d^{\mathrm{lin}}$
  (Section 3.1).
* `Papers.arxiv_2511_02123.weightedCovMatrix`: weighted Gram/covariance matrix
  $\Sigma_t = \lambda I_d + \sum_{s < t} \beta_s \phi_s \phi_s^\top$ (Appendix A.1), with
  symmetry, positive definiteness, rank-one determinant recurrence, and trace upper bound.
* `Papers.arxiv_2511_02123.elliptical_potential_le_logdet`,
  `Papers.arxiv_2511_02123.elliptical_potential_le`: Lemma A.1, bounding
  $\sum_{t=1}^T \min\{\beta_t \|\phi_t\|_{\Sigma_{t-1}^{-1}}^2, 1\}$ by
  $2(\log\det(\Sigma_T) - \log\det(\Sigma_0)) \le 2 d \log(1 + \epsilon T / (d \lambda))$.
* `Papers.arxiv_2511_02123.genDecouplingCoeff_linRewardClass_le`,
  `genDecouplingCoeff_linRewardClass_le_centered`: Proposition 5.2, proving the exact bound
  $\dc_{\lambda, \epsilon, T}(\mathcal{F}_d^{\mathrm{lin}}) \le
  2 d \log(1 + \epsilon T / (d \lambda))$ for every parameter subset
  $\Theta \subseteq \overline{B}(0, 1)$ with unit-bounded features and `[0, 1]`-valued rewards,
  together with the centered unit-diameter specialization matching Appendix A.1.

## Source correspondence

* `camera_ready.tex`:
  * Section 3.1 (line 262): `linRewardFn`, `linRewardClass`.
  * Appendix A.1, Lemma A.1 (`\label{lemma:elliptical_potential}`, lines 551–556):
    `elliptical_potential_le_logdet`, `elliptical_potential_le`.
  * Section 5, Proposition 5.2 (`\label{prop:linear_GDC}`, lines 349–354) and Appendix A.1
    (lines 543–576): `genDecouplingCoeff_linRewardClass_le`,
    `genDecouplingCoeff_linRewardClass_le_centered`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_02123

open Matrix

section LinearClass

variable {𝒳 𝒜 : Type*} {d : ℕ}

/-- Linear reward function $f_\theta(z) = \langle \theta, \phi(z) \rangle$ induced by parameter
`θ : EuclideanSpace ℝ (Fin d)` and feature map `phi : 𝒳 × 𝒜 → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def linRewardFn (phi : 𝒳 × 𝒜 → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (z : 𝒳 × 𝒜) : ℝ :=
  @inner ℝ (EuclideanSpace ℝ (Fin d)) _ θ (phi z)

/-- Unfolding lemma for `linRewardFn`. -/
theorem linRewardFn_def (phi : 𝒳 × 𝒜 → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (z : 𝒳 × 𝒜) :
    linRewardFn phi θ z = @inner ℝ (EuclideanSpace ℝ (Fin d)) _ θ (phi z) := by
  rfl

/-- Linear reward function class
$\mathcal{F}_d^{\mathrm{lin}} = \{f_\theta : \theta \in \Theta\}$. -/
def linRewardClass (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (phi : 𝒳 × 𝒜 → EuclideanSpace ℝ (Fin d)) : Set (𝒳 × 𝒜 → ℝ) :=
  {f | ∃ θ ∈ Θ, f = linRewardFn phi θ}

/-- Membership characterization for `linRewardClass`. -/
@[simp, grind =]
theorem mem_linRewardClass_iff {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {phi : 𝒳 × 𝒜 → EuclideanSpace ℝ (Fin d)} {f : 𝒳 × 𝒜 → ℝ} :
    f ∈ linRewardClass Θ phi ↔ ∃ θ ∈ Θ, f = linRewardFn phi θ := by
  rfl

private theorem inner_euclideanSpace_eq_dotProduct (u v : EuclideanSpace ℝ (Fin d)) :
    @inner ℝ (EuclideanSpace ℝ (Fin d)) _ u v = (fun i ↦ u i) ⬝ᵥ (fun i ↦ v i) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp [dotProduct]

private theorem norm_sq_euclideanSpace_eq_dotProduct (u : EuclideanSpace ℝ (Fin d)) :
    ‖u‖ ^ 2 = (fun i ↦ u i) ⬝ᵥ (fun i ↦ u i) := by
  rw [← real_inner_self_eq_norm_sq, inner_euclideanSpace_eq_dotProduct]

end LinearClass

/-! ### Weighted Covariance Matrices and Elliptical Potential Lemma (Lemma A.1) -/

section EllipticalPotential

variable {d : ℕ}

/-- Weighted covariance / Gram matrix after `k` steps:
$\Sigma_k = \lambda I_d + \sum_{s : \mathrm{Fin}\ k} \beta_s \phi_s \phi_s^\top$. -/
def weightedCovMatrix (lam : ℝ) {T : ℕ} (beta : Fin T → ℝ)
    (phi : Fin T → EuclideanSpace ℝ (Fin d)) (k : ℕ) (hk : k ≤ T) :
    Matrix (Fin d) (Fin d) ℝ :=
  lam • (1 : Matrix (Fin d) (Fin d) ℝ) +
    ∑ s : Fin k, beta ⟨s.1, Nat.lt_of_lt_of_le s.2 hk⟩ •
      vecMulVec (fun i ↦ phi ⟨s.1, Nat.lt_of_lt_of_le s.2 hk⟩ i)
        (fun i ↦ phi ⟨s.1, Nat.lt_of_lt_of_le s.2 hk⟩ i)

/-- At `k = 0`, `weightedCovMatrix` equals `lam • 1`. -/
@[simp, grind =]
theorem weightedCovMatrix_zero (lam : ℝ) {T : ℕ} (beta : Fin T → ℝ)
    (phi : Fin T → EuclideanSpace ℝ (Fin d)) :
    weightedCovMatrix lam beta phi 0 (Nat.zero_le T) = lam • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  simp [weightedCovMatrix]

/-- Rank-one recurrence for `weightedCovMatrix`:
$\Sigma_{t+1} = \Sigma_t + \beta_t \phi_t \phi_t^\top$. -/
theorem weightedCovMatrix_succ (lam : ℝ) {T : ℕ} (beta : Fin T → ℝ)
    (phi : Fin T → EuclideanSpace ℝ (Fin d)) (t : Fin T) :
    weightedCovMatrix lam beta phi (t.1 + 1) t.2 =
      weightedCovMatrix lam beta phi t.1 t.2.le +
        beta t • vecMulVec (fun i ↦ phi t i) (fun i ↦ phi t i) := by
  simp only [weightedCovMatrix, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last,
    ← add_assoc]

/-- Each rank-one outer product `c • vecMulVec v v` is positive semidefinite when `0 ≤ c`. -/
theorem posSemidef_smul_vecMulVec_self {c : ℝ} (hc : 0 ≤ c) (v : Fin d → ℝ) :
    (c • vecMulVec v v).PosSemidef :=
  (posSemidef_vecMulVec_self_star v).smul hc

/-- `weightedCovMatrix` is positive definite whenever `0 < lam` and `∀ t, 0 ≤ beta t`. -/
theorem posDef_weightedCovMatrix {lam : ℝ} (hlam : 0 < lam) {T : ℕ} {beta : Fin T → ℝ}
    (hbeta : ∀ t, 0 ≤ beta t) (phi : Fin T → EuclideanSpace ℝ (Fin d)) (k : ℕ) (hk : k ≤ T) :
    (weightedCovMatrix lam beta phi k hk).PosDef := by
  have h1 : (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := Matrix.PosDef.one.smul hlam
  have h2 : (∑ s : Fin k, beta ⟨s.1, Nat.lt_of_lt_of_le s.2 hk⟩ •
      vecMulVec (fun i ↦ phi ⟨s.1, Nat.lt_of_lt_of_le s.2 hk⟩ i)
        (fun i ↦ phi ⟨s.1, Nat.lt_of_lt_of_le s.2 hk⟩ i)).PosSemidef := by
    induction k with
    | zero => simp [Matrix.PosSemidef.zero]
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      exact (ih (Nat.le_of_succ_le hk)).add
        (posSemidef_smul_vecMulVec_self (hbeta _) _)
  exact h1.add_posSemidef h2

/-- Quadratic form expansion of `weightedCovMatrix`:
`w ⬝ᵥ (Σ_k *ᵥ w) = lam * (w ⬝ᵥ w) + ∑ s < k, beta s * (w ⬝ᵥ φ_s) ^ 2`. -/
theorem dotProduct_weightedCovMatrix_mulVec (lam : ℝ) {T : ℕ} (beta : Fin T → ℝ)
    (phi : Fin T → EuclideanSpace ℝ (Fin d)) (k : ℕ) (hk : k ≤ T) (w : Fin d → ℝ) :
    w ⬝ᵥ (weightedCovMatrix lam beta phi k hk *ᵥ w) =
      lam * (w ⬝ᵥ w) +
        ∑ s : Fin k, beta ⟨s.1, Nat.lt_of_lt_of_le s.2 hk⟩ *
          (w ⬝ᵥ (fun i ↦ phi ⟨s.1, Nat.lt_of_lt_of_le s.2 hk⟩ i)) ^ 2 := by
  simp only [weightedCovMatrix, add_mulVec, smul_mulVec, sum_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_sum, one_mulVec, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hvec : vecMulVec (fun i ↦ phi ⟨s.1, Nat.lt_of_lt_of_le s.2 hk⟩ i)
      (fun i ↦ phi ⟨s.1, Nat.lt_of_lt_of_le s.2 hk⟩ i) *ᵥ w =
      ((fun i ↦ phi ⟨s.1, Nat.lt_of_lt_of_le s.2 hk⟩ i) ⬝ᵥ w) •
        (fun i ↦ phi ⟨s.1, Nat.lt_of_lt_of_le s.2 hk⟩ i) := by
    ext i
    simp only [vecMulVec, of_apply, mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hvec, dotProduct_smul, smul_eq_mul, dotProduct_comm]
  ring

private lemma posSemidef_dotProduct_mulVec_nonneg {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (v : Fin d → ℝ) :
    0 ≤ v ⬝ᵥ (M *ᵥ v) := by
  let v' : Fin d →₀ ℝ := Finsupp.equivFunOnFinite.symm v
  have hsum := hM.2 v'
  have heq : (v'.sum fun i xi ↦ v'.sum fun j xj ↦ star xi * M i j * xj) = v ⬝ᵥ (M *ᵥ v) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [dotProduct, mulVec, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hvi : v' i = v i := rfl
    have hvj : v' j = v j := rfl
    rw [hvi, hvj]
    ring
  rwa [heq] at hsum

private lemma posDef_dotProduct_mulVec_pos {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) {v : Fin d → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ (M *ᵥ v) := by
  let v' : Fin d →₀ ℝ := Finsupp.equivFunOnFinite.symm v
  have hv' : v' ≠ 0 := fun h ↦ hv (by ext i; exact DFunLike.congr_fun h i)
  have hsum := hM.2 hv'
  have heq : (v'.sum fun i xi ↦ v'.sum fun j xj ↦ star xi * M i j * xj) = v ⬝ᵥ (M *ᵥ v) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [dotProduct, mulVec, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hvi : v' i = v i := rfl
    have hvj : v' j = v j := rfl
    rw [hvi, hvj]
    ring
  rwa [heq] at hsum

/-- Cauchy–Schwarz inequality in the inner product induced by a real positive-definite matrix `M`:
`(u ⬝ᵥ (M *ᵥ x)) ^ 2 ≤ (u ⬝ᵥ (M *ᵥ u)) * (x ⬝ᵥ (M *ᵥ x))`. -/
theorem sq_dotProduct_mulVec_le_of_posDef {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef)
    (u x : Fin d → ℝ) :
    (u ⬝ᵥ (M *ᵥ x)) ^ 2 ≤ (u ⬝ᵥ (M *ᵥ u)) * (x ⬝ᵥ (M *ᵥ x)) := by
  have hsymm : M.IsSymm := hM.isHermitian
  have hsymm_dot : ∀ a b : Fin d → ℝ, a ⬝ᵥ (M *ᵥ b) = b ⬝ᵥ (M *ᵥ a) := by
    intro a b
    calc a ⬝ᵥ (M *ᵥ b) = (a ᵥ* M) ⬝ᵥ b := dotProduct_mulVec a M b
      _ = (Mᵀ *ᵥ a) ⬝ᵥ b := by rw [mulVec_transpose]
      _ = (M *ᵥ a) ⬝ᵥ b := by rw [hsymm.eq]
      _ = b ⬝ᵥ (M *ᵥ a) := dotProduct_comm _ _
  have hquad : ∀ r : ℝ,
      0 ≤ (u ⬝ᵥ (M *ᵥ u)) - 2 * r * (u ⬝ᵥ (M *ᵥ x)) + r ^ 2 * (x ⬝ᵥ (M *ᵥ x)) := by
    intro r
    have hnonneg : 0 ≤ (u - r • x) ⬝ᵥ (M *ᵥ (u - r • x)) :=
      posSemidef_dotProduct_mulVec_nonneg hM.posSemidef _
    have hexp : (u - r • x) ⬝ᵥ (M *ᵥ (u - r • x)) =
        (u ⬝ᵥ (M *ᵥ u)) - 2 * r * (u ⬝ᵥ (M *ᵥ x)) + r ^ 2 * (x ⬝ᵥ (M *ᵥ x)) := by
      simp only [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, sub_dotProduct,
        smul_dotProduct, smul_eq_mul, hsymm_dot x u]
      ring
    linarith
  by_cases hx0 : x = 0
  · subst hx0; simp
  · have hxpos : 0 < x ⬝ᵥ (M *ᵥ x) := posDef_dotProduct_mulVec_pos hM hx0
    have hinst := hquad ((u ⬝ᵥ (M *ᵥ x)) / (x ⬝ᵥ (M *ᵥ x)))
    have hclear : (x ⬝ᵥ (M *ᵥ x)) *
        ((u ⬝ᵥ (M *ᵥ u)) - 2 * ((u ⬝ᵥ (M *ᵥ x)) / (x ⬝ᵥ (M *ᵥ x))) * (u ⬝ᵥ (M *ᵥ x)) +
          ((u ⬝ᵥ (M *ᵥ x)) / (x ⬝ᵥ (M *ᵥ x))) ^ 2 * (x ⬝ᵥ (M *ᵥ x))) =
        (u ⬝ᵥ (M *ᵥ u)) * (x ⬝ᵥ (M *ᵥ x)) - (u ⬝ᵥ (M *ᵥ x)) ^ 2 := by
      field_simp [hxpos.ne']
      ring
    have hmul := mul_nonneg hxpos.le hinst
    linarith

/-- Weighted inner-product Cauchy–Schwarz with `M` and `M⁻¹`:
`(w ⬝ᵥ v) ^ 2 ≤ (w ⬝ᵥ (M *ᵥ w)) * (v ⬝ᵥ (M⁻¹ *ᵥ v))` for `M.PosDef`. -/
theorem sq_dotProduct_le_mul_inv_of_posDef {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef)
    (w v : Fin d → ℝ) :
    (w ⬝ᵥ v) ^ 2 ≤ (w ⬝ᵥ (M *ᵥ w)) * (v ⬝ᵥ (M⁻¹ *ᵥ v)) := by
  have hcs := sq_dotProduct_mulVec_le_of_posDef hM w (M⁻¹ *ᵥ v)
  have hmul_inv : M *ᵥ (M⁻¹ *ᵥ v) = v := by
    rw [mulVec_mulVec, mul_nonsing_inv M (IsUnit.mk0 M.det hM.det_pos.ne'), one_mulVec]
  rw [hmul_inv] at hcs
  have hsymm_inv : (M⁻¹ *ᵥ v) ⬝ᵥ v = v ⬝ᵥ (M⁻¹ *ᵥ v) := dotProduct_comm _ _
  rwa [hsymm_inv] at hcs

/-- Rank-one determinant recurrence for `weightedCovMatrix`:
`det Σ_{t+1} = det Σ_t * (1 + beta t * (φ_t ⬝ᵥ (Σ_t⁻¹ *ᵥ φ_t)))`. -/
theorem det_weightedCovMatrix_succ {lam : ℝ} (hlam : 0 < lam) {T : ℕ} {beta : Fin T → ℝ}
    (hbeta : ∀ t, 0 ≤ beta t) (phi : Fin T → EuclideanSpace ℝ (Fin d)) (t : Fin T) :
    (weightedCovMatrix lam beta phi (t.1 + 1) t.2).det =
      (weightedCovMatrix lam beta phi t.1 t.2.le).det *
        (1 + beta t * ((fun i ↦ phi t i) ⬝ᵥ
          ((weightedCovMatrix lam beta phi t.1 t.2.le)⁻¹ *ᵥ (fun i ↦ phi t i)))) := by
  rw [weightedCovMatrix_succ]
  have hpd := posDef_weightedCovMatrix hlam hbeta phi t.1 t.2.le
  have hsmul : beta t • vecMulVec (fun i ↦ phi t i) (fun i ↦ phi t i) =
      vecMulVec (fun i ↦ beta t * phi t i) (fun i ↦ phi t i) := by
    ext i j
    simp [vecMulVec, mul_assoc]
  rw [hsmul, det_add_vecMulVec hpd.isUnit]
  congr 1
  have hlin : (weightedCovMatrix lam beta phi t.1 t.2.le)⁻¹ *ᵥ (fun i ↦ beta t * phi t i) =
      beta t • ((weightedCovMatrix lam beta phi t.1 t.2.le)⁻¹ *ᵥ (fun i ↦ phi t i)) := by
    have heq : (fun i ↦ beta t * phi t i) = beta t • (fun i ↦ phi t i) := by
      ext i; simp
    rw [heq, mulVec_smul]
  rw [hlin, dotProduct_smul, smul_eq_mul]

/-- Elementary inequality `min u 1 ≤ 2 * Real.log (1 + u)` for `0 ≤ u`. -/
private lemma min_one_le_two_mul_log_one_add {u : ℝ} (hu : 0 ≤ u) :
    min u 1 ≤ 2 * Real.log (1 + u) := by
  have hlog_ge : ∀ x : ℝ, 0 ≤ x → x / (1 + x) ≤ Real.log (1 + x) := by
    intro x hx
    have h1x : 0 < 1 + x := by linarith
    have hinv : Real.log ((1 + x)⁻¹) ≤ (1 + x)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1x)
    rw [Real.log_inv] at hinv
    have hdiff : 1 - (1 + x)⁻¹ = x / (1 + x) := by
      field_simp [h1x.ne']
      ring
    linarith
  by_cases hu1 : u ≤ 1
  · rw [min_eq_left hu1]
    have hlog := hlog_ge u hu
    have hdiv : u / 2 ≤ u / (1 + u) :=
      div_le_div_of_nonneg_left hu (by linarith) (by linarith)
    linarith
  · push Not at hu1
    rw [min_eq_right hu1.le]
    have hlog1 := hlog_ge 1 zero_le_one
    have hmono : Real.log 2 ≤ Real.log (1 + u) := Real.log_le_log (by norm_num) (by linarith)
    linarith

/-- **Elliptical potential log-determinant bound**:
for any `lam > 0` and `0 ≤ beta t`,
$\sum_{t=1}^T \min\{\beta_t \|\phi_t\|_{\Sigma_{t-1}^{-1}}^2, 1\} \le
2(\log\det(\Sigma_T) - \log\det(\Sigma_0))$. -/
theorem elliptical_potential_le_logdet {lam : ℝ} (hlam : 0 < lam) {T : ℕ} {beta : Fin T → ℝ}
    (hbeta : ∀ t, 0 ≤ beta t) (phi : Fin T → EuclideanSpace ℝ (Fin d)) :
    ∑ t : Fin T, min (beta t * ((fun i ↦ phi t i) ⬝ᵥ
      ((weightedCovMatrix lam beta phi t.1 t.2.le)⁻¹ *ᵥ (fun i ↦ phi t i)))) 1 ≤
      2 * (Real.log (weightedCovMatrix lam beta phi T le_rfl).det -
        Real.log (weightedCovMatrix lam beta phi 0 (Nat.zero_le T)).det) := by
  have hterm : ∀ t : Fin T,
      min (beta t * ((fun i ↦ phi t i) ⬝ᵥ
        ((weightedCovMatrix lam beta phi t.1 t.2.le)⁻¹ *ᵥ (fun i ↦ phi t i)))) 1 ≤
        2 * (Real.log (weightedCovMatrix lam beta phi (t.1 + 1) t.2).det -
          Real.log (weightedCovMatrix lam beta phi t.1 t.2.le).det) := by
    intro t
    have hpd := posDef_weightedCovMatrix hlam hbeta phi t.1 t.2.le
    set u := beta t * ((fun i ↦ phi t i) ⬝ᵥ
      ((weightedCovMatrix lam beta phi t.1 t.2.le)⁻¹ *ᵥ (fun i ↦ phi t i)))
    have hu : 0 ≤ u :=
      mul_nonneg (hbeta t) (posSemidef_dotProduct_mulVec_nonneg hpd.inv.posSemidef _)
    have hdet_eq := det_weightedCovMatrix_succ hlam hbeta phi t
    have hdet_pos : 0 < (weightedCovMatrix lam beta phi t.1 t.2.le).det := hpd.det_pos
    have hu1_pos : 0 < 1 + u := by linarith
    have hlog_eq : Real.log (weightedCovMatrix lam beta phi (t.1 + 1) t.2).det -
        Real.log (weightedCovMatrix lam beta phi t.1 t.2.le).det = Real.log (1 + u) := by
      rw [hdet_eq, Real.log_mul hdet_pos.ne' hu1_pos.ne']
      ring
    rw [hlog_eq]
    exact min_one_le_two_mul_log_one_add hu
  have htele : ∀ k : ℕ, (hk : k ≤ T) →
      ∑ t : Fin k, (Real.log (weightedCovMatrix lam beta phi (t.1 + 1)
          (Nat.lt_of_lt_of_le t.2 hk)).det -
        Real.log (weightedCovMatrix lam beta phi t.1
          (Nat.le_of_lt (Nat.lt_of_lt_of_le t.2 hk))).det) =
      Real.log (weightedCovMatrix lam beta phi k hk).det -
        Real.log (weightedCovMatrix lam beta phi 0 (Nat.zero_le T)).det := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hk)]
      ring
  calc ∑ t : Fin T, min (beta t * ((fun i ↦ phi t i) ⬝ᵥ
        ((weightedCovMatrix lam beta phi t.1 t.2.le)⁻¹ *ᵥ (fun i ↦ phi t i)))) 1
      ≤ ∑ t : Fin T, 2 * (Real.log (weightedCovMatrix lam beta phi (t.1 + 1) t.2).det -
          Real.log (weightedCovMatrix lam beta phi t.1 t.2.le).det) :=
        Finset.sum_le_sum fun t _ ↦ hterm t
    _ = 2 * ∑ t : Fin T, (Real.log (weightedCovMatrix lam beta phi (t.1 + 1) t.2).det -
          Real.log (weightedCovMatrix lam beta phi t.1 t.2.le).det) := by
        rw [← Finset.mul_sum]
    _ = 2 * (Real.log (weightedCovMatrix lam beta phi T le_rfl).det -
          Real.log (weightedCovMatrix lam beta phi 0 (Nat.zero_le T)).det) := by
        rw [htele T le_rfl]

private theorem sum_log_one_add_elliptical_eq_logdet {lam : ℝ} (hlam : 0 < lam) {T : ℕ}
    {beta : Fin T → ℝ} (hbeta : ∀ t, 0 ≤ beta t) (phi : Fin T → EuclideanSpace ℝ (Fin d)) :
    ∑ t : Fin T, Real.log (1 + beta t * ((fun i ↦ phi t i) ⬝ᵥ
      ((weightedCovMatrix lam beta phi t.1 t.2.le)⁻¹ *ᵥ (fun i ↦ phi t i)))) =
      Real.log (weightedCovMatrix lam beta phi T le_rfl).det -
        Real.log (weightedCovMatrix lam beta phi 0 (Nat.zero_le T)).det := by
  have hterm : ∀ t : Fin T,
      Real.log (1 + beta t * ((fun i ↦ phi t i) ⬝ᵥ
        ((weightedCovMatrix lam beta phi t.1 t.2.le)⁻¹ *ᵥ (fun i ↦ phi t i)))) =
        Real.log (weightedCovMatrix lam beta phi (t.1 + 1) t.2).det -
          Real.log (weightedCovMatrix lam beta phi t.1 t.2.le).det := by
    intro t
    have hpd := posDef_weightedCovMatrix hlam hbeta phi t.1 t.2.le
    set u := beta t * ((fun i ↦ phi t i) ⬝ᵥ
      ((weightedCovMatrix lam beta phi t.1 t.2.le)⁻¹ *ᵥ (fun i ↦ phi t i)))
    have hu : 0 ≤ u :=
      mul_nonneg (hbeta t) (posSemidef_dotProduct_mulVec_nonneg hpd.inv.posSemidef _)
    have hdet_eq := det_weightedCovMatrix_succ hlam hbeta phi t
    have hdet_pos : 0 < (weightedCovMatrix lam beta phi t.1 t.2.le).det := hpd.det_pos
    have hu1_pos : 0 < 1 + u := by linarith
    rw [hdet_eq, Real.log_mul hdet_pos.ne' hu1_pos.ne']
    ring
  have htele : ∀ k : ℕ, (hk : k ≤ T) →
      ∑ t : Fin k, (Real.log (weightedCovMatrix lam beta phi (t.1 + 1)
          (Nat.lt_of_lt_of_le t.2 hk)).det -
        Real.log (weightedCovMatrix lam beta phi t.1
          (Nat.le_of_lt (Nat.lt_of_lt_of_le t.2 hk))).det) =
      Real.log (weightedCovMatrix lam beta phi k hk).det -
        Real.log (weightedCovMatrix lam beta phi 0 (Nat.zero_le T)).det := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hk)]
      ring
  calc ∑ t : Fin T, Real.log (1 + beta t * ((fun i ↦ phi t i) ⬝ᵥ
        ((weightedCovMatrix lam beta phi t.1 t.2.le)⁻¹ *ᵥ (fun i ↦ phi t i))))
      = ∑ t : Fin T, (Real.log (weightedCovMatrix lam beta phi (t.1 + 1) t.2).det -
          Real.log (weightedCovMatrix lam beta phi t.1 t.2.le).det) :=
        Finset.sum_congr rfl fun t _ ↦ hterm t
    _ = Real.log (weightedCovMatrix lam beta phi T le_rfl).det -
          Real.log (weightedCovMatrix lam beta phi 0 (Nat.zero_le T)).det := htele T le_rfl

private theorem logdet_weightedCovMatrix_sub_le {lam eps : ℝ} (hlam : 0 < lam) (heps : 0 < eps)
    {T : ℕ} {beta : Fin T → ℝ} (hbeta_nonneg : ∀ t, 0 ≤ beta t) (hbeta_le : ∀ t, beta t ≤ eps)
    {phi : Fin T → EuclideanSpace ℝ (Fin d)} (hphi : ∀ t, ‖phi t‖ ≤ 1) :
    Real.log (weightedCovMatrix lam beta phi T le_rfl).det -
      Real.log (weightedCovMatrix lam beta phi 0 (Nat.zero_le T)).det ≤
      (d : ℝ) * Real.log (1 + eps * (T : ℝ) / ((d : ℝ) * lam)) := by
  by_cases hd : d = 0
  · subst hd
    simp [weightedCovMatrix]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have htr : (weightedCovMatrix lam beta phi T le_rfl).trace ≤ (d : ℝ) * lam + eps * (T : ℝ) := by
    simp only [weightedCovMatrix, trace_add, trace_smul, trace_one, Fintype.card_fin,
      smul_eq_mul, trace_sum]
    have hsum_le : ∑ s : Fin T, beta ⟨s.1, s.2⟩ *
        (vecMulVec (fun i ↦ phi ⟨s.1, s.2⟩ i) (fun i ↦ phi ⟨s.1, s.2⟩ i)).trace ≤
        eps * (T : ℝ) := by
      calc ∑ s : Fin T, beta ⟨s.1, s.2⟩ *
            (vecMulVec (fun i ↦ phi ⟨s.1, s.2⟩ i) (fun i ↦ phi ⟨s.1, s.2⟩ i)).trace
          ≤ ∑ _s : Fin T, eps := by
            refine Finset.sum_le_sum fun s _ ↦ ?_
            have htr_v : (vecMulVec (fun i ↦ phi ⟨s.1, s.2⟩ i)
                (fun i ↦ phi ⟨s.1, s.2⟩ i)).trace = ‖phi ⟨s.1, s.2⟩‖ ^ 2 := by
              rw [trace_vecMulVec, norm_sq_euclideanSpace_eq_dotProduct]
            rw [htr_v]
            have hnsq : ‖phi ⟨s.1, s.2⟩‖ ^ 2 ≤ 1 := by
              nlinarith [norm_nonneg (phi ⟨s.1, s.2⟩), hphi ⟨s.1, s.2⟩]
            nlinarith [hbeta_nonneg ⟨s.1, s.2⟩, hbeta_le ⟨s.1, s.2⟩]
        _ = eps * (T : ℝ) := by simp [mul_comm]
    linarith
  set c := lam + eps * (T : ℝ) / (d : ℝ)
  have hc_pos : 0 < c := by positivity
  have hpdT := posDef_weightedCovMatrix hlam hbeta_nonneg phi T le_rfl
  have hpdC : (c⁻¹ • weightedCovMatrix lam beta phi T le_rfl).PosDef :=
    hpdT.smul (inv_pos.mpr hc_pos)
  have hlog_det_C := Matrix.log_det_le_trace_sub_card hpdC
  simp only [Fintype.card_fin, trace_smul, smul_eq_mul] at hlog_det_C
  have htr_C : c⁻¹ * (weightedCovMatrix lam beta phi T le_rfl).trace ≤ (d : ℝ) := by
    rw [inv_mul_le_iff₀ hc_pos]
    have hcd : c * (d : ℝ) = (d : ℝ) * lam + eps * (T : ℝ) := by
      simp only [c]
      field_simp [hd_pos.ne']
    linarith
  have hdetC : (c⁻¹ • weightedCovMatrix lam beta phi T le_rfl).det =
      (c⁻¹) ^ d * (weightedCovMatrix lam beta phi T le_rfl).det := by
    rw [det_smul, Fintype.card_fin]
  rw [hdetC, Real.log_mul (pow_ne_zero d (inv_ne_zero hc_pos.ne')) hpdT.det_pos.ne',
    Real.log_pow, Real.log_inv] at hlog_det_C
  have hlog0 : Real.log (weightedCovMatrix lam beta phi 0 (Nat.zero_le T)).det =
      (d : ℝ) * Real.log lam := by
    rw [weightedCovMatrix_zero, det_smul, det_one, mul_one, Fintype.card_fin, Real.log_pow]
  have hc_div : c / lam = 1 + eps * (T : ℝ) / ((d : ℝ) * lam) := by
    simp only [c]
    field_simp [hd_pos.ne', hlam.ne']
  rw [hlog0, ← hc_div, Real.log_div hc_pos.ne' hlam.ne']
  linarith

/-- **Weighted elliptical potential inequality**:
for `lam > 0`, `eps > 0`, `0 ≤ beta t ≤ eps`, and `‖phi t‖ ≤ 1`,
$\sum_{t=1}^T \min\{\beta_t \|\phi_t\|_{\Sigma_{t-1}^{-1}}^2, 1\} \le
2 d \log(1 + \epsilon T / (d \lambda))$. -/
theorem elliptical_potential_le {lam eps : ℝ} (hlam : 0 < lam) (heps : 0 < eps) {T : ℕ}
    {beta : Fin T → ℝ} (hbeta_nonneg : ∀ t, 0 ≤ beta t) (hbeta_le : ∀ t, beta t ≤ eps)
    {phi : Fin T → EuclideanSpace ℝ (Fin d)} (hphi : ∀ t, ‖phi t‖ ≤ 1) :
    ∑ t : Fin T, min (beta t * ((fun i ↦ phi t i) ⬝ᵥ
      ((weightedCovMatrix lam beta phi t.1 t.2.le)⁻¹ *ᵥ (fun i ↦ phi t i)))) 1 ≤
      2 * (d : ℝ) * Real.log (1 + eps * (T : ℝ) / ((d : ℝ) * lam)) := by
  have h1 := elliptical_potential_le_logdet hlam hbeta_nonneg phi
  have h2 := logdet_weightedCovMatrix_sub_le hlam heps hbeta_nonneg hbeta_le hphi
  linarith

end EllipticalPotential

/-! ### Proposition 5.2: Generalized Decoupling Coefficient of Linear Reward Classes -/

section PropLinearGDC

variable {𝒳 𝒜 : Type*} {d : ℕ}

private lemma min_one_sqrt_le_add_log_one_add {Q u γ : ℝ}
    (hQ : 0 ≤ Q) (hu : 0 ≤ u) (hγ : 0 < γ) :
    min 1 (Real.sqrt (Q * u)) ≤ γ * Q + (1 + 1 / (4 * γ)) * Real.log (1 + u) := by
  have h1u : 0 < 1 + u := by linarith
  have hlog_ge : u / (1 + u) ≤ Real.log (1 + u) := by
    have hinv : Real.log ((1 + u)⁻¹) ≤ (1 + u)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
    rw [Real.log_inv] at hinv
    have hdiff : 1 - (1 + u)⁻¹ = u / (1 + u) := by
      field_simp [h1u.ne']
      ring
    linarith
  have hfac_pos : 0 < 1 + 1 / (4 * γ) := by positivity
  have hrat_le : (4 * γ + 1) * u / (4 * γ * (1 + u)) ≤
      (1 + 1 / (4 * γ)) * Real.log (1 + u) := by
    have heq : (4 * γ + 1) * u / (4 * γ * (1 + u)) = (1 + 1 / (4 * γ)) * (u / (1 + u)) := by
      field_simp [hγ.ne', h1u.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_left hlog_ge hfac_pos.le
  by_cases hu_le : u ≤ 4 * γ
  · have hdiv_ge : u / (4 * γ) ≤ (4 * γ + 1) * u / (4 * γ * (1 + u)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hu hγ.le]
    have hamgm : Real.sqrt (Q * u) ≤ γ * Q + u / (4 * γ) := by
      set a := Real.sqrt (γ * Q)
      set b := Real.sqrt (u / (4 * γ))
      have ha2 : a ^ 2 = γ * Q := Real.sq_sqrt (by positivity)
      have hb2 : b ^ 2 = u / (4 * γ) := Real.sq_sqrt (by positivity)
      have hab : 2 * (a * b) = Real.sqrt (Q * u) := by
        rw [← Real.sqrt_mul (by positivity)]
        have hsimp : (γ * Q) * (u / (4 * γ)) = Q * u / 4 := by
          field_simp [hγ.ne']
        rw [hsimp, Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq zero_le_two]
        ring
      nlinarith [sq_nonneg (a - b)]
    exact (min_le_right _ _).trans (by linarith)
  · push Not at hu_le
    have hone_le : 1 ≤ (4 * γ + 1) * u / (4 * γ * (1 + u)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hγQ : 0 ≤ γ * Q := mul_nonneg hγ.le hQ
    exact (min_le_left _ _).trans (by linarith)

private lemma le_two_mul_log_one_add_of_le_two {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    x ≤ 2 * Real.log (1 + x) := by
  have h1x : 0 < 1 + x := by linarith
  by_cases hx1 : x ≤ 1
  · have hinv : Real.log ((1 + x)⁻¹) ≤ (1 + x)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1x)
    rw [Real.log_inv] at hinv
    have hdiff : 1 - (1 + x)⁻¹ = x / (1 + x) := by
      field_simp [h1x.ne']
      ring
    have hdiv : x / 2 ≤ x / (1 + x) :=
      div_le_div_of_nonneg_left hx0 h1x (by linarith)
    linarith
  · push Not at hx1
    have htwo_lt_log9 : 2 < 2 * Real.log 3 := by
      have hexp : (5 / 6 : ℝ) < Real.exp (-1 / 6) := by
        linarith [Real.add_one_lt_exp (by norm_num : (-1 / 6 : ℝ) ≠ 0)]
      have hpow : (5 / 6 : ℝ) ^ 12 < Real.exp (-1 / 6) ^ 12 :=
        pow_lt_pow_left₀ hexp (by norm_num) (by norm_num)
      have hexp_pow : Real.exp (-1 / 6) ^ 12 = Real.exp (-2) := by
        rw [← Real.exp_nat_mul]
        norm_num
      have h19 : (1 / 9 : ℝ) < Real.exp (-2) :=
        lt_trans (by norm_num) (hexp_pow ▸ hpow)
      have he2 : Real.exp 2 < 9 := by
        rw [Real.exp_neg] at h19
        have hinv := (lt_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 9) (Real.exp_pos 2)).mp h19
        norm_num at hinv
        exact hinv
      have hlog9 : 2 < Real.log 9 := by
        rw [← Real.log_exp 2]
        exact Real.log_lt_log (Real.exp_pos 2) he2
      have h9 : Real.log 9 = 2 * Real.log 3 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
        ring
      linarith
    have h3div_pos : 0 < 3 / (1 + x) := by positivity
    have hub : Real.log (3 / (1 + x)) ≤ 3 / (1 + x) - 1 :=
      Real.log_le_sub_one_of_pos h3div_pos
    rw [Real.log_div (by norm_num) h1x.ne'] at hub
    have hsub : 3 / (1 + x) - 1 = (2 - x) / (1 + x) := by
      field_simp [h1x.ne']
      ring
    have hquad : x ≤ 2 - 2 * ((2 - x) / (1 + x)) := by
      have hclear : x * (1 + x) ≤ 2 * (1 + x) - 2 * (2 - x) := by
        nlinarith
      rw [← mul_le_mul_iff_left₀ h1x]
      have hrhs : (2 - 2 * ((2 - x) / (1 + x))) * (1 + x) = 2 * (1 + x) - 2 * (2 - x) := by
        field_simp [h1x.ne']
      linarith
    linarith

private theorem linear_seq_bound_of_diff_norm_le_two
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {phi : 𝒳 × 𝒜 → EuclideanSpace ℝ (Fin d)}
    (hdiff_norm : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ‖θ₁ - θ₂‖ ≤ 2)
    (hbound : ∀ θ ∈ Θ, ∀ z : 𝒳 × 𝒜, linRewardFn phi θ z ∈ Set.Icc (0 : ℝ) 1)
    (hphi : ∀ z : 𝒳 × 𝒜, ‖phi z‖ ≤ 1)
    {lam eps : ℝ} (hlam : 0 < lam) (heps : 0 < eps) {T : ℕ}
    (Z : Fin T → 𝒳 × 𝒜) {β : Fin T → ℝ} (hβ_pos : ∀ t, 0 < β t) (hβ_le : ∀ t, β t ≤ eps) :
    genDecouplingCoeffSeq (linRewardClass Θ phi) lam Z β ≤
      2 * (d : ℝ) * Real.log (1 + eps * (T : ℝ) / ((d : ℝ) * lam)) := by
  have hℱ : IsUnitIntervalBoundedClass (linRewardClass Θ phi) := by
    rintro f ⟨θ, hθ, rfl⟩ z
    exact hbound θ hθ z
  by_cases hd : d = 0
  · subst hd
    simp only [CharP.cast_eq_zero, mul_zero, zero_mul]
    refine genDecouplingCoeffSeq_le_of_isDecouplingBound
      ⟨le_rfl, fun f_star hf_star f hf γ hγ ↦ ?_⟩
    obtain ⟨θ_star, _, rfl⟩ := hf_star
    choose θ _ hf_eq using hf
    have hzero_lhs : ∑ t : Fin T, (f t (Z t) - linRewardFn phi θ_star (Z t)) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [hf_eq t, Subsingleton.elim (θ t) θ_star, sub_self]
    rw [hzero_lhs]
    have ht1 : 0 ≤ ∑ t : Fin T, (γ / β t) *
        ∑ s : Fin t.1, β ⟨s.1, Nat.lt_trans s.2 t.2⟩ *
          (f t (Z ⟨s.1, Nat.lt_trans s.2 t.2⟩) -
            linRewardFn phi θ_star (Z ⟨s.1, Nat.lt_trans s.2 t.2⟩)) ^ 2 :=
      Finset.sum_nonneg fun t _ ↦ mul_nonneg (div_nonneg hγ.le (hβ_pos t).le)
        (Finset.sum_nonneg fun s _ ↦ mul_nonneg (hβ_pos _).le (sq_nonneg _))
    have ht2 : 0 ≤ γ * lam * ∑ t : Fin T, 1 / β t :=
      mul_nonneg (mul_nonneg hγ.le hlam.le)
        (Finset.sum_nonneg fun t _ ↦ div_nonneg zero_le_one (hβ_pos t).le)
    linarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  set x := eps * (T : ℝ) / ((d : ℝ) * lam)
  have hx0 : 0 ≤ x := by positivity
  by_cases hx2 : x ≤ 2
  · have h1 := genDecouplingCoeffSeq_le_eps_mul_card_div_lam hℱ hlam heps Z hβ_pos hβ_le
    have hdx : eps * (T : ℝ) / lam = (d : ℝ) * x := by
      simp only [x]
      field_simp [hd_pos.ne', hlam.ne']
    have h2 := le_two_mul_log_one_add_of_le_two hx0 hx2
    have hmul := mul_le_mul_of_nonneg_left h2 hd_pos.le
    linarith
  · push Not at hx2
    have hlam4 : 0 < lam / 4 := by linarith
    have hnonneg_bound : 0 ≤ 2 * (d : ℝ) * Real.log (1 + x) := by
      have hlog : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
      positivity
    refine genDecouplingCoeffSeq_le_of_isDecouplingBound
      ⟨hnonneg_bound, fun f_star hf_star f hf γ hγ ↦ ?_⟩
    obtain ⟨θ_star, hθ_star, rfl⟩ := hf_star
    choose θ hθ hf_eq using hf
    set phiZ : Fin T → EuclideanSpace ℝ (Fin d) := fun t ↦ phi (Z t)
    have hstep : ∀ t : Fin T,
        linRewardFn phi (θ t) (Z t) - linRewardFn phi θ_star (Z t) ≤
          (γ / β t) *
            ∑ s : Fin t.1, β ⟨s.1, Nat.lt_trans s.2 t.2⟩ *
              (linRewardFn phi (θ t) (Z ⟨s.1, Nat.lt_trans s.2 t.2⟩) -
                linRewardFn phi θ_star (Z ⟨s.1, Nat.lt_trans s.2 t.2⟩)) ^ 2 +
          γ * lam * (1 / β t) +
          (1 + 1 / (4 * γ)) *
            Real.log (1 + β t * ((fun i ↦ phiZ t i) ⬝ᵥ
              ((weightedCovMatrix (lam / 4) β phiZ t.1 t.2.le)⁻¹ *ᵥ (fun i ↦ phiZ t i)))) := by
      intro t
      set covPrev := weightedCovMatrix (lam / 4) β phiZ t.1 t.2.le
      have hpd := posDef_weightedCovMatrix hlam4 (fun s ↦ (hβ_pos s).le) phiZ t.1 t.2.le
      set w : Fin d → ℝ := fun i ↦ (θ t - θ_star) i
      set v : Fin d → ℝ := fun i ↦ phiZ t i
      set Q := (1 / β t) * (w ⬝ᵥ (covPrev *ᵥ w))
      set u := β t * (v ⬝ᵥ (covPrev⁻¹ *ᵥ v))
      have hQ_nonneg : 0 ≤ Q :=
        mul_nonneg (div_nonneg zero_le_one (hβ_pos t).le)
          (posSemidef_dotProduct_mulVec_nonneg hpd.posSemidef w)
      have hu_nonneg : 0 ≤ u :=
        mul_nonneg (hβ_pos t).le (posSemidef_dotProduct_mulVec_nonneg hpd.inv.posSemidef v)
      have hdiff_eq : linRewardFn phi (θ t) (Z t) - linRewardFn phi θ_star (Z t) = w ⬝ᵥ v := by
        simp only [linRewardFn_def, inner_euclideanSpace_eq_dotProduct, ← sub_dotProduct,
          w, v, phiZ]
        rfl
      have hwv_le_one : w ⬝ᵥ v ≤ 1 := by
        rw [← hdiff_eq]
        exact sub_le_one_of_mem hℱ ⟨θ t, hθ t, rfl⟩ ⟨θ_star, hθ_star, rfl⟩ (Z t)
      have hcs := sq_dotProduct_le_mul_inv_of_posDef hpd w v
      have hQu : Q * u = (w ⬝ᵥ (covPrev *ᵥ w)) * (v ⬝ᵥ (covPrev⁻¹ *ᵥ v)) := by
        simp only [Q, u]
        field_simp [(hβ_pos t).ne']
      have hwv_le_sqrt : w ⬝ᵥ v ≤ Real.sqrt (Q * u) := by
        by_cases hwv : w ⬝ᵥ v ≤ 0
        · exact hwv.trans (Real.sqrt_nonneg _)
        · push Not at hwv
          rw [← Real.sqrt_sq hwv.le, hQu]
          exact Real.sqrt_le_sqrt hcs
      have hwv_min : w ⬝ᵥ v ≤ min 1 (Real.sqrt (Q * u)) := le_min hwv_le_one hwv_le_sqrt
      have hscalar := min_one_sqrt_le_add_log_one_add hQ_nonneg hu_nonneg hγ
      have hw_quad : w ⬝ᵥ (covPrev *ᵥ w) ≤
          lam + ∑ s : Fin t.1, β ⟨s.1, Nat.lt_trans s.2 t.2⟩ *
            (linRewardFn phi (θ t) (Z ⟨s.1, Nat.lt_trans s.2 t.2⟩) -
              linRewardFn phi θ_star (Z ⟨s.1, Nat.lt_trans s.2 t.2⟩)) ^ 2 := by
        rw [dotProduct_weightedCovMatrix_mulVec]
        have hnorm_w : ‖θ t - θ_star‖ ≤ 2 := hdiff_norm (θ t) (hθ t) θ_star hθ_star
        have hww : w ⬝ᵥ w ≤ 4 := by
          rw [← norm_sq_euclideanSpace_eq_dotProduct]
          nlinarith [norm_nonneg (θ t - θ_star)]
        have hsum_eq : ∑ s : Fin t.1, β ⟨s.1, Nat.lt_trans s.2 t.2⟩ *
            (w ⬝ᵥ (fun i ↦ phiZ ⟨s.1, Nat.lt_trans s.2 t.2⟩ i)) ^ 2 =
            ∑ s : Fin t.1, β ⟨s.1, Nat.lt_trans s.2 t.2⟩ *
              (linRewardFn phi (θ t) (Z ⟨s.1, Nat.lt_trans s.2 t.2⟩) -
                linRewardFn phi θ_star (Z ⟨s.1, Nat.lt_trans s.2 t.2⟩)) ^ 2 := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          congr 2
          simp only [linRewardFn_def, inner_euclideanSpace_eq_dotProduct, ← sub_dotProduct,
            w, phiZ]
          rfl
        rw [hsum_eq]
        nlinarith
      have hQ_bound : γ * Q ≤
          (γ / β t) * ∑ s : Fin t.1, β ⟨s.1, Nat.lt_trans s.2 t.2⟩ *
            (linRewardFn phi (θ t) (Z ⟨s.1, Nat.lt_trans s.2 t.2⟩) -
              linRewardFn phi θ_star (Z ⟨s.1, Nat.lt_trans s.2 t.2⟩)) ^ 2 +
          γ * lam * (1 / β t) := by
        have hmul := mul_le_mul_of_nonneg_left hw_quad
          (mul_nonneg hγ.le (div_nonneg zero_le_one (hβ_pos t).le))
        have h1 : γ * (1 / β t) * (w ⬝ᵥ (covPrev *ᵥ w)) = γ * Q := by
          simp only [Q]
          ring
        have h2 : γ * (1 / β t) * (lam + ∑ s : Fin t.1, β ⟨s.1, Nat.lt_trans s.2 t.2⟩ *
            (linRewardFn phi (θ t) (Z ⟨s.1, Nat.lt_trans s.2 t.2⟩) -
              linRewardFn phi θ_star (Z ⟨s.1, Nat.lt_trans s.2 t.2⟩)) ^ 2) =
            (γ / β t) * ∑ s : Fin t.1, β ⟨s.1, Nat.lt_trans s.2 t.2⟩ *
              (linRewardFn phi (θ t) (Z ⟨s.1, Nat.lt_trans s.2 t.2⟩) -
                linRewardFn phi θ_star (Z ⟨s.1, Nat.lt_trans s.2 t.2⟩)) ^ 2 +
            γ * lam * (1 / β t) := by ring
        linarith
      rw [hdiff_eq]
      linarith
    have hsum_log : ∑ t : Fin T, Real.log (1 + β t * ((fun i ↦ phiZ t i) ⬝ᵥ
        ((weightedCovMatrix (lam / 4) β phiZ t.1 t.2.le)⁻¹ *ᵥ (fun i ↦ phiZ t i)))) ≤
        2 * (d : ℝ) * Real.log (1 + x) := by
      rw [sum_log_one_add_elliptical_eq_logdet hlam4 (fun t ↦ (hβ_pos t).le) phiZ]
      have hld := logdet_weightedCovMatrix_sub_le hlam4 heps (fun t ↦ (hβ_pos t).le) hβ_le
        (fun t ↦ hphi (Z t))
      have h4x : eps * (T : ℝ) / ((d : ℝ) * (lam / 4)) = 4 * x := by
        simp only [x]
        field_simp [hd_pos.ne', hlam.ne']
      rw [h4x] at hld
      have hsq_ge : 1 + 4 * x ≤ (1 + x) ^ 2 := by nlinarith
      have hlog_sq : Real.log (1 + 4 * x) ≤ 2 * Real.log (1 + x) := by
        have hle := Real.log_le_log (by positivity) hsq_ge
        rw [Real.log_pow] at hle
        norm_num at hle
        exact hle
      have hmul := mul_le_mul_of_nonneg_left hlog_sq hd_pos.le
      linarith
    have h14_nonneg : 0 ≤ 1 + 1 / (4 * γ) := by positivity
    calc ∑ t : Fin T, (f t (Z t) - linRewardFn phi θ_star (Z t))
        = ∑ t : Fin T, (linRewardFn phi (θ t) (Z t) - linRewardFn phi θ_star (Z t)) :=
          Finset.sum_congr rfl fun t _ ↦ by rw [hf_eq t]
      _ ≤ ∑ t : Fin T, ((γ / β t) *
            ∑ s : Fin t.1, β ⟨s.1, Nat.lt_trans s.2 t.2⟩ *
              (linRewardFn phi (θ t) (Z ⟨s.1, Nat.lt_trans s.2 t.2⟩) -
                linRewardFn phi θ_star (Z ⟨s.1, Nat.lt_trans s.2 t.2⟩)) ^ 2 +
            γ * lam * (1 / β t) +
            (1 + 1 / (4 * γ)) *
              Real.log (1 + β t * ((fun i ↦ phiZ t i) ⬝ᵥ
                ((weightedCovMatrix (lam / 4) β phiZ t.1 t.2.le)⁻¹ *ᵥ (fun i ↦ phiZ t i))))) :=
          Finset.sum_le_sum fun t _ ↦ hstep t
      _ = ∑ t : Fin T, (γ / β t) *
            ∑ s : Fin t.1, β ⟨s.1, Nat.lt_trans s.2 t.2⟩ *
              (f t (Z ⟨s.1, Nat.lt_trans s.2 t.2⟩) -
                linRewardFn phi θ_star (Z ⟨s.1, Nat.lt_trans s.2 t.2⟩)) ^ 2 +
          γ * lam * ∑ t : Fin T, 1 / β t +
          (1 + 1 / (4 * γ)) * ∑ t : Fin T, Real.log (1 + β t * ((fun i ↦ phiZ t i) ⬝ᵥ
            ((weightedCovMatrix (lam / 4) β phiZ t.1 t.2.le)⁻¹ *ᵥ (fun i ↦ phiZ t i)))) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum, hf_eq]
      _ ≤ ∑ t : Fin T, (γ / β t) *
            ∑ s : Fin t.1, β ⟨s.1, Nat.lt_trans s.2 t.2⟩ *
              (f t (Z ⟨s.1, Nat.lt_trans s.2 t.2⟩) -
                linRewardFn phi θ_star (Z ⟨s.1, Nat.lt_trans s.2 t.2⟩)) ^ 2 +
          γ * lam * ∑ t : Fin T, 1 / β t +
          (1 + 1 / (4 * γ)) * (2 * (d : ℝ) * Real.log (1 + x)) := by
          gcongr

/-- **Linear generalized decoupling bound**:
for the linear reward function class
$\mathcal{F}_d^{\mathrm{lin}} = \{f_\theta : \theta \in \Theta\}$ with parameter set
$\Theta \subseteq \overline{B}(0, 1)$, unit-bounded features `‖phi z‖ ≤ 1`, and `[0, 1]`-valued
rewards, the generalized decoupling coefficient satisfies
$\dc_{\lambda, \epsilon, T}(\mathcal{F}_d^{\mathrm{lin}}) \le
2 d \log(1 + \epsilon T / (d \lambda))$. -/
theorem genDecouplingCoeff_linRewardClass_le
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {phi : 𝒳 × 𝒜 → EuclideanSpace ℝ (Fin d)}
    (hΘ : Θ ⊆ Metric.closedBall 0 1)
    (hbound : ∀ θ ∈ Θ, ∀ z : 𝒳 × 𝒜, linRewardFn phi θ z ∈ Set.Icc (0 : ℝ) 1)
    (hphi : ∀ z : 𝒳 × 𝒜, ‖phi z‖ ≤ 1)
    {lam eps : ℝ} (hlam : 0 < lam) (heps : 0 < eps) (T : ℕ) (h𝒳 : Nonempty (𝒳 × 𝒜) ∨ T = 0) :
    genDecouplingCoeff (linRewardClass Θ phi) lam eps T ≤
      2 * (d : ℝ) * Real.log (1 + eps * (T : ℝ) / ((d : ℝ) * lam)) := by
  have hne : {r : ℝ | ∃ (Z : Fin T → 𝒳 × 𝒜) (β : Fin T → ℝ),
      (∀ t, 0 < β t) ∧ (∀ t, β t ≤ eps) ∧
        r = genDecouplingCoeffSeq (linRewardClass Θ phi) lam Z β}.Nonempty := by
    rcases h𝒳 with ⟨⟨z₀⟩⟩ | rfl
    · exact ⟨_, fun _ ↦ z₀, fun _ ↦ eps, fun _ ↦ heps, fun _ ↦ le_rfl, rfl⟩
    · exact ⟨_, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
        fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, rfl⟩
  refine csSup_le hne ?_
  rintro r ⟨Z, β, hβ_pos, hβ_le, rfl⟩
  refine linear_seq_bound_of_diff_norm_le_two (fun θ₁ hθ₁ θ₂ hθ₂ ↦ ?_)
    hbound hphi hlam heps Z hβ_pos hβ_le
  have hn1 : ‖θ₁‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hΘ hθ₁
  have hn2 : ‖θ₂‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hΘ hθ₂
  linarith [norm_sub_le θ₁ θ₂]

/-- **Centered linear generalized decoupling bound**:
for the linear reward class $\mathcal{F}_d^{\mathrm{lin}} = \{f_\theta : \theta \in \Theta\}$
with unit-bounded features `‖phi z‖ ≤ 1`, `[0, 1]`-valued rewards, and pairwise parameter
separation `‖θ₁ - θ₂‖ ≤ 1` (as when $\theta_* = 0$ is translated to the origin),
$\dc_{\lambda, \epsilon, T}(\mathcal{F}_d^{\mathrm{lin}}) \le
2 d \log(1 + \epsilon T / (d \lambda))$. -/
theorem genDecouplingCoeff_linRewardClass_le_centered
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {phi : 𝒳 × 𝒜 → EuclideanSpace ℝ (Fin d)}
    (hbound : ∀ θ ∈ Θ, ∀ z : 𝒳 × 𝒜, linRewardFn phi θ z ∈ Set.Icc (0 : ℝ) 1)
    (hphi : ∀ z : 𝒳 × 𝒜, ‖phi z‖ ≤ 1)
    (hdiff_norm : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ‖θ₁ - θ₂‖ ≤ 1)
    {lam eps : ℝ} (hlam : 0 < lam) (heps : 0 < eps) (T : ℕ) (h𝒳 : Nonempty (𝒳 × 𝒜) ∨ T = 0) :
    genDecouplingCoeff (linRewardClass Θ phi) lam eps T ≤
      2 * (d : ℝ) * Real.log (1 + eps * (T : ℝ) / ((d : ℝ) * lam)) := by
  have hne : {r : ℝ | ∃ (Z : Fin T → 𝒳 × 𝒜) (β : Fin T → ℝ),
      (∀ t, 0 < β t) ∧ (∀ t, β t ≤ eps) ∧
        r = genDecouplingCoeffSeq (linRewardClass Θ phi) lam Z β}.Nonempty := by
    rcases h𝒳 with ⟨⟨z₀⟩⟩ | rfl
    · exact ⟨_, fun _ ↦ z₀, fun _ ↦ eps, fun _ ↦ heps, fun _ ↦ le_rfl, rfl⟩
    · exact ⟨_, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
        fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, rfl⟩
  refine csSup_le hne ?_
  rintro r ⟨Z, β, hβ_pos, hβ_le, rfl⟩
  exact linear_seq_bound_of_diff_norm_le_two
    (fun θ₁ hθ₁ θ₂ hθ₂ ↦ (hdiff_norm θ₁ hθ₁ θ₂ hθ₂).trans one_le_two)
    hbound hphi hlam heps Z hβ_pos hβ_le

end PropLinearGDC

/-! ### Intended-Domain Non-Vacuity Witness -/

section NonVacuity

private noncomputable def twoArmLinPhi (z : Unit × Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single z.2 1

private noncomputable def twoArmLinParams : Set (EuclideanSpace ℝ (Fin 2)) :=
  {0, EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 1 (1 : ℝ)}

private theorem twoArmLin_closedBall : twoArmLinParams ⊆ Metric.closedBall 0 1 := by
  intro θ hθ
  rw [Metric.mem_closedBall, dist_zero_right]
  rcases hθ with rfl | rfl | rfl <;> simp

private theorem twoArmLin_bound :
    ∀ θ ∈ twoArmLinParams, ∀ z : Unit × Fin 2,
      linRewardFn twoArmLinPhi θ z ∈ Set.Icc (0 : ℝ) 1 := by
  intro θ hθ z
  rcases hθ with rfl | rfl | rfl
  · simp [linRewardFn, twoArmLinPhi]
  · simp only [linRewardFn, twoArmLinPhi, EuclideanSpace.inner_single_left,
      PiLp.single_apply, RCLike.conj_to_real]
    by_cases h : z.2 = 0 <;> simp [h, eq_comm]
  · simp only [linRewardFn, twoArmLinPhi, EuclideanSpace.inner_single_left,
      PiLp.single_apply, RCLike.conj_to_real]
    by_cases h : z.2 = 1 <;> simp [h, eq_comm]

private theorem twoArmLin_phi_norm : ∀ z : Unit × Fin 2, ‖twoArmLinPhi z‖ ≤ 1 := by
  intro z
  simp [twoArmLinPhi]

/-- Intended-domain non-vacuity witness for linear contextual bandits with `d = 2` and
orthogonal standard basis parameters on the unit sphere (diameter `√2 > 1`): `linRewardClass`
is `[0, 1]`-bounded and satisfies `0 ≤ genDecouplingCoeff ≤ 2 * 2 * log (1 + 2 / 2)`. -/
theorem exists_nonvacuous_linear_bandit_witness :
    ∃ (Θ : Set (EuclideanSpace ℝ (Fin 2)))
      (phi : Unit × Fin 2 → EuclideanSpace ℝ (Fin 2)),
      Θ ⊆ Metric.closedBall 0 1 ∧
      (∀ θ ∈ Θ, ∀ z : Unit × Fin 2, linRewardFn phi θ z ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ z : Unit × Fin 2, ‖phi z‖ ≤ 1) ∧
      0 ≤ genDecouplingCoeff (linRewardClass Θ phi) 1 1 2 ∧
      genDecouplingCoeff (linRewardClass Θ phi) 1 1 2 ≤
        2 * (2 : ℝ) * Real.log (1 + 1 * (2 : ℝ) / ((2 : ℝ) * 1)) := by
  have hℱ : IsUnitIntervalBoundedClass (linRewardClass twoArmLinParams twoArmLinPhi) := by
    rintro _ ⟨θ, hθ, rfl⟩ z
    exact twoArmLin_bound θ hθ z
  exact ⟨twoArmLinParams, twoArmLinPhi, twoArmLin_closedBall, twoArmLin_bound,
    twoArmLin_phi_norm,
    genDecouplingCoeff_nonneg hℱ zero_le_one zero_lt_one (Or.inl ⟨((), 0)⟩),
    genDecouplingCoeff_linRewardClass_le twoArmLin_closedBall twoArmLin_bound
      twoArmLin_phi_norm zero_lt_one zero_lt_one 2 (Or.inl ⟨((), 0)⟩)⟩

end NonVacuity

end Papers.arxiv_2511_02123

