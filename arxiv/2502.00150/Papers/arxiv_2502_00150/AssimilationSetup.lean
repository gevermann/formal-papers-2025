module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alen Alexanderian, Hugo Díaz, Vishwas Rao,
   Arvind K. Saibaba, "Optimal sensor placement under model uncertainty in the weak-constraint
   4D-Var framework", arXiv:2502.00150, https://arxiv.org/abs/2502.00150. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Linear-Gaussian Weak-Constraint and Strong-Constraint 4D-Var Formulations

This module formalizes the finite-dimensional discrete-time linear-Gaussian data assimilation
framework of Section 2 of Alexanderian, Díaz, Rao, and Saibaba
(`arXiv:2502.00150`), covering both Strong-Constraint 4D-Var (SC4D-Var) and Weak-Constraint
4D-Var (WC4D-Var).

## Main declarations

- `LinearGaussianAssimilation`: finite-dimensional discrete-time linear-Gaussian assimilation
  specification bundling forward propagators `M_{\ell \mapsto \ell+1}`, linear observation
  operators `H_\ell`, background prior `(u_0^b, B)` with `B > 0`, model-error covariances
  `Q_\ell > 0`, and observation-noise covariances `R_\ell > 0` (`\label{assumption:data}` through
  `\label{assumption:model_measurement_error}`).
- `LinearGaussianAssimilation.evolutionOp`: multi-step evolution semigroup `M_{j \mapsto \ell}`.
- `LinearGaussianAssimilation.trajectoryDiffOp`,
  `LinearGaussianAssimilation.trajectoryPropagatorOp`,
  `LinearGaussianAssimilation.trajectoryDiffOp_mul_trajectoryPropagatorOp`,
  `LinearGaussianAssimilation.det_trajectoryDiffOp`: trajectory-to-noise bidiagonal operator
  `L`, its lower-triangular inverse `L⁻¹`, and `det L = 1`.
- `LinearGaussianAssimilation.modCov`, `LinearGaussianAssimilation.priorMean`,
  `LinearGaussianAssimilation.priorCov`, `LinearGaussianAssimilation.priorPrecision_eq`,
  `LinearGaussianAssimilation.map_propagator_modMeasure`: forecast prior covariance
  `\Gamma_{\mathrm{pr}} = L⁻¹ \Gamma_{\mathrm{mod}} L⁻ᵀ > 0` and pushforward Gaussian law.
- `LinearGaussianAssimilation.wcObjective`, `LinearGaussianAssimilation.wcPostPrecision`,
  `LinearGaussianAssimilation.wcPostCov`, `LinearGaussianAssimilation.wcPostMean`,
  `LinearGaussianAssimilation.wcObjective_sub_min`: WC4D-Var variational objective and Bayesian
  Gaussian posterior.
- `LinearGaussianAssimilation.scObjective`, `LinearGaussianAssimilation.scPostPrecision`,
  `LinearGaussianAssimilation.scPostCov`, `LinearGaussianAssimilation.scPostMean`: SC4D-Var
  variational objective and Bayesian Gaussian posterior.

## Source correspondence

- `2back.tex`:
  - `\label{assumption:data}`, `\label{assumption:model_measurement_error}`:
    `LinearGaussianAssimilation`.
  - `\label{eq:EvolProp}`: `evolutionOp`, `evolutionOp_self`, `evolutionOp_comp`.
  - `\label{eq:def_L}`, `\label{lemma:L}`: `trajectoryDiffOp`, `trajectoryPropagatorOp`,
    `trajectoryDiffOp_mul_trajectoryPropagatorOp`, `trajectoryPropagatorOp_mul_trajectoryDiffOp`,
    `det_trajectoryDiffOp`.
  - `\label{def:G_mod}`, `\label{def:distribution_uprior}`: `modMean`, `modCov`, `priorMean`,
    `priorCov`, `posDef_priorCov`, `inv_priorCov`, `map_propagator_modMeasure`.
  - `\label{def:Jwc}`, `\label{def:distribution_upost}`: `wcObjective`, `wcPostPrecision`,
    `wcPostCov`, `wcPostMean`, `wcObjective_sub_min`.

## Formalization Notes

In `2back.tex` (Section 2.1, equations for `\bm{\Gamma}_{\text{sc,post}}^{-1}` and
`\bmu_{0,sc}^{\text{post}}`), the sum lower index is printed as `\ell = 1` instead of `\ell = 0`,
omitting the `\ell = 0` observation term present in `\mathcal{J}_{\text{SC}}` and in the
SC4D-Var EIG criterion (`3eig.tex`). `scPostPrecision` and `scPostMean` sum over all
`0 \le \ell \le n_T`.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2502_00150

/-- Block-diagonal matrix with `(outer × inner)` product indexing `Fin m × Fin p` by
`Fin m × Fin q`. -/
def blockDiagSteps {m p q : ℕ} (A : Fin m → Matrix (Fin p) (Fin q) ℝ) :
    Matrix (Fin m × Fin p) (Fin m × Fin q) ℝ :=
  fun x y ↦ if x.1 = y.1 then A x.1 x.2 y.2 else 0

theorem blockDiagSteps_apply_same {m p q : ℕ} (A : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (i : Fin m) (a : Fin p) (b : Fin q) :
    blockDiagSteps A (i, a) (i, b) = A i a b := by
  simp [blockDiagSteps]

theorem blockDiagSteps_apply_ne {m p q : ℕ} (A : Fin m → Matrix (Fin p) (Fin q) ℝ)
    {i j : Fin m} (hij : i ≠ j) (a : Fin p) (b : Fin q) :
    blockDiagSteps A (i, a) (j, b) = 0 := by
  simp [blockDiagSteps, hij]

theorem blockDiagSteps_mul {m p q r : ℕ} (A : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (B : Fin m → Matrix (Fin q) (Fin r) ℝ) :
    blockDiagSteps A * blockDiagSteps B = blockDiagSteps (fun i ↦ A i * B i) := by
  ext ⟨i, a⟩ ⟨j, c⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · simp [blockDiagSteps, Matrix.mul_apply]
    · intro k _ hki
      apply Finset.sum_eq_zero
      intro b _
      rw [blockDiagSteps_apply_ne A hki.symm, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [blockDiagSteps_apply_ne _ hij]
    apply Finset.sum_eq_zero
    intro k _
    apply Finset.sum_eq_zero
    intro b _
    by_cases hik : i = k
    · subst hik
      rw [blockDiagSteps_apply_ne B hij, mul_zero]
    · rw [blockDiagSteps_apply_ne A hik, zero_mul]

theorem blockDiagSteps_transpose {m p q : ℕ} (A : Fin m → Matrix (Fin p) (Fin q) ℝ) :
    (blockDiagSteps A)ᵀ = blockDiagSteps (fun i ↦ (A i)ᵀ) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst hij; simp [blockDiagSteps]
  · simp [blockDiagSteps, hij, Ne.symm hij]

theorem blockDiagSteps_one {m p : ℕ} :
    blockDiagSteps (fun _ : Fin m ↦ (1 : Matrix (Fin p) (Fin p) ℝ)) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst hij
    by_cases hab : a = b
    · subst hab; simp [blockDiagSteps]
    · simp [blockDiagSteps, hab]
  · have hne : (i, a) ≠ (j, b) := fun h ↦ hij (congrArg Prod.fst h)
    simp [blockDiagSteps, hij, hne]

theorem blockDiagSteps_inv {m p : ℕ} (A : Fin m → Matrix (Fin p) (Fin p) ℝ)
    (hA : ∀ i, IsUnit (A i).det) :
    (blockDiagSteps A)⁻¹ = blockDiagSteps (fun i ↦ (A i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [blockDiagSteps_mul]
  have h1 : (fun i ↦ A i * (A i)⁻¹) = fun _ ↦ 1 :=
    funext fun i ↦ Matrix.mul_nonsing_inv _ (hA i)
  rw [h1, blockDiagSteps_one]

theorem blockDiagSteps_apply {m p q : ℕ} (A : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (x : Fin m × Fin p) (y : Fin m × Fin q) :
    blockDiagSteps A x y = if x.1 = y.1 then A x.1 x.2 y.2 else 0 := by
  simp [blockDiagSteps]

theorem posSemidef_blockDiagSteps {m p : ℕ} {A : Fin m → Matrix (Fin p) (Fin p) ℝ}
    (hA : ∀ i, (A i).PosSemidef) :
    (blockDiagSteps A).PosSemidef := by
  have hHerm : (blockDiagSteps A).IsHermitian := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.conjTranspose_apply, star_trivial]
    by_cases hij : i = j
    · subst hij
      simpa [blockDiagSteps_apply_same] using (hA i).isHermitian.apply a b
    · rw [blockDiagSteps_apply_ne _ (Ne.symm hij), blockDiagSteps_apply_ne _ hij]
  refine ⟨hHerm, fun x ↦ ?_⟩
  change 0 ≤ x.sum fun u xu ↦ x.sum fun v xv ↦ star xu * blockDiagSteps A u v * xv
  have hquad :
      (x.sum fun u xu ↦ x.sum fun v xv ↦ star xu * blockDiagSteps A u v * xv) =
        ∑ i : Fin m, (fun a ↦ x (i, a)) ⬝ᵥ (A i *ᵥ fun a ↦ x (i, a)) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [Fintype.sum_prod_type, star_trivial, blockDiagSteps_apply, dotProduct,
      Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp [mul_assoc]
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hquad]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  let xi : Fin p →₀ ℝ := Finsupp.equivFunOnFinite.symm (fun a ↦ x (i, a))
  have hqi := (hA i).2 xi
  change 0 ≤ xi.sum fun a xa ↦ xi.sum fun b xb ↦ star xa * A i a b * xb at hqi
  have heq_i :
      (xi.sum fun a xa ↦ xi.sum fun b xb ↦ star xa * A i a b * xb) =
        (fun a ↦ x (i, a)) ⬝ᵥ (A i *ᵥ fun a ↦ x (i, a)) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have ha : xi a = x (i, a) := by simp [xi]
    have hb : xi b = x (i, b) := by simp [xi]
    rw [ha, hb, mul_assoc]
  rwa [heq_i] at hqi

theorem posDef_blockDiagSteps {m p : ℕ} {A : Fin m → Matrix (Fin p) (Fin p) ℝ}
    (hA : ∀ i, (A i).PosDef) :
    (blockDiagSteps A).PosDef := by
  refine ⟨(posSemidef_blockDiagSteps fun i ↦ (hA i).posSemidef).isHermitian, ?_⟩
  intro x hx
  change 0 < x.sum fun p xp ↦ x.sum fun q xq ↦ star xp * blockDiagSteps A p q * xq
  have hquad :
      (x.sum fun p xp ↦ x.sum fun q xq ↦ star xp * blockDiagSteps A p q * xq) =
        ∑ i : Fin m, (fun a ↦ x (i, a)) ⬝ᵥ (A i *ᵥ fun a ↦ x (i, a)) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [Fintype.sum_prod_type, star_trivial, blockDiagSteps_apply, dotProduct,
      Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp [mul_assoc]
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hquad]
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      0 ≤ (fun a ↦ x (i, a)) ⬝ᵥ (A i *ᵥ fun a ↦ x (i, a)) := by
    intro i _
    let xi : Fin p →₀ ℝ := Finsupp.equivFunOnFinite.symm (fun a ↦ x (i, a))
    have hqi := (hA i).posSemidef.2 xi
    change 0 ≤ xi.sum fun a xa ↦ xi.sum fun b xb ↦ star xa * A i a b * xb at hqi
    have heq_i :
        (xi.sum fun a xa ↦ xi.sum fun b xb ↦ star xa * A i a b * xb) =
          (fun a ↦ x (i, a)) ⬝ᵥ (A i *ᵥ fun a ↦ x (i, a)) := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have ha : xi a = x (i, a) := by simp [xi]
      have hb : xi b = x (i, b) := by simp [xi]
      rw [ha, hb, mul_assoc]
    rwa [heq_i] at hqi
  have hx_fn : (⇑x : Fin m × Fin p → ℝ) ≠ 0 := by
    intro h0
    apply hx
    ext q
    exact congrFun h0 q
  obtain ⟨⟨i₀, a₀⟩, hne⟩ := Function.ne_iff.mp hx_fn
  let xi₀ : Fin p →₀ ℝ := Finsupp.equivFunOnFinite.symm (fun a ↦ x (i₀, a))
  have hxi₀_ne : xi₀ ≠ 0 := by
    intro h0
    apply hne
    have ha₀ : xi₀ a₀ = x (i₀, a₀) := by simp [xi₀]
    rw [← ha₀, h0]
    rfl
  have hpos : 0 < (fun a ↦ x (i₀, a)) ⬝ᵥ (A i₀ *ᵥ fun a ↦ x (i₀, a)) := by
    have hqi := (hA i₀).2 hxi₀_ne
    change 0 < xi₀.sum fun a xa ↦ xi₀.sum fun b xb ↦ star xa * A i₀ a b * xb at hqi
    have heq_i :
        (xi₀.sum fun a xa ↦ xi₀.sum fun b xb ↦ star xa * A i₀ a b * xb) =
          (fun a ↦ x (i₀, a)) ⬝ᵥ (A i₀ *ᵥ fun a ↦ x (i₀, a)) := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have ha : xi₀ a = x (i₀, a) := by simp [xi₀]
      have hb : xi₀ b = x (i₀, b) := by simp [xi₀]
      rw [ha, hb, mul_assoc]
    rwa [heq_i] at hqi
  exact Finset.sum_pos' hnonneg ⟨i₀, Finset.mem_univ i₀, hpos⟩


/-- Finite-dimensional discrete-time linear-Gaussian data assimilation model over `nT + 1` time
steps (`0 ≤ ℓ ≤ nT`), spatial state dimension `dS`, and sensor count `ns`. -/
structure LinearGaussianAssimilation (nT dS ns : ℕ) where
  /-- Linear forward model operators `M_{\ell \mapsto \ell+1}` for `0 ≤ \ell ≤ nT - 1`. -/
  forwardOp : Fin nT → Matrix (Fin dS) (Fin dS) ℝ
  /-- Linear observation operators `H_\ell` for `0 ≤ \ell ≤ nT`. -/
  obsOpStep : Fin (nT + 1) → Matrix (Fin ns) (Fin dS) ℝ
  /-- Background mean `u_0^b` for the initial state. -/
  backgroundMean : Fin dS → ℝ
  /-- Background covariance matrix `B` for the initial state. -/
  backgroundCov : Matrix (Fin dS) (Fin dS) ℝ
  /-- Positive definiteness of the background covariance `B`. -/
  backgroundCov_posDef : backgroundCov.PosDef
  /-- Model error covariance matrices `Q_\ell` for `1 ≤ \ell ≤ nT`. -/
  modelCovStep : Fin nT → Matrix (Fin dS) (Fin dS) ℝ
  /-- Positive definiteness of each model error covariance `Q_\ell`. -/
  modelCovStep_posDef : ∀ l : Fin nT, (modelCovStep l).PosDef
  /-- Measurement noise covariance matrices `R_\ell` for `0 ≤ \ell ≤ nT`. -/
  measCovStep : Fin (nT + 1) → Matrix (Fin ns) (Fin ns) ℝ
  /-- Positive definiteness of each measurement noise covariance `R_\ell`. -/
  measCovStep_posDef : ∀ l : Fin (nT + 1), (measCovStep l).PosDef

namespace LinearGaussianAssimilation

variable {nT dS ns : ℕ} (M : LinearGaussianAssimilation nT dS ns)

/-! ### Evolution Semigroup and Trajectory-to-Noise Operator `L` -/

/-- Auxiliary forward propagation by `k` steps starting from time index `j`. -/
private def evolutionStepAux (j : ℕ) : ℕ → Matrix (Fin dS) (Fin dS) ℝ
  | 0 => 1
  | k + 1 =>
    if h : j + k < nT then
      M.forwardOp ⟨j + k, h⟩ * evolutionStepAux j k
    else
      0

/-- Multi-step evolution operator `M_{j \mapsto \ell}`: equals `1` when
`j = \ell`, the ordered product `M_{\ell-1 \mapsto \ell} \cdots M_{j \mapsto j+1}` when `j < \ell`,
and `0` when `\ell < j`. -/
def evolutionOp (j l : Fin (nT + 1)) : Matrix (Fin dS) (Fin dS) ℝ :=
  if j ≤ l then evolutionStepAux M j.1 (l.1 - j.1) else 0

@[simp]
theorem evolutionOp_self (l : Fin (nT + 1)) : M.evolutionOp l l = 1 := by
  simp [evolutionOp, evolutionStepAux]

theorem evolutionOp_of_gt {j l : Fin (nT + 1)} (h : l < j) : M.evolutionOp j l = 0 := by
  simp [evolutionOp, not_le.mpr h]

theorem evolutionOp_succ_right {j : Fin (nT + 1)} {l : Fin nT} (hjl : j ≤ l.castSucc) :
    M.evolutionOp j l.succ = M.forwardOp l * M.evolutionOp j l.castSucc := by
  have hjl' : j.1 ≤ l.1 := hjl
  have hsucc : j ≤ l.succ := Nat.le_succ_of_le hjl'
  have hsub : l.succ.1 - j.1 = (l.1 - j.1) + 1 := by
    simp only [Fin.val_succ]
    omega
  have hsum : j.1 + (l.1 - j.1) = l.1 := Nat.add_sub_of_le hjl'
  simp only [evolutionOp, hjl, hsucc, ↓reduceIte, hsub, evolutionStepAux, Fin.val_castSucc]
  have hlt : j.1 + (l.1 - j.1) < nT := by omega
  rw [dite_eq_left_of_eq_true (eq_true hlt)]
  congr 1
  ext; simp [hsum]

/-- Semigroup composition property `M_{k \mapsto \ell} M_{j \mapsto k} = M_{j \mapsto \ell}` for
`j ≤ k ≤ \ell`. -/
theorem evolutionOp_comp {j k l : Fin (nT + 1)} (hjk : j ≤ k) (hkl : k ≤ l) :
    M.evolutionOp k l * M.evolutionOp j k = M.evolutionOp j l := by
  obtain ⟨k', hk'⟩ := k
  obtain ⟨l', hl'⟩ := l
  change j.1 ≤ k' at hjk
  change k' ≤ l' at hkl
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
  induction d with
  | zero =>
    have heq : (⟨k' + 0, hl'⟩ : Fin (nT + 1)) = ⟨k', hk'⟩ := by
      ext; simp
    rw [heq, evolutionOp_self, Matrix.one_mul]
  | succ d ih =>
    have hlt_mid : k' + d < nT := by omega
    let mid : Fin nT := ⟨k' + d, hlt_mid⟩
    have hmid_succ : (⟨k' + (d + 1), hl'⟩ : Fin (nT + 1)) = mid.succ := by
      ext; simp [mid, Nat.add_assoc]
    have hjk_mid : j ≤ mid.castSucc := by
      change j.1 ≤ k' + d
      omega
    have hk_mid : (⟨k', hk'⟩ : Fin (nT + 1)) ≤ mid.castSucc := by
      change k' ≤ k' + d
      omega
    have hmid_cast : mid.castSucc = ⟨k' + d, Nat.lt_succ_of_lt hlt_mid⟩ := rfl
    rw [hmid_succ, M.evolutionOp_succ_right hk_mid, Matrix.mul_assoc, hmid_cast,
      ih (Nat.lt_succ_of_lt hlt_mid) (Nat.le_add_right k' d), ← hmid_cast,
      M.evolutionOp_succ_right hjk_mid]

/-- Trajectory-to-noise linear operator `L`. -/
def trajectoryDiffOp :
    Matrix (Fin (nT + 1) × Fin dS) (Fin (nT + 1) × Fin dS) ℝ :=
  fun p q ↦
    if p.1 = q.1 then
      (1 : Matrix (Fin dS) (Fin dS) ℝ) p.2 q.2
    else if h : q.1.1 + 1 = p.1.1 then
      -(M.forwardOp ⟨q.1.1, by omega⟩ p.2 q.2)
    else
      0

/-- Lower-triangular trajectory propagator `L⁻¹`. -/
def trajectoryPropagatorOp :
    Matrix (Fin (nT + 1) × Fin dS) (Fin (nT + 1) × Fin dS) ℝ :=
  fun p q ↦ M.evolutionOp q.1 p.1 p.2 q.2

theorem trajectoryDiffOp_apply_diag (l : Fin (nT + 1)) (a b : Fin dS) :
    M.trajectoryDiffOp (l, a) (l, b) = (1 : Matrix (Fin dS) (Fin dS) ℝ) a b := by
  simp [trajectoryDiffOp]

theorem trajectoryDiffOp_apply_subdiag (l : Fin nT) (a b : Fin dS) :
    M.trajectoryDiffOp (l.succ, a) (l.castSucc, b) = -(M.forwardOp l a b) := by
  have hne : l.succ ≠ l.castSucc := Fin.ne_of_val_ne (by simp)
  have hstep : l.castSucc.1 + 1 = l.succ.1 := by simp
  simp only [trajectoryDiffOp, hne, ↓reduceIte, dite_eq_left_of_eq_true (eq_true hstep)]
  congr 2

theorem trajectoryDiffOp_apply_eq_zero {i j : Fin (nT + 1)} (hne : i ≠ j)
    (hstep : j.1 + 1 ≠ i.1) (a b : Fin dS) :
    M.trajectoryDiffOp (i, a) (j, b) = 0 := by
  simp [trajectoryDiffOp, hne, hstep]

theorem trajectoryPropagatorOp_apply (i j : Fin (nT + 1)) (a b : Fin dS) :
    M.trajectoryPropagatorOp (i, a) (j, b) = M.evolutionOp j i a b := by
  simp [trajectoryPropagatorOp]

theorem evolutionOp_congr {nT dS ns ns' : ℕ}
    (M : LinearGaussianAssimilation nT dS ns)
    (M' : LinearGaussianAssimilation nT dS ns')
    (h : M.forwardOp = M'.forwardOp) (j l : Fin (nT + 1)) :
    M.evolutionOp j l = M'.evolutionOp j l := by
  have haux : ∀ (j0 k : ℕ), evolutionStepAux M j0 k = evolutionStepAux M' j0 k := by
    intro j0 k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [evolutionStepAux]
      split_ifs with hlt
      · rw [h, ih]
      · rfl
  simp only [evolutionOp]
  split_ifs
  · exact haux j.1 (l.1 - j.1)
  · rfl

theorem trajectoryPropagatorOp_congr {nT dS ns ns' : ℕ}
    (M : LinearGaussianAssimilation nT dS ns)
    (M' : LinearGaussianAssimilation nT dS ns')
    (h : M.forwardOp = M'.forwardOp) :
    M.trajectoryPropagatorOp = M'.trajectoryPropagatorOp := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [trajectoryPropagatorOp_apply, M.evolutionOp_congr M' h]


/-- Left inverse identity `L * L⁻¹ = 1`. -/
theorem trajectoryDiffOp_mul_trajectoryPropagatorOp :
    M.trajectoryDiffOp * M.trajectoryPropagatorOp = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Fin.cases ?_ ?_ i
  · rw [Finset.sum_eq_single (0 : Fin (nT + 1))]
    · simp only [trajectoryDiffOp_apply_diag, trajectoryPropagatorOp_apply,
        ← Matrix.mul_apply, Matrix.one_mul]
      by_cases hj0 : j = 0
      · subst hj0
        rw [evolutionOp_self]
        by_cases hab : a = b
        · subst hab; simp
        · have hne : ((0 : Fin (nT + 1)), a) ≠ (0, b) := fun h ↦ hab (congrArg Prod.snd h)
          rw [Matrix.one_apply_ne hab, Matrix.one_apply_ne hne]
      · have hpos : (0 : Fin (nT + 1)) < j := Fin.pos_of_ne_zero hj0
        have hne : ((0 : Fin (nT + 1)), a) ≠ (j, b) := fun h ↦ hj0 (congrArg Prod.fst h).symm
        rw [M.evolutionOp_of_gt hpos, Matrix.zero_apply, Matrix.one_apply_ne hne]
    · intro k _ hk0
      apply Finset.sum_eq_zero
      intro c _
      rw [M.trajectoryDiffOp_apply_eq_zero hk0.symm (by simp), zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · intro i'
    have hsplit :
        (∑ k : Fin (nT + 1), ∑ c : Fin dS,
          M.trajectoryDiffOp (i'.succ, a) (k, c) * M.trajectoryPropagatorOp (k, c) (j, b)) =
        (∑ c : Fin dS,
          M.trajectoryDiffOp (i'.succ, a) (i'.succ, c) *
            M.trajectoryPropagatorOp (i'.succ, c) (j, b)) +
        (∑ c : Fin dS,
          M.trajectoryDiffOp (i'.succ, a) (i'.castSucc, c) *
            M.trajectoryPropagatorOp (i'.castSucc, c) (j, b)) := by
      have hne_idx : i'.succ ≠ i'.castSucc := Fin.ne_of_val_ne (by simp)
      refine Finset.sum_eq_add i'.succ i'.castSucc hne_idx ?_ ?_ ?_
      · intro k _ hk_ne
        rcases hk_ne with ⟨h1, h2⟩
        apply Finset.sum_eq_zero
        intro c _
        have hstep : k.1 + 1 ≠ i'.succ.1 := by
          intro h
          apply h2
          ext
          simpa using h
        rw [M.trajectoryDiffOp_apply_eq_zero h1.symm hstep, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hsplit]
    simp only [trajectoryDiffOp_apply_diag, trajectoryDiffOp_apply_subdiag,
      trajectoryPropagatorOp_apply, ← Matrix.mul_apply, Matrix.one_mul, neg_mul,
      Finset.sum_neg_distrib, ← sub_eq_add_neg]
    by_cases hji : j ≤ i'.castSucc
    · have hij_ne : (i'.succ, a) ≠ (j, b) := by
        intro h
        have h1 : i'.succ = j := congrArg Prod.fst h
        have : i'.1 + 1 ≤ i'.1 := by
          have : i'.succ.1 ≤ i'.castSucc.1 := h1 ▸ hji
          simp at this
        omega
      rw [M.evolutionOp_succ_right hji, sub_self, Matrix.one_apply_ne hij_ne]
    · have hgt1 : i'.castSucc < j := not_le.mp hji
      have h_zero : (M.forwardOp i' * M.evolutionOp j i'.castSucc) a b = 0 := by
        rw [M.evolutionOp_of_gt hgt1, Matrix.mul_zero, Matrix.zero_apply]
      rw [h_zero, sub_zero]
      by_cases hji_succ : j = i'.succ
      · subst hji_succ
        rw [evolutionOp_self]
        by_cases hab : a = b
        · subst hab; simp
        · have hne : (i'.succ, a) ≠ (i'.succ, b) := fun h ↦ hab (congrArg Prod.snd h)
          rw [Matrix.one_apply_ne hab, Matrix.one_apply_ne hne]
      · have hgt2 : i'.succ < j := lt_of_le_of_ne (not_le.mp hji) (Ne.symm hji_succ)
        rw [M.evolutionOp_of_gt hgt2, Matrix.zero_apply]
        have hij_ne : (i'.succ, a) ≠ (j, b) := fun h ↦ hji_succ (congrArg Prod.fst h).symm
        simp [hij_ne]

/-- Right inverse identity `L⁻¹ * L = 1`. -/
theorem trajectoryPropagatorOp_mul_trajectoryDiffOp :
    M.trajectoryPropagatorOp * M.trajectoryDiffOp = 1 :=
  mul_eq_one_comm.mp M.trajectoryDiffOp_mul_trajectoryPropagatorOp

theorem isUnit_trajectoryDiffOp : IsUnit M.trajectoryDiffOp :=
  ⟨⟨M.trajectoryDiffOp, M.trajectoryPropagatorOp,
    M.trajectoryDiffOp_mul_trajectoryPropagatorOp,
    M.trajectoryPropagatorOp_mul_trajectoryDiffOp⟩, rfl⟩

theorem isUnit_trajectoryPropagatorOp : IsUnit M.trajectoryPropagatorOp :=
  ⟨⟨M.trajectoryPropagatorOp, M.trajectoryDiffOp,
    M.trajectoryPropagatorOp_mul_trajectoryDiffOp,
    M.trajectoryDiffOp_mul_trajectoryPropagatorOp⟩, rfl⟩

theorem inv_trajectoryDiffOp : M.trajectoryDiffOp⁻¹ = M.trajectoryPropagatorOp :=
  Matrix.inv_eq_right_inv M.trajectoryDiffOp_mul_trajectoryPropagatorOp

/-- Determinant identity `det L = 1`. -/
theorem det_trajectoryDiffOp : M.trajectoryDiffOp.det = 1 := by
  let e : (Fin (nT + 1) × Fin dS) ≃ Fin ((nT + 1) * dS) := finProdFinEquiv
  rw [← Matrix.det_transpose, ← Matrix.det_reindex_self e M.trajectoryDiffOpᵀ,
    Matrix.det_of_isUpperTriangular]
  · simp [trajectoryDiffOp]
  · intro i j hij
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply]
    obtain ⟨⟨ti, ai⟩, rfl⟩ := e.surjective i
    obtain ⟨⟨tj, aj⟩, rfl⟩ := e.surjective j
    simp only [Equiv.symm_apply_apply]
    have hlt : aj.1 + dS * tj.1 < ai.1 + dS * ti.1 := by
      simpa [e, finProdFinEquiv] using hij
    have htj_le : tj.1 ≤ ti.1 := by
      by_contra hgt
      push Not at hgt
      have h1 : dS * (ti.1 + 1) ≤ dS * tj.1 := Nat.mul_le_mul_left dS hgt
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega
    by_cases hteq : ti = tj
    · subst hteq
      have ha : aj.1 < ai.1 := by omega
      have hne_a : aj ≠ ai := Fin.ne_of_val_ne (Nat.ne_of_lt ha)
      rw [M.trajectoryDiffOp_apply_diag, Matrix.one_apply_ne hne_a]
    · have hne_t : tj ≠ ti := Ne.symm hteq
      have hstep : ti.1 + 1 ≠ tj.1 := by
        intro h
        have hti_lt : ti.1 < tj.1 := by omega
        exact absurd hti_lt (not_lt.mpr htj_le)
      exact M.trajectoryDiffOp_apply_eq_zero hne_t hstep aj ai

/-! ### Block Operators, Model Error Covariance, and Forecast Prior -/

/-- Block-diagonal observation operator `H = blkdiag(H_0, \dots, H_{n_T})`. -/
def obsOp : Matrix (Fin (nT + 1) × Fin ns) (Fin (nT + 1) × Fin dS) ℝ :=
  blockDiagSteps M.obsOpStep

theorem obsOp_def : M.obsOp = blockDiagSteps M.obsOpStep := by rfl

/-- Block-diagonal measurement noise covariance `\Gamma_R = blkdiag(R_0, \dots, R_{n_T})`. -/
def measCov : Matrix (Fin (nT + 1) × Fin ns) (Fin (nT + 1) × Fin ns) ℝ :=
  blockDiagSteps M.measCovStep

theorem measCov_def : M.measCov = blockDiagSteps M.measCovStep := by rfl

theorem posDef_measCov : M.measCov.PosDef :=
  posDef_blockDiagSteps M.measCovStep_posDef

/-- Joint mean vector `\mu_{\mathrm{mod}} = [(u_0^b)^\top, 0^\top]^\top`. -/
def modMean : Fin (nT + 1) × Fin dS → ℝ :=
  fun p ↦ if p.1 = 0 then M.backgroundMean p.2 else 0

theorem modMean_def :
    M.modMean = fun p ↦ if p.1 = 0 then M.backgroundMean p.2 else 0 := by rfl

/-- Step-wise covariance blocks `[B, Q_1, \dots, Q_{n_T}]` for `\Gamma_{\mathrm{mod}}`. -/
def modCovStep : Fin (nT + 1) → Matrix (Fin dS) (Fin dS) ℝ :=
  Fin.cases M.backgroundCov M.modelCovStep

theorem modCovStep_zero : M.modCovStep 0 = M.backgroundCov := by rfl

theorem modCovStep_succ (l : Fin nT) : M.modCovStep l.succ = M.modelCovStep l := by rfl

theorem modCovStep_posDef (l : Fin (nT + 1)) : (M.modCovStep l).PosDef :=
  Fin.cases M.backgroundCov_posDef M.modelCovStep_posDef l

/-- Joint prior/model covariance `\Gamma_{\mathrm{mod}} = blkdiag(B, Q_1, \dots, Q_{n_T})`. -/
def modCov : Matrix (Fin (nT + 1) × Fin dS) (Fin (nT + 1) × Fin dS) ℝ :=
  blockDiagSteps M.modCovStep

theorem modCov_def : M.modCov = blockDiagSteps M.modCovStep := by rfl

theorem posDef_modCov : M.modCov.PosDef :=
  posDef_blockDiagSteps M.modCovStep_posDef

/-- Forecast prior mean `u_{\mathrm{pr}} = L⁻¹ \mu_{\mathrm{mod}}`. -/
def priorMean : Fin (nT + 1) × Fin dS → ℝ :=
  M.trajectoryPropagatorOp *ᵥ M.modMean

theorem priorMean_def : M.priorMean = M.trajectoryPropagatorOp *ᵥ M.modMean := by rfl

/-- Forecast prior covariance `\Gamma_{\mathrm{pr}} = L⁻¹ \Gamma_{\mathrm{mod}} L⁻ᵀ`. -/
def priorCov : Matrix (Fin (nT + 1) × Fin dS) (Fin (nT + 1) × Fin dS) ℝ :=
  M.trajectoryPropagatorOp * M.modCov * M.trajectoryPropagatorOpᵀ

theorem priorCov_def :
    M.priorCov = M.trajectoryPropagatorOp * M.modCov * M.trajectoryPropagatorOpᵀ := by rfl

theorem posDef_priorCov : M.priorCov.PosDef := by
  have hmul :
      M.trajectoryPropagatorOp * M.modCov * M.trajectoryPropagatorOpᵀ =
        M.trajectoryPropagatorOp * M.modCov * M.trajectoryPropagatorOpᴴ := by
    simp [Matrix.conjTranspose_eq_transpose_of_trivial]
  change (M.trajectoryPropagatorOp * M.modCov * M.trajectoryPropagatorOpᵀ).PosDef
  rw [hmul]
  refine M.posDef_modCov.mul_mul_conjTranspose_same ?_
  intro u v huv
  have huv' : u ᵥ* M.trajectoryPropagatorOp = v ᵥ* M.trajectoryPropagatorOp := huv
  calc u = u ᵥ* 1 := by simp
    _ = u ᵥ* (M.trajectoryPropagatorOp * M.trajectoryDiffOp) := by
        rw [M.trajectoryPropagatorOp_mul_trajectoryDiffOp]
    _ = (u ᵥ* M.trajectoryPropagatorOp) ᵥ* M.trajectoryDiffOp := by
        rw [Matrix.vecMul_vecMul]
    _ = (v ᵥ* M.trajectoryPropagatorOp) ᵥ* M.trajectoryDiffOp := by rw [huv']
    _ = v ᵥ* (M.trajectoryPropagatorOp * M.trajectoryDiffOp) := by
        rw [← Matrix.vecMul_vecMul]
    _ = v ᵥ* 1 := by rw [M.trajectoryPropagatorOp_mul_trajectoryDiffOp]
    _ = v := by simp

/-- Precision formula `\Gamma_{\mathrm{pr}}^{-1} = L^\top \Gamma_{\mathrm{mod}}^{-1} L`. -/
theorem inv_priorCov :
    M.priorCov⁻¹ = M.trajectoryDiffOpᵀ * M.modCov⁻¹ * M.trajectoryDiffOp := by
  apply Matrix.inv_eq_right_inv
  calc (M.trajectoryPropagatorOp * M.modCov * M.trajectoryPropagatorOpᵀ) *
        (M.trajectoryDiffOpᵀ * M.modCov⁻¹ * M.trajectoryDiffOp)
      = M.trajectoryPropagatorOp * M.modCov *
          ((M.trajectoryPropagatorOpᵀ * M.trajectoryDiffOpᵀ) * M.modCov⁻¹) *
          M.trajectoryDiffOp := by
        simp only [Matrix.mul_assoc]
    _ = M.trajectoryPropagatorOp * (M.modCov * M.modCov⁻¹) * M.trajectoryDiffOp := by
        rw [← Matrix.transpose_mul, M.trajectoryDiffOp_mul_trajectoryPropagatorOp,
          Matrix.transpose_one, Matrix.one_mul]
        simp only [Matrix.mul_assoc]
    _ = M.trajectoryPropagatorOp * M.trajectoryDiffOp := by
        rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr M.posDef_modCov.det_pos.ne'),
          Matrix.mul_one]
    _ = 1 := M.trajectoryPropagatorOp_mul_trajectoryDiffOp

theorem det_priorCov : M.priorCov.det = M.modCov.det := by
  have hdet_inv : M.trajectoryPropagatorOp.det = 1 := by
    have hmul : (M.trajectoryDiffOp * M.trajectoryPropagatorOp).det = 1 := by
      rw [M.trajectoryDiffOp_mul_trajectoryPropagatorOp, Matrix.det_one]
    rw [Matrix.det_mul, M.det_trajectoryDiffOp, one_mul] at hmul
    exact hmul
  simp only [priorCov, Matrix.det_mul, Matrix.det_transpose, hdet_inv, one_mul, mul_one]

/-- Pushforward Gaussian law `u = L⁻¹ p ~ \mathcal{N}(u_{\mathrm{pr}}, \Gamma_{\mathrm{pr}})`
from `p ~ \mathcal{N}(\mu_{\mathrm{mod}}, \Gamma_{\mathrm{mod}})`. -/
theorem map_propagator_modMeasure :
    (ProbabilityTheory.multivariateGaussian
        (WithLp.toLp 2 M.modMean) M.modCov).map
      (fun p ↦ M.trajectoryPropagatorOp.toEuclideanLin p) =
    ProbabilityTheory.multivariateGaussian
      (WithLp.toLp 2 M.priorMean) M.priorCov := by
  have h := TauCeti.Probability.map_affine_multivariateGaussian
    (WithLp.toLp 2 M.modMean) M.posDef_modCov.posSemidef
    M.trajectoryPropagatorOp (0 : EuclideanSpace ℝ (Fin (nT + 1) × Fin dS))
  have hmean : M.trajectoryPropagatorOp.toEuclideanLin (WithLp.toLp 2 M.modMean) =
      WithLp.toLp 2 M.priorMean := by
    ext p
    simp [Matrix.toEuclideanLin, priorMean]
  simpa [hmean, priorCov] using h

/-! ### WC4D-Var Variational Objective and Bayesian Posterior -/

/-- WC4D-Var variational objective `\mathcal{J}_{\mathrm{WC}}(u)`. -/
def wcObjective (y : Fin (nT + 1) × Fin ns → ℝ) (u : Fin (nT + 1) × Fin dS → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (u - M.priorMean) ⬝ᵥ (M.priorCov⁻¹ *ᵥ (u - M.priorMean)) +
    (1 / 2 : ℝ) * (M.obsOp *ᵥ u - y) ⬝ᵥ (M.measCov⁻¹ *ᵥ (M.obsOp *ᵥ u - y))

/-- Action of `L` at the initial step `\ell = 0`: `(L u)_0 = u_0`. -/
theorem trajectoryDiffOp_mulVec_apply_zero (u : Fin (nT + 1) × Fin dS → ℝ) (a : Fin dS) :
    (M.trajectoryDiffOp *ᵥ u) (0, a) = u (0, a) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (0 : Fin (nT + 1))]
  · simp [trajectoryDiffOp_apply_diag, Matrix.one_apply]
  · intro j _ hj0
    apply Finset.sum_eq_zero
    intro b _
    rw [M.trajectoryDiffOp_apply_eq_zero hj0.symm (by simp), zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Action of `L` at step `\ell + 1`: `(L u)_{\ell+1} = u_{\ell+1} - M_{\ell \mapsto \ell+1}
u_\ell`. -/
theorem trajectoryDiffOp_mulVec_apply_succ (u : Fin (nT + 1) × Fin dS → ℝ) (l : Fin nT)
    (a : Fin dS) :
    (M.trajectoryDiffOp *ᵥ u) (l.succ, a) =
      u (l.succ, a) - (M.forwardOp l *ᵥ fun b ↦ u (l.castSucc, b)) a := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hne : l.succ ≠ l.castSucc := Fin.ne_of_val_ne (by simp)
  have hsplit :
      (∑ k : Fin (nT + 1), ∑ b : Fin dS, M.trajectoryDiffOp (l.succ, a) (k, b) * u (k, b)) =
        (∑ b : Fin dS, M.trajectoryDiffOp (l.succ, a) (l.succ, b) * u (l.succ, b)) +
          ∑ b : Fin dS, M.trajectoryDiffOp (l.succ, a) (l.castSucc, b) * u (l.castSucc, b) := by
    refine Finset.sum_eq_add l.succ l.castSucc hne ?_ ?_ ?_
    · intro k _ hk
      apply Finset.sum_eq_zero
      intro b _
      have hstep : k.1 + 1 ≠ l.succ.1 := by
        intro h; apply hk.2; ext; simpa using h
      rw [M.trajectoryDiffOp_apply_eq_zero hk.1.symm hstep, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hsplit]
  simp only [trajectoryDiffOp_apply_diag, trajectoryDiffOp_apply_subdiag, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, neg_mul,
    Finset.sum_neg_distrib, ← sub_eq_add_neg, Matrix.mulVec, dotProduct]

/-- Action of `L⁻¹` (`u = L⁻¹ p`): `u_\ell = ∑_{j \le \ell} M_{j \mapsto \ell} p_j`. -/
theorem trajectoryPropagatorOp_mulVec_apply (p : Fin (nT + 1) × Fin dS → ℝ)
    (l : Fin (nT + 1)) (a : Fin dS) :
    (M.trajectoryPropagatorOp *ᵥ p) (l, a) =
      ∑ j : Fin (nT + 1), (M.evolutionOp j l *ᵥ fun b ↦ p (j, b)) a := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [trajectoryPropagatorOp_apply, Matrix.mulVec, dotProduct]

/-- Expanded three-term form of the WC4D-Var variational objective `\mathcal{J}_{\mathrm{WC}}(u)`
matching `\label{def:Jwc}` (`2back.tex:119-123`). -/
theorem wcObjective_eq_expanded (y : Fin (nT + 1) × Fin ns → ℝ) (u : Fin (nT + 1) × Fin dS → ℝ) :
    M.wcObjective y u =
      (1 / 2 : ℝ) * ((fun a ↦ u (0, a)) - M.backgroundMean) ⬝ᵥ
          (M.backgroundCov⁻¹ *ᵥ ((fun a ↦ u (0, a)) - M.backgroundMean)) +
        (1 / 2 : ℝ) * ∑ l : Fin (nT + 1),
          (M.obsOpStep l *ᵥ (fun a ↦ u (l, a)) - fun i ↦ y (l, i)) ⬝ᵥ
            ((M.measCovStep l)⁻¹ *ᵥ
              (M.obsOpStep l *ᵥ (fun a ↦ u (l, a)) - fun i ↦ y (l, i))) +
        (1 / 2 : ℝ) * ∑ l : Fin nT,
          ((fun a ↦ u (l.succ, a)) - M.forwardOp l *ᵥ (fun a ↦ u (l.castSucc, a))) ⬝ᵥ
            ((M.modelCovStep l)⁻¹ *ᵥ
              ((fun a ↦ u (l.succ, a)) - M.forwardOp l *ᵥ (fun a ↦ u (l.castSucc, a)))) := by
  have hquad_block : ∀ {p : ℕ} (A : Fin (nT + 1) → Matrix (Fin p) (Fin p) ℝ)
      (v : Fin (nT + 1) × Fin p → ℝ),
      v ⬝ᵥ (blockDiagSteps A *ᵥ v) =
        ∑ l : Fin (nT + 1), (fun a ↦ v (l, a)) ⬝ᵥ (A l *ᵥ fun a ↦ v (l, a)) := by
    intro p A v
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, blockDiagSteps_apply]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    rw [Finset.sum_eq_single l]
    · simp
    · intro k _ hkl
      apply Finset.sum_eq_zero
      intro b _
      simp [hkl.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hdiff_prior :
      M.trajectoryDiffOp *ᵥ (u - M.priorMean) = M.trajectoryDiffOp *ᵥ u - M.modMean := by
    rw [Matrix.mulVec_sub, M.priorMean_def, Matrix.mulVec_mulVec,
      M.trajectoryDiffOp_mul_trajectoryPropagatorOp, Matrix.one_mulVec]
  have hmod_inv : M.modCov⁻¹ = blockDiagSteps (fun l ↦ (M.modCovStep l)⁻¹) := by
    rw [M.modCov_def, blockDiagSteps_inv]
    exact fun l ↦ isUnit_iff_ne_zero.mpr (M.modCovStep_posDef l).det_pos.ne'
  have hmeas_inv : M.measCov⁻¹ = blockDiagSteps (fun l ↦ (M.measCovStep l)⁻¹) := by
    rw [M.measCov_def, blockDiagSteps_inv]
    exact fun l ↦ isUnit_iff_ne_zero.mpr (M.measCovStep_posDef l).det_pos.ne'
  have hprior_term :
      (u - M.priorMean) ⬝ᵥ (M.priorCov⁻¹ *ᵥ (u - M.priorMean)) =
        ((fun a ↦ u (0, a)) - M.backgroundMean) ⬝ᵥ
            (M.backgroundCov⁻¹ *ᵥ ((fun a ↦ u (0, a)) - M.backgroundMean)) +
          ∑ l : Fin nT,
            ((fun a ↦ u (l.succ, a)) - M.forwardOp l *ᵥ (fun a ↦ u (l.castSucc, a))) ⬝ᵥ
              ((M.modelCovStep l)⁻¹ *ᵥ
                ((fun a ↦ u (l.succ, a)) - M.forwardOp l *ᵥ (fun a ↦ u (l.castSucc, a)))) := by
    calc (u - M.priorMean) ⬝ᵥ (M.priorCov⁻¹ *ᵥ (u - M.priorMean))
        = (u - M.priorMean) ⬝ᵥ
            ((M.trajectoryDiffOpᵀ * M.modCov⁻¹ * M.trajectoryDiffOp) *ᵥ (u - M.priorMean)) := by
          rw [M.inv_priorCov]
      _ = (M.trajectoryDiffOp *ᵥ (u - M.priorMean)) ⬝ᵥ
            (M.modCov⁻¹ *ᵥ (M.trajectoryDiffOp *ᵥ (u - M.priorMean))) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
            Matrix.vecMul_transpose, dotProduct_comm]
      _ = (M.trajectoryDiffOp *ᵥ u - M.modMean) ⬝ᵥ
            (blockDiagSteps (fun l ↦ (M.modCovStep l)⁻¹) *ᵥ
              (M.trajectoryDiffOp *ᵥ u - M.modMean)) := by
          rw [hdiff_prior, hmod_inv]
      _ = ∑ l : Fin (nT + 1),
            (fun a ↦ (M.trajectoryDiffOp *ᵥ u - M.modMean) (l, a)) ⬝ᵥ
              ((M.modCovStep l)⁻¹ *ᵥ fun a ↦ (M.trajectoryDiffOp *ᵥ u - M.modMean) (l, a)) :=
          hquad_block _ _
      _ = _ := by
          rw [Fin.sum_univ_succ]
          congr 1
          · have hv0 : (fun a ↦ (M.trajectoryDiffOp *ᵥ u - M.modMean) (0, a)) =
                (fun a ↦ u (0, a)) - M.backgroundMean := by
              ext a
              simp [M.trajectoryDiffOp_mulVec_apply_zero, M.modMean_def]
            rw [hv0, M.modCovStep_zero]
          · refine Finset.sum_congr rfl fun l _ ↦ ?_
            have hv : (fun a ↦ (M.trajectoryDiffOp *ᵥ u - M.modMean) (l.succ, a)) =
                (fun a ↦ u (l.succ, a)) - M.forwardOp l *ᵥ fun b ↦ u (l.castSucc, b) := by
              ext a
              simp [M.trajectoryDiffOp_mulVec_apply_succ, M.modMean_def]
            rw [hv, M.modCovStep_succ]
  have hobs_vec : ∀ l : Fin (nT + 1),
      (fun i ↦ (M.obsOp *ᵥ u - y) (l, i)) =
        M.obsOpStep l *ᵥ (fun a ↦ u (l, a)) - fun i ↦ y (l, i) := by
    intro l
    ext i
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, M.obsOp_def,
      blockDiagSteps_apply]
    rw [Finset.sum_eq_single l]
    · simp
    · intro k _ hkl
      apply Finset.sum_eq_zero
      intro b _
      simp [hkl.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hobs_term :
      (M.obsOp *ᵥ u - y) ⬝ᵥ (M.measCov⁻¹ *ᵥ (M.obsOp *ᵥ u - y)) =
        ∑ l : Fin (nT + 1),
          (M.obsOpStep l *ᵥ (fun a ↦ u (l, a)) - fun i ↦ y (l, i)) ⬝ᵥ
            ((M.measCovStep l)⁻¹ *ᵥ
              (M.obsOpStep l *ᵥ (fun a ↦ u (l, a)) - fun i ↦ y (l, i))) := by
    rw [hmeas_inv, hquad_block]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hobs_vec l]
  rw [wcObjective, hprior_term, hobs_term]
  ring

/-- WC4D-Var posterior precision matrix `\Gamma_{\mathrm{post}}^{-1} = H^\top \Gamma_R^{-1} H +
\Gamma_{\mathrm{pr}}^{-1}`. -/
def wcPostPrecision : Matrix (Fin (nT + 1) × Fin dS) (Fin (nT + 1) × Fin dS) ℝ :=
  M.obsOpᵀ * M.measCov⁻¹ * M.obsOp + M.priorCov⁻¹

theorem wcPostPrecision_def :
    M.wcPostPrecision = M.obsOpᵀ * M.measCov⁻¹ * M.obsOp + M.priorCov⁻¹ := by rfl

theorem posDef_wcPostPrecision : M.wcPostPrecision.PosDef := by
  have hobs : (M.obsOpᵀ * M.measCov⁻¹ * M.obsOp).PosSemidef := by
    have h := M.posDef_measCov.inv.posSemidef.conjTranspose_mul_mul_same M.obsOp
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  rw [wcPostPrecision, add_comm (M.obsOpᵀ * M.measCov⁻¹ * M.obsOp) M.priorCov⁻¹]
  exact M.posDef_priorCov.inv.add_posSemidef hobs

/-- WC4D-Var posterior covariance matrix `\Gamma_{\mathrm{post}}`. -/
def wcPostCov : Matrix (Fin (nT + 1) × Fin dS) (Fin (nT + 1) × Fin dS) ℝ :=
  M.wcPostPrecision⁻¹

theorem wcPostCov_def : M.wcPostCov = M.wcPostPrecision⁻¹ := by rfl

theorem posDef_wcPostCov : M.wcPostCov.PosDef :=
  M.posDef_wcPostPrecision.inv

/-- WC4D-Var posterior mean `u_{\mathrm{post}} = \Gamma_{\mathrm{post}}(H^\top \Gamma_R^{-1} y +
\Gamma_{\mathrm{pr}}^{-1} u_{\mathrm{pr}})`. -/
def wcPostMean (y : Fin (nT + 1) × Fin ns → ℝ) : Fin (nT + 1) × Fin dS → ℝ :=
  M.wcPostCov *ᵥ (M.obsOpᵀ *ᵥ (M.measCov⁻¹ *ᵥ y) + M.priorCov⁻¹ *ᵥ M.priorMean)

theorem wcPostMean_def (y : Fin (nT + 1) × Fin ns → ℝ) :
    M.wcPostMean y =
      M.wcPostCov *ᵥ (M.obsOpᵀ *ᵥ (M.measCov⁻¹ *ᵥ y) + M.priorCov⁻¹ *ᵥ M.priorMean) := by rfl

private lemma symm_quad_sub {ι : Type*} [Fintype ι] {P : Matrix ι ι ℝ} (hP : P.IsSymm)
    (x x0 : ι → ℝ) :
    x ⬝ᵥ (P *ᵥ x) - x0 ⬝ᵥ (P *ᵥ x0) =
      (x - x0) ⬝ᵥ (P *ᵥ (x - x0)) + 2 * ((x - x0) ⬝ᵥ (P *ᵥ x0)) := by
  have hcross : x0 ⬝ᵥ (P *ᵥ (x - x0)) = (x - x0) ⬝ᵥ (P *ᵥ x0) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP.eq, dotProduct_comm]
  have hx : x = (x - x0) + x0 := (sub_add_cancel x x0).symm
  conv_lhs => rw [hx]
  simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add]
  linarith

private lemma dot_mulVec_left {m n : Type*} [Fintype m] [Fintype n] (H : Matrix m n ℝ)
    (x : n → ℝ) (y : m → ℝ) :
    (H *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Hᵀ *ᵥ y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private lemma quad_conj_mulVec {m n : Type*} [Fintype m] [Fintype n] (H : Matrix m n ℝ)
    (P : Matrix m m ℝ) (x : n → ℝ) :
    (H *ᵥ x) ⬝ᵥ (P *ᵥ (H *ᵥ x)) = x ⬝ᵥ ((Hᵀ * P * H) *ᵥ x) := by
  rw [dot_mulVec_left, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- Quadratic completion identity showing that `u_{\mathrm{post}}` is the unique global minimizer
of `\mathcal{J}_{\mathrm{WC}}` with Hessian `\Gamma_{\mathrm{post}}^{-1}`. -/
theorem wcObjective_sub_min (y : Fin (nT + 1) × Fin ns → ℝ) (u : Fin (nT + 1) × Fin dS → ℝ) :
    M.wcObjective y u - M.wcObjective y (M.wcPostMean y) =
      (1 / 2 : ℝ) * (u - M.wcPostMean y) ⬝ᵥ (M.wcPostPrecision *ᵥ (u - M.wcPostMean y)) := by
  set up := M.wcPostMean y
  have h1 :
      (u - M.priorMean) ⬝ᵥ (M.priorCov⁻¹ *ᵥ (u - M.priorMean)) -
        (up - M.priorMean) ⬝ᵥ (M.priorCov⁻¹ *ᵥ (up - M.priorMean)) =
      (u - up) ⬝ᵥ (M.priorCov⁻¹ *ᵥ (u - up)) +
        2 * ((u - up) ⬝ᵥ (M.priorCov⁻¹ *ᵥ (up - M.priorMean))) := by
    have h := symm_quad_sub M.posDef_priorCov.inv.isHermitian.isSymm
      (u - M.priorMean) (up - M.priorMean)
    have hdiff : (u - M.priorMean) - (up - M.priorMean) = u - up := sub_sub_sub_cancel_right u up _
    rwa [hdiff] at h
  have h2 :
      (M.obsOp *ᵥ u - y) ⬝ᵥ (M.measCov⁻¹ *ᵥ (M.obsOp *ᵥ u - y)) -
        (M.obsOp *ᵥ up - y) ⬝ᵥ (M.measCov⁻¹ *ᵥ (M.obsOp *ᵥ up - y)) =
      (u - up) ⬝ᵥ ((M.obsOpᵀ * M.measCov⁻¹ * M.obsOp) *ᵥ (u - up)) +
        2 * ((u - up) ⬝ᵥ (M.obsOpᵀ *ᵥ (M.measCov⁻¹ *ᵥ (M.obsOp *ᵥ up - y)))) := by
    have h := symm_quad_sub M.posDef_measCov.inv.isHermitian.isSymm
      (M.obsOp *ᵥ u - y) (M.obsOp *ᵥ up - y)
    have hdiff : (M.obsOp *ᵥ u - y) - (M.obsOp *ᵥ up - y) = M.obsOp *ᵥ (u - up) := by
      rw [sub_sub_sub_cancel_right, Matrix.mulVec_sub]
    rw [hdiff, quad_conj_mulVec, dot_mulVec_left] at h
    exact h
  have hgrad :
      M.priorCov⁻¹ *ᵥ (up - M.priorMean) +
        M.obsOpᵀ *ᵥ (M.measCov⁻¹ *ᵥ (M.obsOp *ᵥ up - y)) = 0 := by
    have hlin :
        M.priorCov⁻¹ *ᵥ (up - M.priorMean) +
          M.obsOpᵀ *ᵥ (M.measCov⁻¹ *ᵥ (M.obsOp *ᵥ up - y)) =
          M.wcPostPrecision *ᵥ up -
            (M.obsOpᵀ *ᵥ (M.measCov⁻¹ *ᵥ y) + M.priorCov⁻¹ *ᵥ M.priorMean) := by
      simp only [wcPostPrecision, Matrix.add_mulVec, Matrix.mulVec_sub, ← Matrix.mulVec_mulVec]
      abel
    rw [hlin]
    have hcancel : M.wcPostPrecision *ᵥ up =
        M.obsOpᵀ *ᵥ (M.measCov⁻¹ *ᵥ y) + M.priorCov⁻¹ *ᵥ M.priorMean := by
      dsimp only [up, wcPostMean, wcPostCov]
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr M.posDef_wcPostPrecision.det_pos.ne'),
        Matrix.one_mulVec]
    rw [hcancel, sub_self]
  have hcross_zero :
      (u - up) ⬝ᵥ (M.priorCov⁻¹ *ᵥ (up - M.priorMean)) +
        (u - up) ⬝ᵥ (M.obsOpᵀ *ᵥ (M.measCov⁻¹ *ᵥ (M.obsOp *ᵥ up - y))) = 0 := by
    rw [← dotProduct_add, hgrad, dotProduct_zero]
  have hquad_sum :
      (u - up) ⬝ᵥ (M.priorCov⁻¹ *ᵥ (u - up)) +
        (u - up) ⬝ᵥ ((M.obsOpᵀ * M.measCov⁻¹ * M.obsOp) *ᵥ (u - up)) =
      (u - up) ⬝ᵥ (M.wcPostPrecision *ᵥ (u - up)) := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, wcPostPrecision,
      add_comm M.priorCov⁻¹ (M.obsOpᵀ * M.measCov⁻¹ * M.obsOp)]
  simp only [wcObjective]
  linarith

/-! ### SC4D-Var Variational Objective and Bayesian Posterior -/

/-- Strong-constraint trajectory `u_\ell = M_{0 \mapsto \ell} u_0` generated by an initial state
`u_0`. -/
def scTrajectory (u0 : Fin dS → ℝ) : Fin (nT + 1) × Fin dS → ℝ :=
  fun p ↦ (M.evolutionOp 0 p.1 *ᵥ u0) p.2

theorem scTrajectory_zero (u0 : Fin dS → ℝ) (a : Fin dS) :
    M.scTrajectory u0 (0, a) = u0 a := by
  simp [scTrajectory]

theorem scTrajectory_succ (u0 : Fin dS → ℝ) (l : Fin nT) :
    (fun a ↦ M.scTrajectory u0 (l.succ, a)) =
      M.forwardOp l *ᵥ (fun a ↦ M.scTrajectory u0 (l.castSucc, a)) := by
  ext a
  simp only [scTrajectory]
  rw [M.evolutionOp_succ_right (Fin.zero_le _), ← Matrix.mulVec_mulVec]

/-- SC4D-Var variational objective `\mathcal{J}_{\mathrm{SC}}(u_0)`. -/
def scObjective (y : Fin (nT + 1) × Fin ns → ℝ) (u0 : Fin dS → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (u0 - M.backgroundMean) ⬝ᵥ (M.backgroundCov⁻¹ *ᵥ (u0 - M.backgroundMean)) +
    (1 / 2 : ℝ) * ∑ l : Fin (nT + 1),
      (M.obsOpStep l *ᵥ (M.evolutionOp 0 l *ᵥ u0) - fun i ↦ y (l, i)) ⬝ᵥ
        ((M.measCovStep l)⁻¹ *ᵥ
          (M.obsOpStep l *ᵥ (M.evolutionOp 0 l *ᵥ u0) - fun i ↦ y (l, i)))

/-- SC4D-Var posterior precision matrix `\Gamma_{\mathrm{sc,post}}^{-1} = B^{-1} +
\sum_{\ell=0}^{n_T} (H_\ell M_{0\mapsto\ell})^\top R_\ell^{-1} (H_\ell M_{0\mapsto\ell})`. -/
def scPostPrecision : Matrix (Fin dS) (Fin dS) ℝ :=
  M.backgroundCov⁻¹ +
    ∑ l : Fin (nT + 1),
      (M.obsOpStep l * M.evolutionOp 0 l)ᵀ * (M.measCovStep l)⁻¹ *
        (M.obsOpStep l * M.evolutionOp 0 l)

theorem scPostPrecision_def :
    M.scPostPrecision =
      M.backgroundCov⁻¹ +
        ∑ l : Fin (nT + 1),
          (M.obsOpStep l * M.evolutionOp 0 l)ᵀ * (M.measCovStep l)⁻¹ *
            (M.obsOpStep l * M.evolutionOp 0 l) := by rfl

theorem posDef_scPostPrecision : M.scPostPrecision.PosDef := by
  have hsum :
      (∑ l : Fin (nT + 1),
        (M.obsOpStep l * M.evolutionOp 0 l)ᵀ * (M.measCovStep l)⁻¹ *
          (M.obsOpStep l * M.evolutionOp 0 l)).PosSemidef := by
    refine Finset.sum_induction _ (fun A : Matrix (Fin dS) (Fin dS) ℝ ↦ A.PosSemidef)
      (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun l _ ↦ ?_
    have h := (M.measCovStep_posDef l).inv.posSemidef.conjTranspose_mul_mul_same
      (M.obsOpStep l * M.evolutionOp 0 l)
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  exact M.backgroundCov_posDef.inv.add_posSemidef hsum

/-- SC4D-Var posterior covariance `\Gamma_{\mathrm{sc,post}}`. -/
def scPostCov : Matrix (Fin dS) (Fin dS) ℝ :=
  M.scPostPrecision⁻¹

theorem scPostCov_def : M.scPostCov = M.scPostPrecision⁻¹ := by rfl

theorem posDef_scPostCov : M.scPostCov.PosDef :=
  M.posDef_scPostPrecision.inv

/-- SC4D-Var posterior mean `u_{0,\mathrm{sc}}^{\mathrm{post}}`. -/
def scPostMean (y : Fin (nT + 1) × Fin ns → ℝ) : Fin dS → ℝ :=
  M.scPostCov *ᵥ
    (M.backgroundCov⁻¹ *ᵥ M.backgroundMean +
      ∑ l : Fin (nT + 1),
        (M.obsOpStep l * M.evolutionOp 0 l)ᵀ *ᵥ
          ((M.measCovStep l)⁻¹ *ᵥ fun i ↦ y (l, i)))

theorem scPostMean_def (y : Fin (nT + 1) × Fin ns → ℝ) :
    M.scPostMean y =
      M.scPostCov *ᵥ
        (M.backgroundCov⁻¹ *ᵥ M.backgroundMean +
          ∑ l : Fin (nT + 1),
            (M.obsOpStep l * M.evolutionOp 0 l)ᵀ *ᵥ
              ((M.measCovStep l)⁻¹ *ᵥ fun i ↦ y (l, i))) := by rfl

/-- Quadratic completion identity showing that `u_{0,\mathrm{sc}}^{\mathrm{post}}` minimizes
`\mathcal{J}_{\mathrm{SC}}` with Hessian `\Gamma_{\mathrm{sc,post}}^{-1}`. -/
theorem scObjective_sub_min (y : Fin (nT + 1) × Fin ns → ℝ) (u0 : Fin dS → ℝ) :
    M.scObjective y u0 - M.scObjective y (M.scPostMean y) =
      (1 / 2 : ℝ) * (u0 - M.scPostMean y) ⬝ᵥ (M.scPostPrecision *ᵥ (u0 - M.scPostMean y)) := by
  set up := M.scPostMean y
  have h1 :
      (u0 - M.backgroundMean) ⬝ᵥ (M.backgroundCov⁻¹ *ᵥ (u0 - M.backgroundMean)) -
        (up - M.backgroundMean) ⬝ᵥ (M.backgroundCov⁻¹ *ᵥ (up - M.backgroundMean)) =
      (u0 - up) ⬝ᵥ (M.backgroundCov⁻¹ *ᵥ (u0 - up)) +
        2 * ((u0 - up) ⬝ᵥ (M.backgroundCov⁻¹ *ᵥ (up - M.backgroundMean))) := by
    have h := symm_quad_sub M.backgroundCov_posDef.inv.isHermitian.isSymm
      (u0 - M.backgroundMean) (up - M.backgroundMean)
    have hdiff : (u0 - M.backgroundMean) - (up - M.backgroundMean) = u0 - up :=
      sub_sub_sub_cancel_right u0 up _
    rwa [hdiff] at h
  have hstep : ∀ l : Fin (nT + 1),
      (M.obsOpStep l *ᵥ (M.evolutionOp 0 l *ᵥ u0) - fun i ↦ y (l, i)) ⬝ᵥ
        ((M.measCovStep l)⁻¹ *ᵥ
          (M.obsOpStep l *ᵥ (M.evolutionOp 0 l *ᵥ u0) - fun i ↦ y (l, i))) -
      (M.obsOpStep l *ᵥ (M.evolutionOp 0 l *ᵥ up) - fun i ↦ y (l, i)) ⬝ᵥ
        ((M.measCovStep l)⁻¹ *ᵥ
          (M.obsOpStep l *ᵥ (M.evolutionOp 0 l *ᵥ up) - fun i ↦ y (l, i))) =
      (u0 - up) ⬝ᵥ
        (((M.obsOpStep l * M.evolutionOp 0 l)ᵀ * (M.measCovStep l)⁻¹ *
          (M.obsOpStep l * M.evolutionOp 0 l)) *ᵥ (u0 - up)) +
      2 * ((u0 - up) ⬝ᵥ
        ((M.obsOpStep l * M.evolutionOp 0 l)ᵀ *ᵥ
          ((M.measCovStep l)⁻¹ *ᵥ
            (M.obsOpStep l *ᵥ (M.evolutionOp 0 l *ᵥ up) - fun i ↦ y (l, i))))) := by
    intro l
    set Al := M.obsOpStep l * M.evolutionOp 0 l
    have hmul_u0 : M.obsOpStep l *ᵥ (M.evolutionOp 0 l *ᵥ u0) = Al *ᵥ u0 := by
      simp [Al, Matrix.mulVec_mulVec]
    have hmul_up : M.obsOpStep l *ᵥ (M.evolutionOp 0 l *ᵥ up) = Al *ᵥ up := by
      simp [Al, Matrix.mulVec_mulVec]
    rw [hmul_u0, hmul_up]
    have h := symm_quad_sub (M.measCovStep_posDef l).inv.isHermitian.isSymm
      (Al *ᵥ u0 - fun i ↦ y (l, i)) (Al *ᵥ up - fun i ↦ y (l, i))
    have hdiff : (Al *ᵥ u0 - fun i ↦ y (l, i)) - (Al *ᵥ up - fun i ↦ y (l, i)) =
        Al *ᵥ (u0 - up) := by
      rw [sub_sub_sub_cancel_right, Matrix.mulVec_sub]
    rw [hdiff, quad_conj_mulVec, dot_mulVec_left] at h
    exact h
  have hsum_steps :
      (∑ l : Fin (nT + 1),
        (M.obsOpStep l *ᵥ (M.evolutionOp 0 l *ᵥ u0) - fun i ↦ y (l, i)) ⬝ᵥ
          ((M.measCovStep l)⁻¹ *ᵥ
            (M.obsOpStep l *ᵥ (M.evolutionOp 0 l *ᵥ u0) - fun i ↦ y (l, i)))) -
      (∑ l : Fin (nT + 1),
        (M.obsOpStep l *ᵥ (M.evolutionOp 0 l *ᵥ up) - fun i ↦ y (l, i)) ⬝ᵥ
          ((M.measCovStep l)⁻¹ *ᵥ
            (M.obsOpStep l *ᵥ (M.evolutionOp 0 l *ᵥ up) - fun i ↦ y (l, i)))) =
      (u0 - up) ⬝ᵥ
        ((∑ l : Fin (nT + 1),
          (M.obsOpStep l * M.evolutionOp 0 l)ᵀ * (M.measCovStep l)⁻¹ *
            (M.obsOpStep l * M.evolutionOp 0 l)) *ᵥ (u0 - up)) +
      2 * ((u0 - up) ⬝ᵥ
        (∑ l : Fin (nT + 1),
          (M.obsOpStep l * M.evolutionOp 0 l)ᵀ *ᵥ
            ((M.measCovStep l)⁻¹ *ᵥ
              (M.obsOpStep l *ᵥ (M.evolutionOp 0 l *ᵥ up) - fun i ↦ y (l, i))))) := by
    rw [← Finset.sum_sub_distrib]
    simp only [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Matrix.sum_mulVec, dotProduct_sum, dotProduct_sum]
  have hgrad :
      M.backgroundCov⁻¹ *ᵥ (up - M.backgroundMean) +
        ∑ l : Fin (nT + 1),
          (M.obsOpStep l * M.evolutionOp 0 l)ᵀ *ᵥ
            ((M.measCovStep l)⁻¹ *ᵥ
              (M.obsOpStep l *ᵥ (M.evolutionOp 0 l *ᵥ up) - fun i ↦ y (l, i))) = 0 := by
    have hstep_lin : ∀ l : Fin (nT + 1),
        (M.obsOpStep l * M.evolutionOp 0 l)ᵀ *ᵥ
          ((M.measCovStep l)⁻¹ *ᵥ
            (M.obsOpStep l *ᵥ (M.evolutionOp 0 l *ᵥ up) - fun i ↦ y (l, i))) =
        (((M.obsOpStep l * M.evolutionOp 0 l)ᵀ * (M.measCovStep l)⁻¹ *
          (M.obsOpStep l * M.evolutionOp 0 l)) *ᵥ up) -
        ((M.obsOpStep l * M.evolutionOp 0 l)ᵀ *ᵥ ((M.measCovStep l)⁻¹ *ᵥ fun i ↦ y (l, i))) := by
      intro l
      simp only [Matrix.mulVec_sub, ← Matrix.mulVec_mulVec]
    simp_rw [hstep_lin, Finset.sum_sub_distrib, ← Matrix.sum_mulVec]
    have hlin :
        M.backgroundCov⁻¹ *ᵥ (up - M.backgroundMean) +
          ((∑ l : Fin (nT + 1),
            (M.obsOpStep l * M.evolutionOp 0 l)ᵀ * (M.measCovStep l)⁻¹ *
              (M.obsOpStep l * M.evolutionOp 0 l)) *ᵥ up -
            ∑ l : Fin (nT + 1),
              (M.obsOpStep l * M.evolutionOp 0 l)ᵀ *ᵥ
                ((M.measCovStep l)⁻¹ *ᵥ fun i ↦ y (l, i))) =
          M.scPostPrecision *ᵥ up -
            (M.backgroundCov⁻¹ *ᵥ M.backgroundMean +
              ∑ l : Fin (nT + 1),
                (M.obsOpStep l * M.evolutionOp 0 l)ᵀ *ᵥ
                  ((M.measCovStep l)⁻¹ *ᵥ fun i ↦ y (l, i))) := by
      simp only [scPostPrecision, Matrix.add_mulVec, Matrix.mulVec_sub]
      abel
    rw [hlin]
    have hcancel : M.scPostPrecision *ᵥ up =
        M.backgroundCov⁻¹ *ᵥ M.backgroundMean +
          ∑ l : Fin (nT + 1),
            (M.obsOpStep l * M.evolutionOp 0 l)ᵀ *ᵥ
              ((M.measCovStep l)⁻¹ *ᵥ fun i ↦ y (l, i)) := by
      dsimp only [up, scPostMean, scPostCov]
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr M.posDef_scPostPrecision.det_pos.ne'),
        Matrix.one_mulVec]
    rw [hcancel, sub_self]
  have hcross_zero :
      (u0 - up) ⬝ᵥ (M.backgroundCov⁻¹ *ᵥ (up - M.backgroundMean)) +
        (u0 - up) ⬝ᵥ
          (∑ l : Fin (nT + 1),
            (M.obsOpStep l * M.evolutionOp 0 l)ᵀ *ᵥ
              ((M.measCovStep l)⁻¹ *ᵥ
                (M.obsOpStep l *ᵥ (M.evolutionOp 0 l *ᵥ up) - fun i ↦ y (l, i)))) = 0 := by
    rw [← dotProduct_add, hgrad, dotProduct_zero]
  have hquad_sum :
      (u0 - up) ⬝ᵥ (M.backgroundCov⁻¹ *ᵥ (u0 - up)) +
        (u0 - up) ⬝ᵥ
          ((∑ l : Fin (nT + 1),
            (M.obsOpStep l * M.evolutionOp 0 l)ᵀ * (M.measCovStep l)⁻¹ *
              (M.obsOpStep l * M.evolutionOp 0 l)) *ᵥ (u0 - up)) =
      (u0 - up) ⬝ᵥ (M.scPostPrecision *ᵥ (u0 - up)) := by
    rw [← dotProduct_add, ← Matrix.add_mulVec]
    rfl
  simp only [scObjective]
  linarith

end LinearGaussianAssimilation

end Papers.arxiv_2502_00150
