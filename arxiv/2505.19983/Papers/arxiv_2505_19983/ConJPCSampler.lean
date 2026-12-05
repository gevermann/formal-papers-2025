module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Wu, Zhiyong Chen, Dazhi He, Feng Yang,
   Meixia Tao, Xiaodong Xu, Wenjun Zhang, Ping Zhang, "ICDM: Interference Cancellation Diffusion
   Models for Wireless Semantic Communications", arXiv:2505.19983 (v1),
   https://arxiv.org/abs/2505.19983. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_19983.GuidanceGradient
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# p-Order Joint Conditional Predict-Correct (p-ConJPC) Sampler

This module formalizes the Joint Conditional Gradient (JCG) module, the Vandermonde linear
system for generalized polynomial interpolation coefficients, and the `p`-order Joint Conditional
Predict-Correct (`p`-ConJPC) sampling algorithm from Section III.C of Tong Wu et al., *ICDM:
Interference Cancellation Diffusion Models for Wireless Semantic Communications*
(`arXiv:2505.19983v1`).

## Main declarations

- `Papers.arxiv_2505_19983.jointCondGradTheta`,
  `Papers.arxiv_2505_19983.jointCondGradPhi`: the JCG module outputs
  `r_θ = s_θ(x_t, t) - β r̄_x` and `r_φ = s_φ(z_t, t) - γ r̄_z` (Eq. (40)), together with
  their reduction to unconditional scores when `β = 0` or `γ = 0`.
- `Papers.arxiv_2505_19983.logSNR`, `Papers.arxiv_2505_19983.logSNRStep`,
  `Papers.arxiv_2505_19983.conjpcNodeWeight`: log-SNR schedule `ρ_t = (1/2) log(α_t / (1 - α_t))`,
  step increment `η_t = ρ_t - ρ_{t-1}`, and interpolation nodes `w_{m,t}` (`ICDM-v1.tex:516`).
- `Papers.arxiv_2505_19983.conjpcGammaMatrix`,
  `Papers.arxiv_2505_19983.isUnit_conjpcGammaMatrix_of_injective`,
  `Papers.arxiv_2505_19983.isUnit_conjpcGammaMatrix_of_strictAnti`: the `p × p` Vandermonde
  interpolation matrix `Γ_p(t)` (Eq. (44)) and proof of its invertibility whenever the nodes
  `w_{m,t}` are distinct (in particular, under any strictly monotone log-SNR schedule).
- `Papers.arxiv_2505_19983.psiCoeff`, `Papers.arxiv_2505_19983.conjpcBVector`,
  `Papers.arxiv_2505_19983.conjpcOptimalCoeffs`: the recursive coefficients `ψ_m`, right-hand
  side `b_p(t)`, and optimal coefficients `o_t^p = (1 / η_t) Γ_p(t)^{-1} b_p(t)` (Eqs. (43)–(44)).
- `Papers.arxiv_2505_19983.conjpcPredict`, `Papers.arxiv_2505_19983.conjpcCorrect`,
  `Papers.arxiv_2505_19983.conjpcStep`, `Papers.arxiv_2505_19983.conjpcTrajectory`: predictor,
  corrector, and multi-step `p`-ConJPC sampling iterations (Eqs. (41), (45)–(49), Algorithms 2–3).

## Source correspondence

- `ICDM-v1.tex` (`arXiv:2505.19983v1`):
  - Eq. (40) (`ICDM-v1.tex:495-498`): `jointCondGradTheta`, `jointCondGradPhi`.
  - Eqs. (41)–(49) (`ICDM-v1.tex:508-610`): `logSNR`, `logSNRStep`, `conjpcNodeWeight`,
    `conjpcGammaMatrix`, `psiCoeff`, `conjpcBVector`, `conjpcOptimalCoeffs`,
    `conjpcPredict`, `conjpcCorrect`.
  - Algorithms 2 and 3 (`ICDM-v1.tex:551-601`): `conjpcStep`, `conjpcTrajectory`.
-/

@[expose] public section

open Matrix Real Finset
open scoped RealInnerProductSpace

namespace Papers.arxiv_2505_19983

section JCGModule

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Joint conditional gradient `r_θ(x_t, z_t, y, h_x, t) = s_θ(x_t, t) - β r̄_x(x_t, z_t, y, h_x)`
for the desired signal (Eq. (40), `ICDM-v1.tex:495`). -/
noncomputable def jointCondGradTheta
    (s_theta : EuclideanSpace ℝ (ι ⊕ ι) → ℕ → EuclideanSpace ℝ (ι ⊕ ι))
    (β P_x P_z : ℝ)
    (W_x W_z W_n : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (α : ℕ → ℝ) (x_t z_t y : EuclideanSpace ℝ (ι ⊕ ι)) (t : ℕ) :
    EuclideanSpace ℝ (ι ⊕ ι) :=
  s_theta x_t t - β • surrogateGradX P_x P_z W_x W_z W_n (α t) x_t z_t y

/-- Joint conditional gradient `r_φ(x_t, z_t, y, h_x, t) = s_φ(z_t, t) - γ r̄_z(x_t, z_t, y, h_x)`
for the interference (Eq. (40), `ICDM-v1.tex:497`). -/
noncomputable def jointCondGradPhi
    (s_phi : EuclideanSpace ℝ (ι ⊕ ι) → ℕ → EuclideanSpace ℝ (ι ⊕ ι))
    (γ P_x P_z : ℝ)
    (W_x W_z W_n : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (α : ℕ → ℝ) (x_t z_t y : EuclideanSpace ℝ (ι ⊕ ι)) (t : ℕ) :
    EuclideanSpace ℝ (ι ⊕ ι) :=
  s_phi z_t t - γ • surrogateGradZ P_x P_z W_x W_z W_n (α t) x_t z_t y

/-- Setting `β = 0` reduces `jointCondGradTheta` to the unconditional score `s_θ(x_t, t)`
(`ICDM-v1.tex:613`). -/
@[simp]
theorem jointCondGradTheta_zero_guidance
    (s_theta : EuclideanSpace ℝ (ι ⊕ ι) → ℕ → EuclideanSpace ℝ (ι ⊕ ι))
    (P_x P_z : ℝ) (W_x W_z W_n : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (α : ℕ → ℝ) (x_t z_t y : EuclideanSpace ℝ (ι ⊕ ι)) (t : ℕ) :
    jointCondGradTheta s_theta 0 P_x P_z W_x W_z W_n α x_t z_t y t = s_theta x_t t := by
  simp [jointCondGradTheta]

/-- Setting `γ = 0` reduces `jointCondGradPhi` to the unconditional score `s_φ(z_t, t)`
(`ICDM-v1.tex:613`). -/
@[simp]
theorem jointCondGradPhi_zero_guidance
    (s_phi : EuclideanSpace ℝ (ι ⊕ ι) → ℕ → EuclideanSpace ℝ (ι ⊕ ι))
    (P_x P_z : ℝ) (W_x W_z W_n : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (α : ℕ → ℝ) (x_t z_t y : EuclideanSpace ℝ (ι ⊕ ι)) (t : ℕ) :
    jointCondGradPhi s_phi 0 P_x P_z W_x W_z W_n α x_t z_t y t = s_phi z_t t := by
  simp [jointCondGradPhi]

end JCGModule

section VandermondeCoefficients

/-- Log-SNR schedule parameter `ρ_t = (1 / 2) log(α_t / (1 - α_t))` (`ICDM-v1.tex:516`). -/
noncomputable def logSNR (α : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (α / (1 - α))

/-- Log-SNR step increment `η_t = ρ_t - ρ_{t-1}` (`ICDM-v1.tex:516`). -/
noncomputable def logSNRStep (α : ℕ → ℝ) (t : ℕ) : ℝ :=
  logSNR (α t) - logSNR (α (t - 1))

/-- Interpolation node weights `w_{m,t}` for `m ∈ Fin p` (representing 1-based indices `1, ..., p`):
`w_{m,t} = (ρ_{t - (m+1) - 1} - ρ_{t-1}) / η_t` for `m + 1 < p`, and `w_{p,t} = 1`
(`ICDM-v1.tex:516`). -/
noncomputable def conjpcNodeWeight (p : ℕ) (α : ℕ → ℝ) (t : ℕ) (m : Fin p) : ℝ :=
  if m.1 + 1 = p then 1
  else (logSNR (α (t - (m.1 + 1) - 1)) - logSNR (α (t - 1))) / logSNRStep α t

/-- The last node weight `w_{p,t}` equals `1` (`ICDM-v1.tex:516`). -/
@[simp]
theorem conjpcNodeWeight_last (p : ℕ) (α : ℕ → ℝ) (t : ℕ) :
    conjpcNodeWeight (p + 1) α t (Fin.last p) = 1 := by
  simp [conjpcNodeWeight]

/-- Vandermonde interpolation matrix `Γ_p(t)` with `(i, j)`-entry `w_j^i`
(Eq. (44), `ICDM-v1.tex:522-527`). -/
def conjpcGammaMatrix {p : ℕ} (w : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (Matrix.vandermonde w)ᵀ

@[simp]
theorem conjpcGammaMatrix_apply {p : ℕ} (w : Fin p → ℝ) (i j : Fin p) :
    conjpcGammaMatrix w i j = w j ^ i.1 := rfl

/-- Exact determinant of `Γ_p(t)`: `∏_{i < j} (w_j - w_i)`. -/
theorem det_conjpcGammaMatrix {p : ℕ} (w : Fin p → ℝ) :
    (conjpcGammaMatrix w).det = ∏ i : Fin p, ∏ j ∈ Finset.Ioi i, (w j - w i) := by
  rw [conjpcGammaMatrix, Matrix.det_transpose, Matrix.det_vandermonde]

/-- `Γ_p(t)` is invertible (`IsUnit`) whenever the nodes `w : Fin p → ℝ` are pairwise distinct. -/
theorem isUnit_conjpcGammaMatrix_of_injective {p : ℕ} {w : Fin p → ℝ}
    (hw : Function.Injective w) :
    IsUnit (conjpcGammaMatrix w) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_conjpcGammaMatrix]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
  rw [Finset.mem_Ioi] at hj
  exact sub_ne_zero.mpr (hw.ne hj.ne')

/-- Under a strictly decreasing log-SNR schedule (`ρ_0 > ρ_1 > ... > ρ_t`), the nodes
`conjpcNodeWeight p α t` are pairwise distinct and `Γ_p(t)` is invertible for every `p ≤ t`. -/
theorem isUnit_conjpcGammaMatrix_of_strictAnti {p : ℕ} {α : ℕ → ℝ} {t : ℕ} (ht : p ≤ t)
    (hanti : ∀ a b, a < b → b ≤ t → logSNR (α b) < logSNR (α a)) :
    IsUnit (conjpcGammaMatrix (conjpcNodeWeight p α t)) := by
  apply isUnit_conjpcGammaMatrix_of_injective
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · intro i
    exact Fin.elim0 i
  · have ht1 : t - 1 < t := Nat.sub_lt (lt_of_lt_of_le hp ht) Nat.one_pos
    have hstep_neg : logSNRStep α t < 0 := sub_neg.mpr (hanti (t - 1) t ht1 le_rfl)
    have hstep_ne : logSNRStep α t ≠ 0 := hstep_neg.ne
    intro i j hij
    by_cases hip : i.1 + 1 = p <;> by_cases hjp : j.1 + 1 = p
    · ext
      omega
    · have hj_lt : j.1 + 1 < p := lt_of_le_of_ne j.2 hjp
      have hidx_lt : t - (j.1 + 1) - 1 < t - 1 := by omega
      have hnum_pos : 0 < logSNR (α (t - (j.1 + 1) - 1)) - logSNR (α (t - 1)) :=
        sub_pos.mpr (hanti _ _ hidx_lt ht1.le)
      have hwj_neg : conjpcNodeWeight p α t j < 0 := by
        simp only [conjpcNodeWeight, hjp, ↓reduceIte]
        exact div_neg_of_pos_of_neg hnum_pos hstep_neg
      have hwi_one : conjpcNodeWeight p α t i = 1 := by
        simp [conjpcNodeWeight, hip]
      linarith
    · have hi_lt : i.1 + 1 < p := lt_of_le_of_ne i.2 hip
      have hidx_lt : t - (i.1 + 1) - 1 < t - 1 := by omega
      have hnum_pos : 0 < logSNR (α (t - (i.1 + 1) - 1)) - logSNR (α (t - 1)) :=
        sub_pos.mpr (hanti _ _ hidx_lt ht1.le)
      have hwi_neg : conjpcNodeWeight p α t i < 0 := by
        simp only [conjpcNodeWeight, hip, ↓reduceIte]
        exact div_neg_of_pos_of_neg hnum_pos hstep_neg
      have hwj_one : conjpcNodeWeight p α t j = 1 := by
        simp [conjpcNodeWeight, hjp]
      linarith
    · simp only [conjpcNodeWeight, hip, hjp, ↓reduceIte] at hij
      have hnum_eq : logSNR (α (t - (i.1 + 1) - 1)) = logSNR (α (t - (j.1 + 1) - 1)) := by
        have hdiv := (div_left_inj₀ hstep_ne).mp hij
        linarith
      have hi_lt : i.1 + 1 < p := lt_of_le_of_ne i.2 hip
      have hj_lt : j.1 + 1 < p := lt_of_le_of_ne j.2 hjp
      have hidx_i : t - (i.1 + 1) - 1 ≤ t := by omega
      have hidx_j : t - (j.1 + 1) - 1 ≤ t := by omega
      have hidx_eq : t - (i.1 + 1) - 1 = t - (j.1 + 1) - 1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (hanti _ _ hlt hidx_j).ne hnum_eq.symm
        · exact (hanti _ _ hgt hidx_i).ne hnum_eq
      ext
      omega

/-- Recursive exponential-integrator coefficients `ψ_1, ψ_2, ...` (`m = 0` corresponds to `ψ_1`)
(`ICDM-v1.tex:531`). -/
noncomputable def psiCoeff (η : ℝ) : ℕ → ℝ
  | 0 => (Real.exp η - 1) / η
  | m + 1 => (Real.exp (psiCoeff η m) - 1) / η

/-- Right-hand side vector `b_p(t)` with `(m + 1)`-th entry
`((ψ_{m+1} - 1 / (m+1)!) / η) * (m+1)!` (`ICDM-v1.tex:530`). -/
noncomputable def conjpcBVector (p : ℕ) (η : ℝ) : Fin p → ℝ :=
  fun m ↦ ((psiCoeff η m.1 - 1 / (Nat.factorial (m.1 + 1) : ℝ)) / η) *
    (Nat.factorial (m.1 + 1) : ℝ)

/-- Optimal polynomial interpolation coefficients `o_t^p = (1 / η_t) Γ_p(t)^{-1} b_p(t)`
(Eq. (43), `ICDM-v1.tex:518`). -/
noncomputable def conjpcOptimalCoeffs {p : ℕ} (η : ℝ) (w : Fin p → ℝ) : Fin p → ℝ :=
  (1 / η) • (conjpcGammaMatrix w)⁻¹.mulVec (conjpcBVector p η)

/-- For order `p = 1`, `Γ_1(t) = [1]` and `o_{1,t}^1 = (1 / η) ((ψ_1 - 1) / η)`. -/
theorem conjpcOptimalCoeffs_one (η : ℝ) (w : Fin 1 → ℝ) :
    conjpcOptimalCoeffs η w 0 = (1 / η) * ((psiCoeff η 0 - 1) / η) := by
  have hGamma : conjpcGammaMatrix w = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [conjpcGammaMatrix]
  simp [conjpcOptimalCoeffs, hGamma, conjpcBVector, psiCoeff]

end VandermondeCoefficients

section ConJPCSteps

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Gradient finite-difference vectors `D_{m,t}^x` and `D_{m,t}^z` for `1 ≤ m ≤ p - 1`
(Eqs. (45)–(46), `ICDM-v1.tex:535-538`). -/
noncomputable def conjpcGradDiff
    (w_m : ℝ) (r_prev_m r_prev : EuclideanSpace ℝ (ι ⊕ ι)) :
    EuclideanSpace ℝ (ι ⊕ ι) :=
  (1 / w_m) • (r_prev_m - r_prev)

/-- Predictor interpolation node weights `w_{m,t} = (ρ_{t - (m+1) - 1} - ρ_{t-1}) / η_t`
for `m ∈ Fin (p - 1)` (representing `1 ≤ m + 1 ≤ p - 1`, without the corrector's `w_{p,t} = 1`
endpoint override; `ICDM-v1.tex:516, 561-568`). -/
noncomputable def conjpcPredNodeWeight (p : ℕ) (α : ℕ → ℝ) (t : ℕ) (m : Fin (p - 1)) : ℝ :=
  conjpcNodeWeight p α t ⟨m.1, by omega⟩

/-- For `p = 2`, the sole predictor node weight `w_{1,t}` equals `(ρ_{t-2} - ρ_{t-1}) / η_t`
(and is not overridden to `1`; `ICDM-v1.tex:516`). -/
theorem conjpcPredNodeWeight_two (α : ℕ → ℝ) (t : ℕ) :
    conjpcPredNodeWeight 2 α t 0 =
      (logSNR (α (t - 2)) - logSNR (α (t - 1))) / logSNRStep α t := by
  simp [conjpcPredNodeWeight, conjpcNodeWeight, Nat.sub_sub]

/-- `p`-order ConJPC predictor step producing `(x̄_t, z̄_t)` from the previous `p` iterates
`(x_{t-1}, z_{t-1}), ..., (x_{t-p}, z_{t-p})` (Eq. (41), `ICDM-v1.tex:508-511`). -/
noncomputable def conjpcPredict
    (p : ℕ)
    (s_theta s_phi : EuclideanSpace ℝ (ι ⊕ ι) → ℕ → EuclideanSpace ℝ (ι ⊕ ι))
    (β γ P_x P_z : ℝ)
    (W_x W_z W_n : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (α : ℕ → ℝ) (y : EuclideanSpace ℝ (ι ⊕ ι))
    (x_hist z_hist : ℕ → EuclideanSpace ℝ (ι ⊕ ι)) (t : ℕ) :
    EuclideanSpace ℝ (ι ⊕ ι) × EuclideanSpace ℝ (ι ⊕ ι) :=
  let η_t := logSNRStep α t
  let scale_prev := Real.sqrt (α t / α (t - 1))
  let scale_grad := Real.sqrt (1 - α t)
  let r_x0 := jointCondGradTheta s_theta β P_x P_z W_x W_z W_n α
    (x_hist (t - 1)) (z_hist (t - 1)) y (t - 1)
  let r_z0 := jointCondGradPhi s_phi γ P_x P_z W_x W_z W_n α
    (x_hist (t - 1)) (z_hist (t - 1)) y (t - 1)
  let w_pred := conjpcPredNodeWeight p α t
  let o_pred := conjpcOptimalCoeffs η_t w_pred
  let corr_x := ∑ m : Fin (p - 1),
    let w_m := w_pred m
    let d_m := conjpcGradDiff w_m
      (jointCondGradTheta s_theta β P_x P_z W_x W_z W_n α
        (x_hist (t - m.1 - 2)) (z_hist (t - m.1 - 2)) y (t - m.1 - 2))
      r_x0
    (o_pred m / w_m) • d_m
  let corr_z := ∑ m : Fin (p - 1),
    let w_m := w_pred m
    let d_m := conjpcGradDiff w_m
      (jointCondGradPhi s_phi γ P_x P_z W_x W_z W_n α
        (x_hist (t - m.1 - 2)) (z_hist (t - m.1 - 2)) y (t - m.1 - 2))
      r_z0
    (o_pred m / w_m) • d_m
  ( -(scale_grad * (Real.exp η_t - 1)) • r_x0 + scale_prev • x_hist (t - 1) -
      (scale_grad * η_t) • corr_x,
    -(scale_grad * (Real.exp η_t - 1)) • r_z0 + scale_prev • z_hist (t - 1) -
      (scale_grad * η_t) • corr_z )

/-- `p`-order ConJPC corrector step refining `(x̄_t, z̄_t)` into `(x_t, z_t)` using the
unconditional score evaluations `s_θ(x̄_t, t)` and `s_φ(z̄_t, t)` (Eqs. (47)–(49),
`ICDM-v1.tex:605-610`). -/
noncomputable def conjpcCorrect
    (p : ℕ)
    (s_theta s_phi : EuclideanSpace ℝ (ι ⊕ ι) → ℕ → EuclideanSpace ℝ (ι ⊕ ι))
    (β γ P_x P_z : ℝ)
    (W_x W_z W_n : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (α : ℕ → ℝ) (y : EuclideanSpace ℝ (ι ⊕ ι))
    (x_hist z_hist : ℕ → EuclideanSpace ℝ (ι ⊕ ι))
    (x_bar z_bar : EuclideanSpace ℝ (ι ⊕ ι)) (t : ℕ) :
    EuclideanSpace ℝ (ι ⊕ ι) × EuclideanSpace ℝ (ι ⊕ ι) :=
  let η_t := logSNRStep α t
  let scale_prev := Real.sqrt (α t / α (t - 1))
  let scale_grad := Real.sqrt (1 - α t)
  let r_x0 := jointCondGradTheta s_theta β P_x P_z W_x W_z W_n α
    (x_hist (t - 1)) (z_hist (t - 1)) y (t - 1)
  let r_z0 := jointCondGradPhi s_phi γ P_x P_z W_x W_z W_n α
    (x_hist (t - 1)) (z_hist (t - 1)) y (t - 1)
  let w_corr := conjpcNodeWeight p α t
  let o_corr := conjpcOptimalCoeffs η_t w_corr
  let d_x (m : Fin p) : EuclideanSpace ℝ (ι ⊕ ι) :=
    if m.1 + 1 = p then s_theta x_bar t - r_x0
    else conjpcGradDiff (w_corr m)
      (jointCondGradTheta s_theta β P_x P_z W_x W_z W_n α
        (x_hist (t - m.1 - 2)) (z_hist (t - m.1 - 2)) y (t - m.1 - 2))
      r_x0
  let d_z (m : Fin p) : EuclideanSpace ℝ (ι ⊕ ι) :=
    if m.1 + 1 = p then s_phi z_bar t - r_z0
    else conjpcGradDiff (w_corr m)
      (jointCondGradPhi s_phi γ P_x P_z W_x W_z W_n α
        (x_hist (t - m.1 - 2)) (z_hist (t - m.1 - 2)) y (t - m.1 - 2))
      r_z0
  let corr_x := ∑ m : Fin p, (o_corr m / w_corr m) • d_x m
  let corr_z := ∑ m : Fin p, (o_corr m / w_corr m) • d_z m
  ( -(scale_grad * (Real.exp η_t - 1)) • r_x0 + scale_prev • x_hist (t - 1) -
      (scale_grad * η_t) • corr_x,
    -(scale_grad * (Real.exp η_t - 1)) • r_z0 + scale_prev • z_hist (t - 1) -
      (scale_grad * η_t) • corr_z )

/-- Single combined `p`-order ConJPC predict-correct step (Algorithm 2, `ICDM-v1.tex:551-576`). -/
noncomputable def conjpcStep
    (p : ℕ)
    (s_theta s_phi : EuclideanSpace ℝ (ι ⊕ ι) → ℕ → EuclideanSpace ℝ (ι ⊕ ι))
    (β γ P_x P_z : ℝ)
    (W_x W_z W_n : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (α : ℕ → ℝ) (y : EuclideanSpace ℝ (ι ⊕ ι))
    (x_hist z_hist : ℕ → EuclideanSpace ℝ (ι ⊕ ι)) (t : ℕ) :
    EuclideanSpace ℝ (ι ⊕ ι) × EuclideanSpace ℝ (ι ⊕ ι) :=
  let pred := conjpcPredict p s_theta s_phi β γ P_x P_z W_x W_z W_n α y x_hist z_hist t
  conjpcCorrect p s_theta s_phi β γ P_x P_z W_x W_z W_n α y x_hist z_hist pred.1 pred.2 t

/-- Auxiliary `t`-step state history produced by structural recursion on `t`. -/
noncomputable def conjpcPrefix
    (p : ℕ)
    (s_theta s_phi : EuclideanSpace ℝ (ι ⊕ ι) → ℕ → EuclideanSpace ℝ (ι ⊕ ι))
    (β γ P_x P_z : ℝ)
    (W_x W_z W_n : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (α : ℕ → ℝ) (y x_0 z_0 : EuclideanSpace ℝ (ι ⊕ ι)) :
    ℕ → ℕ → EuclideanSpace ℝ (ι ⊕ ι) × EuclideanSpace ℝ (ι ⊕ ι)
  | 0 => fun _ ↦ (x_0, z_0)
  | t + 1 =>
      let prev := conjpcPrefix p s_theta s_phi β γ P_x P_z W_x W_z W_n α y x_0 z_0 t
      let next := conjpcStep (min (t + 1) p) s_theta s_phi β γ P_x P_z W_x W_z W_n α y
        (fun k ↦ (prev k).1) (fun k ↦ (prev k).2) (t + 1)
      fun k ↦ if k = t + 1 then next else prev k

/-- Multi-step ICDM interference cancellation sampling trajectory `(x_t, z_t)` for `t = 0, ..., T`,
using adaptive order `min t p` during the initial steps `1 ≤ t ≤ p` and order `p` for `t > p`
(Algorithm 3, `ICDM-v1.tex:578-601`). -/
noncomputable def conjpcTrajectory
    (p : ℕ)
    (s_theta s_phi : EuclideanSpace ℝ (ι ⊕ ι) → ℕ → EuclideanSpace ℝ (ι ⊕ ι))
    (β γ P_x P_z : ℝ)
    (W_x W_z W_n : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (α : ℕ → ℝ) (y x_0 z_0 : EuclideanSpace ℝ (ι ⊕ ι)) (t : ℕ) :
    EuclideanSpace ℝ (ι ⊕ ι) × EuclideanSpace ℝ (ι ⊕ ι) :=
  conjpcPrefix p s_theta s_phi β γ P_x P_z W_x W_z W_n α y x_0 z_0 t t

/-- For `p = 1`, the predictor step reduces to a single-step exponential Euler update without
higher-order finite-difference history (`ICDM-v1.tex:508`). -/
theorem conjpcPredict_one_fst
    (s_theta s_phi : EuclideanSpace ℝ (ι ⊕ ι) → ℕ → EuclideanSpace ℝ (ι ⊕ ι))
    (β γ P_x P_z : ℝ)
    (W_x W_z W_n : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (α : ℕ → ℝ) (y : EuclideanSpace ℝ (ι ⊕ ι))
    (x_hist z_hist : ℕ → EuclideanSpace ℝ (ι ⊕ ι)) (t : ℕ) :
    (conjpcPredict 1 s_theta s_phi β γ P_x P_z W_x W_z W_n α y x_hist z_hist t).1 =
      -(Real.sqrt (1 - α t) * (Real.exp (logSNRStep α t) - 1)) •
        jointCondGradTheta s_theta β P_x P_z W_x W_z W_n α
          (x_hist (t - 1)) (z_hist (t - 1)) y (t - 1) +
      Real.sqrt (α t / α (t - 1)) • x_hist (t - 1) := by
  simp [conjpcPredict]

end ConJPCSteps

end Papers.arxiv_2505_19983
