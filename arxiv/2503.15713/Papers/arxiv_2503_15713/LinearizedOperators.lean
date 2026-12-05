module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Dyachenko, Dmitry E. Pelinovsky,
   "Bifurcations of unstable eigenvalues for Stokes waves derived from conserved energy",
   arXiv:2503.15713 (v1), https://arxiv.org/abs/2503.15713. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15713.ConservedQuantities

/-!
# Linearized Operators and Co-Periodic Spectral Stability Problem

This module defines the linearized operators $\mathcal{M}$, $\mathcal{M}^*$, and $\mathcal{L}$
around a periodic profile $\eta \in H^3_{\mathrm{per}}(\mathbb{T})$ and the co-periodic spectral
stability eigenvalue problem from Sections 2.4, 3, and 5 of
`arXiv:2503.15713v1`:

* Bounded operators `mOp η` ($\mathcal{M} v = (1 + K\eta)v + \eta'\mathcal{H}v$) and
  `mAdjOp η` ($\mathcal{M}^* w = (1 + K\eta)w - \mathcal{H}(\eta' w)$) on $L^2(\mathbb{T})$, with
  adjointness `inner0_mOp_left` and action on $1$ and $\eta'$.
* Linearized Babenko operator `lOp c η` ($\mathcal{L} v = c^2 K v - (1 + K\eta)v - \eta K v -
  K(\eta v)$) from $H^1_{\mathrm{per}}(\mathbb{T})$ to $L^2(\mathbb{T})$, symmetry
  `inner0_lOp_symm`, `lOp_constOne` ($\mathcal{L} 1 = -(1 + 2K\eta)$), and
  translational kernel `lOp_derivOp` ($\mathcal{L}\eta' = 0$ when `IsBabenkoSolution c η`).
* Parity preservation of $\mathcal{M}$, $\mathcal{M}^*$, and $\mathcal{L}$ when $\eta$ is even.
* Co-periodic spectral stability problem (`IsSpectralEigenvalueReal`,
  `IsSpectralEigenvalueComplex`), symmetry kernel eigenfunctions $(\eta', 0)$ and $(0, 1)$
  (Remark 3), block inverse of $B$ (Remark 4), Fredholm orthogonality conditions for $\lambda \ne 0$
  (`\label{orth-conditions}`, Remark 5), and equivalence with the quadratic operator pencil
  (Section 5).

## Main declarations

* `Papers.arxiv_2503_15713.mOp`, `Papers.arxiv_2503_15713.mAdjOp`,
  `Papers.arxiv_2503_15713.inner0_mOp_left`: linearized conformal Jacobian operator and its
  $L^2(\mathbb{T})$ adjoint.
* `Papers.arxiv_2503_15713.lOp`, `Papers.arxiv_2503_15713.inner0_lOp_symm`,
  `Papers.arxiv_2503_15713.lOp_constOne`, `Papers.arxiv_2503_15713.lOp_derivOp`: linearized
  Babenko operator, symmetry, and action on $1$ and $\eta'$.
* `Papers.arxiv_2503_15713.IsSpectralEigenvalueReal`,
  `Papers.arxiv_2503_15713.IsSpectralEigenvalueComplex`: real and complex co-periodic spectral
  stability eigenvalue predicates.
* `Papers.arxiv_2503_15713.orth_conditions_of_eigenfunction_complex`,
  `Papers.arxiv_2503_15713.orth_conditions_of_eigenfunction`,
  `Papers.arxiv_2503_15713.kInvStokes`, `Papers.arxiv_2503_15713.quadratic_pencil_iff`,
  `Papers.arxiv_2503_15713.quadratic_pencil_complex_iff`,
  `Papers.arxiv_2503_15713.isSpectralEigenvalueReal_iff_quadratic_pencil`,
  `Papers.arxiv_2503_15713.isSpectralEigenvalueComplex_iff_quadratic_pencil`: orthogonality
  conditions for nonzero real/complex eigenfunctions and equivalence with the quadratic pencil.

## Source correspondence

* `main.tex`:
  * `\label{lin-Bab-eq}`–`\label{L-on-1}`: operators $\mathcal{M}, \mathcal{M}^*, \mathcal{L}$,
    $\mathcal{L}\eta' = 0$, and $\mathcal{L} 1 = -(1 + 2K\eta)$.
  * `\label{spec-Bab-eq-aux}`, Remarks 3–5:
    spectral stability problem, kernel eigenfunctions, block inverse of $B$, and complex/real
    orthogonality conditions.
  * Section 5 (lines 797–803): equivalence between `\eqref{spec-Bab-eq}` ($\lambda \ne 0$) and
    the quadratic pencil $[\mathcal{M}^* K_\eta^{-1} \mathcal{M}\lambda^2 - 2c\mathcal{H}\lambda
    - \mathcal{L}] v = 0$.

## Formalization Notes

None.
-/

public section

noncomputable section

open UnitAddTorus

namespace Papers.arxiv_2503_15713

private lemma toLower_toLower_lin {m₁ m₂ m₃ : ℕ} (h12 : m₁ ≤ m₂) (h23 : m₂ ≤ m₃) (u : Hper m₃) :
    PeriodicSobolev.toLower h12 (PeriodicSobolev.toLower h23 u) =
      PeriodicSobolev.toLower (h12.trans h23) u :=
  PeriodicSobolev.ext (by simp [PeriodicSobolev.val_toLower])

private lemma toLower_self_zero (u : Hper 0) :
    PeriodicSobolev.toLower (Nat.zero_le 0) u = u :=
  PeriodicSobolev.ext (by simp)

private lemma inner0_constOne_kOp0 (w : Hper 1) :
    inner0 (constOne 0) (kOp 0 w) = 0 := by
  have h := inner0_constOne_kOp 0 w
  rwa [toLower_self_zero] at h

/-! ### Linearized Operators $\mathcal{M}$, $\mathcal{M}^*$, and $\mathcal{L}$ -/

/-- Bounded operator $\mathcal{M} v := (1 + K\eta) v + \eta' \mathcal{H} v$ on $L^2(\mathbb{T})$
(line 314). -/
def mOp (η : Hper 3) : Hper 0 →L[ℝ] Hper 0 :=
  mulOp0 (constOne 2 + kOp 2 η) + (mulOp0 (derivOp 2 η)).comp (hilbertOp 0)

/-- Evaluation of `mOp η v`. -/
theorem mOp_apply (η : Hper 3) (v : Hper 0) :
    mOp η v =
      mulOp0 (constOne 2 + kOp 2 η) v + mulOp0 (derivOp 2 η) (hilbertOp 0 v) := by
  unfold mOp; rfl

/-- Bounded adjoint operator $\mathcal{M}^* w := (1 + K\eta) w - \mathcal{H}(\eta' w)$ on
$L^2(\mathbb{T})$ (line 315). -/
def mAdjOp (η : Hper 3) : Hper 0 →L[ℝ] Hper 0 :=
  mulOp0 (constOne 2 + kOp 2 η) - (hilbertOp 0).comp (mulOp0 (derivOp 2 η))

/-- Evaluation of `mAdjOp η w`. -/
theorem mAdjOp_apply (η : Hper 3) (w : Hper 0) :
    mAdjOp η w =
      mulOp0 (constOne 2 + kOp 2 η) w - hilbertOp 0 (mulOp0 (derivOp 2 η) w) := by
  unfold mAdjOp; rfl

/-- Linearized Babenko operator
$\mathcal{L} v := c^2 K v - (1 + K\eta) v - \eta K v - K(\eta v)$ from
$H^1_{\mathrm{per}}(\mathbb{T})$ to $L^2(\mathbb{T})$. -/
def lOp (c : ℝ) (η : Hper 3) : Hper 1 →L[ℝ] Hper 0 :=
  (c ^ 2) • kOp 0 -
    (mulOp0 (constOne 2 + kOp 2 η)).comp (PeriodicSobolev.toLower (Nat.zero_le 1)) -
    (mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) η)).comp (kOp 0) -
    (kOp 0).comp (mulOp1 η)

/-- Evaluation of `lOp c η v`. -/
theorem lOp_apply (c : ℝ) (η : Hper 3) (v : Hper 1) :
    lOp c η v =
      (c ^ 2) • kOp 0 v -
        mulOp0 (constOne 2 + kOp 2 η) (PeriodicSobolev.toLower (Nat.zero_le 1) v) -
        mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) η) (kOp 0 v) -
        kOp 0 (mulOp1 η v) := by
  unfold lOp; rfl

/-- $\mathcal{M}^*$ is the $L^2(\mathbb{T})$-adjoint of $\mathcal{M}$:
`inner0 (mOp η v) w = inner0 v (mAdjOp η w)` (line 321). -/
theorem inner0_mOp_left (η : Hper 3) (v w : Hper 0) :
    inner0 (mOp η v) w = inner0 v (mAdjOp η w) := by
  rw [mOp_apply, mAdjOp_apply, inner0_add_left, inner0_sub_right,
    inner0_mulOp0_left, inner0_mulOp0_left, inner0_hilbertOp_skew]
  ring

/-- Symmetry of $\mathcal{L}$ with respect to `inner0`:
`inner0 (lOp c η u) (toLower _ v) = inner0 (toLower _ u) (lOp c η v)` (line 321). -/
theorem inner0_lOp_symm (c : ℝ) (η : Hper 3) (u v : Hper 1) :
    inner0 (lOp c η u) (PeriodicSobolev.toLower (Nat.zero_le 1) v) =
      inner0 (PeriodicSobolev.toLower (Nat.zero_le 1) u) (lOp c η v) := by
  have h1 : inner0 (kOp 0 u) (PeriodicSobolev.toLower (Nat.zero_le 1) v) =
      inner0 (PeriodicSobolev.toLower (Nat.zero_le 1) u) (kOp 0 v) :=
    (inner0_kOp_symm u v).symm
  have h2 : inner0 (mulOp0 (constOne 2 + kOp 2 η) (PeriodicSobolev.toLower (Nat.zero_le 1) u))
      (PeriodicSobolev.toLower (Nat.zero_le 1) v) =
      inner0 (PeriodicSobolev.toLower (Nat.zero_le 1) u)
        (mulOp0 (constOne 2 + kOp 2 η) (PeriodicSobolev.toLower (Nat.zero_le 1) v)) :=
    inner0_mulOp0_left _ _ _
  have h3 : inner0 (mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) η) (kOp 0 u))
      (PeriodicSobolev.toLower (Nat.zero_le 1) v) =
      inner0 (PeriodicSobolev.toLower (Nat.zero_le 1) u) (kOp 0 (mulOp1 η v)) := by
    rw [inner0_mulOp0_left, ← toLower_mulOp1, inner0_kOp_symm]
  have h4 : inner0 (kOp 0 (mulOp1 η u)) (PeriodicSobolev.toLower (Nat.zero_le 1) v) =
      inner0 (PeriodicSobolev.toLower (Nat.zero_le 1) u)
        (mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) η) (kOp 0 v)) := by
    rw [← inner0_kOp_symm, toLower_mulOp1, inner0_mulOp0_left]
  rw [lOp_apply, lOp_apply]
  simp only [inner0_sub_left, inner0_sub_right, inner0_smul_left, inner0_smul_right]
  rw [h1, h2, h3, h4]
  ring

/-! ### Action of $\mathcal{M}$, $\mathcal{M}^*$, and $\mathcal{L}$ on $1$ and $\eta'$ -/

/-- $\mathcal{M} 1 = 1 + K\eta$. -/
@[simp]
theorem mOp_constOne (η : Hper 3) :
    mOp η (constOne 0) =
      constOne 0 + PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η) := by
  rw [mOp_apply, hilbertOp_constOne, map_zero, add_zero, mulOp0_constOne_right, map_add,
    toLower_constOne]

/-- $\mathcal{M}^* 1 = 1 + 2 K\eta$ (lines 455, 484). -/
@[simp]
theorem mAdjOp_constOne (η : Hper 3) :
    mAdjOp η (constOne 0) =
      constOne 0 + (2 : ℝ) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η) := by
  rw [mAdjOp_apply, mulOp0_constOne_right, map_add, toLower_constOne,
    mulOp0_constOne_right, ← toLower_hilbertOp (Nat.zero_le 2) (derivOp 2 η),
    hilbertOp_derivOp 2 η, map_neg, sub_neg_eq_add, two_smul]
  abel

/-- $\mathcal{M} \eta' = \eta'$ (line 453). -/
@[simp]
theorem mOp_derivOp (η : Hper 3) :
    mOp η (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η)) =
      PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η) := by
  rw [mOp_apply, ← toLower_hilbertOp (Nat.zero_le 2) (derivOp 2 η), hilbertOp_derivOp 2 η,
    map_neg, mulOp0_add_left, mulOp0_constOne_left, mulOp0_comm_toLower (kOp 2 η) (derivOp 2 η),
    (mulOp0 (derivOp 2 η)).map_neg]
  abel

/-- Identity $\mathcal{L} 1 = -(1 + 2K\eta)$ (`\label{L-on-1}`, line 330). -/
@[simp]
theorem lOp_constOne (c : ℝ) (η : Hper 3) :
    lOp c η (constOne 1) =
      -(constOne 0 + (2 : ℝ) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η)) := by
  rw [lOp_apply, kOp_constOne, smul_zero, zero_sub, map_zero, sub_zero,
    toLower_constOne (Nat.zero_le 1), mulOp0_constOne_right, map_add, toLower_constOne]
  have h1 : kOp 0 (mulOp1 η (constOne 1)) =
      PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η) := by
    have hm : mulOp1 η (constOne 1) = PeriodicSobolev.toLower (by omega : 1 ≤ 3) η := by
      apply PeriodicSobolev.toLower_injective (Nat.zero_le 1)
      rw [toLower_mulOp1, toLower_constOne (Nat.zero_le 1), mulOp0_constOne_right,
        toLower_toLower_lin, toLower_toLower_lin]
    rw [hm, ← toLower_kOp (Nat.zero_le 2) η]
  rw [h1, two_smul]
  abel

/-- Translational symmetry identity $\mathcal{L} \eta' = 0$ for any Babenko solution
(`IsBabenkoSolution c η`, Remark 2, line 327). -/
theorem lOp_derivOp (c : ℝ) (η : Hper 3) (hη : IsBabenkoSolution c η) :
    lOp c η (PeriodicSobolev.toLower (Nat.le_succ 1) (derivOp 2 η)) = 0 := by
  have hres : babenkoResidual c η = 0 := (isBabenkoSolution_iff c η).1 hη
  let kη1 : Hper 1 := PeriodicSobolev.toLower (Nat.le_succ 1) (kOp 2 η)
  let dη1 : Hper 1 := PeriodicSobolev.toLower (Nat.le_succ 1) (derivOp 2 η)
  have hmul_eq : mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) η)
        (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η)) =
      PeriodicSobolev.toLower (Nat.zero_le 1) (mulOp1 η kη1) := by
    rw [toLower_mulOp1, toLower_toLower_lin]
  have hk_deriv : derivOp 0 kη1 = kOp 0 dη1 := by
    apply PeriodicSobolev.ext
    refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun n ↦ ?_) (fun n ↦ ?_)
    · simp only [kη1, dη1, PeriodicSobolev.val_toLower, torusCosCoeff_derivOp,
        torusSinCoeff_kOp, torusCosCoeff_kOp]; ring
    · simp only [kη1, dη1, PeriodicSobolev.val_toLower, torusSinCoeff_derivOp,
        torusCosCoeff_kOp, torusSinCoeff_kOp]; ring
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · have hsin := congrArg (fun u : Hper 0 ↦ -(k 0 : ℝ) * torusSinCoeff u.val k) hres
    rw [PeriodicSobolev.val_zero, torusSinCoeff_zero_periodic Real.two_pi_pos, mul_zero] at hsin
    rw [babenkoResidual_def, hmul_eq] at hsin
    have hd1 : -(k 0 : ℝ) * torusSinCoeff
          ((c ^ 2) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η)).val k =
        torusCosCoeff ((c ^ 2) • kOp 0 dη1).val k := by
      simp only [dη1, PeriodicSobolev.val_smul, torusSinCoeff_smul_periodic Real.two_pi_pos,
        torusCosCoeff_smul_periodic Real.two_pi_pos, PeriodicSobolev.val_toLower,
        torusSinCoeff_kOp, torusCosCoeff_kOp, torusCosCoeff_derivOp]
      ring
    have hd2 : -(k 0 : ℝ) * torusSinCoeff (PeriodicSobolev.toLower (Nat.zero_le 3) η).val k =
        torusCosCoeff (PeriodicSobolev.toLower (Nat.zero_le 1) dη1).val k := by
      simp only [dη1, PeriodicSobolev.val_toLower, torusCosCoeff_derivOp]
    have hd3 : -(k 0 : ℝ) * torusSinCoeff ((1 / 2 : ℝ) • kOp 0 (sqHper1 η)).val k =
        torusCosCoeff (kOp 0 (mulOp1 η dη1)).val k := by
      have hk := congrArg (fun u : Hper 0 ↦ torusCosCoeff u.val k) (derivOp_sqHper1 η)
      simp only [torusCosCoeff_derivOp, PeriodicSobolev.val_smul,
        torusCosCoeff_smul_periodic Real.two_pi_pos] at hk
      simp only [PeriodicSobolev.val_smul, torusSinCoeff_smul_periodic Real.two_pi_pos,
        torusSinCoeff_kOp, torusCosCoeff_kOp, dη1]
      calc
        -(k 0 : ℝ) * (1 / 2 * (|(k 0 : ℝ)| * torusSinCoeff (sqHper1 η).val k))
            = |(k 0 : ℝ)| * ((1 / 2 : ℝ) * (-(k 0 : ℝ) * torusSinCoeff (sqHper1 η).val k)) := by
              ring
        _ = |(k 0 : ℝ)| * ((1 / 2 : ℝ) * (2 * torusCosCoeff
              (mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) η)
                (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))).val k)) := by
              rw [hk]
        _ = |(k 0 : ℝ)| * torusCosCoeff (PeriodicSobolev.toLower (Nat.zero_le 1)
              (mulOp1 η (PeriodicSobolev.toLower (Nat.le_succ 1) (derivOp 2 η)))).val k := by
              rw [toLower_mulOp1, toLower_toLower_lin]; ring
        _ = |(k 0 : ℝ)| * torusCosCoeff
              (mulOp1 η (PeriodicSobolev.toLower (Nat.le_succ 1) (derivOp 2 η))).val k := by
              simp only [PeriodicSobolev.val_toLower]
    have hd4 : -(k 0 : ℝ) * torusSinCoeff
          (PeriodicSobolev.toLower (Nat.zero_le 1) (mulOp1 η kη1)).val k =
        torusCosCoeff (mulOp0 (kOp 2 η) (PeriodicSobolev.toLower (Nat.zero_le 1) dη1) +
          mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) η) (kOp 0 dη1)).val k := by
      have hd := congrArg (fun u : Hper 0 ↦ torusCosCoeff u.val k) (derivOp_mulOp1 η kη1)
      have h1 : PeriodicSobolev.toLower (Nat.zero_le 1) kη1 =
          PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η) := toLower_toLower_lin _ _ _
      have h2 : mulOp0 (derivOp 2 η) (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η)) =
          mulOp0 (kOp 2 η) (PeriodicSobolev.toLower (Nat.zero_le 1) dη1) := by
        rw [mulOp0_comm_toLower]
        simp only [dη1, toLower_toLower_lin]
      rw [h1, hk_deriv, h2, PeriodicSobolev.val_add, torusCosCoeff_add_periodic Real.two_pi_pos,
        torusCosCoeff_derivOp] at hd
      rw [PeriodicSobolev.val_add, torusCosCoeff_add_periodic Real.two_pi_pos]
      simpa only [PeriodicSobolev.val_toLower] using hd
    rw [PeriodicSobolev.val_zero, torusCosCoeff_zero_periodic Real.two_pi_pos, lOp_apply]
    simp only [PeriodicSobolev.val_sub, torusCosCoeff_sub_periodic Real.two_pi_pos,
      torusSinCoeff_sub_periodic Real.two_pi_pos] at hsin ⊢
    change torusCosCoeff ((c ^ 2) • kOp 0 dη1).val k -
        torusCosCoeff (mulOp0 (constOne 2 + kOp 2 η)
          (PeriodicSobolev.toLower (Nat.zero_le 1) dη1)).val k -
        torusCosCoeff (mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) η) (kOp 0 dη1)).val k -
        torusCosCoeff (kOp 0 (mulOp1 η dη1)).val k = 0
    have hsplit : mulOp0 (constOne 2 + kOp 2 η) (PeriodicSobolev.toLower (Nat.zero_le 1) dη1) =
        PeriodicSobolev.toLower (Nat.zero_le 1) dη1 +
          mulOp0 (kOp 2 η) (PeriodicSobolev.toLower (Nat.zero_le 1) dη1) := by
      rw [mulOp0_add_left, mulOp0_constOne_left]
    rw [hsplit, PeriodicSobolev.val_add, torusCosCoeff_add_periodic Real.two_pi_pos]
    rw [PeriodicSobolev.val_add, torusCosCoeff_add_periodic Real.two_pi_pos] at hd4
    linarith
  · have hcos := congrArg (fun u : Hper 0 ↦ (k 0 : ℝ) * torusCosCoeff u.val k) hres
    rw [PeriodicSobolev.val_zero, torusCosCoeff_zero_periodic Real.two_pi_pos, mul_zero] at hcos
    rw [babenkoResidual_def, hmul_eq] at hcos
    have hd1 : (k 0 : ℝ) * torusCosCoeff
          ((c ^ 2) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η)).val k =
        torusSinCoeff ((c ^ 2) • kOp 0 dη1).val k := by
      simp only [dη1, PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic Real.two_pi_pos,
        torusSinCoeff_smul_periodic Real.two_pi_pos, PeriodicSobolev.val_toLower,
        torusCosCoeff_kOp, torusSinCoeff_kOp, torusSinCoeff_derivOp]
      ring
    have hd2 : (k 0 : ℝ) * torusCosCoeff (PeriodicSobolev.toLower (Nat.zero_le 3) η).val k =
        torusSinCoeff (PeriodicSobolev.toLower (Nat.zero_le 1) dη1).val k := by
      simp only [dη1, PeriodicSobolev.val_toLower, torusSinCoeff_derivOp]
    have hd3 : (k 0 : ℝ) * torusCosCoeff ((1 / 2 : ℝ) • kOp 0 (sqHper1 η)).val k =
        torusSinCoeff (kOp 0 (mulOp1 η dη1)).val k := by
      have hk := congrArg (fun u : Hper 0 ↦ torusSinCoeff u.val k) (derivOp_sqHper1 η)
      simp only [torusSinCoeff_derivOp, PeriodicSobolev.val_smul,
        torusSinCoeff_smul_periodic Real.two_pi_pos] at hk
      simp only [PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic Real.two_pi_pos,
        torusCosCoeff_kOp, torusSinCoeff_kOp, dη1]
      calc
        (k 0 : ℝ) * (1 / 2 * (|(k 0 : ℝ)| * torusCosCoeff (sqHper1 η).val k))
            = |(k 0 : ℝ)| * ((1 / 2 : ℝ) * ((k 0 : ℝ) * torusCosCoeff (sqHper1 η).val k)) := by
              ring
        _ = |(k 0 : ℝ)| * ((1 / 2 : ℝ) * (2 * torusSinCoeff
              (mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) η)
                (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))).val k)) := by
              rw [hk]
        _ = |(k 0 : ℝ)| * torusSinCoeff (PeriodicSobolev.toLower (Nat.zero_le 1)
              (mulOp1 η (PeriodicSobolev.toLower (Nat.le_succ 1) (derivOp 2 η)))).val k := by
              rw [toLower_mulOp1, toLower_toLower_lin]; ring
        _ = |(k 0 : ℝ)| * torusSinCoeff
              (mulOp1 η (PeriodicSobolev.toLower (Nat.le_succ 1) (derivOp 2 η))).val k := by
              simp only [PeriodicSobolev.val_toLower]
    have hd4 : (k 0 : ℝ) * torusCosCoeff
          (PeriodicSobolev.toLower (Nat.zero_le 1) (mulOp1 η kη1)).val k =
        torusSinCoeff (mulOp0 (kOp 2 η) (PeriodicSobolev.toLower (Nat.zero_le 1) dη1) +
          mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) η) (kOp 0 dη1)).val k := by
      have hd := congrArg (fun u : Hper 0 ↦ torusSinCoeff u.val k) (derivOp_mulOp1 η kη1)
      have h1 : PeriodicSobolev.toLower (Nat.zero_le 1) kη1 =
          PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η) := toLower_toLower_lin _ _ _
      have h2 : mulOp0 (derivOp 2 η) (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η)) =
          mulOp0 (kOp 2 η) (PeriodicSobolev.toLower (Nat.zero_le 1) dη1) := by
        rw [mulOp0_comm_toLower]
        simp only [dη1, toLower_toLower_lin]
      rw [h1, hk_deriv, h2, PeriodicSobolev.val_add, torusSinCoeff_add_periodic Real.two_pi_pos,
        torusSinCoeff_derivOp] at hd
      rw [PeriodicSobolev.val_add, torusSinCoeff_add_periodic Real.two_pi_pos]
      simpa only [PeriodicSobolev.val_toLower] using hd
    rw [PeriodicSobolev.val_zero, torusSinCoeff_zero_periodic Real.two_pi_pos, lOp_apply]
    simp only [PeriodicSobolev.val_sub, torusSinCoeff_sub_periodic Real.two_pi_pos,
      torusCosCoeff_sub_periodic Real.two_pi_pos] at hcos ⊢
    change torusSinCoeff ((c ^ 2) • kOp 0 dη1).val k -
        torusSinCoeff (mulOp0 (constOne 2 + kOp 2 η)
          (PeriodicSobolev.toLower (Nat.zero_le 1) dη1)).val k -
        torusSinCoeff (mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) η) (kOp 0 dη1)).val k -
        torusSinCoeff (kOp 0 (mulOp1 η dη1)).val k = 0
    have hsplit : mulOp0 (constOne 2 + kOp 2 η) (PeriodicSobolev.toLower (Nat.zero_le 1) dη1) =
        PeriodicSobolev.toLower (Nat.zero_le 1) dη1 +
          mulOp0 (kOp 2 η) (PeriodicSobolev.toLower (Nat.zero_le 1) dη1) := by
      rw [mulOp0_add_left, mulOp0_constOne_left]
    rw [hsplit, PeriodicSobolev.val_add, torusSinCoeff_add_periodic Real.two_pi_pos]
    rw [PeriodicSobolev.val_add, torusSinCoeff_add_periodic Real.two_pi_pos] at hd4
    linarith

/-! ### Parity Preservation for Even Profiles $\eta$ -/

private lemma hilbertOp0_even {v : Hper 0} (hv : IsEvenPeriodic v) :
    IsOddPeriodic (hilbertOp 0 v) := by
  have h := IsEvenPeriodic.hilbertOp (m := 0) (by rwa [toLower_self_zero])
  rwa [toLower_self_zero] at h

private lemma hilbertOp0_odd {v : Hper 0} (hv : IsOddPeriodic v) :
    IsEvenPeriodic (hilbertOp 0 v) := by
  have h := IsOddPeriodic.hilbertOp (m := 0) (by rwa [toLower_self_zero])
  rwa [toLower_self_zero] at h

private lemma kOp0_even {v : Hper 1}
    (hv : IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le 1) v)) :
    IsEvenPeriodic (kOp 0 v) := by
  have h := IsEvenPeriodic.kOp (m := 0) hv
  rwa [toLower_self_zero] at h

private lemma kOp0_odd {v : Hper 1}
    (hv : IsOddPeriodic (PeriodicSobolev.toLower (Nat.zero_le 1) v)) :
    IsOddPeriodic (kOp 0 v) := by
  have h := IsOddPeriodic.kOp (m := 0) hv
  rwa [toLower_self_zero] at h

private lemma mulOp0_odd_even {f : Hper 2} {u : Hper 0}
    (hf : IsOddPeriodic (PeriodicSobolev.toLower (Nat.zero_le 2) f))
    (hu : IsEvenPeriodic u) : IsOddPeriodic (mulOp0 f u) := fun k ↦ by
  rw [isOddPeriodic_def] at hf
  simp only [PeriodicSobolev.val_toLower] at hf
  rw [← inner0_cosMode_left, inner0_comm, inner0_mulOp0_left]
  refine inner0_eq_zero_of_even_odd hu fun n ↦ ?_
  rw [(torusCoeff_mulOp0_cosMode f k n).1, hf (n - k), hf (n + k)]
  ring

private lemma smul0_even (r : ℝ) {u : Hper 0} (hu : IsEvenPeriodic u) :
    IsEvenPeriodic (r • u) := fun k ↦ by
  rw [PeriodicSobolev.val_smul, torusSinCoeff_smul_periodic Real.two_pi_pos, hu k, mul_zero]

private lemma smul0_odd (r : ℝ) {u : Hper 0} (hu : IsOddPeriodic u) :
    IsOddPeriodic (r • u) := fun k ↦ by
  rw [PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic Real.two_pi_pos, hu k, mul_zero]

private lemma sub0_even {u v : Hper 0} (hu : IsEvenPeriodic u) (hv : IsEvenPeriodic v) :
    IsEvenPeriodic (u - v) := fun k ↦ by
  rw [PeriodicSobolev.val_sub, torusSinCoeff_sub_periodic Real.two_pi_pos, hu k, hv k, sub_zero]

private lemma sub0_odd {u v : Hper 0} (hu : IsOddPeriodic u) (hv : IsOddPeriodic v) :
    IsOddPeriodic (u - v) := fun k ↦ by
  rw [PeriodicSobolev.val_sub, torusCosCoeff_sub_periodic Real.two_pi_pos, hu k, hv k, sub_zero]

private lemma isEvenPeriodic_one_add_kOp {η : Hper 3}
    (hη : IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le 3) η)) :
    IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le 2) (constOne 2 + kOp 2 η)) := by
  rw [map_add, toLower_constOne]
  exact isEvenPeriodic_constOne.add (hη.kOp (m := 2))

/-- $\mathcal{M}$ preserves even parity when $\eta$ is even. -/
theorem IsEvenPeriodic.mOp_even {η : Hper 3}
    (hη : IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le 3) η))
    {v : Hper 0} (hv : IsEvenPeriodic v) : IsEvenPeriodic (mOp η v) := by
  rw [mOp_apply]
  exact ((isEvenPeriodic_one_add_kOp hη).mulOp0_even hv).add
    ((hη.derivOp (m := 2)).mulOp0_odd (hilbertOp0_even hv))

/-- $\mathcal{M}$ preserves odd parity when $\eta$ is even. -/
theorem IsEvenPeriodic.mOp_odd {η : Hper 3}
    (hη : IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le 3) η))
    {v : Hper 0} (hv : IsOddPeriodic v) : IsOddPeriodic (mOp η v) := by
  rw [mOp_apply]
  exact ((isEvenPeriodic_one_add_kOp hη).mulOp0_odd hv).add
    (mulOp0_odd_even (hη.derivOp (m := 2)) (hilbertOp0_odd hv))

/-- $\mathcal{M}^*$ preserves even parity when $\eta$ is even. -/
theorem IsEvenPeriodic.mAdjOp_even {η : Hper 3}
    (hη : IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le 3) η))
    {w : Hper 0} (hw : IsEvenPeriodic w) : IsEvenPeriodic (mAdjOp η w) := by
  rw [mAdjOp_apply]
  exact sub0_even ((isEvenPeriodic_one_add_kOp hη).mulOp0_even hw)
    (hilbertOp0_odd (mulOp0_odd_even (hη.derivOp (m := 2)) hw))

/-- $\mathcal{M}^*$ preserves odd parity when $\eta$ is even. -/
theorem IsEvenPeriodic.mAdjOp_odd {η : Hper 3}
    (hη : IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le 3) η))
    {w : Hper 0} (hw : IsOddPeriodic w) : IsOddPeriodic (mAdjOp η w) := by
  rw [mAdjOp_apply]
  exact sub0_odd ((isEvenPeriodic_one_add_kOp hη).mulOp0_odd hw)
    (hilbertOp0_even ((hη.derivOp (m := 2)).mulOp0_odd hw))

/-- $\mathcal{L}$ preserves even parity when $\eta$ is even. -/
theorem IsEvenPeriodic.lOp_even (c : ℝ) {η : Hper 3}
    (hη : IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le 3) η))
    {v : Hper 1} (hv : IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le 1) v)) :
    IsEvenPeriodic (lOp c η v) := by
  rw [lOp_apply]
  have hη2 : IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le 2)
      (PeriodicSobolev.toLower (by omega : 2 ≤ 3) η)) := by
    rwa [toLower_toLower_lin]
  have h2 := IsEvenPeriodic.mulOp0_even (isEvenPeriodic_one_add_kOp hη) hv
  have h3 := IsEvenPeriodic.mulOp0_even hη2 (kOp0_even hv)
  have hm : IsEvenPeriodic (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (mulOp1 η v)) := by
    rw [toLower_mulOp1]
    exact IsEvenPeriodic.mulOp0_even hη2 hv
  exact sub0_even (sub0_even (sub0_even (smul0_even (c ^ 2) (kOp0_even hv)) h2) h3)
    (kOp0_even hm)

/-- $\mathcal{L}$ preserves odd parity when $\eta$ is even. -/
theorem IsEvenPeriodic.lOp_odd (c : ℝ) {η : Hper 3}
    (hη : IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le 3) η))
    {v : Hper 1} (hv : IsOddPeriodic (PeriodicSobolev.toLower (Nat.zero_le 1) v)) :
    IsOddPeriodic (lOp c η v) := by
  rw [lOp_apply]
  have hη2 : IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le 2)
      (PeriodicSobolev.toLower (by omega : 2 ≤ 3) η)) := by
    rwa [toLower_toLower_lin]
  have h2 := IsEvenPeriodic.mulOp0_odd (isEvenPeriodic_one_add_kOp hη) hv
  have h3 := IsEvenPeriodic.mulOp0_odd hη2 (kOp0_odd hv)
  have hm : IsOddPeriodic (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (mulOp1 η v)) := by
    rw [toLower_mulOp1]
    exact IsEvenPeriodic.mulOp0_odd hη2 hv
  exact sub0_odd (sub0_odd (sub0_odd (smul0_odd (c ^ 2) (kOp0_odd hv)) h2) h3)
    (kOp0_odd hm)

/-! ### Co-Periodic Spectral Stability Problem and Remarks 3–5 -/

/-- Real eigenvalue predicate for the generalized spectral problem:
$K w = \lambda \mathcal{M} v$ and $\mathcal{L} v = \lambda (\mathcal{M}^* w - 2c \mathcal{H} v)$
with $(v, w) \ne (0, 0)$. -/
def IsSpectralEigenvalueReal (c : ℝ) (η : Hper 3) (lam : ℝ) (v w : Hper 1) : Prop :=
  (v ≠ 0 ∨ w ≠ 0) ∧
    kOp 0 w = lam • mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) v) ∧
    lOp c η v = lam •
      (mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 1) w) -
        (2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) v))

/-- Complex eigenvalue predicate for the generalized spectral problem
split into real and imaginary components $(v_{\mathrm{re}} + i v_{\mathrm{im}},
w_{\mathrm{re}} + i w_{\mathrm{im}}) \ne (0, 0)$ with $\lambda \in \mathbb{C}$. -/
def IsSpectralEigenvalueComplex (c : ℝ) (η : Hper 3) (lam : ℂ)
    (vRe vIm wRe wIm : Hper 1) : Prop :=
  (vRe ≠ 0 ∨ vIm ≠ 0 ∨ wRe ≠ 0 ∨ wIm ≠ 0) ∧
    kOp 0 wRe =
      lam.re • mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) vRe) -
        lam.im • mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) vIm) ∧
    kOp 0 wIm =
      lam.re • mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) vIm) +
        lam.im • mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) vRe) ∧
    lOp c η vRe =
      lam.re • (mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 1) wRe) -
          (2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) vRe)) -
        lam.im • (mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 1) wIm) -
          (2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) vIm)) ∧
    lOp c η vIm =
      lam.re • (mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 1) wIm) -
          (2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) vIm)) +
        lam.im • (mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 1) wRe) -
          (2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) vRe))

/-- Unfolding lemma for `IsSpectralEigenvalueReal`. -/
@[simp]
theorem isSpectralEigenvalueReal_iff (c : ℝ) (η : Hper 3) (lam : ℝ) (v w : Hper 1) :
    IsSpectralEigenvalueReal c η lam v w ↔
      (v ≠ 0 ∨ w ≠ 0) ∧
        kOp 0 w = lam • mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) v) ∧
        lOp c η v = lam •
          (mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 1) w) -
            (2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) v)) :=
  Iff.rfl

/-- Unfolding lemma for `IsSpectralEigenvalueComplex`. -/
@[simp]
theorem isSpectralEigenvalueComplex_iff (c : ℝ) (η : Hper 3) (lam : ℂ)
    (vRe vIm wRe wIm : Hper 1) :
    IsSpectralEigenvalueComplex c η lam vRe vIm wRe wIm ↔
      (vRe ≠ 0 ∨ vIm ≠ 0 ∨ wRe ≠ 0 ∨ wIm ≠ 0) ∧
        kOp 0 wRe =
          lam.re • mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) vRe) -
            lam.im • mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) vIm) ∧
        kOp 0 wIm =
          lam.re • mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) vIm) +
            lam.im • mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) vRe) ∧
        lOp c η vRe =
          lam.re • (mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 1) wRe) -
              (2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) vRe)) -
            lam.im • (mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 1) wIm) -
              (2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) vIm)) ∧
        lOp c η vIm =
          lam.re • (mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 1) wIm) -
              (2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) vIm)) +
            lam.im • (mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 1) wRe) -
              (2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) vRe)) :=
  Iff.rfl

/-- A real eigenvalue `IsSpectralEigenvalueReal c η r v w` embeds as a complex eigenvalue
`lam = (r : ℂ)` with zero imaginary component. -/
theorem isSpectralEigenvalueComplex_of_real {c : ℝ} {η : Hper 3} {r : ℝ} {v w : Hper 1}
    (h : IsSpectralEigenvalueReal c η r v w) :
    IsSpectralEigenvalueComplex c η (r : ℂ) v 0 w 0 := by
  rcases h with ⟨hne, hk, hl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rcases hne with hv | hw
    · exact Or.inl hv
    · exact Or.inr (Or.inr (Or.inl hw))
  · simp only [Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero, hk]
  · simp only [Complex.ofReal_re, Complex.ofReal_im, map_zero, smul_zero, zero_smul, add_zero]
  · simp only [Complex.ofReal_re, Complex.ofReal_im, map_zero, smul_zero, sub_zero, hl]
  · simp only [Complex.ofReal_re, Complex.ofReal_im, map_zero, smul_zero, sub_zero, zero_smul,
      add_zero]

/-- A purely imaginary eigenvalue `lam = (ω : ℂ) * Complex.I` corresponds to the real system:
`kOp 0 wRe = -(ω • mOp η vIm)`, `kOp 0 wIm = ω • mOp η vRe`,
`lOp c η vRe = -(ω • (mAdjOp η wIm - (2 * c) • hilbertOp 0 vIm))`, and
`lOp c η vIm = ω • (mAdjOp η wRe - (2 * c) • hilbertOp 0 vRe)`. -/
theorem isSpectralEigenvalueComplex_of_imag {c : ℝ} {η : Hper 3} {ω : ℝ}
    {vRe vIm wRe wIm : Hper 1}
    (hne : vRe ≠ 0 ∨ vIm ≠ 0 ∨ wRe ≠ 0 ∨ wIm ≠ 0)
    (hkRe : kOp 0 wRe = -(ω • mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) vIm)))
    (hkIm : kOp 0 wIm = ω • mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) vRe))
    (hlRe : lOp c η vRe =
      -(ω • (mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 1) wIm) -
        (2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) vIm))))
    (hlIm : lOp c η vIm =
      ω • (mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 1) wRe) -
        (2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) vRe))) :
    IsSpectralEigenvalueComplex c η ((ω : ℂ) * Complex.I) vRe vIm wRe wIm := by
  refine ⟨hne, ?_, ?_, ?_, ?_⟩ <;>
    simp [Complex.mul_re, Complex.mul_im, hkRe, hkIm, hlRe, hlIm, sub_eq_add_neg]

/-- Remark 3 (lines 346–348): $(\eta', 0)$ and $(0, 1)$ lie in the kernel ($\lambda = 0$) of
the spectral stability problem whenever `IsBabenkoSolution c η`. -/
theorem kernel_eigenfunctions_zero {c : ℝ} {η : Hper 3}
    (hη : IsBabenkoSolution c η)
    (hd : PeriodicSobolev.toLower (Nat.le_succ 1) (derivOp 2 η) ≠ 0) :
    IsSpectralEigenvalueReal c η 0
        (PeriodicSobolev.toLower (Nat.le_succ 1) (derivOp 2 η)) 0 ∧
      IsSpectralEigenvalueReal c η 0 0 (constOne 1) := by
  refine ⟨⟨Or.inl hd, ?_, ?_⟩, ⟨Or.inr (constOne_ne_zero 1), ?_, ?_⟩⟩
  · simp only [map_zero, zero_smul]
  · simp only [lOp_derivOp c η hη, zero_smul]
  · simp only [kOp_constOne, zero_smul]
  · simp only [map_zero, smul_zero, sub_zero, zero_smul]

/-- Remark 4 (lines 384–387): explicit block inverse formula for
$B = \begin{pmatrix} \mathcal{M} & 0 \\ -2c\mathcal{H} & \mathcal{M}^* \end{pmatrix}$
given inverses of $\mathcal{M}$ and $\mathcal{M}^*$. -/
theorem blockB_inverse_formula (c : ℝ) (η : Hper 3)
    (mInv mAdjInv : Hper 0 →L[ℝ] Hper 0)
    (hmR : ∀ f, mOp η (mInv f) = f) (hmL : ∀ v, mInv (mOp η v) = v)
    (haR : ∀ g, mAdjOp η (mAdjInv g) = g) (haL : ∀ w, mAdjInv (mAdjOp η w) = w) :
    (∀ f g : Hper 0,
      let v := mInv f
      let w := mAdjInv (g + (2 * c) • hilbertOp 0 (mInv f))
      mOp η v = f ∧ (-(2 * c) • hilbertOp 0 v + mAdjOp η w) = g) ∧
    (∀ v w : Hper 0,
      let f := mOp η v
      let g := -(2 * c) • hilbertOp 0 v + mAdjOp η w
      mInv f = v ∧ mAdjInv (g + (2 * c) • hilbertOp 0 (mInv f)) = w) := by
  refine ⟨fun f g ↦ ?_, fun v w ↦ ?_⟩
  · dsimp only
    rw [hmR f, haR]
    refine ⟨rfl, ?_⟩
    module
  · dsimp only
    rw [hmL v]
    have hsum : (-(2 * c) • hilbertOp 0 v + mAdjOp η w) + (2 * c) • hilbertOp 0 v = mAdjOp η w := by
      module
    rw [hsum, haL w]
    exact ⟨rfl, rfl⟩

private lemma real_imag_eq_zero_of_complex_mul_eq_zero {a b x y : ℝ} (hab : a ≠ 0 ∨ b ≠ 0)
    (h1 : a * x - b * y = 0) (h2 : a * y + b * x = 0) : x = 0 ∧ y = 0 := by
  have hsq : a ^ 2 + b ^ 2 ≠ 0 := by
    rcases hab with ha | hb
    · exact ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b))
    · exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hb))
  have hx : (a ^ 2 + b ^ 2) * x = 0 := by linear_combination a * h1 + b * h2
  have hy : (a ^ 2 + b ^ 2) * y = 0 := by linear_combination a * h2 - b * h1
  exact ⟨(mul_eq_zero.1 hx).resolve_left hsq, (mul_eq_zero.1 hy).resolve_left hsq⟩

private lemma complex_ne_zero_parts {lam : ℂ} (hlam : lam ≠ 0) : lam.re ≠ 0 ∨ lam.im ≠ 0 := by
  by_contra h
  push Not at h
  exact hlam (Complex.ext h.1 h.2)

private lemma inner0_derivOp_mAdjOp (η : Hper 3) (w : Hper 1) :
    inner0 (PeriodicSobolev.toLower (Nat.zero_le 1)
        (PeriodicSobolev.toLower (Nat.le_succ 1) (derivOp 2 η)))
      (mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 1) w)) =
    inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))
      (PeriodicSobolev.toLower (Nat.zero_le 1) w) := by
  rw [← inner0_mOp_left, toLower_toLower_lin, mOp_derivOp]

private lemma inner0_derivOp_hilbertOp_lin (η : Hper 3) (v : Hper 1) :
    inner0 (PeriodicSobolev.toLower (Nat.zero_le 1)
        (PeriodicSobolev.toLower (Nat.le_succ 1) (derivOp 2 η)))
      (hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) v)) =
    inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
      (PeriodicSobolev.toLower (Nat.zero_le 1) v) := by
  rw [inner0_hilbertOp_skew]
  have hd : PeriodicSobolev.toLower (Nat.zero_le 1)
      (PeriodicSobolev.toLower (Nat.le_succ 1) (derivOp 2 η)) =
      derivOp 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 3) η) := by
    apply PeriodicSobolev.ext
    refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
    · simp [PeriodicSobolev.val_toLower]
    · simp [PeriodicSobolev.val_toLower]
  have hkη : PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η) =
      kOp 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 3) η) :=
    toLower_kOp (Nat.zero_le 2) η
  rw [hd, ← inner0_neg_left, neg_hilbertOp_derivOp, hkη]

/-- Remark 6 (`\label{orth-conditions}`, lines 579–591): every complex eigenfunction
$(v_{\mathrm{re}} + i v_{\mathrm{im}}, w_{\mathrm{re}} + i w_{\mathrm{im}})$ of
`\eqref{spec-Bab-eq}` with $\lambda \in \mathbb{C} \setminus \{0\}$ satisfies the two
orthogonality conditions $\langle 1 + 2K\eta, v \rangle = 0$ and
$\langle \eta', w \rangle - 2c\langle K\eta, v \rangle = 0$ on both real and imaginary parts. -/
theorem orth_conditions_of_eigenfunction_complex {c : ℝ} {η : Hper 3}
    (hη : IsBabenkoSolution c η) {lam : ℂ} (hlam : lam ≠ 0) {vRe vIm wRe wIm : Hper 1}
    (heig : IsSpectralEigenvalueComplex c η lam vRe vIm wRe wIm) :
    (inner0 (constOne 0 + (2 : ℝ) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
        (PeriodicSobolev.toLower (Nat.zero_le 1) vRe) = 0 ∧
      inner0 (constOne 0 + (2 : ℝ) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
        (PeriodicSobolev.toLower (Nat.zero_le 1) vIm) = 0) ∧
      (inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))
          (PeriodicSobolev.toLower (Nat.zero_le 1) wRe) -
        2 * c * inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
          (PeriodicSobolev.toLower (Nat.zero_le 1) vRe) = 0 ∧
       inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))
          (PeriodicSobolev.toLower (Nat.zero_le 1) wIm) -
        2 * c * inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
          (PeriodicSobolev.toLower (Nat.zero_le 1) vIm) = 0) := by
  rcases heig with ⟨_, hkRe, hkIm, hlRe, hlIm⟩
  have hpart := complex_ne_zero_parts hlam
  have h1Re : lam.re * inner0 (constOne 0 + (2 : ℝ) •
        PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
        (PeriodicSobolev.toLower (Nat.zero_le 1) vRe) -
      lam.im * inner0 (constOne 0 + (2 : ℝ) •
        PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
        (PeriodicSobolev.toLower (Nat.zero_le 1) vIm) = 0 := by
    have h0 := inner0_constOne_kOp0 wRe
    rw [hkRe, inner0_sub_right, inner0_smul_right, inner0_smul_right,
      inner0_comm (constOne 0) (mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) vRe)),
      inner0_mOp_left, mAdjOp_constOne,
      inner0_comm (constOne 0) (mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) vIm)),
      inner0_mOp_left, mAdjOp_constOne,
      inner0_comm (PeriodicSobolev.toLower (Nat.zero_le 1) vRe),
      inner0_comm (PeriodicSobolev.toLower (Nat.zero_le 1) vIm)] at h0
    convert h0
  have h1Im : lam.re * inner0 (constOne 0 + (2 : ℝ) •
        PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
        (PeriodicSobolev.toLower (Nat.zero_le 1) vIm) +
      lam.im * inner0 (constOne 0 + (2 : ℝ) •
        PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
        (PeriodicSobolev.toLower (Nat.zero_le 1) vRe) = 0 := by
    have h0 := inner0_constOne_kOp0 wIm
    rw [hkIm, inner0_add_right, inner0_smul_right, inner0_smul_right,
      inner0_comm (constOne 0) (mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) vIm)),
      inner0_mOp_left, mAdjOp_constOne,
      inner0_comm (constOne 0) (mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) vRe)),
      inner0_mOp_left, mAdjOp_constOne,
      inner0_comm (PeriodicSobolev.toLower (Nat.zero_le 1) vIm),
      inner0_comm (PeriodicSobolev.toLower (Nat.zero_le 1) vRe)] at h0
    convert h0
  have h2Re : lam.re * (inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))
          (PeriodicSobolev.toLower (Nat.zero_le 1) wRe) -
        2 * c * inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
          (PeriodicSobolev.toLower (Nat.zero_le 1) vRe)) -
      lam.im * (inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))
          (PeriodicSobolev.toLower (Nat.zero_le 1) wIm) -
        2 * c * inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
          (PeriodicSobolev.toLower (Nat.zero_le 1) vIm)) = 0 := by
    have h0 : inner0 (PeriodicSobolev.toLower (Nat.zero_le 1)
        (PeriodicSobolev.toLower (Nat.le_succ 1) (derivOp 2 η))) (lOp c η vRe) = 0 := by
      rw [← inner0_lOp_symm, lOp_derivOp c η hη, inner0_def, inner_zero_left, mul_zero]
    rw [hlRe, inner0_sub_right, inner0_smul_right, inner0_smul_right, inner0_sub_right,
      inner0_sub_right, inner0_smul_right, inner0_smul_right, inner0_derivOp_mAdjOp,
      inner0_derivOp_mAdjOp, inner0_derivOp_hilbertOp_lin, inner0_derivOp_hilbertOp_lin] at h0
    convert h0
  have h2Im : lam.re * (inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))
          (PeriodicSobolev.toLower (Nat.zero_le 1) wIm) -
        2 * c * inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
          (PeriodicSobolev.toLower (Nat.zero_le 1) vIm)) +
      lam.im * (inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))
          (PeriodicSobolev.toLower (Nat.zero_le 1) wRe) -
        2 * c * inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
          (PeriodicSobolev.toLower (Nat.zero_le 1) vRe)) = 0 := by
    have h0 : inner0 (PeriodicSobolev.toLower (Nat.zero_le 1)
        (PeriodicSobolev.toLower (Nat.le_succ 1) (derivOp 2 η))) (lOp c η vIm) = 0 := by
      rw [← inner0_lOp_symm, lOp_derivOp c η hη, inner0_def, inner_zero_left, mul_zero]
    rw [hlIm, inner0_add_right, inner0_smul_right, inner0_smul_right, inner0_sub_right,
      inner0_sub_right, inner0_smul_right, inner0_smul_right, inner0_derivOp_mAdjOp,
      inner0_derivOp_mAdjOp, inner0_derivOp_hilbertOp_lin, inner0_derivOp_hilbertOp_lin] at h0
    convert h0
  exact ⟨real_imag_eq_zero_of_complex_mul_eq_zero hpart h1Re h1Im,
    real_imag_eq_zero_of_complex_mul_eq_zero hpart h2Re h2Im⟩

/-- Remark 6 (`\label{orth-conditions}`, lines 588–591): every real eigenfunction $(v, w)$ of
`\eqref{spec-Bab-eq}` with $\lambda \ne 0$ satisfies the two orthogonality conditions
$\langle 1 + 2K\eta, v \rangle = 0$ and $\langle \eta', w \rangle - 2c\langle K\eta, v \rangle = 0$.
-/
theorem orth_conditions_of_eigenfunction {c : ℝ} {η : Hper 3} (hη : IsBabenkoSolution c η)
    {lam : ℝ} (hlam : lam ≠ 0) {v w : Hper 1}
    (heig : IsSpectralEigenvalueReal c η lam v w) :
    inner0 (constOne 0 + (2 : ℝ) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
        (PeriodicSobolev.toLower (Nat.zero_le 1) v) = 0 ∧
      inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))
          (PeriodicSobolev.toLower (Nat.zero_le 1) w) -
        2 * c * inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
          (PeriodicSobolev.toLower (Nat.zero_le 1) v) = 0 := by
  have h := orth_conditions_of_eigenfunction_complex hη (Complex.ofReal_ne_zero.2 hlam)
    (isSpectralEigenvalueComplex_of_real heig)
  exact ⟨h.1.1, h.2.1⟩

/-- Stokes-normalized pseudoinverse $K_\eta^{-1} : L^2(\mathbb{T}) \toL[\mathbb{R}]
H^1_{\mathrm{per}}(\mathbb{T})$ solving $K(K_\eta^{-1} f) = f$ on zero-mean `f` subject to
the spectral gauge condition $\langle 1 + K\eta, K_\eta^{-1} f \rangle = 0$ (Section 5,
lines 797–803). -/
def kInvStokes (η : Hper 3) : Hper 0 →L[ℝ] Hper 1 :=
  kInv0 0 -
    (((2 * Real.pi)⁻¹ • innerSL ℝ (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))).comp
      ((PeriodicSobolev.toLower (Nat.zero_le 1)).comp (kInv0 0))).smulRight (constOne 1)

/-- Evaluation of `kInvStokes η f`. -/
theorem kInvStokes_apply (η : Hper 3) (f : Hper 0) :
    kInvStokes η f = kInv0 0 f -
      inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
        (PeriodicSobolev.toLower (Nat.zero_le 1) (kInv0 0 f)) • constOne 1 := by
  unfold kInvStokes
  rfl

/-- `kInvStokes η f` is orthogonal to `1 + Kη` in `L^2(𝕋)`. -/
@[simp]
theorem inner0_one_add_kOp_kInvStokes (η : Hper 3) (f : Hper 0) :
    inner0 (constOne 0 + PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
      (PeriodicSobolev.toLower (Nat.zero_le 1) (kInvStokes η f)) = 0 := by
  rw [kInvStokes_apply, map_sub, map_smul, toLower_constOne, inner0_sub_right,
    inner0_add_left, inner0_constOne_kInv0, zero_add, inner0_smul_right,
    inner0_add_left, inner0_constOne_self, inner0_comm _ (constOne 0),
    inner0_constOne_kOp, add_zero, mul_one, sub_self]

/-- `kOp 0 (kInvStokes η f) = f` whenever `f` has zero mean. -/
theorem kOp_kInvStokes_of_zeroMean {η : Hper 3} {f : Hper 0}
    (hf : inner0 (constOne 0) (PeriodicSobolev.toLower (Nat.zero_le 0) f) = 0) :
    kOp 0 (kInvStokes η f) = f := by
  rw [kInvStokes_apply, map_sub, map_smul, kOp_constOne, smul_zero, sub_zero,
    kOp_kInv0_of_zeroMean hf]

/-- Unique solution `w = kInvStokes η g` of `kOp 0 w = g` satisfying the Stokes spectral
normalization `inner0 (1 + Kη) (toLower _ w) = 0`. -/
theorem eq_kInvStokes_of_kOp_eq {η : Hper 3} {w : Hper 1} {g : Hper 0}
    (hw : kOp 0 w = g)
    (hwη : inner0 (constOne 0 + PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
      (PeriodicSobolev.toLower (Nat.zero_le 1) w) = 0) :
    w = kInvStokes η g := by
  have hg : inner0 (constOne 0) (PeriodicSobolev.toLower (Nat.zero_le 0) g) = 0 := by
    rw [toLower_self_zero, ← hw, inner0_constOne_kOp0]
  have hker : kOp 0 (w - kInvStokes η g) = 0 := by
    rw [map_sub, hw, kOp_kInvStokes_of_zeroMean hg, sub_self]
  obtain ⟨c', hc'⟩ := (ker_kOp_iff (w - kInvStokes η g)).1 hker
  have hc0 : c' = 0 := by
    have h0 := congrArg (fun u : Hper 1 ↦
      inner0 (constOne 0 + PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
        (PeriodicSobolev.toLower (Nat.zero_le 1) u)) hc'
    rw [map_sub, inner0_sub_right, hwη, inner0_one_add_kOp_kInvStokes, sub_zero, map_smul,
      toLower_constOne, inner0_smul_right, inner0_add_left, inner0_constOne_self,
      inner0_comm _ (constOne 0), inner0_constOne_kOp, add_zero, mul_one] at h0
    exact h0.symm
  rw [hc0, zero_smul] at hc'
  exact sub_eq_zero.1 hc'

private lemma inner0_constOne_hilbertOp_lin (f : Hper 0) :
    inner0 (constOne 0) (hilbertOp 0 f) = 0 := by
  rw [inner0_constOne_left, torusCosCoeff_hilbertOp]
  simp

private lemma inner0_constOne_lOp (c : ℝ) (η : Hper 3) (v : Hper 1) :
    inner0 (constOne 0) (lOp c η v) =
      -(inner0 (constOne 0 + (2 : ℝ) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
        (PeriodicSobolev.toLower (Nat.zero_le 1) v)) := by
  rw [← toLower_constOne (Nat.zero_le 1), ← inner0_lOp_symm, lOp_constOne, inner0_neg_left,
    toLower_constOne]

private lemma inner0_constOne_mAdjOp (η : Hper 3) (w : Hper 1) :
    inner0 (constOne 0) (mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 1) w)) =
      inner0 (constOne 0 + PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
        (PeriodicSobolev.toLower (Nat.zero_le 1) w) := by
  rw [← inner0_mOp_left, mOp_constOne]

/-- Section 5 (lines 797–803): for real $\lambda \ne 0$, the spectral stability system
`\eqref{spec-Bab-eq}` is equivalent (with no auxiliary mean assumption on $w$) to
$w = \lambda K_\eta^{-1} \mathcal{M} v$, the orthogonality condition
$\langle 1 + 2K\eta, v \rangle = 0$, and the quadratic operator pencil
$[\mathcal{M}^* K_\eta^{-1} \mathcal{M}\lambda^2 - 2c\mathcal{H}\lambda - \mathcal{L}] v = 0$.
-/
theorem quadratic_pencil_iff (c : ℝ) (η : Hper 3) {lam : ℝ} (hlam : lam ≠ 0)
    (v w : Hper 1) :
    (kOp 0 w = lam • mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) v) ∧
      lOp c η v = lam •
        (mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 1) w) -
          (2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) v))) ↔
    (w = lam • kInvStokes η (mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) v)) ∧
      inner0 (constOne 0 + (2 : ℝ) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
        (PeriodicSobolev.toLower (Nat.zero_le 1) v) = 0 ∧
      (lam ^ 2) • mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 1)
          (kInvStokes η (mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) v)))) -
        (2 * c * lam) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) v) -
        lOp c η v = 0) := by
  have hlow : ∀ u : Hper 1, PeriodicSobolev.toLower (Nat.zero_le 1) (lam • u) =
      lam • PeriodicSobolev.toLower (Nat.zero_le 1) u :=
    fun u ↦ (PeriodicSobolev.toLower (Nat.zero_le 1)).map_smul lam u
  have hadj : ∀ u : Hper 0, mAdjOp η (lam • u) = lam • mAdjOp η u :=
    fun u ↦ (mAdjOp η).map_smul lam u
  have hpow : lam * lam = lam ^ 2 := by ring
  have h2c : lam * (2 * c) = 2 * c * lam := by ring
  have horth_iff : inner0 (constOne 0) (mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) v)) = 0 ↔
      inner0 (constOne 0 + (2 : ℝ) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
        (PeriodicSobolev.toLower (Nat.zero_le 1) v) = 0 := by
    rw [inner0_comm (constOne 0), inner0_mOp_left, mAdjOp_constOne, inner0_comm]
  have hzm_iff : ∀ z : Hper 0,
      inner0 (constOne 0) (PeriodicSobolev.toLower (Nat.zero_le 0) z) = 0 ↔
      inner0 (constOne 0) z = 0 := fun z ↦ by rw [toLower_self_zero]
  constructor
  · rintro ⟨hk, hl⟩
    have hm_zm : inner0 (constOne 0) (mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) v)) = 0 := by
      have h0 : inner0 (constOne 0) (kOp 0 w) = 0 := inner0_constOne_kOp0 w
      rw [hk, inner0_smul_right] at h0
      exact (mul_eq_zero.1 h0).resolve_left hlam
    have horth := horth_iff.1 hm_zm
    have hw_orth : inner0 (constOne 0 + PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
        (PeriodicSobolev.toLower (Nat.zero_le 1) w) = 0 := by
      have h0 := congrArg (inner0 (constOne 0)) hl
      rw [inner0_constOne_lOp, horth, neg_zero, inner0_smul_right, inner0_sub_right,
        inner0_constOne_mAdjOp, inner0_smul_right, inner0_constOne_hilbertOp_lin, mul_zero,
        sub_zero] at h0
      exact (mul_eq_zero.1 h0.symm).resolve_left hlam
    have hw_eq : w = lam • kInvStokes η (mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) v)) := by
      rw [eq_kInvStokes_of_kOp_eq hk hw_orth, (kInvStokes η).map_smul]
    refine ⟨hw_eq, horth, ?_⟩
    rw [hl, hw_eq, hlow, hadj, smul_sub, smul_smul, smul_smul, hpow, h2c]
    abel
  · rintro ⟨hw_eq, horth, hpencil⟩
    have hm_zm : inner0 (constOne 0)
        (PeriodicSobolev.toLower (Nat.zero_le 0)
          (mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) v))) = 0 :=
      (hzm_iff _).2 (horth_iff.2 horth)
    have hk : kOp 0 w = lam • mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) v) := by
      rw [hw_eq, (kOp 0).map_smul, kOp_kInvStokes_of_zeroMean hm_zm]
    have hl : lOp c η v = lam •
        (mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 1) w) -
          (2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) v)) := by
      have h0 := sub_eq_zero.1 hpencil
      rw [hw_eq, hlow, hadj, smul_sub, smul_smul, smul_smul, hpow, h2c]
      exact h0.symm
    exact ⟨hk, hl⟩

/-- Section 5 (lines 797–803): equivalence between `IsSpectralEigenvalueReal c η lam v w`
for $\lambda \ne 0$ and the quadratic operator pencil problem. -/
theorem isSpectralEigenvalueReal_iff_quadratic_pencil (c : ℝ) (η : Hper 3) {lam : ℝ}
    (hlam : lam ≠ 0) (v w : Hper 1) :
    IsSpectralEigenvalueReal c η lam v w ↔
      (v ≠ 0 ∧
        w = lam • kInvStokes η (mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) v)) ∧
        inner0 (constOne 0 + (2 : ℝ) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
          (PeriodicSobolev.toLower (Nat.zero_le 1) v) = 0 ∧
        (lam ^ 2) • mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 1)
            (kInvStokes η (mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) v)))) -
          (2 * c * lam) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) v) -
          lOp c η v = 0) := by
  rw [isSpectralEigenvalueReal_iff, quadratic_pencil_iff c η hlam v w]
  constructor
  · rintro ⟨hv | hw, hw_eq, horth, hpencil⟩
    · exact ⟨hv, hw_eq, horth, hpencil⟩
    · have hv : v ≠ 0 := fun hv0 ↦ hw (by rw [hw_eq, hv0, map_zero, map_zero, map_zero, smul_zero])
      exact ⟨hv, hw_eq, horth, hpencil⟩
  · rintro ⟨hv, hw_eq, horth, hpencil⟩
    exact ⟨Or.inl hv, hw_eq, horth, hpencil⟩

/-- Section 5 (lines 797–803): for any complex $\lambda \in \mathbb{C} \setminus \{0\}$, the
spectral stability system `\eqref{spec-Bab-eq}` is equivalent (with no auxiliary mean assumption)
to recovering $w = \lambda K_\eta^{-1} \mathcal{M} v$, the orthogonality conditions
$\langle 1 + 2K\eta, v_{\mathrm{re}} \rangle = \langle 1 + 2K\eta, v_{\mathrm{im}} \rangle = 0$,
and the real and imaginary parts of the quadratic operator pencil
$[\mathcal{M}^* K_\eta^{-1} \mathcal{M}\lambda^2 - 2c\mathcal{H}\lambda - \mathcal{L}] v = 0$.
-/
theorem quadratic_pencil_complex_iff (c : ℝ) (η : Hper 3) {lam : ℂ} (hlam : lam ≠ 0)
    (vRe vIm wRe wIm : Hper 1) :
    (kOp 0 wRe =
        lam.re • mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) vRe) -
          lam.im • mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) vIm) ∧
      kOp 0 wIm =
        lam.re • mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) vIm) +
          lam.im • mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) vRe) ∧
      lOp c η vRe =
        lam.re • (mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 1) wRe) -
            (2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) vRe)) -
          lam.im • (mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 1) wIm) -
            (2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) vIm)) ∧
      lOp c η vIm =
        lam.re • (mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 1) wIm) -
            (2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) vIm)) +
          lam.im • (mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 1) wRe) -
            (2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) vRe))) ↔
    (wRe =
        lam.re • kInvStokes η (mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) vRe)) -
          lam.im • kInvStokes η (mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) vIm)) ∧
      wIm =
        lam.re • kInvStokes η (mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) vIm)) +
          lam.im • kInvStokes η (mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) vRe)) ∧
      inner0 (constOne 0 + (2 : ℝ) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
        (PeriodicSobolev.toLower (Nat.zero_le 1) vRe) = 0 ∧
      inner0 (constOne 0 + (2 : ℝ) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
        (PeriodicSobolev.toLower (Nat.zero_le 1) vIm) = 0 ∧
      (lam ^ 2).re • mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 1)
          (kInvStokes η (mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) vRe)))) -
        (lam ^ 2).im • mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 1)
          (kInvStokes η (mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) vIm)))) -
        (2 * c) • (lam.re • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) vRe) -
          lam.im • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) vIm)) -
        lOp c η vRe = 0 ∧
      (lam ^ 2).re • mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 1)
          (kInvStokes η (mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) vIm)))) +
        (lam ^ 2).im • mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 1)
          (kInvStokes η (mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) vRe)))) -
        (2 * c) • (lam.re • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) vIm) +
          lam.im • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) vRe)) -
        lOp c η vIm = 0) := by
  let L₁ : Hper 1 →L[ℝ] Hper 0 := PeriodicSobolev.toLower (Nat.zero_le 1)
  let yRe := mOp η (L₁ vRe)
  let yIm := mOp η (L₁ vIm)
  let zRe := kInvStokes η yRe
  let zIm := kInvStokes η yIm
  let ARe := mAdjOp η (L₁ zRe)
  let AIm := mAdjOp η (L₁ zIm)
  have hpart := complex_ne_zero_parts hlam
  have hlam_re : (lam ^ 2).re = lam.re * lam.re - lam.im * lam.im := by
    rw [sq, Complex.mul_re]
  have hlam_im : (lam ^ 2).im = lam.re * lam.im + lam.im * lam.re := by
    rw [sq, Complex.mul_im]
  have horth_iff : ∀ v : Hper 1,
      inner0 (constOne 0) (mOp η (L₁ v)) = 0 ↔
      inner0 (constOne 0 + (2 : ℝ) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
        (L₁ v) = 0 := fun v ↦ by
    rw [inner0_comm (constOne 0), inner0_mOp_left, mAdjOp_constOne, inner0_comm]
  have hwRe_sub : ∀ hwRe : wRe = lam.re • zRe - lam.im • zIm,
      mAdjOp η (L₁ wRe) = lam.re • ARe - lam.im • AIm := fun hwRe ↦ by
    rw [hwRe, map_sub, map_smul, map_smul, map_sub, map_smul, map_smul]
  have hwIm_sub : ∀ hwIm : wIm = lam.re • zIm + lam.im • zRe,
      mAdjOp η (L₁ wIm) = lam.re • AIm + lam.im • ARe := fun hwIm ↦ by
    rw [hwIm, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
  constructor
  · rintro ⟨hkRe, hkIm, hlRe, hlIm⟩
    have hm1 : lam.re * inner0 (constOne 0) yRe - lam.im * inner0 (constOne 0) yIm = 0 := by
      have h0 := inner0_constOne_kOp0 wRe
      rw [hkRe, inner0_sub_right, inner0_smul_right, inner0_smul_right] at h0
      exact h0
    have hm2 : lam.re * inner0 (constOne 0) yIm + lam.im * inner0 (constOne 0) yRe = 0 := by
      have h0 := inner0_constOne_kOp0 wIm
      rw [hkIm, inner0_add_right, inner0_smul_right, inner0_smul_right] at h0
      exact h0
    obtain ⟨hmRe, hmIm⟩ := real_imag_eq_zero_of_complex_mul_eq_zero hpart hm1 hm2
    have hoRe := (horth_iff vRe).1 hmRe
    have hoIm := (horth_iff vIm).1 hmIm
    have hwη1 : lam.re * inner0 (constOne 0 + PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
          (L₁ wRe) -
        lam.im * inner0 (constOne 0 + PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
          (L₁ wIm) = 0 := by
      have h0 := congrArg (inner0 (constOne 0)) hlRe
      rw [inner0_constOne_lOp, hoRe, neg_zero, inner0_sub_right, inner0_smul_right,
        inner0_smul_right, inner0_sub_right, inner0_sub_right, inner0_constOne_mAdjOp,
        inner0_constOne_mAdjOp, inner0_smul_right, inner0_smul_right,
        inner0_constOne_hilbertOp_lin, inner0_constOne_hilbertOp_lin, mul_zero, sub_zero,
        sub_zero] at h0
      exact h0.symm
    have hwη2 : lam.re * inner0 (constOne 0 + PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
          (L₁ wIm) +
        lam.im * inner0 (constOne 0 + PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
          (L₁ wRe) = 0 := by
      have h0 := congrArg (inner0 (constOne 0)) hlIm
      rw [inner0_constOne_lOp, hoIm, neg_zero, inner0_add_right, inner0_smul_right,
        inner0_smul_right, inner0_sub_right, inner0_sub_right, inner0_constOne_mAdjOp,
        inner0_constOne_mAdjOp, inner0_smul_right, inner0_smul_right,
        inner0_constOne_hilbertOp_lin, inner0_constOne_hilbertOp_lin, mul_zero, sub_zero,
        sub_zero] at h0
      exact h0.symm
    obtain ⟨hwηRe, hwηIm⟩ := real_imag_eq_zero_of_complex_mul_eq_zero hpart hwη1 hwη2
    have hwRe_eq : wRe = lam.re • zRe - lam.im • zIm := by
      have hk := eq_kInvStokes_of_kOp_eq (η := η) hkRe hwηRe
      rwa [map_sub, map_smul, map_smul] at hk
    have hwIm_eq : wIm = lam.re • zIm + lam.im • zRe := by
      have hk := eq_kInvStokes_of_kOp_eq (η := η) hkIm hwηIm
      rwa [map_add, map_smul, map_smul] at hk
    refine ⟨hwRe_eq, hwIm_eq, hoRe, hoIm, ?_, ?_⟩
    · rw [hlRe, hwRe_sub hwRe_eq, hwIm_sub hwIm_eq, hlam_re, hlam_im]
      module
    · rw [hlIm, hwRe_sub hwRe_eq, hwIm_sub hwIm_eq, hlam_re, hlam_im]
      module
  · rintro ⟨hwRe_eq, hwIm_eq, hoRe, hoIm, hpRe, hpIm⟩
    have hmRe : inner0 (constOne 0) (PeriodicSobolev.toLower (Nat.zero_le 0) yRe) = 0 := by
      rw [toLower_self_zero]; exact (horth_iff vRe).2 hoRe
    have hmIm : inner0 (constOne 0) (PeriodicSobolev.toLower (Nat.zero_le 0) yIm) = 0 := by
      rw [toLower_self_zero]; exact (horth_iff vIm).2 hoIm
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hwRe_eq, map_sub, map_smul, map_smul, kOp_kInvStokes_of_zeroMean hmRe,
        kOp_kInvStokes_of_zeroMean hmIm]
    · rw [hwIm_eq, map_add, map_smul, map_smul, kOp_kInvStokes_of_zeroMean hmIm,
        kOp_kInvStokes_of_zeroMean hmRe]
    · have h0 := sub_eq_zero.1 hpRe
      rw [← h0, hwRe_sub hwRe_eq, hwIm_sub hwIm_eq, hlam_re, hlam_im]
      module
    · have h0 := sub_eq_zero.1 hpIm
      rw [← h0, hwRe_sub hwRe_eq, hwIm_sub hwIm_eq, hlam_re, hlam_im]
      module

/-- Section 5 (lines 797–803): equivalence between `IsSpectralEigenvalueComplex c η lam` for
$\lambda \in \mathbb{C} \setminus \{0\}$ and the complex quadratic operator pencil problem. -/
theorem isSpectralEigenvalueComplex_iff_quadratic_pencil (c : ℝ) (η : Hper 3) {lam : ℂ}
    (hlam : lam ≠ 0) (vRe vIm wRe wIm : Hper 1) :
    IsSpectralEigenvalueComplex c η lam vRe vIm wRe wIm ↔
      ((vRe ≠ 0 ∨ vIm ≠ 0) ∧
        wRe =
          lam.re • kInvStokes η (mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) vRe)) -
            lam.im • kInvStokes η (mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) vIm)) ∧
        wIm =
          lam.re • kInvStokes η (mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) vIm)) +
            lam.im • kInvStokes η (mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) vRe)) ∧
        inner0 (constOne 0 + (2 : ℝ) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
          (PeriodicSobolev.toLower (Nat.zero_le 1) vRe) = 0 ∧
        inner0 (constOne 0 + (2 : ℝ) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
          (PeriodicSobolev.toLower (Nat.zero_le 1) vIm) = 0 ∧
        (lam ^ 2).re • mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 1)
            (kInvStokes η (mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) vRe)))) -
          (lam ^ 2).im • mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 1)
            (kInvStokes η (mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) vIm)))) -
          (2 * c) • (lam.re • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) vRe) -
            lam.im • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) vIm)) -
          lOp c η vRe = 0 ∧
        (lam ^ 2).re • mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 1)
            (kInvStokes η (mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) vIm)))) +
          (lam ^ 2).im • mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 1)
            (kInvStokes η (mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) vRe)))) -
          (2 * c) • (lam.re • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) vIm) +
            lam.im • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) vRe)) -
          lOp c η vIm = 0) := by
  rw [isSpectralEigenvalueComplex_iff, quadratic_pencil_complex_iff c η hlam vRe vIm wRe wIm]
  constructor
  · rintro ⟨hne, hwRe, hwIm, hrest⟩
    refine ⟨?_, hwRe, hwIm, hrest⟩
    rcases hne with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · by_contra hv0
      push Not at hv0
      exact h (by simp [hwRe, hv0.1, hv0.2])
    · by_contra hv0
      push Not at hv0
      exact h (by simp [hwIm, hv0.1, hv0.2])
  · rintro ⟨hv, hrest⟩
    exact ⟨by rcases hv with h | h <;> simp [h], hrest⟩

end Papers.arxiv_2503_15713
