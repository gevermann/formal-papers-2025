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

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Papers.arxiv_2503_15713.ParitySubspaces

/-!
# Conformal Hardy Identity, Injectivity and Explicit Inverse of $\mathcal{M}$ and $B$

This module establishes the conformal Hardy identity for analytic boundary values on $\mathbb{T}$,
applies it to the Babenko conformal Jacobian factor $w_0(p_1^2 + p_2^2) = c^2$ under
`NonStagnation`, proves injectivity and explicit bounded invertibility of $\mathcal{M}$ and
$\mathcal{M}^*$ (Remark 4, `main.tex:384-387`, `\cite[Eq. (13)]{dyachenko_semenova2022}`), and
constructs the explicit block inverse of
$B = \begin{pmatrix} \mathcal{M} & 0 \\ -2c\mathcal{H} & \mathcal{M}^* \end{pmatrix}$.

## Main declarations

* `Papers.arxiv_2503_15713.hilbertOp_kOp_pub`,
  `Papers.arxiv_2503_15713.eq_smul_constOne_of_hilbertOp_eq_zero`,
  `Papers.arxiv_2503_15713.inner0_hilbertOp_hilbertOp`: Hilbert transform identities on
  $L^2(\mathbb{T})$.
* `Papers.arxiv_2503_15713.mOp_injective_of_babenko`: injectivity of `mOp η` on non-stagnant
  Babenko solutions with $c \ne 0$.
* `Papers.arxiv_2503_15713.mInvOp`, `Papers.arxiv_2503_15713.mAdjInvOp`,
  `Papers.arxiv_2503_15713.isInvertible_mOp`, `Papers.arxiv_2503_15713.isInvertible_mAdjOp`:
  explicit bounded inverses of $\mathcal{M}$ and $\mathcal{M}^*$.
* `Papers.arxiv_2503_15713.blockBOp`, `Papers.arxiv_2503_15713.blockBInvOp`,
  `Papers.arxiv_2503_15713.isInvertible_blockBOp`: explicit invertibility of the block operator
  $B$ in `\eqref{spec-Bab-eq}` (Remark 4).

## Source correspondence

* `main.tex`:
  * Remark 4 (lines 384–387) and `\eqref{spec-Bab-eq}`: bounded invertibility of $\mathcal{M}$,
    $\mathcal{M}^*$, and $B$ via conformal Hardy duality.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology UnitAddTorus
open scoped InnerProductSpace

namespace Papers.arxiv_2503_15713

private def hper0OfCont (w : C(UnitAddTorus (Fin 1), ℝ)) : Hper 0 :=
  mulContOp w (constOne 0)

private lemma coeFn_constOne0 :
    ((constOne 0).val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume] fun _ ↦ (1 : ℝ) := by
  have h : (constOne 0).val =
      (PeriodicSobolev.toLower (Nat.zero_le 2) (constOne 2)).val := by rw [toLower_constOne]
  rw [h, PeriodicSobolev.val_toLower]
  filter_upwards [contRep_ae_eq_vol (constOne 2)] with x hx
  rw [hx, contRep_constOne, ContinuousMap.coe_one, Pi.one_apply]

private lemma coeFn_hper0OfCont (w : C(UnitAddTorus (Fin 1), ℝ)) :
    ((hper0OfCont w).val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume] w := by
  filter_upwards [coeFn_mulContOp w (constOne 0), coeFn_constOne0] with x hx h1
  dsimp only [hper0OfCont]
  rw [hx, h1, mul_one]

private lemma hper0OfCont_contRep (f : Hper 2) :
    hper0OfCont (contRep f) = PeriodicSobolev.toLower (Nat.zero_le 2) f := by
  rw [hper0OfCont, mulContOp_contRep, mulOp0_constOne_right]

private lemma mulContOp_mul (w₁ w₂ : C(UnitAddTorus (Fin 1), ℝ)) (u : Hper 0) :
    mulContOp (w₁ * w₂) u = mulContOp w₁ (mulContOp w₂ u) := by
  apply PeriodicSobolev.ext; apply Lp.ext
  refine (ae_periodicBoxMeasure_iff Real.two_pi_pos).2 ?_
  filter_upwards [coeFn_mulContOp (w₁ * w₂) u, coeFn_mulContOp w₁ (mulContOp w₂ u),
    coeFn_mulContOp w₂ u] with x h1 h2 h3
  rw [h1, h2, h3, ContinuousMap.coe_mul, Pi.mul_apply, mul_assoc]

private lemma mulContOp_one (u : Hper 0) : mulContOp 1 u = u := by
  apply PeriodicSobolev.ext; apply Lp.ext
  refine (ae_periodicBoxMeasure_iff Real.two_pi_pos).2 ?_
  filter_upwards [coeFn_mulContOp 1 u] with x h1
  rw [h1, ContinuousMap.coe_one, Pi.one_apply, one_mul]

private lemma mulContOp_add_left (w₁ w₂ : C(UnitAddTorus (Fin 1), ℝ)) (u : Hper 0) :
    mulContOp (w₁ + w₂) u = mulContOp w₁ u + mulContOp w₂ u := by
  apply PeriodicSobolev.ext; apply Lp.ext
  refine (ae_periodicBoxMeasure_iff Real.two_pi_pos).2 ?_
  filter_upwards [coeFn_mulContOp (w₁ + w₂) u, coeFn_mulContOp w₁ u, coeFn_mulContOp w₂ u,
    (ae_periodicBoxMeasure_iff Real.two_pi_pos).1
      (Lp.coeFn_add (mulContOp w₁ u).val (mulContOp w₂ u).val)] with x h1 h2 h3 h4
  rw [PeriodicSobolev.val_add, h4, Pi.add_apply, h1, h2, h3, ContinuousMap.coe_add, Pi.add_apply,
    add_mul]

private lemma mulContOp_sub_left (w₁ w₂ : C(UnitAddTorus (Fin 1), ℝ)) (u : Hper 0) :
    mulContOp (w₁ - w₂) u = mulContOp w₁ u - mulContOp w₂ u := by
  apply PeriodicSobolev.ext; apply Lp.ext
  refine (ae_periodicBoxMeasure_iff Real.two_pi_pos).2 ?_
  filter_upwards [coeFn_mulContOp (w₁ - w₂) u, coeFn_mulContOp w₁ u, coeFn_mulContOp w₂ u,
    (ae_periodicBoxMeasure_iff Real.two_pi_pos).1
      (Lp.coeFn_sub (mulContOp w₁ u).val (mulContOp w₂ u).val)] with x h1 h2 h3 h4
  rw [PeriodicSobolev.val_sub, h4, Pi.sub_apply, h1, h2, h3, ContinuousMap.coe_sub, Pi.sub_apply,
    sub_mul]

private lemma mulContOp_neg_left (w : C(UnitAddTorus (Fin 1), ℝ)) (u : Hper 0) :
    mulContOp (-w) u = -mulContOp w u := by
  apply PeriodicSobolev.ext; apply Lp.ext
  refine (ae_periodicBoxMeasure_iff Real.two_pi_pos).2 ?_
  filter_upwards [coeFn_mulContOp (-w) u, coeFn_mulContOp w u,
    (ae_periodicBoxMeasure_iff Real.two_pi_pos).1
      (Lp.coeFn_neg (mulContOp w u).val)] with x h1 h2 h3
  rw [PeriodicSobolev.val_neg, h3, Pi.neg_apply, h1, h2, ContinuousMap.coe_neg, Pi.neg_apply,
    neg_mul]

private lemma mulContOp_zero_left (u : Hper 0) :
    mulContOp (0 : C(UnitAddTorus (Fin 1), ℝ)) u = 0 := by
  have h := mulContOp_sub_left 1 1 u
  rw [sub_self, sub_self] at h
  exact h

private lemma mulContOp_eq_zero_of_pos {w : C(UnitAddTorus (Fin 1), ℝ)} (hw : ∀ x, 0 < w x)
    {u : Hper 0} (hu : mulContOp w u = 0) : u = 0 := by
  let winv : C(UnitAddTorus (Fin 1), ℝ) :=
    ⟨fun x ↦ (w x)⁻¹, w.continuous.inv₀ fun x ↦ (hw x).ne'⟩
  have h1 : winv * w = 1 := by
    ext x
    exact inv_mul_cancel₀ (hw x).ne'
  calc
    u = mulContOp 1 u := (mulContOp_one u).symm
    _ = mulContOp (winv * w) u := by rw [h1]
    _ = mulContOp winv (mulContOp w u) := mulContOp_mul winv w u
    _ = 0 := by rw [hu, map_zero]

private lemma inner0_mulContOp_left (w : C(UnitAddTorus (Fin 1), ℝ)) (u v : Hper 0) :
    inner0 (mulContOp w u) v = inner0 u (mulContOp w v) := by
  rw [inner0_def, inner0_def, inner_hper_zero_eq, inner_hper_zero_eq,
    inner_periodicBoxMeasure_eq Real.two_pi_pos, inner_periodicBoxMeasure_eq Real.two_pi_pos,
    L2.inner_def, L2.inner_def]
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [coeFn_periodicL2ToVolCLE Real.two_pi_pos (mulContOp w u).val,
    coeFn_periodicL2ToVolCLE Real.two_pi_pos v.val,
    coeFn_periodicL2ToVolCLE Real.two_pi_pos u.val,
    coeFn_periodicL2ToVolCLE Real.two_pi_pos (mulContOp w v).val,
    coeFn_mulContOp w u, coeFn_mulContOp w v] with x h1 h2 h3 h4 h5 h6
  simp only [RCLike.inner_apply, conj_trivial, h1, h2, h3, h4, h5, h6]
  ring

private lemma toLower_cosMode_ch (k : Fin 1 → ℤ) :
    PeriodicSobolev.toLower (Nat.zero_le 2) (cosMode 2 k) = cosMode 0 k := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun _ ↦ ?_) (fun _ ↦ ?_) <;>
    simp [PeriodicSobolev.val_toLower]

private lemma toLower_sinMode_ch (k : Fin 1 → ℤ) :
    PeriodicSobolev.toLower (Nat.zero_le 2) (sinMode 2 k) = sinMode 0 k := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun _ ↦ ?_) (fun _ ↦ ?_) <;>
    simp [PeriodicSobolev.val_toLower]

private lemma mulContOp_cosMode (w : C(UnitAddTorus (Fin 1), ℝ)) (k : Fin 1 → ℤ) :
    mulContOp w (cosMode 0 k) = mulOp0 (cosMode 2 k) (hper0OfCont w) := by
  apply PeriodicSobolev.ext; apply Lp.ext
  refine (ae_periodicBoxMeasure_iff Real.two_pi_pos).2 ?_
  have hlow := congrArg (fun u : Hper 0 ↦ (u.val : UnitAddTorus (Fin 1) → ℝ))
    (toLower_cosMode_ch k)
  rw [PeriodicSobolev.val_toLower] at hlow
  filter_upwards [coeFn_mulContOp w (cosMode 0 k), coeFn_mulOp0 (cosMode 2 k) (hper0OfCont w),
    coeFn_hper0OfCont w, contRep_ae_eq_vol (cosMode 2 k)] with x h1 h2 h3 h4
  rw [h1, h2, h3, ← h4, hlow, mul_comm]

private lemma mulContOp_sinMode (w : C(UnitAddTorus (Fin 1), ℝ)) (k : Fin 1 → ℤ) :
    mulContOp w (sinMode 0 k) = mulOp0 (sinMode 2 k) (hper0OfCont w) := by
  apply PeriodicSobolev.ext; apply Lp.ext
  refine (ae_periodicBoxMeasure_iff Real.two_pi_pos).2 ?_
  have hlow := congrArg (fun u : Hper 0 ↦ (u.val : UnitAddTorus (Fin 1) → ℝ))
    (toLower_sinMode_ch k)
  rw [PeriodicSobolev.val_toLower] at hlow
  filter_upwards [coeFn_mulContOp w (sinMode 0 k), coeFn_mulOp0 (sinMode 2 k) (hper0OfCont w),
    coeFn_hper0OfCont w, contRep_ae_eq_vol (sinMode 2 k)] with x h1 h2 h3 h4
  rw [h1, h2, h3, ← h4, hlow, mul_comm]

private lemma mulOp0_cosMode_cosMode (k n : Fin 1 → ℤ) :
    mulOp0 (cosMode 2 k) (cosMode 0 n) =
      (1 / 2 : ℝ) • (cosMode 0 (n - k) + cosMode 0 (n + k)) := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun m ↦ ?_) (fun m ↦ ?_)
  · rw [(torusCoeff_mulOp0_cosMode (cosMode 2 k) n m).1, PeriodicSobolev.val_smul,
      torusCosCoeff_smul_periodic Real.two_pi_pos, PeriodicSobolev.val_add,
      torusCosCoeff_add_periodic Real.two_pi_pos]
    simp only [torusCosCoeff_cosMode]
    have h1 : (m - n = k) ↔ (m = n + k) := by
      constructor <;> intro h <;> ext i <;> have hi := congrFun h i <;>
        simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢ <;> omega
    have h2 : (m - n = -k) ↔ (m = n - k) := by
      constructor <;> intro h <;> ext i <;> have hi := congrFun h i <;>
        simp only [Pi.sub_apply, Pi.neg_apply] at hi ⊢ <;> omega
    have h3 : (m + n = k) ↔ (m = -(n - k)) := by
      constructor <;> intro h <;> ext i <;> have hi := congrFun h i <;>
        simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at hi ⊢ <;> omega
    have h4 : (m + n = -k) ↔ (m = -(n + k)) := by
      constructor <;> intro h <;> ext i <;> have hi := congrFun h i <;>
        simp only [Pi.add_apply, Pi.neg_apply] at hi ⊢ <;> omega
    simp only [h1, h2, h3, h4]
    ring
  · rw [(torusCoeff_mulOp0_cosMode (cosMode 2 k) n m).2, PeriodicSobolev.val_smul,
      torusSinCoeff_smul_periodic Real.two_pi_pos, PeriodicSobolev.val_add,
      torusSinCoeff_add_periodic Real.two_pi_pos]
    simp

private lemma mulOp0_cosMode_sinMode (k n : Fin 1 → ℤ) :
    mulOp0 (cosMode 2 k) (sinMode 0 n) =
      (1 / 2 : ℝ) • (sinMode 0 (n + k) + sinMode 0 (n - k)) := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun m ↦ ?_) (fun m ↦ ?_)
  · rw [(torusCoeff_mulOp0_sinMode (cosMode 2 k) n m).1, PeriodicSobolev.val_smul,
      torusCosCoeff_smul_periodic Real.two_pi_pos, PeriodicSobolev.val_add,
      torusCosCoeff_add_periodic Real.two_pi_pos]
    simp
  · rw [(torusCoeff_mulOp0_sinMode (cosMode 2 k) n m).2, PeriodicSobolev.val_smul,
      torusSinCoeff_smul_periodic Real.two_pi_pos, PeriodicSobolev.val_add,
      torusSinCoeff_add_periodic Real.two_pi_pos]
    simp only [torusCosCoeff_cosMode, torusSinCoeff_sinMode]
    have h1 : (m - n = k) ↔ (m = n + k) := by
      constructor <;> intro h <;> ext i <;> have hi := congrFun h i <;>
        simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢ <;> omega
    have h2 : (m - n = -k) ↔ (m = n - k) := by
      constructor <;> intro h <;> ext i <;> have hi := congrFun h i <;>
        simp only [Pi.sub_apply, Pi.neg_apply] at hi ⊢ <;> omega
    have h3 : (m + n = k) ↔ (m = -(n - k)) := by
      constructor <;> intro h <;> ext i <;> have hi := congrFun h i <;>
        simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at hi ⊢ <;> omega
    have h4 : (m + n = -k) ↔ (m = -(n + k)) := by
      constructor <;> intro h <;> ext i <;> have hi := congrFun h i <;>
        simp only [Pi.add_apply, Pi.neg_apply] at hi ⊢ <;> omega
    simp only [h1, h2, h3, h4]
    ring

private lemma mulOp0_sinMode_sinMode (k n : Fin 1 → ℤ) :
    mulOp0 (sinMode 2 k) (sinMode 0 n) =
      (1 / 2 : ℝ) • (cosMode 0 (k - n) - cosMode 0 (k + n)) := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun m ↦ ?_) (fun m ↦ ?_)
  · rw [(torusCoeff_mulOp0_sinMode (sinMode 2 k) n m).1, PeriodicSobolev.val_smul,
      torusCosCoeff_smul_periodic Real.two_pi_pos, PeriodicSobolev.val_sub,
      torusCosCoeff_sub_periodic Real.two_pi_pos]
    simp only [torusSinCoeff_sinMode, torusCosCoeff_cosMode]
    have h1 : (m - n = -k) ↔ (m = -(k - n)) := by
      constructor <;> intro h <;> ext i <;> have hi := congrFun h i <;>
        simp only [Pi.sub_apply, Pi.neg_apply] at hi ⊢ <;> omega
    have h2 : (m - n = k) ↔ (m = k + n) := by
      constructor <;> intro h <;> ext i <;> have hi := congrFun h i <;>
        simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢ <;> omega
    have h3 : (m + n = -k) ↔ (m = -(k + n)) := by
      constructor <;> intro h <;> ext i <;> have hi := congrFun h i <;>
        simp only [Pi.add_apply, Pi.neg_apply] at hi ⊢ <;> omega
    have h4 : (m + n = k) ↔ (m = k - n) := by
      constructor <;> intro h <;> ext i <;> have hi := congrFun h i <;>
        simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢ <;> omega
    simp only [h1, h2, h3, h4]
    ring
  · rw [(torusCoeff_mulOp0_sinMode (sinMode 2 k) n m).2, PeriodicSobolev.val_smul,
      torusSinCoeff_smul_periodic Real.two_pi_pos, PeriodicSobolev.val_sub,
      torusSinCoeff_sub_periodic Real.two_pi_pos]
    simp

private lemma torusCoeff_mulContOp_cosMode (w : C(UnitAddTorus (Fin 1), ℝ)) (k n : Fin 1 → ℤ) :
    torusCosCoeff (mulContOp w (cosMode 0 k)).val n =
      (torusCosCoeff (hper0OfCont w).val (n - k) +
        torusCosCoeff (hper0OfCont w).val (n + k)) / 2 ∧
    torusSinCoeff (mulContOp w (cosMode 0 k)).val n =
      (torusSinCoeff (hper0OfCont w).val (n - k) +
        torusSinCoeff (hper0OfCont w).val (n + k)) / 2 := by
  refine ⟨?_, ?_⟩
  · rw [← inner0_cosMode_left, mulContOp_cosMode, inner0_comm, inner0_mulOp0_left,
      mulOp0_cosMode_cosMode, inner0_smul_right, inner0_add_right, inner0_comm,
      inner0_cosMode_left, inner0_comm (hper0OfCont w), inner0_cosMode_left]
    ring
  · have hs := inner0_sinMode_left n (mulContOp w (cosMode 0 k))
    rw [mulContOp_cosMode, inner0_comm, inner0_mulOp0_left, mulOp0_cosMode_sinMode,
      inner0_smul_right, inner0_add_right, inner0_comm, inner0_sinMode_left,
      inner0_comm (hper0OfCont w), inner0_sinMode_left] at hs
    rw [mulContOp_cosMode]
    linarith

private lemma torusCoeff_mulContOp_sinMode (w : C(UnitAddTorus (Fin 1), ℝ)) (k n : Fin 1 → ℤ) :
    torusCosCoeff (mulContOp w (sinMode 0 k)).val n =
      (torusSinCoeff (hper0OfCont w).val (n - k) -
        torusSinCoeff (hper0OfCont w).val (n + k)) / 2 ∧
    torusSinCoeff (mulContOp w (sinMode 0 k)).val n =
      -(torusCosCoeff (hper0OfCont w).val (n - k) -
        torusCosCoeff (hper0OfCont w).val (n + k)) / 2 := by
  refine ⟨?_, ?_⟩
  · rw [← inner0_cosMode_left, mulContOp_sinMode, inner0_comm, inner0_mulOp0_left,
      ← toLower_cosMode_ch n, mulOp0_comm_toLower, toLower_sinMode_ch k,
      mulOp0_cosMode_sinMode, inner0_smul_right, inner0_add_right,
      inner0_comm, inner0_sinMode_left, inner0_comm (hper0OfCont w), inner0_sinMode_left,
      show k + n = n + k from by abel, show k - n = -(n - k) from by abel,
      torusSinCoeff_neg]
    ring
  · have hs := inner0_sinMode_left n (mulContOp w (sinMode 0 k))
    rw [mulContOp_sinMode, inner0_comm, inner0_mulOp0_left, mulOp0_sinMode_sinMode,
      inner0_smul_right, inner0_sub_right, inner0_comm, inner0_cosMode_left,
      inner0_comm (hper0OfCont w), inner0_cosMode_left,
      show k - n = -(n - k) from by abel, show k + n = n + k from by abel,
      torusCosCoeff_neg] at hs
    rw [mulContOp_sinMode]
    linarith

private lemma intSgn_hardy_id (a b : ℤ) (_hb : b ≠ 0) :
    intSgn b - intSgn b * intSgn a * intSgn (a - b) - intSgn a + intSgn (a - b) = 0 := by
  simp only [intSgn_def]
  split_ifs <;> first | (norm_num; done) | omega

private lemma hilbertOp_hardy_mulContOp (w₁ w₂ : C(UnitAddTorus (Fin 1), ℝ))
    (hw : hilbertOp 0 (hper0OfCont w₁) = hper0OfCont w₂) (v : Hper 0) :
    hilbertOp 0 (mulContOp w₁ v - mulContOp w₂ (hilbertOp 0 v)) =
      mulContOp w₁ (hilbertOp 0 v) + mulContOp w₂ v := by
  set W₁ := hper0OfCont w₁
  set W₂ := hper0OfCont w₂
  have hcW : ∀ m, torusCosCoeff W₂.val m = -intSgn (m 0) * torusSinCoeff W₁.val m := fun m ↦ by
    have h := congrArg (fun u : Hper 0 ↦ torusCosCoeff u.val m) hw
    rwa [torusCosCoeff_hilbertOp, eq_comm] at h
  have hsW : ∀ m, torusSinCoeff W₂.val m = intSgn (m 0) * torusCosCoeff W₁.val m := fun m ↦ by
    have h := congrArg (fun u : Hper 0 ↦ torusSinCoeff u.val m) hw
    rwa [torusSinCoeff_hilbertOp, eq_comm] at h
  have hcos_test : ∀ n : Fin 1 → ℤ,
      intSgn (n 0) • mulContOp w₁ (sinMode 0 n) +
          intSgn (n 0) • hilbertOp 0 (mulContOp w₂ (sinMode 0 n)) =
        -hilbertOp 0 (mulContOp w₁ (cosMode 0 n)) + mulContOp w₂ (cosMode 0 n) := by
    intro n
    apply PeriodicSobolev.ext
    refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
    · simp only [PeriodicSobolev.val_add, PeriodicSobolev.val_neg, PeriodicSobolev.val_smul,
        torusCosCoeff_add_periodic Real.two_pi_pos, torusCosCoeff_neg_periodic Real.two_pi_pos,
        torusCosCoeff_smul_periodic Real.two_pi_pos, torusCosCoeff_hilbertOp]
      rw [(torusCoeff_mulContOp_sinMode w₁ n k).1, (torusCoeff_mulContOp_sinMode w₂ n k).2,
        (torusCoeff_mulContOp_cosMode w₁ n k).2, (torusCoeff_mulContOp_cosMode w₂ n k).1]
      change intSgn (n 0) * ((torusSinCoeff W₁.val (k - n) - torusSinCoeff W₁.val (k + n)) / 2) +
          intSgn (n 0) * (-intSgn (k 0) * (-(torusCosCoeff W₂.val (k - n) -
            torusCosCoeff W₂.val (k + n)) / 2)) =
        -(-intSgn (k 0) * ((torusSinCoeff W₁.val (k - n) + torusSinCoeff W₁.val (k + n)) / 2)) +
          (torusCosCoeff W₂.val (k - n) + torusCosCoeff W₂.val (k + n)) / 2
      rw [hcW (k - n), hcW (k + n)]
      by_cases hn : n 0 = 0
      · have hkn : k - n = k + n := by ext i; fin_cases i; simp [hn]
        have hk_add : (k + n) 0 = k 0 := by change k 0 + n 0 = k 0; rw [hn, add_zero]
        simp only [hn, hkn, hk_add, intSgn_zero, zero_mul, add_zero]
        ring
      · have h1 := intSgn_hardy_id (k 0) (n 0) hn
        have h2 := intSgn_hardy_id (k 0) (-n 0) (neg_ne_zero.2 hn)
        simp only [intSgn_neg, sub_neg_eq_add] at h2
        have hp1 : (k - n) 0 = k 0 - n 0 := rfl
        have hp2 : (k + n) 0 = k 0 + n 0 := rfl
        rw [hp1, hp2]
        linear_combination (torusSinCoeff W₁.val (k - n) / 2) * h1 +
          (torusSinCoeff W₁.val (k + n) / 2) * h2
    · simp only [PeriodicSobolev.val_add, PeriodicSobolev.val_neg, PeriodicSobolev.val_smul,
        torusSinCoeff_add_periodic Real.two_pi_pos, torusSinCoeff_neg_periodic Real.two_pi_pos,
        torusSinCoeff_smul_periodic Real.two_pi_pos, torusSinCoeff_hilbertOp]
      rw [(torusCoeff_mulContOp_sinMode w₁ n k).2, (torusCoeff_mulContOp_sinMode w₂ n k).1,
        (torusCoeff_mulContOp_cosMode w₁ n k).1, (torusCoeff_mulContOp_cosMode w₂ n k).2]
      change intSgn (n 0) * (-(torusCosCoeff W₁.val (k - n) -
          torusCosCoeff W₁.val (k + n)) / 2) +
          intSgn (n 0) * (intSgn (k 0) * ((torusSinCoeff W₂.val (k - n) -
            torusSinCoeff W₂.val (k + n)) / 2)) =
        -(intSgn (k 0) * ((torusCosCoeff W₁.val (k - n) + torusCosCoeff W₁.val (k + n)) / 2)) +
          (torusSinCoeff W₂.val (k - n) + torusSinCoeff W₂.val (k + n)) / 2
      rw [hsW (k - n), hsW (k + n)]
      by_cases hn : n 0 = 0
      · have hkn : k - n = k + n := by ext i; fin_cases i; simp [hn]
        have hk_add : (k + n) 0 = k 0 := by change k 0 + n 0 = k 0; rw [hn, add_zero]
        simp only [hn, hkn, hk_add, intSgn_zero, zero_mul, add_zero]
        ring
      · have h1 := intSgn_hardy_id (k 0) (n 0) hn
        have h2 := intSgn_hardy_id (k 0) (-n 0) (neg_ne_zero.2 hn)
        simp only [intSgn_neg, sub_neg_eq_add] at h2
        have hp1 : (k - n) 0 = k 0 - n 0 := rfl
        have hp2 : (k + n) 0 = k 0 + n 0 := rfl
        rw [hp1, hp2]
        linear_combination -(torusCosCoeff W₁.val (k - n) / 2) * h1 -
          (torusCosCoeff W₁.val (k + n) / 2) * h2
  have hsin_test : ∀ n : Fin 1 → ℤ,
      intSgn (n 0) • mulContOp w₁ (cosMode 0 n) +
          intSgn (n 0) • hilbertOp 0 (mulContOp w₂ (cosMode 0 n)) =
        hilbertOp 0 (mulContOp w₁ (sinMode 0 n)) - mulContOp w₂ (sinMode 0 n) := by
    intro n
    apply PeriodicSobolev.ext
    refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
    · simp only [PeriodicSobolev.val_add, PeriodicSobolev.val_sub, PeriodicSobolev.val_smul,
        torusCosCoeff_add_periodic Real.two_pi_pos, torusCosCoeff_sub_periodic Real.two_pi_pos,
        torusCosCoeff_smul_periodic Real.two_pi_pos, torusCosCoeff_hilbertOp]
      rw [(torusCoeff_mulContOp_cosMode w₁ n k).1, (torusCoeff_mulContOp_cosMode w₂ n k).2,
        (torusCoeff_mulContOp_sinMode w₁ n k).2, (torusCoeff_mulContOp_sinMode w₂ n k).1]
      change intSgn (n 0) * ((torusCosCoeff W₁.val (k - n) + torusCosCoeff W₁.val (k + n)) / 2) +
          intSgn (n 0) * (-intSgn (k 0) * ((torusSinCoeff W₂.val (k - n) +
            torusSinCoeff W₂.val (k + n)) / 2)) =
        -intSgn (k 0) * (-(torusCosCoeff W₁.val (k - n) - torusCosCoeff W₁.val (k + n)) / 2) -
          (torusSinCoeff W₂.val (k - n) - torusSinCoeff W₂.val (k + n)) / 2
      rw [hsW (k - n), hsW (k + n)]
      by_cases hn : n 0 = 0
      · have hkn : k - n = k + n := by ext i; fin_cases i; simp [hn]
        have hk_add : (k + n) 0 = k 0 := by change k 0 + n 0 = k 0; rw [hn, add_zero]
        simp only [hn, hkn, hk_add, intSgn_zero, zero_mul, add_zero, sub_self, zero_div]
        ring
      · have h1 := intSgn_hardy_id (k 0) (n 0) hn
        have h2 := intSgn_hardy_id (k 0) (-n 0) (neg_ne_zero.2 hn)
        simp only [intSgn_neg, sub_neg_eq_add] at h2
        have hp1 : (k - n) 0 = k 0 - n 0 := rfl
        have hp2 : (k + n) 0 = k 0 + n 0 := rfl
        rw [hp1, hp2]
        linear_combination (torusCosCoeff W₁.val (k - n) / 2) * h1 -
          (torusCosCoeff W₁.val (k + n) / 2) * h2
    · simp only [PeriodicSobolev.val_add, PeriodicSobolev.val_sub, PeriodicSobolev.val_smul,
        torusSinCoeff_add_periodic Real.two_pi_pos, torusSinCoeff_sub_periodic Real.two_pi_pos,
        torusSinCoeff_smul_periodic Real.two_pi_pos, torusSinCoeff_hilbertOp]
      rw [(torusCoeff_mulContOp_cosMode w₁ n k).2, (torusCoeff_mulContOp_cosMode w₂ n k).1,
        (torusCoeff_mulContOp_sinMode w₁ n k).1, (torusCoeff_mulContOp_sinMode w₂ n k).2]
      change intSgn (n 0) * ((torusSinCoeff W₁.val (k - n) + torusSinCoeff W₁.val (k + n)) / 2) +
          intSgn (n 0) * (intSgn (k 0) * ((torusCosCoeff W₂.val (k - n) +
            torusCosCoeff W₂.val (k + n)) / 2)) =
        intSgn (k 0) * ((torusSinCoeff W₁.val (k - n) - torusSinCoeff W₁.val (k + n)) / 2) -
          (-(torusCosCoeff W₂.val (k - n) - torusCosCoeff W₂.val (k + n)) / 2)
      rw [hcW (k - n), hcW (k + n)]
      by_cases hn : n 0 = 0
      · have hkn : k - n = k + n := by ext i; fin_cases i; simp [hn]
        have hk_add : (k + n) 0 = k 0 := by change k 0 + n 0 = k 0; rw [hn, add_zero]
        simp only [hn, hkn, hk_add, intSgn_zero, zero_mul, add_zero, sub_self, zero_div]
        ring
      · have h1 := intSgn_hardy_id (k 0) (n 0) hn
        have h2 := intSgn_hardy_id (k 0) (-n 0) (neg_ne_zero.2 hn)
        simp only [intSgn_neg, sub_neg_eq_add] at h2
        have hp1 : (k - n) 0 = k 0 - n 0 := rfl
        have hp2 : (k + n) 0 = k 0 + n 0 := rfl
        rw [hp1, hp2]
        linear_combination (torusSinCoeff W₁.val (k - n) / 2) * h1 -
          (torusSinCoeff W₁.val (k + n) / 2) * h2
  have hsk : ∀ a b : Hper 0, inner0 (hilbertOp 0 a) b = -inner0 a (hilbertOp 0 b) :=
    fun a b ↦ by linarith [inner0_hilbertOp_skew a b]
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun n ↦ ?_) (fun n ↦ ?_)
  · have hc := congrArg (fun f ↦ inner0 f v) (hcos_test n)
    rw [inner0_add_left, inner0_add_left, inner0_smul_left, inner0_smul_left, inner0_neg_left,
      hsk (mulContOp w₂ (sinMode 0 n)) v, hsk (mulContOp w₁ (cosMode 0 n)) v,
      inner0_mulContOp_left, inner0_sinMode_left, inner0_mulContOp_left, inner0_sinMode_left,
      inner0_mulContOp_left, inner0_cosMode_left, inner0_mulContOp_left,
      inner0_cosMode_left] at hc
    rw [torusCosCoeff_hilbertOp, PeriodicSobolev.val_sub,
      torusSinCoeff_sub_periodic Real.two_pi_pos, PeriodicSobolev.val_add,
      torusCosCoeff_add_periodic Real.two_pi_pos]
    linarith
  · have hs := congrArg (fun f ↦ inner0 f v) (hsin_test n)
    rw [inner0_add_left, inner0_sub_left, inner0_smul_left, inner0_smul_left,
      hsk (mulContOp w₂ (cosMode 0 n)) v, hsk (mulContOp w₁ (sinMode 0 n)) v,
      inner0_mulContOp_left, inner0_cosMode_left, inner0_mulContOp_left, inner0_cosMode_left,
      inner0_mulContOp_left, inner0_sinMode_left, inner0_mulContOp_left,
      inner0_sinMode_left] at hs
    rw [torusSinCoeff_hilbertOp, PeriodicSobolev.val_sub,
      torusCosCoeff_sub_periodic Real.two_pi_pos, PeriodicSobolev.val_add,
      torusSinCoeff_add_periodic Real.two_pi_pos]
    linarith

/-- Operator identity $\mathcal{H} K u = \partial_u u$ on $H^{m+1}_{\mathrm{per}}(\mathbb{T})$. -/
theorem hilbertOp_kOp_pub {m : ℕ} (u : Hper (m + 1)) : hilbertOp m (kOp m u) = derivOp m u := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_hilbertOp, torusSinCoeff_kOp, torusCosCoeff_derivOp]
    rw [← intSgn_mul_cast (k 0)]
    have hsq := intSgn_sq (k 0)
    by_cases hk0 : k 0 = 0
    · simp [hk0]
    · simp only [hk0, ↓reduceIte] at hsq
      linear_combination -(k 0 : ℝ) * torusSinCoeff u.val k * hsq
  · rw [torusSinCoeff_hilbertOp, torusCosCoeff_kOp, torusSinCoeff_derivOp]
    rw [← intSgn_mul_cast (k 0)]
    have hsq := intSgn_sq (k 0)
    by_cases hk0 : k 0 = 0
    · simp [hk0]
    · simp only [hk0, ↓reduceIte] at hsq
      linear_combination (k 0 : ℝ) * torusCosCoeff u.val k * hsq

/-- Kernel of $\mathcal{H}$ in $L^2(\mathbb{T})$: $\mathcal{H} u = 0$ implies $u = \langle 1,
u \rangle \cdot 1$. -/
theorem eq_smul_constOne_of_hilbertOp_eq_zero {u : Hper 0} (hu : hilbertOp 0 u = 0) :
    u = inner0 (constOne 0) u • constOne 0 := by
  let u' := u - inner0 (constOne 0) u • constOne 0
  have hzm : inner0 (constOne 0) u' = 0 := by
    rw [inner0_sub_right, inner0_smul_right, inner0_constOne_self, mul_one, sub_self]
  have h0 : hilbertOp 0 u' = 0 := by
    rw [map_sub, map_smul, hilbertOp_constOne, smul_zero, sub_zero, hu]
  have hneg : -u' = 0 := by
    rw [← hilbertOp_sq_of_zeroMean u' hzm, h0, map_zero]
  exact sub_eq_zero.1 (neg_eq_zero.1 hneg)

/-- Inner product identity $\langle \mathcal{H} f, \mathcal{H} g \rangle = \langle f, g \rangle -
\langle 1, f \rangle \langle 1, g \rangle$. -/
theorem inner0_hilbertOp_hilbertOp (f g : Hper 0) :
    inner0 (hilbertOp 0 f) (hilbertOp 0 g) =
      inner0 f g - inner0 (constOne 0) f * inner0 (constOne 0) g := by
  let g' := g - inner0 (constOne 0) g • constOne 0
  have hzm : inner0 (constOne 0) g' = 0 := by
    rw [inner0_sub_right, inner0_smul_right, inner0_constOne_self, mul_one, sub_self]
  have hg' : hilbertOp 0 g = hilbertOp 0 g' := by
    rw [map_sub, map_smul, hilbertOp_constOne, smul_zero, sub_zero]
  have hskew : inner0 (hilbertOp 0 f) (hilbertOp 0 g') =
      -inner0 f (hilbertOp 0 (hilbertOp 0 g')) := by
    linarith [inner0_hilbertOp_skew f (hilbertOp 0 g')]
  rw [hg', hskew, hilbertOp_sq_of_zeroMean g' hzm, inner0_neg_right,
    inner0_sub_right, inner0_smul_right, inner0_comm (constOne 0) f]
  ring

private lemma conformal_factor_identities {c : ℝ} {η : Hper 3}
    (hη : IsBabenkoSolution c η) :
    let η₂ : Hper 2 := PeriodicSobolev.toLower (Nat.le_succ 2) η
    let w₀ : C(UnitAddTorus (Fin 1), ℝ) :=
      ContinuousMap.const (UnitAddTorus (Fin 1)) (c ^ 2) - (2 : ℝ) • contRep η₂
    let p₁ : C(UnitAddTorus (Fin 1), ℝ) := 1 + contRep (kOp 2 η)
    let p₂ : C(UnitAddTorus (Fin 1), ℝ) := contRep (derivOp 2 η)
    hilbertOp 0 (hper0OfCont p₁) = hper0OfCont p₂ ∧
      hilbertOp 0 (hper0OfCont (w₀ * p₁)) = hper0OfCont (-(w₀ * p₂)) ∧
      (∀ x, w₀ x * (p₁ x ^ 2 + p₂ x ^ 2) = c ^ 2) := by
  intro η₂ w₀ p₁ p₂
  have toLower_derivOp_eq_zero :
      derivOp 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 3) η) =
        PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η) := by
    apply PeriodicSobolev.ext
    refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_) <;>
      simp [PeriodicSobolev.val_toLower]
  let w₁ : C(UnitAddTorus (Fin 1), ℝ) := w₀ * p₁
  let w₂ : C(UnitAddTorus (Fin 1), ℝ) := -(w₀ * p₂)
  have hw₀_op : ∀ u : Hper 0, mulContOp w₀ u = (c ^ 2) • u - (2 : ℝ) • mulOp0 η₂ u :=
    fun u ↦ by
      have hcont : w₀ = contRep ((c ^ 2) • constOne 2 - (2 : ℝ) • η₂) := by
        rw [contRep_sub, contRep_smul, contRep_smul, contRep_constOne]
        ext x
        simp [w₀, η₂]
      rw [hcont, mulContOp_contRep, sub_eq_add_neg ((c ^ 2) • constOne 2),
        mulOp0_add_left, mulOp0_smul_left, mulOp0_constOne_left,
        ← neg_one_smul ℝ ((2 : ℝ) • η₂), mulOp0_smul_left, mulOp0_smul_left,
        neg_one_smul, ← sub_eq_add_neg]
  have hp₁_h0 : hper0OfCont p₁ =
      constOne 0 + PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η) := by
    rw [hper0OfCont, mulContOp_add_left, mulContOp_one, ← hper0OfCont, hper0OfCont_contRep]
  have hp₂_h0 : hper0OfCont p₂ = PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η) :=
    hper0OfCont_contRep _
  have hp_hilb : hilbertOp 0 (hper0OfCont p₁) = hper0OfCont p₂ := by
    rw [hp₁_h0, hp₂_h0, map_add, hilbertOp_constOne, zero_add,
      toLower_kOp (Nat.zero_le 2) η, hilbertOp_kOp_pub, toLower_derivOp_eq_zero]
  have hw₁_eq : hper0OfCont w₁ = (c ^ 2) • constOne 0 -
      (c ^ 2) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η) + kOp 0 (sqHper1 η) := by
    have h0 : hper0OfCont w₁ = mulContOp w₀ (hper0OfCont p₁) := by
      rw [hper0OfCont, hper0OfCont, mulContOp_mul]
    have hbab : (c ^ 2) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η) -
        PeriodicSobolev.toLower (Nat.zero_le 3) η - (1 / 2 : ℝ) • kOp 0 (sqHper1 η) -
        mulOp0 η₂ (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η)) = 0 :=
      (isBabenkoSolution_iff c η).1 hη
    have hbab2 : (2 : ℝ) • ((c ^ 2) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η) -
        PeriodicSobolev.toLower (Nat.zero_le 3) η - (1 / 2 : ℝ) • kOp 0 (sqHper1 η) -
        mulOp0 η₂ (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))) = 0 := by
      rw [hbab, smul_zero]
    rw [h0, hw₀_op, hp₁_h0, map_add, mulOp0_constOne_right, PeriodicSobolev.toLower_toLower]
    apply sub_eq_zero.1
    rw [← hbab2]
    module
  have hw₂_eq : hper0OfCont w₂ =
      -(c ^ 2 • PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η)) +
        derivOp 0 (sqHper1 η) := by
    have h0 : hper0OfCont w₂ = -(mulContOp w₀ (hper0OfCont p₂)) := by
      rw [hper0OfCont, hper0OfCont, mulContOp_neg_left, mulContOp_mul]
    rw [h0, hw₀_op, hp₂_h0, derivOp_sqHper1 η]
    module
  have hw_hilb : hilbertOp 0 (hper0OfCont w₁) = hper0OfCont w₂ := by
    rw [hw₁_eq, hw₂_eq, map_add, map_sub, map_smul, map_smul, hilbertOp_constOne, smul_zero,
      zero_sub, toLower_kOp (Nat.zero_le 2) η, hilbertOp_kOp_pub, hilbertOp_kOp_pub,
      toLower_derivOp_eq_zero]
  have hprod_hilb : hilbertOp 0 (hper0OfCont (w₀ * (p₁ ^ 2 + p₂ ^ 2))) = 0 := by
    have hsplit : hper0OfCont (w₀ * (p₁ ^ 2 + p₂ ^ 2)) =
        mulContOp w₁ (hper0OfCont p₁) - mulContOp w₂ (hilbertOp 0 (hper0OfCont p₁)) := by
      have halg : w₀ * (p₁ ^ 2 + p₂ ^ 2) = w₁ * p₁ - w₂ * p₂ := by
        ext x
        simp only [w₁, w₂, ContinuousMap.coe_mul, ContinuousMap.coe_add, ContinuousMap.coe_sub,
          ContinuousMap.coe_neg, ContinuousMap.coe_pow, Pi.mul_apply, Pi.add_apply, Pi.sub_apply,
          Pi.neg_apply, Pi.pow_apply]
        ring
      rw [hp_hilb]
      change mulContOp (w₀ * (p₁ ^ 2 + p₂ ^ 2)) (constOne 0) =
        mulContOp w₁ (mulContOp p₁ (constOne 0)) - mulContOp w₂ (mulContOp p₂ (constOne 0))
      rw [← mulContOp_mul, ← mulContOp_mul, ← mulContOp_sub_left, halg]
    have hzero :
        mulContOp w₁ (hilbertOp 0 (hper0OfCont p₁)) + mulContOp w₂ (hper0OfCont p₁) = 0 := by
      rw [hp_hilb, hper0OfCont, hper0OfCont, ← mulContOp_mul, ← mulContOp_mul,
        ← mulContOp_add_left]
      have h0 : w₁ * p₂ + w₂ * p₁ = 0 := by
        ext x
        simp only [w₁, w₂, ContinuousMap.coe_add, ContinuousMap.coe_mul, ContinuousMap.coe_neg,
          ContinuousMap.coe_zero, Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Pi.zero_apply]
        ring
      rw [h0, mulContOp_zero_left]
    rw [hsplit, hilbertOp_hardy_mulContOp w₁ w₂ hw_hilb (hper0OfCont p₁), hzero]
  have hmean : inner0 (constOne 0) (hper0OfCont (w₀ * (p₁ ^ 2 + p₂ ^ 2))) = c ^ 2 := by
    have hsplit : hper0OfCont (w₀ * (p₁ ^ 2 + p₂ ^ 2)) =
        mulContOp w₁ (hper0OfCont p₁) - mulContOp w₂ (hper0OfCont p₂) := by
      have halg : w₀ * (p₁ ^ 2 + p₂ ^ 2) = w₁ * p₁ - w₂ * p₂ := by
        ext x
        simp only [w₁, w₂, ContinuousMap.coe_mul, ContinuousMap.coe_add, ContinuousMap.coe_sub,
          ContinuousMap.coe_neg, ContinuousMap.coe_pow, Pi.mul_apply, Pi.add_apply, Pi.sub_apply,
          Pi.neg_apply, Pi.pow_apply]
        ring
      change mulContOp (w₀ * (p₁ ^ 2 + p₂ ^ 2)) (constOne 0) =
        mulContOp w₁ (mulContOp p₁ (constOne 0)) - mulContOp w₂ (mulContOp p₂ (constOne 0))
      rw [← mulContOp_mul, ← mulContOp_mul, ← mulContOp_sub_left, halg]
    rw [hsplit, inner0_sub_right,
      inner0_comm (constOne 0) (mulContOp w₁ (hper0OfCont p₁)), inner0_mulContOp_left,
      inner0_comm (constOne 0) (mulContOp w₂ (hper0OfCont p₂)), inner0_mulContOp_left]
    change inner0 (hper0OfCont p₁) (hper0OfCont w₁) -
      inner0 (hper0OfCont p₂) (hper0OfCont w₂) = _
    rw [inner0_comm (hper0OfCont p₁), inner0_comm (hper0OfCont p₂),
      ← hw_hilb, ← hp_hilb, inner0_hilbertOp_hilbertOp]
    have h1 : inner0 (constOne 0) (hper0OfCont p₁) = 1 := by
      rw [hp₁_h0, inner0_add_right, inner0_constOne_self, inner0_constOne_kOp 2 η, add_zero]
    have h2 : inner0 (constOne 0) (hper0OfCont w₁) = c ^ 2 := by
      rw [hw₁_eq, inner0_add_right, inner0_sub_right, inner0_smul_right, inner0_smul_right,
        inner0_constOne_self, inner0_constOne_kOp 2 η, mul_zero, sub_zero, mul_one]
      have hk0 : inner0 (constOne 0) (kOp 0 (sqHper1 η)) = 0 := by
        have := inner0_constOne_kOp 0 (sqHper1 η)
        rwa [toLower_self_zero_pub] at this
      rw [hk0, add_zero]
    rw [h1, h2]; ring
  have hconst_h0 : hper0OfCont (w₀ * (p₁ ^ 2 + p₂ ^ 2)) = (c ^ 2) • constOne 0 := by
    rw [eq_smul_constOne_of_hilbertOp_eq_zero hprod_hilb, hmean]
  refine ⟨hp_hilb, hw_hilb, fun x ↦ ?_⟩
  have hae : (w₀ * (p₁ ^ 2 + p₂ ^ 2) : C(UnitAddTorus (Fin 1), ℝ)) =ᵐ[volume]
      (ContinuousMap.const (UnitAddTorus (Fin 1)) (c ^ 2) :
        C(UnitAddTorus (Fin 1), ℝ)) := by
    have hc0 : (((c ^ 2) • constOne 0).val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume]
        (ContinuousMap.const (UnitAddTorus (Fin 1)) (c ^ 2) :
          C(UnitAddTorus (Fin 1), ℝ)) := by
      have hs := (ae_periodicBoxMeasure_iff Real.two_pi_pos).1
        (Lp.coeFn_smul (c ^ 2) (constOne 0).val)
      filter_upwards [coeFn_constOne0, hs] with y hy hsm
      rw [PeriodicSobolev.val_smul, hsm, Pi.smul_apply, hy, smul_eq_mul, mul_one]
      rfl
    filter_upwards [coeFn_hper0OfCont (w₀ * (p₁ ^ 2 + p₂ ^ 2)), hc0] with y hy1 hy2
    have heq := congrArg (fun f : Hper 0 ↦ (f.val : UnitAddTorus (Fin 1) → ℝ)) hconst_h0
    rw [← hy1, congrFun heq y, hy2]
  exact congrFun ((Continuous.ae_eq_iff_eq volume
    (w₀ * (p₁ ^ 2 + p₂ ^ 2)).continuous continuous_const).1 hae) x

private def conformalW0 (c : ℝ) (η : Hper 3) : C(UnitAddTorus (Fin 1), ℝ) :=
  ContinuousMap.const (UnitAddTorus (Fin 1)) (c ^ 2) -
    (2 : ℝ) • contRep (PeriodicSobolev.toLower (Nat.le_succ 2) η)

private def conformalP1 (η : Hper 3) : C(UnitAddTorus (Fin 1), ℝ) :=
  1 + contRep (kOp 2 η)

private def conformalP2 (η : Hper 3) : C(UnitAddTorus (Fin 1), ℝ) :=
  contRep (derivOp 2 η)

/-- Explicit bounded inverse operator $\mathcal{M}^{-1} f := c^{-2}\big((1 + K\eta)(w_0 f) -
\eta' \mathcal{H}(w_0 f)\big)$ (`w₀ = c² - 2η`, Remark 4, `main.tex:384-387`). -/
def mInvOp (c : ℝ) (η : Hper 3) : Hper 0 →L[ℝ] Hper 0 :=
  let w₀ := conformalW0 c η
  let p₁ := conformalP1 η
  let p₂ := conformalP2 η
  (c ^ 2)⁻¹ •
    ((mulContOp p₁).comp (mulContOp w₀) -
      (mulContOp p₂).comp ((hilbertOp 0).comp (mulContOp w₀)))

/-- Explicit bounded inverse operator $(\mathcal{M}^*)^{-1} w := c^{-2} w_0 \big((1 + K\eta) w +
\mathcal{H}(\eta' w)\big)$ (adjoint of `mInvOp c η`, Remark 4, `main.tex:384-387`). -/
def mAdjInvOp (c : ℝ) (η : Hper 3) : Hper 0 →L[ℝ] Hper 0 :=
  let w₀ := conformalW0 c η
  let p₁ := conformalP1 η
  let p₂ := conformalP2 η
  (c ^ 2)⁻¹ • (mulContOp w₀).comp (mulContOp p₁ + (hilbertOp 0).comp (mulContOp p₂))

/-- Adjoint relation `inner0 (mInvOp c η f) w = inner0 f (mAdjInvOp c η w)`. -/
theorem inner0_mInvOp_left (c : ℝ) (η : Hper 3) (f w : Hper 0) :
    inner0 (mInvOp c η f) w = inner0 f (mAdjInvOp c η w) := by
  let w₀ := conformalW0 c η
  let p₁ := conformalP1 η
  let p₂ := conformalP2 η
  change inner0 ((c ^ 2)⁻¹ • (mulContOp p₁ (mulContOp w₀ f) -
        mulContOp p₂ (hilbertOp 0 (mulContOp w₀ f)))) w =
    inner0 f ((c ^ 2)⁻¹ • mulContOp w₀ (mulContOp p₁ w + hilbertOp 0 (mulContOp p₂ w)))
  have hsk : inner0 (hilbertOp 0 (mulContOp w₀ f)) (mulContOp p₂ w) =
      -inner0 (mulContOp w₀ f) (hilbertOp 0 (mulContOp p₂ w)) := by
    linarith [inner0_hilbertOp_skew (mulContOp w₀ f) (mulContOp p₂ w)]
  rw [inner0_smul_left, inner0_smul_right, inner0_sub_left, inner0_mulContOp_left,
    inner0_mulContOp_left, inner0_mulContOp_left p₂, hsk, inner0_mulContOp_left w₀,
    map_add, inner0_add_right]
  ring

/-- Right inverse identity `mOp η (mInvOp c η f) = f` on Babenko solutions with $c \ne 0$. -/
theorem mOp_mInvOp {c : ℝ} {η : Hper 3} (hc0 : c ≠ 0) (hη : IsBabenkoSolution c η)
    (f : Hper 0) : mOp η (mInvOp c η f) = f := by
  let w₀ := conformalW0 c η
  let p₁ := conformalP1 η
  let p₂ := conformalP2 η
  obtain ⟨hp_hilb, _, hconst_pt⟩ := conformal_factor_identities hη
  let g := mulContOp w₀ f
  let u := mulContOp p₁ g - mulContOp p₂ (hilbertOp 0 g)
  have hm_eq : ∀ z : Hper 0, mOp η z = mulContOp p₁ z + mulContOp p₂ (hilbertOp 0 z) :=
    fun z ↦ by
      rw [mOp_apply, ← mulContOp_contRep, ← mulContOp_contRep]
      have hp1 : contRep (constOne 2 + kOp 2 η) = p₁ := by
        rw [contRep_add, contRep_constOne]; rfl
      rw [hp1]; rfl
  have hu_hilb : hilbertOp 0 u = mulContOp p₁ (hilbertOp 0 g) + mulContOp p₂ g :=
    hilbertOp_hardy_mulContOp p₁ p₂ hp_hilb g
  have hm_u : mOp η u = mulContOp (p₁ ^ 2 + p₂ ^ 2) g := by
    have hmul : ∀ g' : Hper 0,
        mOp η (mulContOp p₁ g' - mulContOp p₂ (hilbertOp 0 g')) =
          mulContOp (p₁ ^ 2 + p₂ ^ 2) g' := by
      intro g'
      have hu' : hilbertOp 0 (mulContOp p₁ g' - mulContOp p₂ (hilbertOp 0 g')) =
          mulContOp p₁ (hilbertOp 0 g') + mulContOp p₂ g' :=
        hilbertOp_hardy_mulContOp p₁ p₂ hp_hilb g'
      rw [hm_eq, hu', map_sub, map_add, ← mulContOp_mul, ← mulContOp_mul, ← mulContOp_mul,
        ← mulContOp_mul]
      have hsm : mulContOp (p₁ * p₁) g' - mulContOp (p₁ * p₂) (hilbertOp 0 g') +
          (mulContOp (p₂ * p₁) (hilbertOp 0 g') + mulContOp (p₂ * p₂) g') =
          mulContOp (p₁ * p₁ + p₂ * p₂) g' := by
        rw [mulContOp_add_left, mul_comm p₂ p₁]
        abel
      rw [hsm, ← sq p₁, ← sq p₂]
    exact hmul g
  have hm_f : mOp η u = (c ^ 2) • f := by
    rw [hm_u]
    dsimp only [g]
    rw [← mulContOp_mul]
    have hconst : (p₁ ^ 2 + p₂ ^ 2) * w₀ = ContinuousMap.const (UnitAddTorus (Fin 1)) (c ^ 2) := by
      ext x
      rw [ContinuousMap.coe_mul, ContinuousMap.coe_add, ContinuousMap.coe_pow,
        ContinuousMap.coe_pow, ContinuousMap.const_apply, mul_comm]
      exact hconst_pt x
    have hcc : ContinuousMap.const (UnitAddTorus (Fin 1)) (c ^ 2) =
        contRep ((c ^ 2) • constOne 2) := by
      rw [contRep_smul, contRep_constOne]
      ext x
      simp
    rw [hconst, hcc, mulContOp_contRep, mulOp0_smul_left, mulOp0_constOne_left]
  change mOp η ((c ^ 2)⁻¹ • u) = f
  rw [map_smul, hm_f, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hc0), one_smul]

/-- Injectivity of `mOp η` on non-stagnant Babenko solutions with $c \ne 0$
(Remark 4, `main.tex:384-387`). -/
theorem mOp_injective_of_babenko {c : ℝ} {η : Hper 3} (hc0 : c ≠ 0)
    (hη : IsBabenkoSolution c η) (hns : NonStagnation c η) :
    Function.Injective (mOp η) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  let w₀ := conformalW0 c η
  let p₁ := conformalP1 η
  let p₂ := conformalP2 η
  let w₁ : C(UnitAddTorus (Fin 1), ℝ) := w₀ * p₁
  let w₂ : C(UnitAddTorus (Fin 1), ℝ) := -(w₀ * p₂)
  obtain ⟨_, hw_hilb, hconst_pt⟩ := conformal_factor_identities hη
  have hw₀_pos : ∀ x, 0 < w₀ x := fun x ↦ by
    simp only [w₀, conformalW0, ContinuousMap.sub_apply, ContinuousMap.const_apply,
      ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, sub_pos]
    exact nonStagnation_apply hns x
  have hm_rel : mulContOp w₁ v - mulContOp w₂ (hilbertOp 0 v) = mulContOp w₀ (mOp η v) := by
    rw [mOp_apply, map_add, ← mulContOp_contRep, ← mulContOp_contRep,
      ← mulContOp_mul, ← mulContOp_mul]
    have hwa : w₀ * contRep (constOne 2 + kOp 2 η) = w₁ := by
      rw [contRep_add, contRep_constOne]; rfl
    have hwb : -(w₀ * contRep (derivOp 2 η)) = w₂ := rfl
    rw [hwa, ← hwb, mulContOp_neg_left]
    abel
  have h_re : mulContOp w₁ v - mulContOp w₂ (hilbertOp 0 v) = 0 := by
    rw [hm_rel, hv, map_zero]
  have h_im : mulContOp w₁ (hilbertOp 0 v) + mulContOp w₂ v = 0 := by
    rw [← hilbertOp_hardy_mulContOp w₁ w₂ hw_hilb v, h_re, map_zero]
  have h_sum : mulContOp (w₁ ^ 2 + w₂ ^ 2) v = 0 := by
    have heq := congrArg (mulContOp w₁) h_re
    have heq2 := congrArg (mulContOp w₂) h_im
    rw [map_sub, map_zero, ← mulContOp_mul, ← mulContOp_mul] at heq
    rw [map_add, map_zero, ← mulContOp_mul, ← mulContOp_mul] at heq2
    have hadd := congrArg₂ (· + ·) heq heq2
    rw [add_zero] at hadd
    have hregrp :
        (mulContOp (w₁ * w₁) v - mulContOp (w₁ * w₂) (hilbertOp 0 v)) +
          (mulContOp (w₂ * w₁) (hilbertOp 0 v) + mulContOp (w₂ * w₂) v) =
          mulContOp (w₁ ^ 2 + w₂ ^ 2) v := by
      rw [mulContOp_add_left, ← sq w₁, ← sq w₂, mul_comm w₂ w₁]
      abel
    rwa [hregrp] at hadd
  refine mulContOp_eq_zero_of_pos (fun x ↦ ?_) h_sum
  change 0 < w₁ x ^ 2 + w₂ x ^ 2
  have hw_sq : w₁ x ^ 2 + w₂ x ^ 2 = w₀ x * (w₀ x * (p₁ x ^ 2 + p₂ x ^ 2)) := by
    simp only [w₁, w₂, ContinuousMap.coe_mul, ContinuousMap.coe_neg, Pi.mul_apply, Pi.neg_apply]
    ring
  have hcp : w₀ x * (p₁ x ^ 2 + p₂ x ^ 2) = c ^ 2 := hconst_pt x
  rw [hw_sq, hcp]
  exact mul_pos (hw₀_pos x) (sq_pos_of_ne_zero hc0)

/-- Left inverse identity `mInvOp c η (mOp η v) = v` on non-stagnant Babenko solutions
with $c \ne 0$. -/
theorem mInvOp_mOp {c : ℝ} {η : Hper 3} (hc0 : c ≠ 0) (hη : IsBabenkoSolution c η)
    (hns : NonStagnation c η) (v : Hper 0) : mInvOp c η (mOp η v) = v :=
  mOp_injective_of_babenko hc0 hη hns (mOp_mInvOp hc0 hη (mOp η v))

/-- Bounded invertibility of $\mathcal{M} : L^2(\mathbb{T}) \toL[\mathbb{R}] L^2(\mathbb{T})$
(Remark 4, `main.tex:384-387`). -/
theorem isInvertible_mOp {c : ℝ} {η : Hper 3} (hc0 : c ≠ 0) (hη : IsBabenkoSolution c η)
    (hns : NonStagnation c η) : (mOp η).IsInvertible :=
  ⟨{ mOp η with
      invFun := mInvOp c η
      left_inv := mInvOp_mOp hc0 hη hns
      right_inv := mOp_mInvOp hc0 hη
      continuous_toFun := (mOp η).continuous
      continuous_invFun := (mInvOp c η).continuous }, rfl⟩

/-- Left inverse identity `mAdjInvOp c η (mAdjOp η w) = w` on Babenko solutions with $c \ne 0$.
-/
theorem mAdjInvOp_mAdjOp {c : ℝ} {η : Hper 3} (hc0 : c ≠ 0) (hη : IsBabenkoSolution c η)
    (w : Hper 0) : mAdjInvOp c η (mAdjOp η w) = w := by
  have horth : ∀ f : Hper 0, inner0 f (mAdjInvOp c η (mAdjOp η w) - w) = 0 := fun f ↦ by
    rw [inner0_sub_right, ← inner0_mInvOp_left, ← inner0_mOp_left, mOp_mInvOp hc0 hη f, sub_self]
  exact sub_eq_zero.1 (inner0_self_eq_zero.1 (horth _))

/-- Right inverse identity `mAdjOp η (mAdjInvOp c η w) = w` on non-stagnant Babenko solutions
with $c \ne 0$. -/
theorem mAdjOp_mAdjInvOp {c : ℝ} {η : Hper 3} (hc0 : c ≠ 0) (hη : IsBabenkoSolution c η)
    (hns : NonStagnation c η) (w : Hper 0) : mAdjOp η (mAdjInvOp c η w) = w := by
  have horth : ∀ f : Hper 0, inner0 f (mAdjOp η (mAdjInvOp c η w) - w) = 0 := fun f ↦ by
    rw [inner0_sub_right, ← inner0_mOp_left, ← inner0_mInvOp_left,
      mInvOp_mOp hc0 hη hns f, sub_self]
  exact sub_eq_zero.1 (inner0_self_eq_zero.1 (horth _))

/-- Bounded invertibility of $\mathcal{M}^* : L^2(\mathbb{T}) \toL[\mathbb{R}] L^2(\mathbb{T})$
(Remark 4, `main.tex:384-387`). -/
theorem isInvertible_mAdjOp {c : ℝ} {η : Hper 3} (hc0 : c ≠ 0) (hη : IsBabenkoSolution c η)
    (hns : NonStagnation c η) : (mAdjOp η).IsInvertible :=
  ⟨{ mAdjOp η with
      invFun := mAdjInvOp c η
      left_inv := mAdjInvOp_mAdjOp hc0 hη
      right_inv := mAdjOp_mAdjInvOp hc0 hη hns
      continuous_toFun := (mAdjOp η).continuous
      continuous_invFun := (mAdjInvOp c η).continuous }, rfl⟩

/-- Block operator $B = \begin{pmatrix} \mathcal{M} & 0 \\ -2c\mathcal{H} & \mathcal{M}^*
\end{pmatrix} : L^2(\mathbb{T}) \times L^2(\mathbb{T}) \toL[\mathbb{R}]
L^2(\mathbb{T}) \times L^2(\mathbb{T})$ in `\eqref{spec-Bab-eq}` (Remark 4). -/
def blockBOp (c : ℝ) (η : Hper 3) : (Hper 0 × Hper 0) →L[ℝ] (Hper 0 × Hper 0) :=
  ((mOp η).comp (ContinuousLinearMap.fst ℝ (Hper 0) (Hper 0))).prod
    ((-(2 * c) • (hilbertOp 0)).comp (ContinuousLinearMap.fst ℝ (Hper 0) (Hper 0)) +
      (mAdjOp η).comp (ContinuousLinearMap.snd ℝ (Hper 0) (Hper 0)))

/-- Evaluation of `blockBOp c η`. -/
@[simp]
theorem blockBOp_apply (c : ℝ) (η : Hper 3) (v w : Hper 0) :
    blockBOp c η (v, w) = (mOp η v, -(2 * c) • hilbertOp 0 v + mAdjOp η w) := by
  unfold blockBOp
  rfl

/-- Explicit block inverse $B^{-1} = \begin{pmatrix} \mathcal{M}^{-1} & 0 \\
2c(\mathcal{M}^*)^{-1}\mathcal{H}\mathcal{M}^{-1} & (\mathcal{M}^*)^{-1} \end{pmatrix}$
(Remark 4, `main.tex:384-387`). -/
def blockBInvOp (c : ℝ) (η : Hper 3) : (Hper 0 × Hper 0) →L[ℝ] (Hper 0 × Hper 0) :=
  ((mInvOp c η).comp (ContinuousLinearMap.fst ℝ (Hper 0) (Hper 0))).prod
    ((mAdjInvOp c η).comp
      ((ContinuousLinearMap.snd ℝ (Hper 0) (Hper 0)) +
        (2 * c) • ((hilbertOp 0).comp
          ((mInvOp c η).comp (ContinuousLinearMap.fst ℝ (Hper 0) (Hper 0))))))

/-- Evaluation of `blockBInvOp c η`. -/
@[simp]
theorem blockBInvOp_apply (c : ℝ) (η : Hper 3) (f g : Hper 0) :
    blockBInvOp c η (f, g) =
      (mInvOp c η f, mAdjInvOp c η (g + (2 * c) • hilbertOp 0 (mInvOp c η f))) := by
  unfold blockBInvOp
  rfl

/-- Explicit bounded invertibility of the block operator `blockBOp c η` on non-stagnant Babenko
solutions with $c \ne 0$ (Remark 4, `main.tex:384-387`). -/
theorem isInvertible_blockBOp {c : ℝ} {η : Hper 3} (hc0 : c ≠ 0) (hη : IsBabenkoSolution c η)
    (hns : NonStagnation c η) : (blockBOp c η).IsInvertible := by
  have hspec := blockB_inverse_formula c η (mInvOp c η) (mAdjInvOp c η)
    (mOp_mInvOp hc0 hη) (mInvOp_mOp hc0 hη hns)
    (mAdjOp_mAdjInvOp hc0 hη hns) (mAdjInvOp_mAdjOp hc0 hη)
  refine ⟨{ blockBOp c η with
      invFun := blockBInvOp c η
      left_inv := fun ⟨v, w⟩ ↦ by
        change blockBInvOp c η (blockBOp c η (v, w)) = (v, w)
        simp only [blockBOp_apply, blockBInvOp_apply]
        exact Prod.ext (hspec.2 v w).1 (hspec.2 v w).2
      right_inv := fun ⟨f, g⟩ ↦ by
        change blockBOp c η (blockBInvOp c η (f, g)) = (f, g)
        simp only [blockBInvOp_apply, blockBOp_apply]
        exact Prod.ext (hspec.1 f g).1 (hspec.1 f g).2
      continuous_toFun := (blockBOp c η).continuous
      continuous_invFun := (blockBInvOp c η).continuous }, rfl⟩

end Papers.arxiv_2503_15713
