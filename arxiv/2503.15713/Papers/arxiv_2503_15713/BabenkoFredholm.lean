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

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Papers.arxiv_2503_15713.LinearizedOperators
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

import PaperLib.Analysis.Fourier.PeriodicSobolev.Compactness
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Module.Complement
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Fredholm Property, Alternative, and Bounded Pseudoinverse for the Linearized Babenko Operator

This module proves the Fredholm index-zero property, the Fredholm solvability alternative, and the
existence of a bounded orthogonal pseudoinverse for the linearized Babenko operator
$\mathcal{L} : H^1_{\mathrm{per}}(\mathbb{T}) \toL[\mathbb{R}] L^2(\mathbb{T})$ around a Stokes
wave profile $\eta \in H^3_{\mathrm{per}}(\mathbb{T})$ satisfying the non-stagnation condition
$2\eta(u) < c^2$ (`NonStagnation c η`) and Assumption 2 ($\mathrm{Ker}(\mathcal{L}) =
\mathrm{span}(\eta')$):

* `kAddOneCLE`: $(K + 1) : H^1_{\mathrm{per}}(\mathbb{T}) \simeqL[\mathbb{R}] L^2(\mathbb{T})$ is a
  continuous linear equivalence with Fourier symbol $|k| + 1$.
* `mulContCLE`: pointwise multiplication by a strictly positive continuous periodic function
  $w \in C^0(\mathbb{T}, \mathbb{R})$ is a continuous linear equivalence
  $L^2(\mathbb{T}) \simeqL[\mathbb{R}] L^2(\mathbb{T})$.
* `isCompactOperator_hilbertCommutator`: the Calderón-type commutator $[\mathcal{H}, f] :
  L^2(\mathbb{T}) \toL[\mathbb{R}] L^2(\mathbb{T})$ is compact as the operator-norm limit of the
  finite-rank commutators $[\mathcal{H}, \mathrm{freqTrunc}\,S\,f]$.
* `isFredholm_lOp` and `index_lOp_eq_zero`: decomposing
  $\mathcal{L} = M_{c^2 - 2\eta}(K + 1) + R$ into an invertible principal part plus a compact
  remainder $R$ (via Rellich--Kondrachov compactness of `PeriodicSobolev.toLower` and compactness of
  $[\mathcal{H}, \eta]\partial_u$) shows that $\mathcal{L}$ is Fredholm of index $0$.
* `exists_lOp_eq_iff` and `lInv0`: under `IsBabenkoSolution c η`, `NonStagnation c η`,
  `derivOp 2 η ≠ 0`, and $\mathrm{Ker}(\mathcal{L}) = \mathrm{span}(\eta')$, $\mathcal{L} v = g$ is
  solvable iff $\langle \eta', g \rangle = 0$, and the bordered Banach isomorphism yields the
  bounded orthogonal pseudoinverse `lInv0 c η : Hper 0 →L[ℝ] Hper 1`.

## Main declarations

* `Papers.arxiv_2503_15713.NonStagnation`: pointwise Bernoulli non-stagnation condition
  `∀ x, 2 * contRep (toLower _ η) x < c ^ 2`.
* `Papers.arxiv_2503_15713.IsSimpleTranslationalKernel`: Assumption 2,
  $\mathrm{Ker}(\mathcal{L}) = \mathrm{span}(\eta')$.
* `Papers.arxiv_2503_15713.isFredholm_lOp`, `Papers.arxiv_2503_15713.index_lOp_eq_zero`:
  Fredholm property and zero Fredholm index of `lOp c η`.
* `Papers.arxiv_2503_15713.exists_lOp_eq_iff`, `Papers.arxiv_2503_15713.lInv0`,
  `Papers.arxiv_2503_15713.lOp_lInv0`, `Papers.arxiv_2503_15713.lInv0_lOp`: Fredholm
  alternative and bounded orthogonal pseudoinverse $\mathcal{L}^{-1}_0$.

## Source correspondence

* `main.tex`:
  * Assumption 2, and `\label{gen-Bab-eq-4}`: Fredholm
    alternative for $\mathcal{L}$ and unique solvability on $\{\eta'\}^\perp$.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology UnitAddTorus
open scoped InnerProductSpace

namespace Papers.arxiv_2503_15713

/-! ### Principal Part: $(K + 1) : H^1_{\mathrm{per}}(\mathbb{T}) \simeqL[\mathbb{R}]
L^2(\mathbb{T})$ and Strictly Positive Continuous Multipliers -/

/-- Forward operator $(K + 1) : H^1_{\mathrm{per}}(\mathbb{T}) \toL[\mathbb{R}] L^2(\mathbb{T})$. -/
def kAddOneOp : Hper 1 →L[ℝ] Hper 0 :=
  kOp 0 + PeriodicSobolev.toLower (by omega : 0 ≤ 1)

/-- Inverse operator $(K + 1)^{-1} : L^2(\mathbb{T}) \toL[\mathbb{R}]
H^1_{\mathrm{per}}(\mathbb{T})$ with Fourier symbol $(|k_0| + 1)^{-1}$. -/
def kAddOneInvOp : Hper 0 →L[ℝ] Hper 1 :=
  mkFourierOp
    (fun u k ↦ (|(k 0 : ℝ)| + 1)⁻¹ * torusCosCoeff u.val k)
    (fun u k ↦ (|(k 0 : ℝ)| + 1)⁻¹ * torusSinCoeff u.val k)
    (fun u k ↦ by
      simp only [Pi.neg_apply, Int.cast_neg, abs_neg, torusCosCoeff_neg])
    (fun u k ↦ by
      simp only [Pi.neg_apply, Int.cast_neg, abs_neg, torusSinCoeff_neg]; ring)
    (fun u v k ↦ by
      rw [PeriodicSobolev.val_add, torusCosCoeff_add_periodic Real.two_pi_pos]; ring)
    (fun u v k ↦ by
      rw [PeriodicSobolev.val_add, torusSinCoeff_add_periodic Real.two_pi_pos]; ring)
    (fun r u k ↦ by
      rw [PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic Real.two_pi_pos]; ring)
    (fun r u k ↦ by
      rw [PeriodicSobolev.val_smul, torusSinCoeff_smul_periodic Real.two_pi_pos]; ring)
    zero_le_one fun u k ↦ by
      simp only [periodicFreqSq_two_pi, pow_zero, pow_one, one_mul, one_pow]
      have hpos : 0 < |(k 0 : ℝ)| + 1 := by positivity
      have hsq1 : (|(k 0 : ℝ)| + 1) ^ 2 = (k 0 : ℝ) ^ 2 + 2 * |(k 0 : ℝ)| + 1 := by
        rw [add_sq, sq_abs]; ring
      have hle : 1 + (k 0 : ℝ) ^ 2 ≤ (|(k 0 : ℝ)| + 1) ^ 2 := by
        nlinarith [abs_nonneg (k 0 : ℝ)]
      have hcs : 0 ≤ torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2 := by positivity
      have hfac : ((|(k 0 : ℝ)| + 1)⁻¹ * torusCosCoeff u.val k) ^ 2 +
            ((|(k 0 : ℝ)| + 1)⁻¹ * torusSinCoeff u.val k) ^ 2 =
          ((|(k 0 : ℝ)| + 1) ^ 2)⁻¹ *
            (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by
        rw [mul_pow, mul_pow, inv_pow]; ring
      rw [hfac, ← mul_assoc]
      nth_rw 2 [← one_mul (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)]
      refine mul_le_mul_of_nonneg_right ?_ hcs
      rw [mul_inv_le_iff₀ (sq_pos_of_pos hpos)]
      linarith

private lemma torusCosCoeff_kAddOneInvOp (u : Hper 0) (k : Fin 1 → ℤ) :
    torusCosCoeff (kAddOneInvOp u).val k = (|(k 0 : ℝ)| + 1)⁻¹ * torusCosCoeff u.val k :=
  PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs _ _ _ _ _ k

private lemma torusSinCoeff_kAddOneInvOp (u : Hper 0) (k : Fin 1 → ℤ) :
    torusSinCoeff (kAddOneInvOp u).val k = (|(k 0 : ℝ)| + 1)⁻¹ * torusSinCoeff u.val k :=
  PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs _ _ _ _ _ k

private lemma torusCosCoeff_kAddOneOp (u : Hper 1) (k : Fin 1 → ℤ) :
    torusCosCoeff (kAddOneOp u).val k = (|(k 0 : ℝ)| + 1) * torusCosCoeff u.val k := by
  unfold kAddOneOp
  rw [add_apply, PeriodicSobolev.val_add,
    torusCosCoeff_add_periodic Real.two_pi_pos, torusCosCoeff_kOp, PeriodicSobolev.val_toLower]
  ring

private lemma torusSinCoeff_kAddOneOp (u : Hper 1) (k : Fin 1 → ℤ) :
    torusSinCoeff (kAddOneOp u).val k = (|(k 0 : ℝ)| + 1) * torusSinCoeff u.val k := by
  unfold kAddOneOp
  rw [add_apply, PeriodicSobolev.val_add,
    torusSinCoeff_add_periodic Real.two_pi_pos, torusSinCoeff_kOp, PeriodicSobolev.val_toLower]
  ring

/-- Continuous linear equivalence $(K + 1) : H^1_{\mathrm{per}}(\mathbb{T}) \simeqL[\mathbb{R}]
L^2(\mathbb{T})$. -/
def kAddOneCLE : Hper 1 ≃L[ℝ] Hper 0 :=
  { kAddOneOp with
    invFun := kAddOneInvOp
    left_inv := fun u ↦ by
      apply PeriodicSobolev.ext
      refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
      · change torusCosCoeff (kAddOneInvOp (kAddOneOp u)).val k = torusCosCoeff u.val k
        rw [torusCosCoeff_kAddOneInvOp, torusCosCoeff_kAddOneOp, ← mul_assoc,
          inv_mul_cancel₀ (by positivity : |(k 0 : ℝ)| + 1 ≠ 0), one_mul]
      · change torusSinCoeff (kAddOneInvOp (kAddOneOp u)).val k = torusSinCoeff u.val k
        rw [torusSinCoeff_kAddOneInvOp, torusSinCoeff_kAddOneOp, ← mul_assoc,
          inv_mul_cancel₀ (by positivity : |(k 0 : ℝ)| + 1 ≠ 0), one_mul]
    right_inv := fun g ↦ by
      apply PeriodicSobolev.ext
      refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
      · change torusCosCoeff (kAddOneOp (kAddOneInvOp g)).val k = torusCosCoeff g.val k
        rw [torusCosCoeff_kAddOneOp, torusCosCoeff_kAddOneInvOp, ← mul_assoc,
          mul_inv_cancel₀ (by positivity : |(k 0 : ℝ)| + 1 ≠ 0), one_mul]
      · change torusSinCoeff (kAddOneOp (kAddOneInvOp g)).val k = torusSinCoeff g.val k
        rw [torusSinCoeff_kAddOneOp, torusSinCoeff_kAddOneInvOp, ← mul_assoc,
          mul_inv_cancel₀ (by positivity : |(k 0 : ℝ)| + 1 ≠ 0), one_mul]
    continuous_toFun := kAddOneOp.continuous
    continuous_invFun := kAddOneInvOp.continuous }

private lemma memLp_cont_mul (w : C(UnitAddTorus (Fin 1), ℝ)) (u : Hper 0) :
    MemLp (fun x : UnitAddTorus (Fin 1) ↦ w x * (u.val : UnitAddTorus (Fin 1) → ℝ) x) 2
      (periodicBoxMeasure 1 (2 * Real.pi)) := by
  have hu := Lp.memLp u.val
  have haes : AEStronglyMeasurable
      (fun x : UnitAddTorus (Fin 1) ↦ w x * (u.val : UnitAddTorus (Fin 1) → ℝ) x)
      (periodicBoxMeasure 1 (2 * Real.pi)) :=
    w.continuous.aestronglyMeasurable.mul hu.aestronglyMeasurable
  refine (hu.const_smul ‖w‖).mono haes (Eventually.of_forall fun x ↦ ?_)
  rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (norm_nonneg w)]
  exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm w x) (abs_nonneg _)

private def mulContOpFun (w : C(UnitAddTorus (Fin 1), ℝ)) (u : Hper 0) : Hper 0 :=
  ⟨(memLp_cont_mul w u).toLp (fun x ↦ w x * (u.val : UnitAddTorus (Fin 1) → ℝ) x),
  by
    rw [memPeriodicSobolev_iff]
    have hts := hasSum_norm_sq_periodicBoxMeasure Real.two_pi_pos
      ((memLp_cont_mul w u).toLp (fun x ↦ w x * (u.val : UnitAddTorus (Fin 1) → ℝ) x))
    have hpi : (2 * Real.pi) ^ (1 : ℕ) ≠ 0 := by positivity
    refine (hts.summable.mul_left ((2 * Real.pi) ^ (1 : ℕ))⁻¹).congr fun k ↦ ?_
    simp only [pow_zero, one_mul]; field_simp [hpi]⟩

private lemma coeFn_mulContOpFun (w : C(UnitAddTorus (Fin 1), ℝ)) (u : Hper 0) :
    ((mulContOpFun w u).val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume]
      fun x ↦ w x * (u.val : UnitAddTorus (Fin 1) → ℝ) x :=
  (ae_periodicBoxMeasure_iff Real.two_pi_pos).1 (memLp_cont_mul w u).coeFn_toLp

/-- Bounded multiplication operator on $L^2(\mathbb{T})$ by any continuous function
$w \in C(\mathbb{T}, \mathbb{R})$. -/
def mulContOp (w : C(UnitAddTorus (Fin 1), ℝ)) : Hper 0 →L[ℝ] Hper 0 :=
  LinearMap.mkContinuous
    { toFun := mulContOpFun w
      map_add' := fun u v ↦ by
        apply PeriodicSobolev.ext; apply Lp.ext
        refine (ae_periodicBoxMeasure_iff Real.two_pi_pos).2 ?_
        filter_upwards [coeFn_mulContOpFun w (u + v),
          (ae_periodicBoxMeasure_iff Real.two_pi_pos).1
            (Lp.coeFn_add (mulContOpFun w u).val (mulContOpFun w v).val),
          coeFn_mulContOpFun w u, coeFn_mulContOpFun w v,
          (ae_periodicBoxMeasure_iff Real.two_pi_pos).1 (Lp.coeFn_add u.val v.val)] with
          x h1 h2 h3 h4 h5
        rw [PeriodicSobolev.val_add (mulContOpFun w u), h2, Pi.add_apply, h1, h3, h4,
          PeriodicSobolev.val_add u v, h5, Pi.add_apply, mul_add]
      map_smul' := fun r u ↦ by
        apply PeriodicSobolev.ext; apply Lp.ext
        refine (ae_periodicBoxMeasure_iff Real.two_pi_pos).2 ?_
        filter_upwards [coeFn_mulContOpFun w (r • u),
          (ae_periodicBoxMeasure_iff Real.two_pi_pos).1
            (Lp.coeFn_smul r (mulContOpFun w u).val),
          coeFn_mulContOpFun w u,
          (ae_periodicBoxMeasure_iff Real.two_pi_pos).1 (Lp.coeFn_smul r u.val)] with
          x h1 h2 h3 h4
        rw [RingHom.id_apply, PeriodicSobolev.val_smul r (mulContOpFun w u), h2, Pi.smul_apply,
          smul_eq_mul, h1, h3, PeriodicSobolev.val_smul r u, h4, Pi.smul_apply, smul_eq_mul]
        ring }
    ‖w‖ fun u ↦ by
      change ‖mulContOpFun w u‖ ≤ ‖w‖ * ‖u‖
      rw [PeriodicSobolev.norm_zero_order, PeriodicSobolev.toL2_apply,
        PeriodicSobolev.norm_zero_order, PeriodicSobolev.toL2_apply]
      have hle : ‖(mulContOpFun w u).val‖ ≤ ‖‖w‖ • u.val‖ := by
        rw [Lp.norm_def, Lp.norm_def]
        refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
        refine (eLpNorm_congr_ae (memLp_cont_mul w u).coeFn_toLp).trans_le ?_
        rw [eLpNorm_congr_ae (Lp.coeFn_smul ‖w‖ u.val)]
        refine eLpNorm_mono_ae (memLp_cont_mul w u).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ ?_)
        rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (norm_nonneg w)]
        exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm w x) (abs_nonneg _)
      exact hle.trans ((norm_smul_le _ _).trans_eq (by rw [Real.norm_of_nonneg (norm_nonneg w)]))

/-- Almost-everywhere evaluation of `(mulContOp w u).val`. -/
theorem coeFn_mulContOp (w : C(UnitAddTorus (Fin 1), ℝ)) (u : Hper 0) :
    ((mulContOp w u).val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume]
      fun x ↦ w x * (u.val : UnitAddTorus (Fin 1) → ℝ) x :=
  coeFn_mulContOpFun w u

/-- On continuous representatives `contRep f`, `mulContOp` reduces to `mulOp0 f`. -/
@[simp]
theorem mulContOp_contRep (f : Hper 2) : mulContOp (contRep f) = mulOp0 f := by
  apply ContinuousLinearMap.ext
  intro u
  apply PeriodicSobolev.ext; apply Lp.ext
  refine (ae_periodicBoxMeasure_iff Real.two_pi_pos).2 ?_
  filter_upwards [coeFn_mulContOp (contRep f) u, coeFn_mulOp0 f u] with x h1 h2
  rw [h1, h2]

/-- If $w \in C(\mathbb{T}, \mathbb{R})$ satisfies $\forall x, 0 < w(x)$, then `mulContOp w` is a
continuous linear equivalence $L^2(\mathbb{T}) \simeqL[\mathbb{R}] L^2(\mathbb{T})$. -/
def mulContCLE (w : C(UnitAddTorus (Fin 1), ℝ)) (hw : ∀ x, 0 < w x) :
    Hper 0 ≃L[ℝ] Hper 0 :=
  let winv : C(UnitAddTorus (Fin 1), ℝ) :=
    ⟨fun x ↦ (w x)⁻¹, w.continuous.inv₀ fun x ↦ (hw x).ne'⟩
  { mulContOp w with
    invFun := mulContOp winv
    left_inv := fun u ↦ by
      apply PeriodicSobolev.ext; apply Lp.ext
      refine (ae_periodicBoxMeasure_iff Real.two_pi_pos).2 ?_
      filter_upwards [coeFn_mulContOp winv (mulContOp w u), coeFn_mulContOp w u] with x h1 h2
      change ((mulContOp winv (mulContOp w u)).val : UnitAddTorus (Fin 1) → ℝ) x =
        (u.val : UnitAddTorus (Fin 1) → ℝ) x
      rw [h1, h2]
      dsimp only [winv, ContinuousMap.coe_mk]
      rw [← mul_assoc, inv_mul_cancel₀ (hw x).ne', one_mul]
    right_inv := fun u ↦ by
      apply PeriodicSobolev.ext; apply Lp.ext
      refine (ae_periodicBoxMeasure_iff Real.two_pi_pos).2 ?_
      filter_upwards [coeFn_mulContOp w (mulContOp winv u), coeFn_mulContOp winv u] with x h1 h2
      change ((mulContOp w (mulContOp winv u)).val : UnitAddTorus (Fin 1) → ℝ) x =
        (u.val : UnitAddTorus (Fin 1) → ℝ) x
      rw [h1, h2]
      dsimp only [winv, ContinuousMap.coe_mk]
      rw [← mul_assoc, mul_inv_cancel₀ (hw x).ne', one_mul]
    continuous_toFun := (mulContOp w).continuous
    continuous_invFun := (mulContOp winv).continuous }

/-! ### Compactness of the Calderón Commutator $[\mathcal{H}, f]$ -/

/-- Commutator $[\mathcal{H}, f] := \mathcal{H} \circ M_f - M_f \circ \mathcal{H}$ on
$L^2(\mathbb{T})$ for $f \in H^2_{\mathrm{per}}(\mathbb{T})$. -/
def hilbertCommutator (f : Hper 2) : Hper 0 →L[ℝ] Hper 0 :=
  (hilbertOp 0).comp (mulOp0 f) - (mulOp0 f).comp (hilbertOp 0)

private lemma norm_mulOp0_le (f : Hper 2) : ‖mulOp0 f‖ ≤ agmonConstTwoPi * ‖f‖ :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg agmonConstTwoPi_pos.le (norm_nonneg f)) _

private lemma norm_hilbertCommutator_le (f : Hper 2) :
    ‖hilbertCommutator f‖ ≤ 2 * ‖hilbertOp 0‖ * agmonConstTwoPi * ‖f‖ := by
  unfold hilbertCommutator
  calc
    ‖(hilbertOp 0).comp (mulOp0 f) - (mulOp0 f).comp (hilbertOp 0)‖
        ≤ ‖(hilbertOp 0).comp (mulOp0 f)‖ + ‖(mulOp0 f).comp (hilbertOp 0)‖ := norm_sub_le _ _
    _ ≤ ‖hilbertOp 0‖ * ‖mulOp0 f‖ + ‖mulOp0 f‖ * ‖hilbertOp 0‖ :=
        add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
    _ = 2 * ‖hilbertOp 0‖ * ‖mulOp0 f‖ := by ring
    _ ≤ 2 * ‖hilbertOp 0‖ * (agmonConstTwoPi * ‖f‖) :=
        mul_le_mul_of_nonneg_left (norm_mulOp0_le f) (by positivity)
    _ = 2 * ‖hilbertOp 0‖ * agmonConstTwoPi * ‖f‖ := by ring

private lemma hilbertCommutator_sub (f g : Hper 2) :
    hilbertCommutator f - hilbertCommutator g = hilbertCommutator (f - g) := by
  apply ContinuousLinearMap.ext
  intro u
  change (hilbertOp 0 (mulOp0 f u) - mulOp0 f (hilbertOp 0 u)) -
    (hilbertOp 0 (mulOp0 g u) - mulOp0 g (hilbertOp 0 u)) =
    hilbertOp 0 (mulOp0 (f - g) u) - mulOp0 (f - g) (hilbertOp 0 u)
  rw [sub_eq_add_neg f g, mulOp0_add_left, mulOp0_add_left, map_add]
  have hneg1 : mulOp0 (-g) (hilbertOp 0 u) = -(mulOp0 g (hilbertOp 0 u)) := by
    simpa only [neg_one_smul] using mulOp0_smul_left (-1) g (hilbertOp 0 u)
  have hneg2 : mulOp0 (-g) u = -(mulOp0 g u) := by
    simpa only [neg_one_smul] using mulOp0_smul_left (-1) g u
  rw [hneg1, hneg2, map_neg]
  abel

private lemma hilbertOp_cosMode0 (n : Fin 1 → ℤ) :
    hilbertOp 0 (cosMode 0 n) = (-intSgn (n 0)) • sinMode 0 n := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · simp only [torusCosCoeff_hilbertOp, torusSinCoeff_cosMode, PeriodicSobolev.val_smul,
      torusCosCoeff_smul_periodic Real.two_pi_pos, torusCosCoeff_sinMode, mul_zero]
  · simp only [torusSinCoeff_hilbertOp, torusCosCoeff_cosMode, PeriodicSobolev.val_smul,
      torusSinCoeff_smul_periodic Real.two_pi_pos, torusSinCoeff_sinMode]
    rcases eq_or_ne k n with h1 | h1 <;> rcases eq_or_ne k (-n) with h2 | h2
    · have hn0 : n 0 = 0 := by
        have := congrArg (fun f : Fin 1 → ℤ ↦ f 0) (h1.symm.trans h2); simp at this; omega
      rw [h1]; simp [intSgn_def, hn0]
    · rw [h1] at h2 ⊢; simp [h2]
    · rw [h2]; simp only [Pi.neg_apply, intSgn_neg]
      by_cases hneg : -n = n
      · have hn0 : n 0 = 0 := by
          have := congrArg (fun f : Fin 1 → ℤ ↦ f 0) hneg; simp at this; omega
        simp [intSgn_def, hn0]
      · simp [hneg]
    · simp [h1, h2]

private lemma hilbertOp_sinMode0 (n : Fin 1 → ℤ) :
    hilbertOp 0 (sinMode 0 n) = intSgn (n 0) • cosMode 0 n := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · simp only [torusCosCoeff_hilbertOp, torusSinCoeff_sinMode, PeriodicSobolev.val_smul,
      torusCosCoeff_smul_periodic Real.two_pi_pos, torusCosCoeff_cosMode]
    rcases eq_or_ne k n with h1 | h1 <;> rcases eq_or_ne k (-n) with h2 | h2
    · have hn0 : n 0 = 0 := by
        have := congrArg (fun f : Fin 1 → ℤ ↦ f 0) (h1.symm.trans h2); simp at this; omega
      rw [h1]; simp [intSgn_def, hn0]
    · rw [h1] at h2 ⊢; simp [h2]
    · rw [h2]; simp only [Pi.neg_apply, intSgn_neg]
      by_cases hneg : -n = n
      · have hn0 : n 0 = 0 := by
          have := congrArg (fun f : Fin 1 → ℤ ↦ f 0) hneg; simp at this; omega
        simp [intSgn_def, hn0]
      · simp [hneg]
    · simp [h1, h2]
  · simp only [torusSinCoeff_hilbertOp, torusCosCoeff_sinMode, PeriodicSobolev.val_smul,
      torusSinCoeff_smul_periodic Real.two_pi_pos, torusSinCoeff_cosMode, mul_zero]

private lemma hilbertCommutator_freqTrunc_annihilates (S : Finset (Fin 1 → ℤ)) (f : Hper 2) :
    ∃ M : ℕ, ∀ n : Fin 1 → ℤ, M < Int.natAbs (n 0) →
      hilbertCommutator (PeriodicSobolev.freqTrunc S f) (cosMode 0 n) = 0 ∧
      hilbertCommutator (PeriodicSobolev.freqTrunc S f) (sinMode 0 n) = 0 := by
  let S' : Finset (Fin 1 → ℤ) := S ∪ S.image Neg.neg
  refine ⟨S'.sup (fun s ↦ Int.natAbs (s 0)), fun n hn ↦ ?_⟩
  have hzero_outside : ∀ m : Fin 1 → ℤ, m ∉ S' →
      torusCosCoeff (PeriodicSobolev.freqTrunc S f).val m = 0 ∧
      torusSinCoeff (PeriodicSobolev.freqTrunc S f).val m = 0 := fun m hm ↦ by
    rw [PeriodicSobolev.torusCosCoeff_freqTrunc, PeriodicSobolev.torusSinCoeff_freqTrunc]
    simp [S', hm]
  have hsgn_eq : ∀ s ∈ S',
      intSgn ((n - s) 0) = intSgn (n 0) ∧ intSgn ((n + s) 0) = intSgn (n 0) := by
    intro s hs
    have hs_le : Int.natAbs (s 0) ≤ S'.sup (fun t ↦ Int.natAbs (t 0)) :=
      Finset.le_sup (f := fun t ↦ Int.natAbs (t 0)) hs
    have hlt : (Int.natAbs (s 0) : ℤ) < (Int.natAbs (n 0) : ℤ) :=
      Int.ofNat_lt.2 (lt_of_le_of_lt hs_le hn)
    rcases Int.natAbs_eq (n 0) with hn_eq | hn_eq <;>
      rcases Int.natAbs_eq (s 0) with hs_eq | hs_eq <;>
      · simp only [Pi.sub_apply, Pi.add_apply, intSgn_def]
        split_ifs <;> first | exact ⟨rfl, rfl⟩ | omega
  have hcos_zero : hilbertCommutator (PeriodicSobolev.freqTrunc S f) (cosMode 0 n) = 0 := by
    apply PeriodicSobolev.ext
    refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
    · simp only [hilbertCommutator, sub_apply, ContinuousLinearMap.comp_apply,
        PeriodicSobolev.val_sub, torusCosCoeff_sub_periodic Real.two_pi_pos,
        torusCosCoeff_hilbertOp, PeriodicSobolev.val_zero,
        torusCosCoeff_zero_periodic Real.two_pi_pos]
      rw [hilbertOp_cosMode0, map_smul, PeriodicSobolev.val_smul,
        torusCosCoeff_smul_periodic Real.two_pi_pos,
        (torusCoeff_mulOp0_cosMode _ n k).2, (torusCoeff_mulOp0_sinMode _ n k).1]
      by_cases h1 : k - n ∈ S'
      · have hs1 := (hsgn_eq (k - n) h1).2
        have hk1 : n + (k - n) = k := add_sub_cancel n k
        rw [hk1] at hs1
        by_cases h2 : k + n ∈ S'
        · have hs2 := (hsgn_eq (k + n) h2).1
          have hk2 : n - (k + n) = -k := by abel
          rw [hk2, Pi.neg_apply, intSgn_neg] at hs2
          have hn0 : intSgn (n 0) = 0 := by linarith
          rw [hs1, hn0]; ring
        · obtain ⟨_, hs2⟩ := hzero_outside (k + n) h2
          rw [hs2, hs1]; ring
      · obtain ⟨_, hs1⟩ := hzero_outside (k - n) h1
        by_cases h2 : k + n ∈ S'
        · have hs2 := (hsgn_eq (k + n) h2).1
          have hk2 : n - (k + n) = -k := by abel
          rw [hk2, Pi.neg_apply, intSgn_neg] at hs2
          have hs2' : intSgn (k 0) = -intSgn (n 0) := by linarith
          rw [hs1, hs2']; ring
        · obtain ⟨_, hs2⟩ := hzero_outside (k + n) h2
          rw [hs1, hs2]; ring
    · simp only [hilbertCommutator, sub_apply, ContinuousLinearMap.comp_apply,
        PeriodicSobolev.val_sub, torusSinCoeff_sub_periodic Real.two_pi_pos,
        torusSinCoeff_hilbertOp, PeriodicSobolev.val_zero,
        torusSinCoeff_zero_periodic Real.two_pi_pos]
      rw [hilbertOp_cosMode0, map_smul, PeriodicSobolev.val_smul,
        torusSinCoeff_smul_periodic Real.two_pi_pos,
        (torusCoeff_mulOp0_cosMode _ n k).1, (torusCoeff_mulOp0_sinMode _ n k).2]
      by_cases h1 : k - n ∈ S'
      · have hs1 := (hsgn_eq (k - n) h1).2
        have hk1 : n + (k - n) = k := add_sub_cancel n k
        rw [hk1] at hs1
        by_cases h2 : k + n ∈ S'
        · have hs2 := (hsgn_eq (k + n) h2).1
          have hk2 : n - (k + n) = -k := by abel
          rw [hk2, Pi.neg_apply, intSgn_neg] at hs2
          have hn0 : intSgn (n 0) = 0 := by linarith
          rw [hs1, hn0]; ring
        · obtain ⟨hc2, _⟩ := hzero_outside (k + n) h2
          rw [hc2, hs1]; ring
      · obtain ⟨hc1, _⟩ := hzero_outside (k - n) h1
        by_cases h2 : k + n ∈ S'
        · have hs2 := (hsgn_eq (k + n) h2).1
          have hk2 : n - (k + n) = -k := by abel
          rw [hk2, Pi.neg_apply, intSgn_neg] at hs2
          have hs2' : intSgn (k 0) = -intSgn (n 0) := by linarith
          rw [hc1, hs2']; ring
        · obtain ⟨hc2, _⟩ := hzero_outside (k + n) h2
          rw [hc1, hc2]; ring
  have hsin_zero : hilbertCommutator (PeriodicSobolev.freqTrunc S f) (sinMode 0 n) = 0 := by
    apply PeriodicSobolev.ext
    refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
    · simp only [hilbertCommutator, sub_apply, ContinuousLinearMap.comp_apply,
        PeriodicSobolev.val_sub, torusCosCoeff_sub_periodic Real.two_pi_pos,
        torusCosCoeff_hilbertOp, PeriodicSobolev.val_zero,
        torusCosCoeff_zero_periodic Real.two_pi_pos]
      rw [hilbertOp_sinMode0, map_smul, PeriodicSobolev.val_smul,
        torusCosCoeff_smul_periodic Real.two_pi_pos,
        (torusCoeff_mulOp0_sinMode _ n k).2, (torusCoeff_mulOp0_cosMode _ n k).1]
      by_cases h1 : k - n ∈ S'
      · have hs1 := (hsgn_eq (k - n) h1).2
        have hk1 : n + (k - n) = k := add_sub_cancel n k
        rw [hk1] at hs1
        by_cases h2 : k + n ∈ S'
        · have hs2 := (hsgn_eq (k + n) h2).1
          have hk2 : n - (k + n) = -k := by abel
          rw [hk2, Pi.neg_apply, intSgn_neg] at hs2
          have hn0 : intSgn (n 0) = 0 := by linarith
          rw [hs1, hn0]; ring
        · obtain ⟨hc2, _⟩ := hzero_outside (k + n) h2
          rw [hc2, hs1]; ring
      · obtain ⟨hc1, _⟩ := hzero_outside (k - n) h1
        by_cases h2 : k + n ∈ S'
        · have hs2 := (hsgn_eq (k + n) h2).1
          have hk2 : n - (k + n) = -k := by abel
          rw [hk2, Pi.neg_apply, intSgn_neg] at hs2
          have hs2' : intSgn (k 0) = -intSgn (n 0) := by linarith
          rw [hc1, hs2']; ring
        · obtain ⟨hc2, _⟩ := hzero_outside (k + n) h2
          rw [hc1, hc2]; ring
    · simp only [hilbertCommutator, sub_apply, ContinuousLinearMap.comp_apply,
        PeriodicSobolev.val_sub, torusSinCoeff_sub_periodic Real.two_pi_pos,
        torusSinCoeff_hilbertOp, PeriodicSobolev.val_zero,
        torusSinCoeff_zero_periodic Real.two_pi_pos]
      rw [hilbertOp_sinMode0, map_smul, PeriodicSobolev.val_smul,
        torusSinCoeff_smul_periodic Real.two_pi_pos,
        (torusCoeff_mulOp0_sinMode _ n k).1, (torusCoeff_mulOp0_cosMode _ n k).2]
      by_cases h1 : k - n ∈ S'
      · have hs1 := (hsgn_eq (k - n) h1).2
        have hk1 : n + (k - n) = k := add_sub_cancel n k
        rw [hk1] at hs1
        by_cases h2 : k + n ∈ S'
        · have hs2 := (hsgn_eq (k + n) h2).1
          have hk2 : n - (k + n) = -k := by abel
          rw [hk2, Pi.neg_apply, intSgn_neg] at hs2
          have hn0 : intSgn (n 0) = 0 := by linarith
          rw [hs1, hn0]; ring
        · obtain ⟨_, hs2⟩ := hzero_outside (k + n) h2
          rw [hs2, hs1]; ring
      · obtain ⟨_, hs1⟩ := hzero_outside (k - n) h1
        by_cases h2 : k + n ∈ S'
        · have hs2 := (hsgn_eq (k + n) h2).1
          have hk2 : n - (k + n) = -k := by abel
          rw [hk2, Pi.neg_apply, intSgn_neg] at hs2
          have hs2' : intSgn (k 0) = -intSgn (n 0) := by linarith
          rw [hs1, hs2']; ring
        · obtain ⟨_, hs2⟩ := hzero_outside (k + n) h2
          rw [hs1, hs2]; ring
  exact ⟨hcos_zero, hsin_zero⟩

private lemma freqTrunc_eq_sum_cos_sin (S : Finset (Fin 1 → ℤ)) (u : Hper 0) :
    PeriodicSobolev.freqTrunc S u =
      ∑ k ∈ S ∪ S.image Neg.neg,
        (torusCosCoeff u.val k • cosMode 0 k - torusSinCoeff u.val k • sinMode 0 k) := by
  let S' : Finset (Fin 1 → ℤ) := S ∪ S.image Neg.neg
  have hsymm : ∀ k ∈ S', -k ∈ S' := by
    intro k hk
    rcases Finset.mem_union.1 hk with h1 | h2
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨k, h1, rfl⟩)
    · rcases Finset.mem_image.1 h2 with ⟨a, ha, rfl⟩
      rw [neg_neg]
      exact Finset.mem_union_left _ ha
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun n ↦ ?_) (fun n ↦ ?_)
  · rw [PeriodicSobolev.torusCosCoeff_freqTrunc]
    have hsum_coeff : torusCosCoeff
        (∑ k ∈ S', (torusCosCoeff u.val k • cosMode 0 k -
          torusSinCoeff u.val k • sinMode 0 k)).val n =
        ∑ k ∈ S', (torusCosCoeff u.val k *
          ((if n = k then 1 / 2 else 0) + (if n = -k then 1 / 2 else 0))) := by
      induction S' using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty, PeriodicSobolev.val_zero,
          torusCosCoeff_zero_periodic Real.two_pi_pos]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, PeriodicSobolev.val_add,
          torusCosCoeff_add_periodic Real.two_pi_pos, ih, Finset.sum_insert ha,
          PeriodicSobolev.val_sub, torusCosCoeff_sub_periodic Real.two_pi_pos,
          PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic Real.two_pi_pos,
          PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic Real.two_pi_pos,
          torusCosCoeff_cosMode, torusCosCoeff_sinMode]
        ring
    rw [hsum_coeff]
    by_cases hn : n ∈ S'
    · have hnn : -n ∈ S' := hsymm n hn
      have h1 : ∑ k ∈ S', torusCosCoeff u.val k * (if n = k then (1 / 2 : ℝ) else 0) =
          torusCosCoeff u.val n * (1 / 2) := by
        rw [Finset.sum_eq_single n]
        · simp
        · intro k _ hkn; simp [Ne.symm hkn]
        · intro habs; exact absurd hn habs
      have h2 : ∑ k ∈ S', torusCosCoeff u.val k * (if n = -k then (1 / 2 : ℝ) else 0) =
          torusCosCoeff u.val (-n) * (1 / 2) := by
        rw [Finset.sum_eq_single (-n)]
        · simp
        · intro k _ hkn
          have hne : n ≠ -k := fun h ↦ hkn (by rw [h, neg_neg])
          simp [hne]
        · intro habs; exact absurd hnn habs
      simp only [mul_add, Finset.sum_add_distrib, h1, h2, torusCosCoeff_neg, S', hn, ↓reduceIte]
      ring
    · simp only [S', hn, ↓reduceIte]
      refine (Finset.sum_eq_zero fun k hk ↦ ?_).symm
      have h1 : n ≠ k := fun h ↦ hn (h ▸ hk)
      have h2 : n ≠ -k := fun h ↦ hn (h ▸ hsymm k hk)
      simp [h1, h2]
  · rw [PeriodicSobolev.torusSinCoeff_freqTrunc]
    have hsum_coeff : torusSinCoeff
        (∑ k ∈ S', (torusCosCoeff u.val k • cosMode 0 k -
          torusSinCoeff u.val k • sinMode 0 k)).val n =
        ∑ k ∈ S', (-torusSinCoeff u.val k *
          ((if n = -k then 1 / 2 else 0) - (if n = k then 1 / 2 else 0))) := by
      induction S' using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty, PeriodicSobolev.val_zero,
          torusSinCoeff_zero_periodic Real.two_pi_pos]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, PeriodicSobolev.val_add,
          torusSinCoeff_add_periodic Real.two_pi_pos, ih, Finset.sum_insert ha,
          PeriodicSobolev.val_sub, torusSinCoeff_sub_periodic Real.two_pi_pos,
          PeriodicSobolev.val_smul, torusSinCoeff_smul_periodic Real.two_pi_pos,
          PeriodicSobolev.val_smul, torusSinCoeff_smul_periodic Real.two_pi_pos,
          torusSinCoeff_cosMode, torusSinCoeff_sinMode]
        ring
    rw [hsum_coeff]
    by_cases hn : n ∈ S'
    · have hnn : -n ∈ S' := hsymm n hn
      have h1 : ∑ k ∈ S', (-torusSinCoeff u.val k) * (if n = -k then (1 / 2 : ℝ) else 0) =
          (-torusSinCoeff u.val (-n)) * (1 / 2) := by
        rw [Finset.sum_eq_single (-n)]
        · simp
        · intro k _ hkn
          have hne : n ≠ -k := fun h ↦ hkn (by rw [h, neg_neg])
          simp [hne]
        · intro habs; exact absurd hnn habs
      have h2 : ∑ k ∈ S', (-torusSinCoeff u.val k) * (if n = k then (1 / 2 : ℝ) else 0) =
          (-torusSinCoeff u.val n) * (1 / 2) := by
        rw [Finset.sum_eq_single n]
        · simp
        · intro k _ hkn; simp [Ne.symm hkn]
        · intro habs; exact absurd hn habs
      simp only [mul_sub, Finset.sum_sub_distrib, h1, h2, torusSinCoeff_neg, S', hn, ↓reduceIte]
      ring
    · simp only [S', hn, ↓reduceIte]
      refine (Finset.sum_eq_zero fun k hk ↦ ?_).symm
      have h1 : n ≠ k := fun h ↦ hn (h ▸ hk)
      have h2 : n ≠ -k := fun h ↦ hn (h ▸ hsymm k hk)
      simp [h1, h2]

private lemma isCompactOperator_hilbertCommutator_freqTrunc
    (S : Finset (Fin 1 → ℤ)) (f : Hper 2) :
    IsCompactOperator (hilbertCommutator (PeriodicSobolev.freqTrunc S f)) := by
  classical
  obtain ⟨M, hM⟩ := hilbertCommutator_freqTrunc_annihilates S f
  let B : Finset (Fin 1 → ℤ) :=
    (Finset.Icc (-(M : ℤ)) (M : ℤ)).image (fun z _ ↦ z)
  have hmemB : ∀ k : Fin 1 → ℤ, Int.natAbs (k 0) ≤ M → k ∈ B := by
    intro k hk
    refine Finset.mem_image.2 ⟨k 0, Finset.mem_Icc.2 ?_, ?_⟩
    · constructor <;> omega
    · ext i; fin_cases i; rfl
  set T := hilbertCommutator (PeriodicSobolev.freqTrunc S f)
  have hfactor : ∀ u : Hper 0, T u = T (PeriodicSobolev.freqTrunc B u) := by
    intro u
    have hlim : Tendsto (fun R : Finset (Fin 1 → ℤ) ↦
        T (PeriodicSobolev.freqTrunc R (u - PeriodicSobolev.freqTrunc B u))) atTop
        (𝓝 (T (u - PeriodicSobolev.freqTrunc B u))) :=
      (T.continuous.tendsto _).comp (PeriodicSobolev.tendsto_freqTrunc _)
    have hzero : ∀ R : Finset (Fin 1 → ℤ),
        T (PeriodicSobolev.freqTrunc R (u - PeriodicSobolev.freqTrunc B u)) = 0 := by
      intro R
      rw [freqTrunc_eq_sum_cos_sin, map_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : Int.natAbs (k 0) ≤ M
      · have hkB : k ∈ B ∪ B.image Neg.neg := Finset.mem_union_left _ (hmemB k hk)
        have hcos0 : torusCosCoeff (u - PeriodicSobolev.freqTrunc B u).val k = 0 := by
          rw [PeriodicSobolev.val_sub, torusCosCoeff_sub_periodic Real.two_pi_pos,
            PeriodicSobolev.torusCosCoeff_freqTrunc]
          simp [hkB]
        have hsin0 : torusSinCoeff (u - PeriodicSobolev.freqTrunc B u).val k = 0 := by
          rw [PeriodicSobolev.val_sub, torusSinCoeff_sub_periodic Real.two_pi_pos,
            PeriodicSobolev.torusSinCoeff_freqTrunc]
          simp [hkB]
        rw [hcos0, hsin0, zero_smul, zero_smul, sub_zero, map_zero]
      · have hgt : M < Int.natAbs (k 0) := Nat.lt_of_not_ge hk
        obtain ⟨hc0, hs0⟩ := hM k hgt
        rw [map_sub, map_smul, map_smul, hc0, hs0, smul_zero, smul_zero, sub_zero]
    have hTeq : T (u - PeriodicSobolev.freqTrunc B u) = 0 :=
      tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun R ↦ (hzero R).symm)
    rw [map_sub, sub_eq_zero] at hTeq
    exact hTeq
  let S' : Finset (Fin 1 → ℤ) := B ∪ B.image Neg.neg
  let gens : Finset (Hper 0) :=
    S'.image (fun k ↦ T (cosMode 0 k)) ∪ S'.image (fun k ↦ T (sinMode 0 k))
  have hrange : LinearMap.range T.toLinearMap ≤ Submodule.span ℝ (gens : Set (Hper 0)) := by
    rintro _ ⟨u, rfl⟩
    change T u ∈ Submodule.span ℝ (gens : Set (Hper 0))
    rw [hfactor u, freqTrunc_eq_sum_cos_sin, map_sum]
    refine Submodule.sum_mem _ fun k hk ↦ ?_
    rw [map_sub, map_smul, map_smul]
    refine Submodule.sub_mem _ ?_ ?_
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image.2 ⟨k, hk, rfl⟩))
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image.2 ⟨k, hk, rfl⟩))
  have hfg : (LinearMap.range T.toLinearMap).FG :=
    Submodule.FG.of_le (Submodule.fg_span (Finset.finite_toSet gens)) hrange
  exact LinearMap.HasFiniteRange.isCompactOperator hfg

/-- Compactness of the Calderón commutator $[\mathcal{H}, f]$ on $L^2(\mathbb{T})$. -/
theorem isCompactOperator_hilbertCommutator (f : Hper 2) :
    IsCompactOperator (hilbertCommutator f) := by
  refine isCompactOperator_of_tendsto
    (F := fun S : Finset (Fin 1 → ℤ) ↦ hilbertCommutator (PeriodicSobolev.freqTrunc S f))
    (l := atTop) ?_
    (Eventually.of_forall fun S ↦ isCompactOperator_hilbertCommutator_freqTrunc S f)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim0 : Tendsto (fun S : Finset (Fin 1 → ℤ) ↦
      2 * ‖hilbertOp 0‖ * agmonConstTwoPi * ‖PeriodicSobolev.freqTrunc S f - f‖)
      atTop (𝓝 0) := by
    have h1 := (tendsto_iff_norm_sub_tendsto_zero.1 (PeriodicSobolev.tendsto_freqTrunc f)).const_mul
      (2 * ‖hilbertOp 0‖ * agmonConstTwoPi)
    simpa only [mul_zero] using h1
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun S ↦ ?_) hlim0
  rw [hilbertCommutator_sub]
  exact norm_hilbertCommutator_le _

/-! ### Non-Stagnation, Principal Part, and Fredholm Index Zero of $\mathcal{L}$ -/

/-- Bernoulli non-stagnation condition $2\eta(u) < c^2$ for all $u \in \mathbb{T}$. -/
def NonStagnation (c : ℝ) (η : Hper 3) : Prop :=
  ∀ x : UnitAddTorus (Fin 1), 2 * contRep (PeriodicSobolev.toLower (by omega : 2 ≤ 3) η) x < c ^ 2

/-- Unfolding lemma for `NonStagnation`. -/
@[simp]
theorem nonStagnation_iff (c : ℝ) (η : Hper 3) :
    NonStagnation c η ↔
      ∀ x : UnitAddTorus (Fin 1),
        2 * contRep (PeriodicSobolev.toLower (by omega : 2 ≤ 3) η) x < c ^ 2 :=
  Iff.rfl

/-- Pointwise evaluation of `NonStagnation c η`. -/
theorem nonStagnation_apply {c : ℝ} {η : Hper 3} (hns : NonStagnation c η)
    (x : UnitAddTorus (Fin 1)) :
    2 * contRep (PeriodicSobolev.toLower (by omega : 2 ≤ 3) η) x < c ^ 2 :=
  hns x

private def principalWeight (c : ℝ) (η : Hper 3) : C(UnitAddTorus (Fin 1), ℝ) :=
  ContinuousMap.const (UnitAddTorus (Fin 1)) (c ^ 2) -
    (2 : ℝ) • contRep (PeriodicSobolev.toLower (by omega : 2 ≤ 3) η)

private lemma principalWeight_pos {c : ℝ} {η : Hper 3} (hns : NonStagnation c η)
    (x : UnitAddTorus (Fin 1)) : 0 < principalWeight c η x := by
  simp only [principalWeight, ContinuousMap.sub_apply, ContinuousMap.const_apply,
    ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, sub_pos]
  exact hns x

private def principalPart (c : ℝ) (η : Hper 3) (hns : NonStagnation c η) :
    Hper 1 ≃L[ℝ] Hper 0 :=
  kAddOneCLE.trans (mulContCLE (principalWeight c η) (principalWeight_pos hns))

private def compactRemainder (c : ℝ) (η : Hper 3) : Hper 1 →L[ℝ] Hper 0 :=
  -((mulOp0 (constOne 2 + kOp 2 η + (c ^ 2) • constOne 2 -
      (2 : ℝ) • PeriodicSobolev.toLower (by omega : 2 ≤ 3) η)).comp
    (PeriodicSobolev.toLower (by omega : 0 ≤ 1))) +
  (hilbertOp 0).comp ((mulOp0 (derivOp 2 η)).comp (PeriodicSobolev.toLower (by omega : 0 ≤ 1))) +
  (hilbertCommutator (PeriodicSobolev.toLower (by omega : 2 ≤ 3) η)).comp (derivOp 0)

private lemma principalPart_add_compactRemainder (c : ℝ) (η : Hper 3) (hns : NonStagnation c η) :
    (principalPart c η hns : Hper 1 →L[ℝ] Hper 0) + compactRemainder c η = lOp c η := by
  let η2 : Hper 2 := PeriodicSobolev.toLower (by omega : 2 ≤ 3) η
  have hwt : mulContOp (principalWeight c η) =
      mulOp0 ((c ^ 2) • constOne 2 - (2 : ℝ) • η2) := by
    have hcont : principalWeight c η = contRep ((c ^ 2) • constOne 2 - (2 : ℝ) • η2) := by
      rw [contRep_sub, contRep_smul, contRep_smul, contRep_constOne]
      ext x
      simp [principalWeight, η2]
    rw [hcont, mulContOp_contRep]
  apply ContinuousLinearMap.ext
  intro v
  simp only [add_apply, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearEquiv.coe_coe, principalPart, ContinuousLinearEquiv.trans_apply,
    mulContCLE, kAddOneCLE, kAddOneOp, compactRemainder, hilbertCommutator, sub_apply,
    lOp_apply]
  change mulContOp (principalWeight c η)
      (kOp 0 v + PeriodicSobolev.toLower (by omega : 0 ≤ 1) v) +
    (-(mulOp0 (constOne 2 + kOp 2 η + (c ^ 2) • constOne 2 - (2 : ℝ) • η2)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 1) v)) +
      hilbertOp 0 (mulOp0 (derivOp 2 η) (PeriodicSobolev.toLower (by omega : 0 ≤ 1) v)) +
      (hilbertOp 0 (mulOp0 η2 (derivOp 0 v)) - mulOp0 η2 (hilbertOp 0 (derivOp 0 v)))) =
    (c ^ 2) • kOp 0 v -
      mulOp0 (constOne 2 + kOp 2 η) (PeriodicSobolev.toLower (by omega : 0 ≤ 1) v) -
      mulOp0 η2 (kOp 0 v) - kOp 0 (mulOp1 η v)
  have mulOp0_sub_left : ∀ (f g : Hper 2) (u : Hper 0),
      mulOp0 (f - g) u = mulOp0 f u - mulOp0 g u := fun f g u ↦ by
    rw [sub_eq_add_neg, mulOp0_add_left, ← neg_one_smul ℝ g, mulOp0_smul_left,
      neg_one_smul, ← sub_eq_add_neg]
  rw [hwt, map_add, mulOp0_sub_left, mulOp0_sub_left, mulOp0_sub_left,
    mulOp0_add_left, mulOp0_add_left,
    mulOp0_smul_left, mulOp0_smul_left, mulOp0_smul_left, mulOp0_smul_left,
    mulOp0_constOne_left, mulOp0_constOne_left,
    hilbertOp_derivOp 0 v]
  have hleib : hilbertOp 0 (mulOp0 (derivOp 2 η) (PeriodicSobolev.toLower (by omega : 0 ≤ 1) v)) +
      hilbertOp 0 (mulOp0 η2 (derivOp 0 v)) = -(kOp 0 (mulOp1 η v)) := by
    rw [← map_add, ← derivOp_mulOp1 η v, hilbertOp_derivOp 0 (mulOp1 η v)]
  have hneg_mul : mulOp0 η2 (-kOp 0 v) = -(mulOp0 η2 (kOp 0 v)) := map_neg _ _
  rw [hneg_mul]
  calc
    (c ^ 2) • kOp 0 v - (2 : ℝ) • mulOp0 η2 (kOp 0 v) +
        ((c ^ 2) • PeriodicSobolev.toLower (by omega : 0 ≤ 1) v -
          (2 : ℝ) • mulOp0 η2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) v)) +
        (-(PeriodicSobolev.toLower (by omega : 0 ≤ 1) v +
            mulOp0 (kOp 2 η) (PeriodicSobolev.toLower (by omega : 0 ≤ 1) v) +
            (c ^ 2) • PeriodicSobolev.toLower (by omega : 0 ≤ 1) v -
            (2 : ℝ) • mulOp0 η2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) v)) +
          hilbertOp 0 (mulOp0 (derivOp 2 η) (PeriodicSobolev.toLower (by omega : 0 ≤ 1) v)) +
          (hilbertOp 0 (mulOp0 η2 (derivOp 0 v)) - -(mulOp0 η2 (kOp 0 v))))
      = (c ^ 2) • kOp 0 v -
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) v +
            mulOp0 (kOp 2 η) (PeriodicSobolev.toLower (by omega : 0 ≤ 1) v)) -
          mulOp0 η2 (kOp 0 v) +
          (hilbertOp 0 (mulOp0 (derivOp 2 η) (PeriodicSobolev.toLower (by omega : 0 ≤ 1) v)) +
            hilbertOp 0 (mulOp0 η2 (derivOp 0 v))) := by module
    _ = (c ^ 2) • kOp 0 v -
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) v +
            mulOp0 (kOp 2 η) (PeriodicSobolev.toLower (by omega : 0 ≤ 1) v)) -
          mulOp0 η2 (kOp 0 v) - kOp 0 (mulOp1 η v) := by rw [hleib]; module

private lemma isCompactOperator_compactRemainder (c : ℝ) (η : Hper 3) :
    IsCompactOperator (compactRemainder c η) := by
  have hcomp_emb : IsCompactOperator (PeriodicSobolev.toLower (d := 1) (L := 2 * Real.pi)
      (by omega : 0 ≤ 1)) :=
    PeriodicSobolev.isCompactOperator_toLower zero_lt_one
  have h1 : IsCompactOperator
      (-((mulOp0 (constOne 2 + kOp 2 η + (c ^ 2) • constOne 2 -
        (2 : ℝ) • PeriodicSobolev.toLower (by omega : 2 ≤ 3) η)).comp
        (PeriodicSobolev.toLower (by omega : 0 ≤ 1)))) := by
    change IsCompactOperator (-⇑((mulOp0 (constOne 2 + kOp 2 η + (c ^ 2) • constOne 2 -
      (2 : ℝ) • PeriodicSobolev.toLower (by omega : 2 ≤ 3) η)).comp
      (PeriodicSobolev.toLower (by omega : 0 ≤ 1))))
    exact (hcomp_emb.clm_comp (mulOp0 (constOne 2 + kOp 2 η + (c ^ 2) • constOne 2 -
      (2 : ℝ) • PeriodicSobolev.toLower (by omega : 2 ≤ 3) η))).neg
  have h2a : IsCompactOperator
      ((mulOp0 (derivOp 2 η)).comp (PeriodicSobolev.toLower (by omega : 0 ≤ 1))) :=
    hcomp_emb.clm_comp (mulOp0 (derivOp 2 η))
  have h2 : IsCompactOperator
      ((hilbertOp 0).comp
        ((mulOp0 (derivOp 2 η)).comp (PeriodicSobolev.toLower (by omega : 0 ≤ 1)))) :=
    h2a.clm_comp (hilbertOp 0)
  have h3 : IsCompactOperator
      ((hilbertCommutator (PeriodicSobolev.toLower (by omega : 2 ≤ 3) η)).comp (derivOp 0)) :=
    (isCompactOperator_hilbertCommutator
      (PeriodicSobolev.toLower (by omega : 2 ≤ 3) η)).comp_clm (derivOp 0)
  exact (h1.add h2).add h3

/-- Under `NonStagnation c η`, the linearized Babenko operator `lOp c η` is Fredholm. -/
theorem isFredholm_lOp {c : ℝ} {η : Hper 3} (hns : NonStagnation c η) :
    (lOp c η).IsFredholm := by
  rw [← principalPart_add_compactRemainder c η hns]
  exact (principalPart c η hns).isFredholm.add_of_isCompactOperator
    (isCompactOperator_compactRemainder c η)

/-- Under `NonStagnation c η`, the linearized Babenko operator `lOp c η` has Fredholm index `0`. -/
theorem index_lOp_eq_zero {c : ℝ} {η : Hper 3} (hns : NonStagnation c η) :
    (lOp c η).index = 0 := by
  rw [← principalPart_add_compactRemainder c η hns,
    ContinuousLinearMap.index_add_of_isCompactOperator
      (principalPart c η hns).isFredholm (isCompactOperator_compactRemainder c η)]
  have h0 : ContinuousLinearMap.index ((principalPart c η hns : Hper 1 →L[ℝ] Hper 0)) =
      (Module.finrank ℝ (LinearMap.ker ((principalPart c η hns : Hper 1 →L[ℝ] Hper 0) :
        Hper 1 →ₗ[ℝ] Hper 0)) : ℤ) -
      Module.finrank ℝ (Hper 0 ⧸ LinearMap.range ((principalPart c η hns : Hper 1 →L[ℝ] Hper 0) :
        Hper 1 →ₗ[ℝ] Hper 0)) :=
    ContinuousLinearMap.index_eq_finrank_sub _
  have hker : LinearMap.ker ((principalPart c η hns : Hper 1 →L[ℝ] Hper 0) :
      Hper 1 →ₗ[ℝ] Hper 0) = ⊥ :=
    LinearMap.ker_eq_bot.2 (principalPart c η hns).injective
  have hrange : LinearMap.range ((principalPart c η hns : Hper 1 →L[ℝ] Hper 0) :
      Hper 1 →ₗ[ℝ] Hper 0) = ⊤ :=
    LinearMap.range_eq_top.2 (principalPart c η hns).surjective
  have hsub : Subsingleton (Hper 0 ⧸ (⊤ : Submodule ℝ (Hper 0))) :=
    Submodule.Quotient.subsingleton_iff.mpr rfl
  have htop : Module.finrank ℝ (Hper 0 ⧸ (⊤ : Submodule ℝ (Hper 0))) = 0 :=
    @Module.finrank_zero_of_subsingleton ℝ (Hper 0 ⧸ (⊤ : Submodule ℝ (Hper 0))) _ _ _
      inferInstance hsub
  rw [h0, hker, hrange, finrank_bot, htop]
  simp

/-! ### Fredholm Alternative and Bounded Orthogonal Pseudoinverse $\mathcal{L}^{-1}_0$ -/

/-- Assumption 2: $\mathrm{Ker}(\mathcal{L}) = \mathrm{span}(\eta')$, i.e.,
every element of $\mathrm{Ker}(\mathcal{L})$ is a scalar multiple of $\eta'$. -/
def IsSimpleTranslationalKernel (c : ℝ) (η : Hper 3) : Prop :=
  ∀ v : Hper 1, lOp c η v = 0 →
    ∃ a : ℝ, v = a • PeriodicSobolev.toLower (Nat.le_succ 1) (derivOp 2 η)

@[simp] theorem isSimpleTranslationalKernel_iff (c : ℝ) (η : Hper 3) :
    IsSimpleTranslationalKernel c η ↔
      ∀ v : Hper 1, lOp c η v = 0 →
        ∃ a : ℝ, v = a • PeriodicSobolev.toLower (Nat.le_succ 1) (derivOp 2 η) :=
  Iff.rfl

private lemma inner0_eq_zero_iff_inner_eq_zero (f g : Hper 0) :
    inner0 f g = 0 ↔ ⟪f, g⟫_ℝ = 0 := by
  rw [inner0_def, mul_eq_zero]
  simp

private lemma toLower_derivOp_ne_zero {η : Hper 3} (hd : derivOp 2 η ≠ 0) :
    PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η) ≠ 0 := fun h ↦
  hd (PeriodicSobolev.toLower_injective (Nat.zero_le 2) (h.trans (map_zero _).symm))

private lemma toLower1_derivOp_ne_zero {η : Hper 3} (hd : derivOp 2 η ≠ 0) :
    PeriodicSobolev.toLower (Nat.le_succ 1) (derivOp 2 η) ≠ 0 := fun h ↦
  hd (PeriodicSobolev.toLower_injective (Nat.le_succ 1) (h.trans (map_zero _).symm))

/-- Fredholm solvability alternative for $\mathcal{L}$: under
`IsBabenkoSolution c η`, `NonStagnation c η`, `derivOp 2 η ≠ 0`, and
`IsSimpleTranslationalKernel c η`, the inhomogeneous equation `lOp c η v = g` has a solution
`v : Hper 1` if and only if `inner0 (toLower (Nat.zero_le 2) (derivOp 2 η)) g = 0`. -/
theorem exists_lOp_eq_iff {c : ℝ} {η : Hper 3}
    (hη : IsBabenkoSolution c η) (hns : NonStagnation c η)
    (hd : derivOp 2 η ≠ 0) (hker : IsSimpleTranslationalKernel c η) (g : Hper 0) :
    (∃ v : Hper 1, lOp c η v = g) ↔
      inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η)) g = 0 := by
  let dη0 : Hper 0 := PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η)
  let dη1 : Hper 1 := PeriodicSobolev.toLower (Nat.le_succ 1) (derivOp 2 η)
  have hd0 : dη0 ≠ 0 := toLower_derivOp_ne_zero hd
  have hd1 : dη1 ≠ 0 := toLower1_derivOp_ne_zero hd
  have hlow_d : PeriodicSobolev.toLower (Nat.zero_le 1) dη1 = dη0 :=
    PeriodicSobolev.ext (by simp [dη0, dη1])
  let K : Submodule ℝ (Hper 0) := LinearMap.range ((lOp c η : Hper 1 →L[ℝ] Hper 0) :
    Hper 1 →ₗ[ℝ] Hper 0)
  have hFred := isFredholm_lOp hns
  have hK_closed : IsClosed (K : Set (Hper 0)) := hFred.closedComplemented_range.isClosed
  have : CompleteSpace K := hK_closed.completeSpace_coe
  let S₁ : Submodule ℝ (Hper 0) := Submodule.span ℝ ({dη0} : Set (Hper 0))
  have hle : S₁ ≤ Kᗮ := by
    rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_orthogonal]
    rintro _ ⟨v, rfl⟩
    rw [← inner0_eq_zero_iff_inner_eq_zero, inner0_comm, ← hlow_d]
    change inner0 (PeriodicSobolev.toLower (Nat.zero_le 1) dη1) (lOp c η v) = 0
    rw [← inner0_lOp_symm, lOp_derivOp c η hη, inner0_def, inner_zero_left, mul_zero]
  have hker_eq : LinearMap.ker ((lOp c η : Hper 1 →L[ℝ] Hper 0) : Hper 1 →ₗ[ℝ] Hper 0) =
      Submodule.span ℝ ({dη1} : Set (Hper 1)) := by
    ext v
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_span_singleton]
    exact ⟨fun hv ↦ by obtain ⟨a, rfl⟩ := hker v hv; exact ⟨a, rfl⟩,
      fun ⟨a, ha⟩ ↦ by rw [← ha, map_smul]; dsimp only [dη1]; rw [lOp_derivOp c η hη, smul_zero]⟩
  have hfin_ker : Module.finrank ℝ
      (LinearMap.ker ((lOp c η : Hper 1 →L[ℝ] Hper 0) : Hper 1 →ₗ[ℝ] Hper 0)) = 1 := by
    rw [hker_eq, finrank_span_singleton hd1]
  have hidx := index_lOp_eq_zero hns
  rw [ContinuousLinearMap.index_eq_finrank_sub, hfin_ker] at hidx
  change (1 : ℤ) - (Module.finrank ℝ (Hper 0 ⧸ K) : ℤ) = 0 at hidx
  have hfin_coker : Module.finrank ℝ (Hper 0 ⧸ K) = 1 := by omega
  have hfin_orth : Module.finrank ℝ Kᗮ = 1 := by
    rw [← K.quotientEquivOrthogonal.toLinearEquiv.finrank_eq, hfin_coker]
  have : FiniteDimensional ℝ Kᗮ := Module.finite_of_finrank_eq_succ hfin_orth
  have hfin_S₁ : Module.finrank ℝ S₁ = 1 := finrank_span_singleton hd0
  have hS₁_eq : S₁ = Kᗮ := Submodule.eq_of_le_of_finrank_eq hle (hfin_S₁.trans hfin_orth.symm)
  have hK_eq : K = S₁ᗮ := by
    rw [← K.orthogonal_orthogonal, ← hS₁_eq]
  constructor
  · rintro ⟨v, rfl⟩
    change inner0 dη0 (lOp c η v) = 0
    rw [← hlow_d, ← inner0_lOp_symm, lOp_derivOp c η hη, inner0_def, inner_zero_left, mul_zero]
  · intro hg
    have hgK : g ∈ K := by
      rw [hK_eq, Submodule.mem_orthogonal]
      intro u hu
      rcases Submodule.mem_span_singleton.1 hu with ⟨a, rfl⟩
      rw [inner_smul_left, RCLike.conj_to_real, (inner0_eq_zero_iff_inner_eq_zero dη0 g).1 hg,
        mul_zero]
    exact hgK

private def orthDerivFunctional (η : Hper 3) : Hper 1 →L[ℝ] ℝ :=
  (innerSL ℝ (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))).comp
    (PeriodicSobolev.toLower (by omega : 0 ≤ 1))

private def orthDerivSubmodule (η : Hper 3) : Submodule ℝ (Hper 1) :=
  LinearMap.ker (orthDerivFunctional η : Hper 1 →ₗ[ℝ] ℝ)

private lemma isClosed_orthDerivSubmodule (η : Hper 3) :
    IsClosed (orthDerivSubmodule η : Set (Hper 1)) :=
  isClosed_eq (orthDerivFunctional η).continuous continuous_const

private instance instCompleteSpaceOrthDerivSubmodule (η : Hper 3) :
    CompleteSpace (orthDerivSubmodule η) :=
  (isClosed_orthDerivSubmodule η).completeSpace_coe

private lemma mem_orthDerivSubmodule_iff (η : Hper 3) (v : Hper 1) :
    v ∈ orthDerivSubmodule η ↔
      inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))
        (PeriodicSobolev.toLower (by omega : 0 ≤ 1) v) = 0 := by
  rw [inner0_eq_zero_iff_inner_eq_zero]
  rfl

private def borderedLOp (c : ℝ) (η : Hper 3) :
    (ℝ × orthDerivSubmodule η) →L[ℝ] Hper 0 :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight
      (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))).coprod
    ((lOp c η).comp (orthDerivSubmodule η).subtypeL)

private lemma borderedLOp_apply (c : ℝ) (η : Hper 3) (a : ℝ) (v : orthDerivSubmodule η) :
    borderedLOp c η (a, v) =
      a • PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η) + lOp c η v.1 := rfl

private def borderedLCLE {c : ℝ} {η : Hper 3}
    (hη : IsBabenkoSolution c η) (hns : NonStagnation c η)
    (hd : derivOp 2 η ≠ 0) (hker : IsSimpleTranslationalKernel c η) :
    (ℝ × orthDerivSubmodule η) ≃L[ℝ] Hper 0 :=
  ContinuousLinearEquiv.ofBijective (borderedLOp c η)
    (by
      rw [LinearMap.ker_eq_bot]
      rintro ⟨a₁, v₁⟩ ⟨a₂, v₂⟩ heq
      have hdiff : borderedLOp c η (a₁ - a₂, v₁ - v₂) = 0 := by
        have h1 : (a₁ - a₂, v₁ - v₂) = (a₁, v₁) - (a₂, v₂) := rfl
        change (borderedLOp c η) (a₁ - a₂, v₁ - v₂) = 0
        rw [h1, map_sub]
        exact sub_eq_zero.2 heq
      set a := a₁ - a₂
      set v := v₁ - v₂
      have hv_orth : inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) v.1) = 0 :=
        (mem_orthDerivSubmodule_iff η v.1).1 v.2
      have hlin : a • PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η) + lOp c η v.1 = 0 := by
        simpa only [borderedLOp_apply] using hdiff
      have hd0 : PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η) ≠ 0 :=
        toLower_derivOp_ne_zero hd
      have hinner_d : inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))
          (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η)) ≠ 0 := by
        rw [inner0_def, real_inner_self_eq_norm_sq]
        positivity
      have ha0 : a = 0 := by
        have h0 := congrArg (inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))) hlin
        have hlow_d : PeriodicSobolev.toLower (Nat.zero_le 1)
            (PeriodicSobolev.toLower (Nat.le_succ 1) (derivOp 2 η)) =
            PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η) :=
          PeriodicSobolev.ext (by simp)
        have hzero_term : inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))
            (lOp c η v.1) = 0 := by
          rw [← hlow_d, ← inner0_lOp_symm, lOp_derivOp c η hη, inner0_def, inner_zero_left,
            mul_zero]
        have h0r : inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η)) 0 = 0 := by
          rw [inner0_def, inner_zero_right, mul_zero]
        rw [inner0_add_right, inner0_smul_right, hzero_term, add_zero, h0r] at h0
        exact (mul_eq_zero.1 h0).resolve_right hinner_d
      have hv_ker : lOp c η v.1 = 0 := by
        rw [ha0, zero_smul, zero_add] at hlin
        exact hlin
      obtain ⟨b, hb⟩ := hker v.1 hv_ker
      have hb0 : b = 0 := by
        have hlow_d : PeriodicSobolev.toLower (Nat.zero_le 1)
            (PeriodicSobolev.toLower (Nat.le_succ 1) (derivOp 2 η)) =
            PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η) :=
          PeriodicSobolev.ext (by simp)
        rw [hb, map_smul, hlow_d, inner0_smul_right] at hv_orth
        exact (mul_eq_zero.1 hv_orth).resolve_right hinner_d
      have hv1 : v.1 = 0 := by rw [hb, hb0, zero_smul]
      exact Prod.ext (sub_eq_zero.1 ha0) (Subtype.ext (sub_eq_zero.1 hv1)))
    (by
      rw [LinearMap.range_eq_top]
      intro g
      let dη0 : Hper 0 := PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η)
      let dη1 : Hper 1 := PeriodicSobolev.toLower (Nat.le_succ 1) (derivOp 2 η)
      have hlow_d : PeriodicSobolev.toLower (Nat.zero_le 1) dη1 = dη0 :=
        PeriodicSobolev.ext (by simp [dη0, dη1])
      have hinner_d : inner0 dη0 dη0 ≠ 0 := by
        have hd0 : dη0 ≠ 0 := toLower_derivOp_ne_zero hd
        rw [inner0_def, real_inner_self_eq_norm_sq]
        positivity
      let a : ℝ := inner0 dη0 g / inner0 dη0 dη0
      have hg_orth : inner0 dη0 (g - a • dη0) = 0 := by
        rw [inner0_sub_right, inner0_smul_right]
        dsimp only [a]
        rw [div_mul_cancel₀ _ hinner_d, sub_self]
      obtain ⟨u, hu⟩ := (exists_lOp_eq_iff hη hns hd hker (g - a • dη0)).2 hg_orth
      let b : ℝ := inner0 dη0 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) u) / inner0 dη0 dη0
      let v : Hper 1 := u - b • dη1
      have hv_mem : v ∈ orthDerivSubmodule η := by
        rw [mem_orthDerivSubmodule_iff]
        dsimp only [v, dη0]
        rw [map_sub, map_smul, hlow_d, inner0_sub_right, inner0_smul_right]
        dsimp only [b]
        rw [div_mul_cancel₀ _ hinner_d, sub_self]
      refine ⟨(a, ⟨v, hv_mem⟩), ?_⟩
      change borderedLOp c η (a, ⟨v, hv_mem⟩) = g
      rw [borderedLOp_apply]
      dsimp only [v, dη1, dη0]
      rw [map_sub, map_smul, lOp_derivOp c η hη, smul_zero, sub_zero, hu, add_sub_cancel])

/-- Bounded orthogonal pseudoinverse $\mathcal{L}^{-1}_0 : L^2(\mathbb{T}) \toL[\mathbb{R}]
H^1_{\mathrm{per}}(\mathbb{T})$ of $\mathcal{L}$ orthogonal to $\eta'$. -/
def lInv0 {c : ℝ} {η : Hper 3}
    (hη : IsBabenkoSolution c η) (hns : NonStagnation c η)
    (hd : derivOp 2 η ≠ 0) (hker : IsSimpleTranslationalKernel c η) :
    Hper 0 →L[ℝ] Hper 1 :=
  (orthDerivSubmodule η).subtypeL.comp
    ((ContinuousLinearMap.snd ℝ ℝ (orthDerivSubmodule η)).comp
      (borderedLCLE hη hns hd hker).symm.toContinuousLinearMap)

/-- Orthogonality of `lInv0`: `inner0 η' (lInv0 ... g) = 0` for all `g : Hper 0`. -/
@[simp]
theorem inner0_derivOp_lInv0 {c : ℝ} {η : Hper 3}
    (hη : IsBabenkoSolution c η) (hns : NonStagnation c η)
    (hd : derivOp 2 η ≠ 0) (hker : IsSimpleTranslationalKernel c η) (g : Hper 0) :
    inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))
      (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (lInv0 hη hns hd hker g)) = 0 :=
  (mem_orthDerivSubmodule_iff η _).1
    ((ContinuousLinearMap.snd ℝ ℝ (orthDerivSubmodule η))
      ((borderedLCLE hη hns hd hker).symm g)).2

/-- Right inverse property `lOp c η (lInv0 ... g) = g` whenever `inner0 η' g = 0`. -/
theorem lOp_lInv0 {c : ℝ} {η : Hper 3}
    (hη : IsBabenkoSolution c η) (hns : NonStagnation c η)
    (hd : derivOp 2 η ≠ 0) (hker : IsSimpleTranslationalKernel c η) {g : Hper 0}
    (hg : inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η)) g = 0) :
    lOp c η (lInv0 hη hns hd hker g) = g := by
  have happ : borderedLOp c η ((borderedLCLE hη hns hd hker).symm g) = g :=
    (borderedLCLE hη hns hd hker).apply_symm_apply g
  let p := (borderedLCLE hη hns hd hker).symm g
  have hlin : p.1 • PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η) + lOp c η p.2.1 = g := by
    rw [← borderedLOp_apply]
    exact happ
  have hinner_d : inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))
      (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η)) ≠ 0 := by
    have hd0 : PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η) ≠ 0 :=
      toLower_derivOp_ne_zero hd
    rw [inner0_def, real_inner_self_eq_norm_sq]
    positivity
  have hp1 : p.1 = 0 := by
    have h0 := congrArg (inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))) hlin
    have hlow_d : PeriodicSobolev.toLower (Nat.zero_le 1)
        (PeriodicSobolev.toLower (Nat.le_succ 1) (derivOp 2 η)) =
        PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η) :=
      PeriodicSobolev.ext (by simp)
    have hzero_term : inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))
        (lOp c η p.2.1) = 0 := by
      rw [← hlow_d, ← inner0_lOp_symm, lOp_derivOp c η hη, inner0_def, inner_zero_left,
        mul_zero]
    rw [inner0_add_right, inner0_smul_right, hzero_term, add_zero, hg] at h0
    exact (mul_eq_zero.1 h0).resolve_right hinner_d
  change lOp c η p.2.1 = g
  rw [hp1, zero_smul, zero_add] at hlin
  exact hlin

/-- Left inverse property `lInv0 ... (lOp c η v) = v` whenever `inner0 η' v = 0`. -/
theorem lInv0_lOp {c : ℝ} {η : Hper 3}
    (hη : IsBabenkoSolution c η) (hns : NonStagnation c η)
    (hd : derivOp 2 η ≠ 0) (hker : IsSimpleTranslationalKernel c η) {v : Hper 1}
    (hv : inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))
      (PeriodicSobolev.toLower (by omega : 0 ≤ 1) v) = 0) :
    lInv0 hη hns hd hker (lOp c η v) = v := by
  have hv_mem : v ∈ orthDerivSubmodule η := (mem_orthDerivSubmodule_iff η v).2 hv
  have hb : borderedLOp c η (0, ⟨v, hv_mem⟩) = lOp c η v := by
    rw [borderedLOp_apply, zero_smul, zero_add]
  have hsymm : (borderedLCLE hη hns hd hker).symm (borderedLOp c η (0, ⟨v, hv_mem⟩)) =
      (0, ⟨v, hv_mem⟩) :=
    (borderedLCLE hη hns hd hker).symm_apply_apply (0, ⟨v, hv_mem⟩)
  rw [hb] at hsymm
  change ((borderedLCLE hη hns hd hker).symm (lOp c η v)).2.1 = v
  rw [hsymm]

/-- Annihilation of $\eta'$ by the orthogonal pseudoinverse `lInv0`. -/
@[simp]
theorem lInv0_derivOp {c : ℝ} {η : Hper 3}
    (hη : IsBabenkoSolution c η) (hns : NonStagnation c η)
    (hd : derivOp 2 η ≠ 0) (hker : IsSimpleTranslationalKernel c η) :
    lInv0 hη hns hd hker (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η)) = 0 := by
  have hb : borderedLOp c η (1, 0) = PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η) := by
    rw [borderedLOp_apply, one_smul]
    change PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η) + lOp c η 0 = _
    rw [map_zero, add_zero]
  have hsymm : (borderedLCLE hη hns hd hker).symm (borderedLOp c η (1, 0)) = (1, 0) :=
    (borderedLCLE hη hns hd hker).symm_apply_apply (1, 0)
  rw [hb] at hsymm
  change ((borderedLCLE hη hns hd hker).symm
    (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))).2.1 = 0
  rw [hsymm]
  rfl

end Papers.arxiv_2503_15713
