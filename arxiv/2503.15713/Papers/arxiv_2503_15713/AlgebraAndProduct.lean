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

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Embeddings
public import Papers.arxiv_2503_15713.FourierOperators

import Mathlib.Analysis.Fourier.AddCircleMulti
import TauCeti.Analysis.Fourier.Kronecker

/-!
# Pointwise Multiplication, Product Rule, Integration by Parts, and Parity Products on $\mathbb{T}$

This module develops the Sobolev product algebra needed for Babenko's nonlinear equation and its
linearization on $H^m_{\mathrm{per}}(\mathbb{T})$:
* continuous representative `contRep` of any $f \in H^2_{\mathrm{per}}(\mathbb{T})$ via Agmon's
  $H^2_{\mathrm{per}}(\mathbb{T}) \hookrightarrow C^0(\mathbb{T}) \cap L^\infty(\mathbb{T})$
  embedding (`UnitAddTorus.PeriodicSobolev.exists_continuous_rep_and_eLpNorm_bounds_of_two`),
* bounded multiplication operator `mulOp0 (f : Hper 2) : Hper 0 →L[ℝ] Hper 0` on $L^2(\mathbb{T})$
  with symmetry `inner0_mulOp0_left`,
* bounded multiplication operator `mulOp1 (f : Hper 3) : Hper 1 →L[ℝ] Hper 1` on
  $H^1_{\mathrm{per}}(\mathbb{T})$ satisfying the Leibniz product rule
  `derivOp_mulOp1`: $\partial_u (f v) = (\partial_u f) v + f (\partial_u v)$,
* periodic integration by parts `inner0_derivOp_left`:
  $\langle \partial_u f, g \rangle = -\langle f, \partial_u g \rangle$,
* parity multiplication rules (`even * even = even`, `even * odd = odd`, `odd * odd = even`).

## Main declarations

* `Papers.arxiv_2503_15713.contRep`, `Papers.arxiv_2503_15713.contRep_ae_eq`,
  `Papers.arxiv_2503_15713.norm_contRep_le`: continuous representative of $H^2_{\mathrm{per}}$
  functions and uniform sup-norm bound.
* `Papers.arxiv_2503_15713.mulOp0`, `Papers.arxiv_2503_15713.inner0_mulOp0_left`,
  `Papers.arxiv_2503_15713.mulOp0_constOne_left`,
  `Papers.arxiv_2503_15713.mulOp0_constOne_right`: bounded $L^2$ multiplication by
  $H^2_{\mathrm{per}}$ functions.
* `Papers.arxiv_2503_15713.mulOp1`, `Papers.arxiv_2503_15713.derivOp_mulOp1`,
  `Papers.arxiv_2503_15713.inner0_derivOp_left`: bounded $H^1$ multiplication by
  $H^3_{\mathrm{per}}$ functions, Leibniz rule, and integration by parts.
* `Papers.arxiv_2503_15713.IsEvenPeriodic.mulOp0_even`,
  `Papers.arxiv_2503_15713.IsEvenPeriodic.mulOp0_odd`,
  `Papers.arxiv_2503_15713.IsOddPeriodic.mulOp0_odd`: Fourier parity laws for products.

## Source correspondence

* `main.tex`:
  * Integration by parts on $\mathbb{T}$, self-adjointness of multiplication operators, Leibniz
    differentiation of Babenko's equation (\ref{trav-Bab-eq}) to obtain $\mathcal{L}\eta' = 0$ and
    $\mathcal{L}\partial_c\eta + 2c K\eta = 0$, and parity preservation of $\mathcal{M},
    \mathcal{M}^*, \mathcal{L}$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology UnitAddTorus
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2503_15713

/-- Uniform Agmon embedding constant for $H^2_{\mathrm{per}}(\mathbb{T}) \hookrightarrow
C^0(\mathbb{T})$ on $[0, 2\pi]$. -/
def agmonConstTwoPi : ℝ :=
  Classical.choose
    (PeriodicSobolev.exists_continuous_rep_and_eLpNorm_bounds_of_two (d := 1) (by norm_num)
      (2 * Real.pi))

/-- Positivity of `agmonConstTwoPi`. -/
theorem agmonConstTwoPi_pos : 0 < agmonConstTwoPi :=
  (Classical.choose_spec
    (PeriodicSobolev.exists_continuous_rep_and_eLpNorm_bounds_of_two (d := 1) (by norm_num)
      (2 * Real.pi))).1

/-- Continuous representative `contRep f : C(UnitAddTorus (Fin 1), ℝ)` of `f : Hper 2`. -/
def contRep (f : Hper 2) : C(UnitAddTorus (Fin 1), ℝ) :=
  Classical.choose
    ((Classical.choose_spec
      (PeriodicSobolev.exists_continuous_rep_and_eLpNorm_bounds_of_two (d := 1) (by norm_num)
        (2 * Real.pi))).2 f)

/-- `contRep f` agrees almost everywhere with `f.val` under `periodicBoxMeasure 1 (2 * Real.pi)`. -/
theorem contRep_ae_eq (f : Hper 2) :
    (f.val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[periodicBoxMeasure 1 (2 * Real.pi)] contRep f :=
  (Classical.choose_spec
    ((Classical.choose_spec
      (PeriodicSobolev.exists_continuous_rep_and_eLpNorm_bounds_of_two (d := 1) (by norm_num)
        (2 * Real.pi))).2 f)).1

/-- `contRep f` agrees almost everywhere with `f.val` under `volume`. -/
theorem contRep_ae_eq_vol (f : Hper 2) :
    (f.val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume] contRep f :=
  (ae_periodicBoxMeasure_iff Real.two_pi_pos).1 (contRep_ae_eq f)

/-- Pointwise uniform bound `|contRep f x| ≤ agmonConstTwoPi * ‖f‖`. -/
theorem abs_contRep_le (f : Hper 2) (x : UnitAddTorus (Fin 1)) :
    |contRep f x| ≤ agmonConstTwoPi * ‖f‖ :=
  (Classical.choose_spec
    ((Classical.choose_spec
      (PeriodicSobolev.exists_continuous_rep_and_eLpNorm_bounds_of_two (d := 1) (by norm_num)
        (2 * Real.pi))).2 f)).2.1 x

/-- Sup-norm bound `‖contRep f‖ ≤ agmonConstTwoPi * ‖f‖`. -/
theorem norm_contRep_le (f : Hper 2) : ‖contRep f‖ ≤ agmonConstTwoPi * ‖f‖ := by
  rw [ContinuousMap.norm_le _ (mul_nonneg agmonConstTwoPi_pos.le (norm_nonneg f))]
  intro x
  rw [Real.norm_eq_abs]
  exact abs_contRep_le f x

/-- Uniqueness of continuous representatives: if `g : C(UnitAddTorus (Fin 1), ℝ)` agrees a.e.
with `f.val` under `volume`, then `g = contRep f`. -/
theorem contRep_eq_of_ae_eq_vol {f : Hper 2} {g : C(UnitAddTorus (Fin 1), ℝ)}
    (h : (f.val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume] g) : g = contRep f := by
  ext x
  have hae : (g : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume] contRep f :=
    h.symm.trans (contRep_ae_eq_vol f)
  exact congrFun ((Continuous.ae_eq_iff_eq volume g.continuous (contRep f).continuous).1 hae) x

/-- `contRep 0 = 0`. -/
@[simp]
theorem contRep_zero : contRep (0 : Hper 2) = 0 := by
  refine (contRep_eq_of_ae_eq_vol ?_).symm
  filter_upwards [(ae_periodicBoxMeasure_iff Real.two_pi_pos).1 (Lp.coeFn_zero ℝ 2
    (periodicBoxMeasure 1 (2 * Real.pi)))] with x hx
  rw [PeriodicSobolev.val_zero, hx, Pi.zero_apply, ContinuousMap.coe_zero, Pi.zero_apply]

/-- `contRep (f + g) = contRep f + contRep g`. -/
@[simp]
theorem contRep_add (f g : Hper 2) : contRep (f + g) = contRep f + contRep g := by
  refine (contRep_eq_of_ae_eq_vol ?_).symm
  filter_upwards [(ae_periodicBoxMeasure_iff Real.two_pi_pos).1 (Lp.coeFn_add f.val g.val),
    contRep_ae_eq_vol f, contRep_ae_eq_vol g] with x hadd hf hg
  rw [PeriodicSobolev.val_add, hadd, Pi.add_apply, hf, hg, ContinuousMap.coe_add, Pi.add_apply]

/-- `contRep (r • f) = r • contRep f`. -/
@[simp]
theorem contRep_smul (r : ℝ) (f : Hper 2) : contRep (r • f) = r • contRep f := by
  refine (contRep_eq_of_ae_eq_vol ?_).symm
  filter_upwards [(ae_periodicBoxMeasure_iff Real.two_pi_pos).1 (Lp.coeFn_smul r f.val),
    contRep_ae_eq_vol f] with x hsmul hf
  rw [PeriodicSobolev.val_smul, hsmul, Pi.smul_apply, hf, ContinuousMap.coe_smul, Pi.smul_apply]

/-- `contRep (-f) = -contRep f`. -/
@[simp]
theorem contRep_neg (f : Hper 2) : contRep (-f) = -contRep f := by
  simpa only [neg_one_smul] using contRep_smul (-1) f

/-- `contRep (f - g) = contRep f - contRep g`. -/
@[simp]
theorem contRep_sub (f g : Hper 2) : contRep (f - g) = contRep f - contRep g := by
  rw [sub_eq_add_neg, contRep_add, contRep_neg, sub_eq_add_neg]

/-- `contRep (constOne 2) = 1`. -/
@[simp]
theorem contRep_constOne : contRep (constOne 2) = 1 := by
  refine (contRep_eq_of_ae_eq_vol ?_).symm
  have h1 : MemLp (fun _ : UnitAddTorus (Fin 1) ↦ (1 : ℝ)) 2
      (periodicBoxMeasure 1 (2 * Real.pi)) :=
    memLp_const (1 : ℝ)
  have heq : (constOne 2).val = h1.toLp (fun _ ↦ (1 : ℝ)) := by
    refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [torusCosCoeff_constOne,
        torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff Real.two_pi_pos).1 h1.coeFn_toLp)]
      exact (torusCosCoeff_const (1 : ℝ) k).symm
    · rw [torusSinCoeff_constOne,
        torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff Real.two_pi_pos).1 h1.coeFn_toLp)]
      exact (torusSinCoeff_const (1 : ℝ) k).symm
  rw [heq]
  exact (ae_periodicBoxMeasure_iff Real.two_pi_pos).1 h1.coeFn_toLp

/-- `MemLp` for pointwise multiplication of `u : Hper 0` by `contRep f`. -/
theorem memLp_contRep_mul (f : Hper 2) (u : Hper 0) :
    MemLp (fun x : UnitAddTorus (Fin 1) ↦ contRep f x * (u.val : UnitAddTorus (Fin 1) → ℝ) x) 2
      (periodicBoxMeasure 1 (2 * Real.pi)) := by
  have hu : MemLp (u.val : UnitAddTorus (Fin 1) → ℝ) 2 (periodicBoxMeasure 1 (2 * Real.pi)) :=
    Lp.memLp u.val
  have haes : AEStronglyMeasurable
      (fun x : UnitAddTorus (Fin 1) ↦ contRep f x * (u.val : UnitAddTorus (Fin 1) → ℝ) x)
      (periodicBoxMeasure 1 (2 * Real.pi)) :=
    (contRep f).continuous.aestronglyMeasurable.mul hu.aestronglyMeasurable
  have hC : 0 ≤ agmonConstTwoPi * ‖f‖ := mul_nonneg agmonConstTwoPi_pos.le (norm_nonneg f)
  refine (hu.const_smul (agmonConstTwoPi * ‖f‖)).mono haes (Eventually.of_forall fun x ↦ ?_)
  rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg hC]
  exact mul_le_mul_of_nonneg_right (abs_contRep_le f x) (abs_nonneg _)

/-- Underlying function of `mulOp0 f`. -/
def mulOp0Fun (f : Hper 2) (u : Hper 0) : Hper 0 :=
  ⟨(memLp_contRep_mul f u).toLp
    (fun x ↦ contRep f x * (u.val : UnitAddTorus (Fin 1) → ℝ) x),
  by
    rw [memPeriodicSobolev_iff]
    have hts := hasSum_norm_sq_periodicBoxMeasure Real.two_pi_pos
      ((memLp_contRep_mul f u).toLp
        (fun x ↦ contRep f x * (u.val : UnitAddTorus (Fin 1) → ℝ) x))
    have hpi : (2 * Real.pi) ^ (1 : ℕ) ≠ 0 := by positivity
    refine (hts.summable.mul_left ((2 * Real.pi) ^ (1 : ℕ))⁻¹).congr fun k ↦ ?_
    simp only [pow_zero, one_mul]
    field_simp [hpi]⟩

/-- Almost-everywhere evaluation of `(mulOp0Fun f u).val`. -/
theorem coeFn_mulOp0Fun (f : Hper 2) (u : Hper 0) :
    ((mulOp0Fun f u).val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume]
      fun x ↦ contRep f x * (u.val : UnitAddTorus (Fin 1) → ℝ) x :=
  (ae_periodicBoxMeasure_iff Real.two_pi_pos).1 (memLp_contRep_mul f u).coeFn_toLp

/-- Pointwise multiplication operator `mulOp0 (f : Hper 2) : Hper 0 →L[ℝ] Hper 0` on
$L^2(\mathbb{T})$. -/
def mulOp0 (f : Hper 2) : Hper 0 →L[ℝ] Hper 0 :=
  LinearMap.mkContinuous
    { toFun := mulOp0Fun f
      map_add' := fun u v ↦ by
        apply PeriodicSobolev.ext
        apply Lp.ext
        refine (ae_periodicBoxMeasure_iff Real.two_pi_pos).2 ?_
        filter_upwards [coeFn_mulOp0Fun f (u + v),
          (ae_periodicBoxMeasure_iff Real.two_pi_pos).1
            (Lp.coeFn_add (mulOp0Fun f u).val (mulOp0Fun f v).val),
          coeFn_mulOp0Fun f u, coeFn_mulOp0Fun f v,
          (ae_periodicBoxMeasure_iff Real.two_pi_pos).1 (Lp.coeFn_add u.val v.val)] with
          x h1 h2 h3 h4 h5
        rw [PeriodicSobolev.val_add (mulOp0Fun f u), h2, Pi.add_apply, h1, h3, h4,
          PeriodicSobolev.val_add u v, h5, Pi.add_apply, mul_add]
      map_smul' := fun r u ↦ by
        apply PeriodicSobolev.ext
        apply Lp.ext
        refine (ae_periodicBoxMeasure_iff Real.two_pi_pos).2 ?_
        filter_upwards [coeFn_mulOp0Fun f (r • u),
          (ae_periodicBoxMeasure_iff Real.two_pi_pos).1
            (Lp.coeFn_smul r (mulOp0Fun f u).val),
          coeFn_mulOp0Fun f u,
          (ae_periodicBoxMeasure_iff Real.two_pi_pos).1 (Lp.coeFn_smul r u.val)] with
          x h1 h2 h3 h4
        rw [RingHom.id_apply, PeriodicSobolev.val_smul r (mulOp0Fun f u), h2, Pi.smul_apply,
          smul_eq_mul, h1, h3, PeriodicSobolev.val_smul r u, h4, Pi.smul_apply, smul_eq_mul]
        ring }
    (agmonConstTwoPi * ‖f‖) fun u ↦ by
      change ‖mulOp0Fun f u‖ ≤ agmonConstTwoPi * ‖f‖ * ‖u‖
      rw [PeriodicSobolev.norm_zero_order, PeriodicSobolev.toL2_apply,
        PeriodicSobolev.norm_zero_order, PeriodicSobolev.toL2_apply]
      have hC : 0 ≤ agmonConstTwoPi * ‖f‖ := mul_nonneg agmonConstTwoPi_pos.le (norm_nonneg f)
      have hle : ‖(mulOp0Fun f u).val‖ ≤ ‖(agmonConstTwoPi * ‖f‖) • u.val‖ := by
        rw [Lp.norm_def, Lp.norm_def]
        refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
        refine (eLpNorm_congr_ae (memLp_contRep_mul f u).coeFn_toLp).trans_le ?_
        rw [eLpNorm_congr_ae (Lp.coeFn_smul (agmonConstTwoPi * ‖f‖) u.val)]
        refine eLpNorm_mono_ae (memLp_contRep_mul f u).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ ?_)
        rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg hC]
        exact mul_le_mul_of_nonneg_right (abs_contRep_le f x) (abs_nonneg _)
      exact hle.trans ((norm_smul_le _ _).trans_eq (by rw [Real.norm_of_nonneg hC]))

/-- Evaluation of `mulOp0 f u` equals `mulOp0Fun f u`. -/
theorem mulOp0_apply (f : Hper 2) (u : Hper 0) : mulOp0 f u = mulOp0Fun f u := by
  unfold mulOp0
  rfl

/-- Almost-everywhere evaluation of `(mulOp0 f u).val`. -/
theorem coeFn_mulOp0 (f : Hper 2) (u : Hper 0) :
    ((mulOp0 f u).val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume]
      fun x ↦ contRep f x * (u.val : UnitAddTorus (Fin 1) → ℝ) x := by
  rw [mulOp0_apply]
  exact coeFn_mulOp0Fun f u

/-- `mulOp0` is linear in its first argument `f`. -/
theorem mulOp0_add_left (f₁ f₂ : Hper 2) (u : Hper 0) :
    mulOp0 (f₁ + f₂) u = mulOp0 f₁ u + mulOp0 f₂ u := by
  apply PeriodicSobolev.ext
  apply Lp.ext
  refine (ae_periodicBoxMeasure_iff Real.two_pi_pos).2 ?_
  filter_upwards [coeFn_mulOp0 (f₁ + f₂) u,
    (ae_periodicBoxMeasure_iff Real.two_pi_pos).1
      (Lp.coeFn_add (mulOp0 f₁ u).val (mulOp0 f₂ u).val),
    coeFn_mulOp0 f₁ u, coeFn_mulOp0 f₂ u] with x h1 h2 h3 h4
  rw [PeriodicSobolev.val_add, h1, h2, Pi.add_apply, h3, h4, contRep_add,
    ContinuousMap.coe_add, Pi.add_apply, add_mul]

/-- `mulOp0` is scalar-linear in its first argument `f`. -/
theorem mulOp0_smul_left (r : ℝ) (f : Hper 2) (u : Hper 0) :
    mulOp0 (r • f) u = r • mulOp0 f u := by
  apply PeriodicSobolev.ext
  apply Lp.ext
  refine (ae_periodicBoxMeasure_iff Real.two_pi_pos).2 ?_
  filter_upwards [coeFn_mulOp0 (r • f) u,
    (ae_periodicBoxMeasure_iff Real.two_pi_pos).1 (Lp.coeFn_smul r (mulOp0 f u).val),
    coeFn_mulOp0 f u] with x h1 h2 h3
  rw [PeriodicSobolev.val_smul, h1, h2, Pi.smul_apply, smul_eq_mul, h3, contRep_smul,
    ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- `mulOp0 (constOne 2) u = u`. -/
@[simp]
theorem mulOp0_constOne_left (u : Hper 0) : mulOp0 (constOne 2) u = u := by
  apply PeriodicSobolev.ext
  apply Lp.ext
  refine (ae_periodicBoxMeasure_iff Real.two_pi_pos).2 ?_
  filter_upwards [coeFn_mulOp0 (constOne 2) u] with x hx
  rw [hx, contRep_constOne, ContinuousMap.coe_one, Pi.one_apply, one_mul]

/-- `mulOp0 f (constOne 0) = PeriodicSobolev.toLower (Nat.zero_le 2) f`. -/
@[simp]
theorem mulOp0_constOne_right (f : Hper 2) :
    mulOp0 f (constOne 0) = PeriodicSobolev.toLower (Nat.zero_le 2) f := by
  apply PeriodicSobolev.ext
  apply Lp.ext
  refine (ae_periodicBoxMeasure_iff Real.two_pi_pos).2 ?_
  have h1 : ((constOne 0).val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume] fun _ ↦ (1 : ℝ) := by
    have h2 : (constOne 0).val = (PeriodicSobolev.toLower (Nat.zero_le 2) (constOne 2)).val := by
      rw [toLower_constOne]
    rw [h2, PeriodicSobolev.val_toLower]
    filter_upwards [contRep_ae_eq_vol (constOne 2)] with x hx
    rw [hx, contRep_constOne, ContinuousMap.coe_one, Pi.one_apply]
  filter_upwards [coeFn_mulOp0 f (constOne 0), h1, contRep_ae_eq_vol f] with x hx h1x hfx
  rw [hx, h1x, mul_one, PeriodicSobolev.val_toLower, hfx]

/-- Commutativity of multiplication on `Hper 2`:
`mulOp0 f (toLower _ g) = mulOp0 g (toLower _ f)`. -/
theorem mulOp0_comm_toLower (f g : Hper 2) :
    mulOp0 f (PeriodicSobolev.toLower (Nat.zero_le 2) g) =
      mulOp0 g (PeriodicSobolev.toLower (Nat.zero_le 2) f) := by
  apply PeriodicSobolev.ext
  apply Lp.ext
  refine (ae_periodicBoxMeasure_iff Real.two_pi_pos).2 ?_
  filter_upwards [coeFn_mulOp0 f (PeriodicSobolev.toLower (Nat.zero_le 2) g),
    coeFn_mulOp0 g (PeriodicSobolev.toLower (Nat.zero_le 2) f),
    contRep_ae_eq_vol f, contRep_ae_eq_vol g] with x hfg hgf hf hg
  simp only [PeriodicSobolev.val_toLower] at hfg hgf
  rw [hfg, hgf, hf, hg, mul_comm]

/-- On `Hper 0`, `⟪u, v⟫_ℝ = ⟪u.val, v.val⟫_ℝ`. -/
theorem inner_hper_zero_eq (u v : Hper 0) : ⟪u, v⟫_ℝ = ⟪u.val, v.val⟫_ℝ := by
  have h1 := PeriodicSobolev.hasSum_inner u v
  have h2 := hasSum_inner_periodicBoxMeasure Real.two_pi_pos u.val v.val
  refine h1.unique ?_
  simpa only [pow_zero, mul_one] using h2

/-- Self-adjointness of `mulOp0 f` with respect to `inner0`:
`inner0 (mulOp0 f u) v = inner0 u (mulOp0 f v)`. -/
theorem inner0_mulOp0_left (f : Hper 2) (u v : Hper 0) :
    inner0 (mulOp0 f u) v = inner0 u (mulOp0 f v) := by
  rw [inner0_def, inner0_def, inner_hper_zero_eq, inner_hper_zero_eq,
    inner_periodicBoxMeasure_eq Real.two_pi_pos,
    inner_periodicBoxMeasure_eq Real.two_pi_pos, L2.inner_def, L2.inner_def]
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [coeFn_periodicL2ToVolCLE Real.two_pi_pos (mulOp0 f u).val,
    coeFn_periodicL2ToVolCLE Real.two_pi_pos v.val,
    coeFn_periodicL2ToVolCLE Real.two_pi_pos u.val,
    coeFn_periodicL2ToVolCLE Real.two_pi_pos (mulOp0 f v).val,
    coeFn_mulOp0 f u, coeFn_mulOp0 f v] with x h1 h2 h3 h4 h5 h6
  simp only [RCLike.inner_apply, conj_trivial, h1, h2, h3, h4, h5, h6]
  ring

/-- Integration by parts on $\mathbb{T}$:
`inner0 (derivOp 0 f) (toLower _ g) = -inner0 (toLower _ f) (derivOp 0 g)` for `f g : Hper 1`. -/
theorem inner0_derivOp_left (f g : Hper 1) :
    inner0 (derivOp 0 f) (PeriodicSobolev.toLower (Nat.zero_le 1) g) =
      -inner0 (PeriodicSobolev.toLower (Nat.zero_le 1) f) (derivOp 0 g) := by
  rw [inner0_eq_tsum, inner0_eq_tsum, ← tsum_neg]
  refine tsum_congr fun k ↦ ?_
  simp only [PeriodicSobolev.val_toLower, torusCosCoeff_derivOp, torusSinCoeff_derivOp]
  ring

/-- Helper: `u : Hper 0` lies in `Hper 1` with `derivOp 0 u1 = du` whenever `du : Hper 0` has
Fourier coefficients `(-k_0 sin_k(u), k_0 cos_k(u))`. -/
theorem exists_hper1_of_deriv_coeffs (u du : Hper 0)
    (hcos : ∀ k : Fin 1 → ℤ, torusCosCoeff du.val k = -(k 0 : ℝ) * torusSinCoeff u.val k)
    (hsin : ∀ k : Fin 1 → ℤ, torusSinCoeff du.val k = (k 0 : ℝ) * torusCosCoeff u.val k) :
    ∃ u1 : Hper 1,
      PeriodicSobolev.toLower (Nat.zero_le 1) u1 = u ∧ derivOp 0 u1 = du := by
  have hmem : MemPeriodicSobolev (2 * Real.pi) 1 u.val := by
    rw [memPeriodicSobolev_iff]
    have hsum0 := (memPeriodicSobolev_iff (2 * Real.pi) 0 u.val).1 u.mem
    have hsum1 := (memPeriodicSobolev_iff (2 * Real.pi) 0 du.val).1 du.mem
    refine (hsum0.add hsum1).congr fun k ↦ ?_
    rw [periodicFreqSq_two_pi, pow_one, pow_zero, one_mul, one_mul, hcos k, hsin k]
    ring
  refine ⟨⟨u.val, hmem⟩, PeriodicSobolev.ext (PeriodicSobolev.val_toLower (Nat.zero_le 1) _), ?_⟩
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_derivOp, hcos k]
  · rw [torusSinCoeff_derivOp, hsin k]

/-! ### Single-Mode Test Functions, Frequency Shift Multiplication, Leibniz Rule, and Parity -/

private lemma ne_neg_of_ne_zero {k : Fin 1 → ℤ} (hk : k ≠ 0) : k ≠ -k := fun h ↦
  hk (funext fun i ↦ eq_zero_of_neg_eq (by simpa only [Pi.neg_apply] using (congrFun h i).symm))

private lemma integral_mFourier_eq (k : Fin 1 → ℤ) :
    ∫ x : UnitAddTorus (Fin 1), mFourier k x = if k = 0 then 1 else 0 :=
  TauCeti.UnitAddTorus.integral_mFourier k

private lemma torusCosCoeff_eq_re_integral (g : UnitAddTorus (Fin 1) → ℝ) (n : Fin 1 → ℤ)
    (hg : Integrable (fun x ↦ mFourier (-n) x * (g x : ℂ))) :
    torusCosCoeff g n = (∫ x, mFourier (-n) x * (g x : ℂ)).re := by
  rw [torusCosCoeff_def,
    show (∫ x, mFourier (-n) x * (g x : ℂ)).re =
      Complex.reCLM (∫ x, mFourier (-n) x * (g x : ℂ)) from rfl,
    ← Complex.reCLM.integral_comp_comm hg]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [Complex.mul_re]

private lemma torusSinCoeff_eq_im_integral (g : UnitAddTorus (Fin 1) → ℝ) (n : Fin 1 → ℤ)
    (hg : Integrable (fun x ↦ mFourier (-n) x * (g x : ℂ))) :
    torusSinCoeff g n = (∫ x, mFourier (-n) x * (g x : ℂ)).im := by
  rw [torusSinCoeff_def,
    show (∫ x, mFourier (-n) x * (g x : ℂ)).im =
      Complex.imCLM (∫ x, mFourier (-n) x * (g x : ℂ)) from rfl,
    ← Complex.imCLM.integral_comp_comm hg]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [Complex.mul_im]

/-- Pure cosine mode $\cos(k_0 u)$ in `Hper m`. -/
def cosMode (m : ℕ) (k : Fin 1 → ℤ) : Hper m :=
  PeriodicSobolev.ofRealFourierCoeffs
    (fun n ↦ (if n = k then 1 / 2 else 0) + (if n = -k then 1 / 2 else 0))
    (fun _ ↦ 0)
    (fun n ↦ by
      have h1 : (-n = k) ↔ (n = -k) := neg_eq_iff_eq_neg
      have h2 : (-n = -k) ↔ (n = k) := neg_inj
      simp only [h1, h2, add_comm])
    (fun _ ↦ by simp)
    (summable_of_ne_finset_zero (s := {k, -k}) fun n hn ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [hn.1, hn.2])

/-- Cosine Fourier coefficients of `cosMode m k`. -/
@[simp]
theorem torusCosCoeff_cosMode (m : ℕ) (k n : Fin 1 → ℤ) :
    torusCosCoeff (cosMode m k).val n =
      (if n = k then 1 / 2 else 0) + (if n = -k then 1 / 2 else 0) := by
  unfold cosMode
  exact PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs _ _ _ _ _ n

/-- Sine Fourier coefficients of `cosMode m k`. -/
@[simp]
theorem torusSinCoeff_cosMode (m : ℕ) (k n : Fin 1 → ℤ) :
    torusSinCoeff (cosMode m k).val n = 0 := by
  unfold cosMode
  exact PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs _ _ _ _ _ n

/-- Pure sine mode $\sin(k_0 u)$ in `Hper m`. -/
def sinMode (m : ℕ) (k : Fin 1 → ℤ) : Hper m :=
  PeriodicSobolev.ofRealFourierCoeffs
    (fun _ ↦ 0)
    (fun n ↦ (if n = -k then 1 / 2 else 0) - (if n = k then 1 / 2 else 0))
    (fun _ ↦ by simp)
    (fun n ↦ by
      have h1 : (-n = -k) ↔ (n = k) := neg_inj
      have h2 : (-n = k) ↔ (n = -k) := neg_eq_iff_eq_neg
      simp only [h1, h2]; ring)
    (summable_of_ne_finset_zero (s := {k, -k}) fun n hn ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [hn.1, hn.2])

/-- Cosine Fourier coefficients of `sinMode m k`. -/
@[simp]
theorem torusCosCoeff_sinMode (m : ℕ) (k n : Fin 1 → ℤ) :
    torusCosCoeff (sinMode m k).val n = 0 := by
  unfold sinMode
  exact PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs _ _ _ _ _ n

/-- Sine Fourier coefficients of `sinMode m k`. -/
@[simp]
theorem torusSinCoeff_sinMode (m : ℕ) (k n : Fin 1 → ℤ) :
    torusSinCoeff (sinMode m k).val n =
      (if n = -k then 1 / 2 else 0) - (if n = k then 1 / 2 else 0) := by
  unfold sinMode
  exact PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs _ _ _ _ _ n

/-- `inner0 (cosMode 0 k) g = torusCosCoeff g.val k`. -/
theorem inner0_cosMode_left (k : Fin 1 → ℤ) (g : Hper 0) :
    inner0 (cosMode 0 k) g = torusCosCoeff g.val k := by
  rw [inner0_eq_tsum]
  have hsum : HasSum (fun n : Fin 1 → ℤ ↦
      torusCosCoeff (cosMode 0 k).val n * torusCosCoeff g.val n +
        torusSinCoeff (cosMode 0 k).val n * torusSinCoeff g.val n)
      (torusCosCoeff g.val k) := by
    by_cases hk : k = 0
    · subst hk
      have hzero : ∀ n : Fin 1 → ℤ, n ≠ 0 →
          torusCosCoeff (cosMode 0 0).val n * torusCosCoeff g.val n +
            torusSinCoeff (cosMode 0 0).val n * torusSinCoeff g.val n = 0 := fun n hn ↦ by
        simp [hn]
      have hs0 := hasSum_single (0 : Fin 1 → ℤ) hzero
      convert hs0 using 1
      simp only [torusCosCoeff_cosMode, torusSinCoeff_cosMode, neg_zero, ↓reduceIte,
        zero_mul, add_zero]
      ring
    · have hne : k ≠ -k := ne_neg_of_ne_zero hk
      have hfin : ∑ n ∈ ({k, -k} : Finset (Fin 1 → ℤ)),
          (torusCosCoeff (cosMode 0 k).val n * torusCosCoeff g.val n +
            torusSinCoeff (cosMode 0 k).val n * torusSinCoeff g.val n) =
          torusCosCoeff g.val k := by
        rw [Finset.sum_pair hne]
        simp only [torusCosCoeff_cosMode, torusSinCoeff_cosMode, ↓reduceIte, hne,
          add_zero, zero_mul, torusCosCoeff_neg]
        ring
      rw [← hfin]
      refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [hn.1, hn.2]
  exact hsum.tsum_eq

/-- `inner0 (sinMode 0 k) g = -torusSinCoeff g.val k`. -/
theorem inner0_sinMode_left (k : Fin 1 → ℤ) (g : Hper 0) :
    inner0 (sinMode 0 k) g = -torusSinCoeff g.val k := by
  rw [inner0_eq_tsum]
  have hsum : HasSum (fun n : Fin 1 → ℤ ↦
      torusCosCoeff (sinMode 0 k).val n * torusCosCoeff g.val n +
        torusSinCoeff (sinMode 0 k).val n * torusSinCoeff g.val n)
      (-torusSinCoeff g.val k) := by
    by_cases hk : k = 0
    · subst hk
      have hzero : ∀ n : Fin 1 → ℤ, n ≠ 0 →
          torusCosCoeff (sinMode 0 0).val n * torusCosCoeff g.val n +
            torusSinCoeff (sinMode 0 0).val n * torusSinCoeff g.val n = 0 := fun n hn ↦ by
        simp [hn]
      have hs0 := hasSum_single (0 : Fin 1 → ℤ) hzero
      convert hs0 using 1
      simp only [torusCosCoeff_sinMode, torusSinCoeff_zero, zero_mul, mul_zero, add_zero, neg_zero]
    · have hne : k ≠ -k := ne_neg_of_ne_zero hk
      have hfin : ∑ n ∈ ({k, -k} : Finset (Fin 1 → ℤ)),
          (torusCosCoeff (sinMode 0 k).val n * torusCosCoeff g.val n +
            torusSinCoeff (sinMode 0 k).val n * torusSinCoeff g.val n) =
          -torusSinCoeff g.val k := by
        rw [Finset.sum_pair hne]
        simp only [torusCosCoeff_sinMode, torusSinCoeff_sinMode, zero_mul, zero_add,
          torusSinCoeff_neg, hne, ↓reduceIte]
        ring
      rw [← hfin]
      refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [hn.1, hn.2]
  exact hsum.tsum_eq

/-- `derivOp m (cosMode (m + 1) k) = -(k 0 : ℝ) • sinMode m k`. -/
theorem derivOp_cosMode (m : ℕ) (k : Fin 1 → ℤ) :
    derivOp m (cosMode (m + 1) k) = -(k 0 : ℝ) • sinMode m k := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun n ↦ ?_) (fun n ↦ ?_)
  · rw [PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic Real.two_pi_pos,
      torusCosCoeff_derivOp, torusSinCoeff_cosMode, torusCosCoeff_sinMode]
    ring
  · rw [PeriodicSobolev.val_smul, torusSinCoeff_smul_periodic Real.two_pi_pos,
      torusSinCoeff_derivOp, torusCosCoeff_cosMode, torusSinCoeff_sinMode]
    by_cases hk : k = 0
    · subst hk
      by_cases hn : n = 0 <;> simp [hn]
    · have hne : k ≠ -k := ne_neg_of_ne_zero hk
      by_cases h1 : n = k
      · subst h1; simp [hne]
      · by_cases h2 : n = -k
        · subst h2
          simp only [hne.symm, ↓reduceIte, Pi.neg_apply, Int.cast_neg]
          ring
        · simp [h1, h2]

/-- `derivOp m (sinMode (m + 1) k) = (k 0 : ℝ) • cosMode m k`. -/
theorem derivOp_sinMode (m : ℕ) (k : Fin 1 → ℤ) :
    derivOp m (sinMode (m + 1) k) = (k 0 : ℝ) • cosMode m k := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun n ↦ ?_) (fun n ↦ ?_)
  · rw [PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic Real.two_pi_pos,
      torusCosCoeff_derivOp, torusSinCoeff_sinMode, torusCosCoeff_cosMode]
    by_cases hk : k = 0
    · subst hk
      by_cases hn : n = 0 <;> simp [hn]
    · have hne : k ≠ -k := ne_neg_of_ne_zero hk
      by_cases h1 : n = k
      · subst h1
        simp only [hne, ↓reduceIte]
        ring
      · by_cases h2 : n = -k
        · subst h2
          simp only [hne.symm, ↓reduceIte, Pi.neg_apply, Int.cast_neg]
          ring
        · simp [h1, h2]
  · rw [PeriodicSobolev.val_smul, torusSinCoeff_smul_periodic Real.two_pi_pos,
      torusSinCoeff_derivOp, torusCosCoeff_sinMode, torusSinCoeff_cosMode]
    ring

/-- Almost-everywhere evaluation of `(cosMode 0 k).val x = (mFourier k x).re`. -/
theorem coeFn_cosMode (k : Fin 1 → ℤ) :
    ((cosMode 0 k).val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume] fun x ↦ (mFourier k x).re := by
  have hcont : Continuous fun x : UnitAddTorus (Fin 1) ↦ (mFourier k x).re := by fun_prop
  have hmem : MemLp (fun x : UnitAddTorus (Fin 1) ↦ (mFourier k x).re) 2
      (periodicBoxMeasure 1 (2 * Real.pi)) :=
    hcont.memLp_of_hasCompactSupport (.of_compactSpace _)
  have heq : (cosMode 0 k).val = hmem.toLp (fun x ↦ (mFourier k x).re) := by
    refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun n ↦ ?_) (fun n ↦ ?_)
    · rw [torusCosCoeff_cosMode,
        torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff Real.two_pi_pos).1 hmem.coeFn_toLp)]
      have hre : (fun x : UnitAddTorus (Fin 1) ↦ (mFourier k x).re) =
          fun x ↦ ((mFourier k x + mFourier (-k) x) / 2).re := by
        funext x; rw [mFourier_neg]; simp [Complex.add_re]
      rw [hre]
      have hint : Integrable (fun x : UnitAddTorus (Fin 1) ↦
          mFourier (-n) x * (((mFourier k x + mFourier (-k) x) / 2).re : ℂ)) :=
        ((mFourier (-n)).continuous.mul (Complex.continuous_ofReal.comp
          (Complex.continuous_re.comp
            (((mFourier k).continuous.add (mFourier (-k)).continuous).div_const
              _)))).integrable_of_hasCompactSupport (.of_compactSpace _)
      rw [torusCosCoeff_eq_re_integral _ n hint]
      have hsplit : (fun x : UnitAddTorus (Fin 1) ↦
          mFourier (-n) x * (((mFourier k x + mFourier (-k) x) / 2).re : ℂ)) =
          fun x ↦ (mFourier (-n + k) x + mFourier (-n + -k) x) / 2 := by
        funext x
        have hre_c : (((mFourier k x + mFourier (-k) x) / 2).re : ℂ) =
            (mFourier k x + mFourier (-k) x) / 2 := by
          rw [mFourier_neg]
          apply Complex.ext <;> simp [conj_im]
        rw [hre_c, mFourier_add, mFourier_add]; ring
      rw [hsplit, integral_div, integral_add
        ((mFourier (-n + k)).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
        ((mFourier (-n + -k)).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)),
        integral_mFourier_eq, integral_mFourier_eq]
      have h1 : (-n + k = 0) ↔ n = k := ⟨neg_add_eq_zero.1, fun h ↦ by simp [h]⟩
      have h2 : (-n + -k = 0) ↔ n = -k := ⟨neg_add_eq_zero.1, fun h ↦ by simp [h]⟩
      simp only [h1, h2, Complex.div_ofNat, Complex.add_re]
      split_ifs <;> norm_num
    · rw [torusSinCoeff_cosMode,
        torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff Real.two_pi_pos).1 hmem.coeFn_toLp)]
      have hre : (fun x : UnitAddTorus (Fin 1) ↦ (mFourier k x).re) =
          fun x ↦ ((mFourier k x + mFourier (-k) x) / 2).re := by
        funext x; rw [mFourier_neg]; simp [Complex.add_re]
      rw [hre]
      have hint : Integrable (fun x : UnitAddTorus (Fin 1) ↦
          mFourier (-n) x * (((mFourier k x + mFourier (-k) x) / 2).re : ℂ)) :=
        ((mFourier (-n)).continuous.mul (Complex.continuous_ofReal.comp
          (Complex.continuous_re.comp
            (((mFourier k).continuous.add (mFourier (-k)).continuous).div_const
              _)))).integrable_of_hasCompactSupport (.of_compactSpace _)
      rw [torusSinCoeff_eq_im_integral _ n hint]
      have hsplit : (fun x : UnitAddTorus (Fin 1) ↦
          mFourier (-n) x * (((mFourier k x + mFourier (-k) x) / 2).re : ℂ)) =
          fun x ↦ (mFourier (-n + k) x + mFourier (-n + -k) x) / 2 := by
        funext x
        have hre_c : (((mFourier k x + mFourier (-k) x) / 2).re : ℂ) =
            (mFourier k x + mFourier (-k) x) / 2 := by
          rw [mFourier_neg]
          apply Complex.ext <;> simp [conj_im]
        rw [hre_c, mFourier_add, mFourier_add]; ring
      rw [hsplit, integral_div, integral_add
        ((mFourier (-n + k)).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
        ((mFourier (-n + -k)).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)),
        integral_mFourier_eq, integral_mFourier_eq]
      simp only [Complex.div_ofNat, Complex.add_im]
      split_ifs <;> norm_num
  rw [heq]
  exact (ae_periodicBoxMeasure_iff Real.two_pi_pos).1 hmem.coeFn_toLp

/-- Almost-everywhere evaluation of `(sinMode 0 k).val x = (mFourier k x).im`. -/
theorem coeFn_sinMode (k : Fin 1 → ℤ) :
    ((sinMode 0 k).val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume] fun x ↦ (mFourier k x).im := by
  have hcont : Continuous fun x : UnitAddTorus (Fin 1) ↦ (mFourier k x).im := by fun_prop
  have hmem : MemLp (fun x : UnitAddTorus (Fin 1) ↦ (mFourier k x).im) 2
      (periodicBoxMeasure 1 (2 * Real.pi)) :=
    hcont.memLp_of_hasCompactSupport (.of_compactSpace _)
  have heq : (sinMode 0 k).val = hmem.toLp (fun x ↦ (mFourier k x).im) := by
    refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun n ↦ ?_) (fun n ↦ ?_)
    · rw [torusCosCoeff_sinMode,
        torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff Real.two_pi_pos).1 hmem.coeFn_toLp)]
      have him : (fun x : UnitAddTorus (Fin 1) ↦ (mFourier k x).im) =
          fun x ↦ ((mFourier (-k) x - mFourier k x) * I / 2).re := by
        funext x; rw [mFourier_neg]
        simp only [conj_re, conj_im, Complex.div_ofNat, Complex.mul_re, Complex.sub_re,
          Complex.I_re, mul_zero, Complex.sub_im, Complex.I_im, mul_one, zero_sub]
        ring
      rw [him]
      have hint : Integrable (fun x : UnitAddTorus (Fin 1) ↦
          mFourier (-n) x * (((mFourier (-k) x - mFourier k x) * I / 2).re : ℂ)) :=
        ((mFourier (-n)).continuous.mul (Complex.continuous_ofReal.comp
          (Complex.continuous_re.comp
            ((((mFourier (-k)).continuous.sub (mFourier k).continuous).mul
              continuous_const).div_const _)))).integrable_of_hasCompactSupport (.of_compactSpace _)
      rw [torusCosCoeff_eq_re_integral _ n hint]
      have hsplit : (fun x : UnitAddTorus (Fin 1) ↦
          mFourier (-n) x * (((mFourier (-k) x - mFourier k x) * I / 2).re : ℂ)) =
          fun x ↦ (mFourier (-n + -k) x - mFourier (-n + k) x) * I / 2 := by
        funext x
        have him_c : (((mFourier (-k) x - mFourier k x) * I / 2).re : ℂ) =
            (mFourier (-k) x - mFourier k x) * I / 2 := by
          rw [mFourier_neg]
          apply Complex.ext <;> simp [conj_re, conj_im]
        rw [him_c, mFourier_add, mFourier_add]; ring
      rw [hsplit, integral_div, integral_mul_const, integral_sub
        ((mFourier (-n + -k)).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
        ((mFourier (-n + k)).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)),
        integral_mFourier_eq, integral_mFourier_eq]
      simp only [Complex.div_ofNat, Complex.mul_re, Complex.sub_re, Complex.sub_im,
        Complex.I_re, Complex.I_im]
      split_ifs <;> norm_num
    · rw [torusSinCoeff_sinMode,
        torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff Real.two_pi_pos).1 hmem.coeFn_toLp)]
      have him : (fun x : UnitAddTorus (Fin 1) ↦ (mFourier k x).im) =
          fun x ↦ ((mFourier (-k) x - mFourier k x) * I / 2).re := by
        funext x; rw [mFourier_neg]
        simp only [conj_re, conj_im, Complex.div_ofNat, Complex.mul_re, Complex.sub_re,
          Complex.I_re, mul_zero, Complex.sub_im, Complex.I_im, mul_one, zero_sub]
        ring
      rw [him]
      have hint : Integrable (fun x : UnitAddTorus (Fin 1) ↦
          mFourier (-n) x * (((mFourier (-k) x - mFourier k x) * I / 2).re : ℂ)) :=
        ((mFourier (-n)).continuous.mul (Complex.continuous_ofReal.comp
          (Complex.continuous_re.comp
            ((((mFourier (-k)).continuous.sub (mFourier k).continuous).mul
              continuous_const).div_const _)))).integrable_of_hasCompactSupport (.of_compactSpace _)
      rw [torusSinCoeff_eq_im_integral _ n hint]
      have hsplit : (fun x : UnitAddTorus (Fin 1) ↦
          mFourier (-n) x * (((mFourier (-k) x - mFourier k x) * I / 2).re : ℂ)) =
          fun x ↦ (mFourier (-n + -k) x - mFourier (-n + k) x) * I / 2 := by
        funext x
        have him_c : (((mFourier (-k) x - mFourier k x) * I / 2).re : ℂ) =
            (mFourier (-k) x - mFourier k x) * I / 2 := by
          rw [mFourier_neg]
          apply Complex.ext <;> simp [conj_re, conj_im]
        rw [him_c, mFourier_add, mFourier_add]; ring
      rw [hsplit, integral_div, integral_mul_const, integral_sub
        ((mFourier (-n + -k)).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
        ((mFourier (-n + k)).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)),
        integral_mFourier_eq, integral_mFourier_eq]
      have h1 : (-n + -k = 0) ↔ n = -k := ⟨neg_add_eq_zero.1, fun h ↦ by simp [h]⟩
      have h2 : (-n + k = 0) ↔ n = k := ⟨neg_add_eq_zero.1, fun h ↦ by simp [h]⟩
      simp only [h1, h2, Complex.div_ofNat, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.I_re, Complex.I_im]
      split_ifs <;> norm_num
  rw [heq]
  exact (ae_periodicBoxMeasure_iff Real.two_pi_pos).1 hmem.coeFn_toLp

private lemma integrable_mFourier_mul_hper (f : Hper 2) (m : Fin 1 → ℤ) :
    Integrable (fun x : UnitAddTorus (Fin 1) ↦
      mFourier (-m) x * ((f.val : UnitAddTorus (Fin 1) → ℝ) x : ℂ)) := by
  have hf_int : Integrable (f.val : UnitAddTorus (Fin 1) → ℝ) volume :=
    ((Lp.memLp (periodicL2ToVolCLE 1 Real.two_pi_pos f.val)).integrable one_le_two).congr
      (coeFn_periodicL2ToVolCLE Real.two_pi_pos f.val)
  exact (Complex.ofRealCLM.integrable_comp hf_int).bdd_mul (c := 1)
    (mFourier (-m)).continuous.aestronglyMeasurable
    (Eventually.of_forall fun x ↦
      ((mFourier (-m)).norm_coe_le_norm x).trans_eq (mFourier_norm (n := -m)))

/-- Frequency-shift formula for `mulOp0 f (cosMode 0 k)`. -/
theorem torusCoeff_mulOp0_cosMode (f : Hper 2) (k n : Fin 1 → ℤ) :
    torusCosCoeff (mulOp0 f (cosMode 0 k)).val n =
      (torusCosCoeff f.val (n - k) + torusCosCoeff f.val (n + k)) / 2 ∧
    torusSinCoeff (mulOp0 f (cosMode 0 k)).val n =
      (torusSinCoeff f.val (n - k) + torusSinCoeff f.val (n + k)) / 2 := by
  have hint1 := integrable_mFourier_mul_hper f (n - k)
  have hint2 := integrable_mFourier_mul_hper f (n + k)
  have hae : (fun x : UnitAddTorus (Fin 1) ↦
      mFourier (-n) x *
        (((mulOp0 f (cosMode 0 k)).val : UnitAddTorus (Fin 1) → ℝ) x : ℂ)) =ᵐ[volume]
      fun x ↦ (mFourier (-(n - k)) x * ((f.val : UnitAddTorus (Fin 1) → ℝ) x : ℂ) +
        mFourier (-(n + k)) x * ((f.val : UnitAddTorus (Fin 1) → ℝ) x : ℂ)) / 2 := by
    filter_upwards [coeFn_mulOp0 f (cosMode 0 k), coeFn_cosMode k, contRep_ae_eq_vol f] with
      x hmul hcos hf
    rw [hmul, hcos, ← hf]
    have hre : ((mFourier k x).re : ℂ) = (mFourier k x + mFourier (-k) x) / 2 := by
      rw [mFourier_neg]
      apply Complex.ext <;> simp [conj_im]
    push_cast
    rw [hre]
    have h1 : mFourier (-n) x * mFourier k x = mFourier (-(n - k)) x := by
      rw [← mFourier_add]; congr 1; abel_nf
    have h2 : mFourier (-n) x * mFourier (-k) x = mFourier (-(n + k)) x := by
      rw [← mFourier_add]; congr 1; abel_nf
    calc
      mFourier (-n) x * ((f.val x : ℂ) * ((mFourier k x + mFourier (-k) x) / 2))
          = (mFourier (-n) x * mFourier k x * (f.val x : ℂ) +
              mFourier (-n) x * mFourier (-k) x * (f.val x : ℂ)) / 2 := by ring
      _ = (mFourier (-(n - k)) x * (f.val x : ℂ) +
            mFourier (-(n + k)) x * (f.val x : ℂ)) / 2 := by rw [h1, h2]
  have hint_lhs : Integrable (fun x : UnitAddTorus (Fin 1) ↦
      mFourier (-n) x * (((mulOp0 f (cosMode 0 k)).val : UnitAddTorus (Fin 1) → ℝ) x : ℂ)) :=
    ((hint1.add hint2).div_const 2).congr hae.symm
  have hint_eq : ∫ x, mFourier (-n) x *
      (((mulOp0 f (cosMode 0 k)).val : UnitAddTorus (Fin 1) → ℝ) x : ℂ) =
      ((∫ x, mFourier (-(n - k)) x * ((f.val : UnitAddTorus (Fin 1) → ℝ) x : ℂ)) +
        (∫ x, mFourier (-(n + k)) x * ((f.val : UnitAddTorus (Fin 1) → ℝ) x : ℂ))) / 2 := by
    rw [integral_congr_ae hae, integral_div, integral_add hint1 hint2]
  refine ⟨?_, ?_⟩
  · rw [torusCosCoeff_eq_re_integral _ n hint_lhs, hint_eq,
      torusCosCoeff_eq_re_integral _ (n - k) hint1, torusCosCoeff_eq_re_integral _ (n + k) hint2]
    simp [Complex.add_re, Complex.div_ofNat]
  · rw [torusSinCoeff_eq_im_integral _ n hint_lhs, hint_eq,
      torusSinCoeff_eq_im_integral _ (n - k) hint1, torusSinCoeff_eq_im_integral _ (n + k) hint2]
    simp [Complex.add_im, Complex.div_ofNat]

/-- Frequency-shift formula for `mulOp0 f (sinMode 0 k)`. -/
theorem torusCoeff_mulOp0_sinMode (f : Hper 2) (k n : Fin 1 → ℤ) :
    torusCosCoeff (mulOp0 f (sinMode 0 k)).val n =
      (torusSinCoeff f.val (n - k) - torusSinCoeff f.val (n + k)) / 2 ∧
    torusSinCoeff (mulOp0 f (sinMode 0 k)).val n =
      -(torusCosCoeff f.val (n - k) - torusCosCoeff f.val (n + k)) / 2 := by
  have hint1 := integrable_mFourier_mul_hper f (n - k)
  have hint2 := integrable_mFourier_mul_hper f (n + k)
  have hae : (fun x : UnitAddTorus (Fin 1) ↦
      mFourier (-n) x *
        (((mulOp0 f (sinMode 0 k)).val : UnitAddTorus (Fin 1) → ℝ) x : ℂ)) =ᵐ[volume]
      fun x ↦ ((mFourier (-(n + k)) x * ((f.val : UnitAddTorus (Fin 1) → ℝ) x : ℂ) -
        mFourier (-(n - k)) x * ((f.val : UnitAddTorus (Fin 1) → ℝ) x : ℂ)) * I) / 2 := by
    filter_upwards [coeFn_mulOp0 f (sinMode 0 k), coeFn_sinMode k, contRep_ae_eq_vol f] with
      x hmul hsin hf
    rw [hmul, hsin, ← hf]
    have him : ((mFourier k x).im : ℂ) = (mFourier (-k) x - mFourier k x) * I / 2 := by
      rw [mFourier_neg]
      apply Complex.ext <;> simp [conj_re, conj_im]
    push_cast
    rw [him]
    have h1 : mFourier (-n) x * mFourier (-k) x = mFourier (-(n + k)) x := by
      rw [← mFourier_add]; congr 1; abel_nf
    have h2 : mFourier (-n) x * mFourier k x = mFourier (-(n - k)) x := by
      rw [← mFourier_add]; congr 1; abel_nf
    calc
      mFourier (-n) x * ((f.val x : ℂ) * ((mFourier (-k) x - mFourier k x) * I / 2))
          = ((mFourier (-n) x * mFourier (-k) x * (f.val x : ℂ) -
              mFourier (-n) x * mFourier k x * (f.val x : ℂ)) * I) / 2 := by ring
      _ = ((mFourier (-(n + k)) x * (f.val x : ℂ) -
            mFourier (-(n - k)) x * (f.val x : ℂ)) * I) / 2 := by rw [h1, h2]
  have hint_lhs : Integrable (fun x : UnitAddTorus (Fin 1) ↦
      mFourier (-n) x * (((mulOp0 f (sinMode 0 k)).val : UnitAddTorus (Fin 1) → ℝ) x : ℂ)) :=
    (((hint2.sub hint1).mul_const I).div_const 2).congr hae.symm
  have hint_eq : ∫ x, mFourier (-n) x *
      (((mulOp0 f (sinMode 0 k)).val : UnitAddTorus (Fin 1) → ℝ) x : ℂ) =
      (((∫ x, mFourier (-(n + k)) x * ((f.val : UnitAddTorus (Fin 1) → ℝ) x : ℂ)) -
        (∫ x, mFourier (-(n - k)) x * ((f.val : UnitAddTorus (Fin 1) → ℝ) x : ℂ))) * I) / 2 := by
    rw [integral_congr_ae hae, integral_div, integral_mul_const, integral_sub hint2 hint1]
  have he1 : -(n + k) = -n - k := by abel
  have he2 : -(n - k) = -n + k := by abel
  refine ⟨?_, ?_⟩
  · rw [torusCosCoeff_eq_re_integral _ n hint_lhs, hint_eq,
      torusSinCoeff_eq_im_integral _ (n + k) hint2, torusSinCoeff_eq_im_integral _ (n - k) hint1,
      he1, he2]
    simp only [Complex.div_ofNat, Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, mul_one,
      zero_sub, Complex.sub_im]
    ring
  · rw [torusSinCoeff_eq_im_integral _ n hint_lhs, hint_eq,
      torusCosCoeff_eq_re_integral _ (n + k) hint2, torusCosCoeff_eq_re_integral _ (n - k) hint1,
      he1, he2]
    simp only [Complex.div_ofNat, Complex.mul_im, Complex.I_re, mul_zero, Complex.I_im, mul_one,
      add_zero, Complex.sub_re]
    ring

/-- Product of two even functions is even (`even * even = even`). -/
theorem IsEvenPeriodic.mulOp0_even {f : Hper 2} {u : Hper 0}
    (hf : IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le 2) f))
    (hu : IsEvenPeriodic u) : IsEvenPeriodic (mulOp0 f u) := fun k ↦ by
  rw [isEvenPeriodic_def] at hf
  simp only [PeriodicSobolev.val_toLower] at hf
  have hneg : -torusSinCoeff (mulOp0 f u).val k = 0 := by
    rw [← inner0_sinMode_left, inner0_comm, inner0_mulOp0_left]
    refine inner0_eq_zero_of_even_odd hu fun n ↦ ?_
    rw [(torusCoeff_mulOp0_sinMode f k n).1, hf (n - k), hf (n + k)]
    ring
  linarith

/-- Product of an even function and an odd function is odd (`even * odd = odd`). -/
theorem IsEvenPeriodic.mulOp0_odd {f : Hper 2} {u : Hper 0}
    (hf : IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le 2) f))
    (hu : IsOddPeriodic u) : IsOddPeriodic (mulOp0 f u) := fun k ↦ by
  rw [isEvenPeriodic_def] at hf
  simp only [PeriodicSobolev.val_toLower] at hf
  rw [← inner0_cosMode_left, inner0_comm, inner0_mulOp0_left, inner0_comm]
  refine inner0_eq_zero_of_even_odd (fun n ↦ ?_) hu
  rw [(torusCoeff_mulOp0_cosMode f k n).2, hf (n - k), hf (n + k)]
  ring

/-- Product of two odd functions is even (`odd * odd = even`). -/
theorem IsOddPeriodic.mulOp0_odd {f : Hper 2} {u : Hper 0}
    (hf : IsOddPeriodic (PeriodicSobolev.toLower (Nat.zero_le 2) f))
    (hu : IsOddPeriodic u) : IsEvenPeriodic (mulOp0 f u) := fun k ↦ by
  rw [isOddPeriodic_def] at hf
  simp only [PeriodicSobolev.val_toLower] at hf
  have hneg : -torusSinCoeff (mulOp0 f u).val k = 0 := by
    rw [← inner0_sinMode_left, inner0_comm, inner0_mulOp0_left, inner0_comm]
    refine inner0_eq_zero_of_even_odd (fun n ↦ ?_) hu
    rw [(torusCoeff_mulOp0_sinMode f k n).2, hf (n - k), hf (n + k)]
    ring
  linarith

/-- Leibniz product rule on `Hper 1`: for `f : Hper 3` and `u : Hper 1`,
`mulOp0 (toLower (2 ≤ 3) f) (toLower (0 ≤ 1) u)` lifts to `mulOp1 f u : Hper 1` with derivative
`mulOp0 (derivOp 2 f) (toLower (0 ≤ 1) u) + mulOp0 (toLower (2 ≤ 3) f) (derivOp 0 u)`. -/
theorem exists_mulOp1 (f : Hper 3) (u : Hper 1) :
    ∃ fu : Hper 1,
      PeriodicSobolev.toLower (Nat.zero_le 1) fu =
        mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) f)
          (PeriodicSobolev.toLower (Nat.zero_le 1) u) ∧
      derivOp 0 fu =
        mulOp0 (derivOp 2 f) (PeriodicSobolev.toLower (Nat.zero_le 1) u) +
          mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) f) (derivOp 0 u) := by
  let f2 : Hper 2 := PeriodicSobolev.toLower (Nat.le_succ 2) f
  let df2 : Hper 2 := derivOp 2 f
  let u0 : Hper 0 := PeriodicSobolev.toLower (Nat.zero_le 1) u
  let du0 : Hper 0 := derivOp 0 u
  refine exists_hper1_of_deriv_coeffs (mulOp0 f2 u0) (mulOp0 df2 u0 + mulOp0 f2 du0)
    (fun k ↦ ?_) (fun k ↦ ?_)
  · have hcos_eq : torusCosCoeff (mulOp0 df2 u0 + mulOp0 f2 du0).val k =
        inner0 (mulOp0 df2 (cosMode 0 k)) u0 + inner0 (mulOp0 f2 (cosMode 0 k)) du0 := by
      have ha : inner0 (cosMode 0 k) (mulOp0 df2 u0) =
          inner0 (mulOp0 df2 (cosMode 0 k)) u0 := by
        rw [inner0_comm, inner0_mulOp0_left, inner0_comm]
      have hb : inner0 (cosMode 0 k) (mulOp0 f2 du0) =
          inner0 (mulOp0 f2 (cosMode 0 k)) du0 := by
        rw [inner0_comm, inner0_mulOp0_left, inner0_comm]
      rw [← inner0_cosMode_left, inner0_add_right, ha, hb]
    have hsin_eq : torusSinCoeff (mulOp0 f2 u0).val k =
        -inner0 (mulOp0 f2 (sinMode 0 k)) u0 := by
      have hs := inner0_sinMode_left k (mulOp0 f2 u0)
      rw [inner0_comm (sinMode 0 k) (mulOp0 f2 u0), inner0_mulOp0_left,
        inner0_comm u0 (mulOp0 f2 (sinMode 0 k))] at hs
      linarith
    obtain ⟨m1, hm1_low, hm1_deriv⟩ := exists_hper1_of_deriv_coeffs (mulOp0 f2 (cosMode 0 k))
      (mulOp0 df2 (cosMode 0 k) - (k 0 : ℝ) • mulOp0 f2 (sinMode 0 k))
      (fun n ↦ by
        rw [PeriodicSobolev.val_sub, torusCosCoeff_sub_periodic Real.two_pi_pos,
          PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic Real.two_pi_pos,
          (torusCoeff_mulOp0_cosMode df2 k n).1, (torusCoeff_mulOp0_sinMode f2 k n).1,
          (torusCoeff_mulOp0_cosMode f2 k n).2]
        simp only [df2, f2, PeriodicSobolev.val_toLower, torusCosCoeff_derivOp]
        have hn1 : ((n - k) 0 : ℝ) = (n 0 : ℝ) - (k 0 : ℝ) := by simp
        have hn2 : ((n + k) 0 : ℝ) = (n 0 : ℝ) + (k 0 : ℝ) := by simp
        rw [hn1, hn2]; ring)
      (fun n ↦ by
        rw [PeriodicSobolev.val_sub, torusSinCoeff_sub_periodic Real.two_pi_pos,
          PeriodicSobolev.val_smul, torusSinCoeff_smul_periodic Real.two_pi_pos,
          (torusCoeff_mulOp0_cosMode df2 k n).2, (torusCoeff_mulOp0_sinMode f2 k n).2,
          (torusCoeff_mulOp0_cosMode f2 k n).1]
        simp only [df2, f2, PeriodicSobolev.val_toLower, torusSinCoeff_derivOp]
        have hn1 : ((n - k) 0 : ℝ) = (n 0 : ℝ) - (k 0 : ℝ) := by simp
        have hn2 : ((n + k) 0 : ℝ) = (n 0 : ℝ) + (k 0 : ℝ) := by simp
        rw [hn1, hn2]; ring)
    have h1 := inner0_derivOp_left m1 u
    rw [hm1_low, hm1_deriv, inner0_sub_left, inner0_smul_left] at h1
    change inner0 (mulOp0 df2 (cosMode 0 k)) u0 -
        (k 0 : ℝ) * inner0 (mulOp0 f2 (sinMode 0 k)) u0 =
      -inner0 (mulOp0 f2 (cosMode 0 k)) du0 at h1
    rw [hcos_eq, hsin_eq]
    linarith
  · have hsin_eq : torusSinCoeff (mulOp0 df2 u0 + mulOp0 f2 du0).val k =
        -(inner0 (mulOp0 df2 (sinMode 0 k)) u0 + inner0 (mulOp0 f2 (sinMode 0 k)) du0) := by
      have hs := inner0_sinMode_left k (mulOp0 df2 u0 + mulOp0 f2 du0)
      rw [inner0_add_right] at hs
      have h1 : inner0 (sinMode 0 k) (mulOp0 df2 u0) =
          inner0 (mulOp0 df2 (sinMode 0 k)) u0 := by
        rw [inner0_comm, inner0_mulOp0_left, inner0_comm]
      have h2 : inner0 (sinMode 0 k) (mulOp0 f2 du0) =
          inner0 (mulOp0 f2 (sinMode 0 k)) du0 := by
        rw [inner0_comm, inner0_mulOp0_left, inner0_comm]
      rw [h1, h2] at hs
      linarith
    have hcos_eq : torusCosCoeff (mulOp0 f2 u0).val k =
        inner0 (mulOp0 f2 (cosMode 0 k)) u0 := by
      rw [← inner0_cosMode_left, inner0_comm (cosMode 0 k) (mulOp0 f2 u0), inner0_mulOp0_left,
        inner0_comm u0 (mulOp0 f2 (cosMode 0 k))]
    obtain ⟨m1, hm1_low, hm1_deriv⟩ := exists_hper1_of_deriv_coeffs (mulOp0 f2 (sinMode 0 k))
      (mulOp0 df2 (sinMode 0 k) + (k 0 : ℝ) • mulOp0 f2 (cosMode 0 k))
      (fun n ↦ by
        rw [PeriodicSobolev.val_add, torusCosCoeff_add_periodic Real.two_pi_pos,
          PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic Real.two_pi_pos,
          (torusCoeff_mulOp0_sinMode df2 k n).1, (torusCoeff_mulOp0_cosMode f2 k n).1,
          (torusCoeff_mulOp0_sinMode f2 k n).2]
        simp only [df2, f2, PeriodicSobolev.val_toLower, torusSinCoeff_derivOp]
        have hn1 : ((n - k) 0 : ℝ) = (n 0 : ℝ) - (k 0 : ℝ) := by simp
        have hn2 : ((n + k) 0 : ℝ) = (n 0 : ℝ) + (k 0 : ℝ) := by simp
        rw [hn1, hn2]; ring)
      (fun n ↦ by
        rw [PeriodicSobolev.val_add, torusSinCoeff_add_periodic Real.two_pi_pos,
          PeriodicSobolev.val_smul, torusSinCoeff_smul_periodic Real.two_pi_pos,
          (torusCoeff_mulOp0_sinMode df2 k n).2, (torusCoeff_mulOp0_cosMode f2 k n).2,
          (torusCoeff_mulOp0_sinMode f2 k n).1]
        simp only [df2, f2, PeriodicSobolev.val_toLower, torusCosCoeff_derivOp]
        have hn1 : ((n - k) 0 : ℝ) = (n 0 : ℝ) - (k 0 : ℝ) := by simp
        have hn2 : ((n + k) 0 : ℝ) = (n 0 : ℝ) + (k 0 : ℝ) := by simp
        rw [hn1, hn2]; ring)
    have h1 := inner0_derivOp_left m1 u
    rw [hm1_low, hm1_deriv, inner0_add_left, inner0_smul_left] at h1
    change inner0 (mulOp0 df2 (sinMode 0 k)) u0 +
        (k 0 : ℝ) * inner0 (mulOp0 f2 (cosMode 0 k)) u0 =
      -inner0 (mulOp0 f2 (sinMode 0 k)) du0 at h1
    rw [hsin_eq, hcos_eq]
    linarith

/-- Bundled `Hper 1` multiplication operator `mulOp1 (f : Hper 3) : Hper 1 →L[ℝ] Hper 1`
lifting `mulOp0 (toLower (2 ≤ 3) f)`. -/
def mulOp1 (f : Hper 3) : Hper 1 →L[ℝ] Hper 1 :=
  let C : ℝ := 2 * agmonConstTwoPi * ‖PeriodicSobolev.toLower (Nat.le_succ 2) f‖ +
    2 * agmonConstTwoPi * ‖derivOp 2 f‖ + 1
  LinearMap.mkContinuous
    { toFun := fun u ↦ Classical.choose (exists_mulOp1 f u)
      map_add' := fun u v ↦ by
        apply PeriodicSobolev.toLower_injective (Nat.zero_le 1)
        have h1 := (Classical.choose_spec (exists_mulOp1 f (u + v))).1
        have h2 := (Classical.choose_spec (exists_mulOp1 f u)).1
        have h3 := (Classical.choose_spec (exists_mulOp1 f v)).1
        rw [h1, map_add, map_add]
        conv_rhs => rw [map_add, h2, h3]
      map_smul' := fun r u ↦ by
        apply PeriodicSobolev.toLower_injective (Nat.zero_le 1)
        have h1 := (Classical.choose_spec (exists_mulOp1 f (r • u))).1
        have h2 := (Classical.choose_spec (exists_mulOp1 f u)).1
        rw [RingHom.id_apply, h1, map_smul, map_smul]
        conv_rhs => rw [map_smul, h2] }
    C fun u ↦ by
      have hCpos : 0 ≤ C := by
        dsimp only [C]
        have h1 : 0 ≤ agmonConstTwoPi * ‖PeriodicSobolev.toLower (Nat.le_succ 2) f‖ :=
          mul_nonneg agmonConstTwoPi_pos.le (norm_nonneg _)
        have h2 : 0 ≤ agmonConstTwoPi * ‖derivOp 2 f‖ :=
          mul_nonneg agmonConstTwoPi_pos.le (norm_nonneg _)
        linarith
      let fu := Classical.choose (exists_mulOp1 f u)
      have hfu1 : PeriodicSobolev.toLower (Nat.zero_le 1) fu =
          mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) f)
            (PeriodicSobolev.toLower (Nat.zero_le 1) u) :=
        (Classical.choose_spec (exists_mulOp1 f u)).1
      have hfu2 : derivOp 0 fu =
          mulOp0 (derivOp 2 f) (PeriodicSobolev.toLower (Nat.zero_le 1) u) +
            mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) f) (derivOp 0 u) :=
        (Classical.choose_spec (exists_mulOp1 f u)).2
      have hsq : ‖fu‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
        have hsum_fu : ‖fu‖ ^ 2 =
            ‖PeriodicSobolev.toLower (Nat.zero_le 1) fu‖ ^ 2 + ‖derivOp 0 fu‖ ^ 2 := by
          rw [PeriodicSobolev.norm_sq_eq_tsum, PeriodicSobolev.norm_sq_eq_tsum,
            PeriodicSobolev.norm_sq_eq_tsum, ← mul_add, ← Summable.tsum_add]
          · congr 1
            refine tsum_congr fun k ↦ ?_
            simp only [PeriodicSobolev.val_toLower, torusCosCoeff_derivOp, torusSinCoeff_derivOp,
              periodicFreqSq_two_pi, pow_one, pow_zero, one_mul]
            ring
          · exact ((memPeriodicSobolev_iff (2 * Real.pi) 0 _).1
              (PeriodicSobolev.toLower (Nat.zero_le 1) fu).mem).congr fun k ↦ by
              simp [pow_zero]
          · exact ((memPeriodicSobolev_iff (2 * Real.pi) 0 _).1 (derivOp 0 fu).mem).congr fun k ↦ by
              simp [pow_zero]
        have hsum_u : ‖u‖ ^ 2 =
            ‖PeriodicSobolev.toLower (Nat.zero_le 1) u‖ ^ 2 + ‖derivOp 0 u‖ ^ 2 := by
          rw [PeriodicSobolev.norm_sq_eq_tsum, PeriodicSobolev.norm_sq_eq_tsum,
            PeriodicSobolev.norm_sq_eq_tsum, ← mul_add, ← Summable.tsum_add]
          · congr 1
            refine tsum_congr fun k ↦ ?_
            simp only [PeriodicSobolev.val_toLower, torusCosCoeff_derivOp, torusSinCoeff_derivOp,
              periodicFreqSq_two_pi, pow_one, pow_zero, one_mul]
            ring
          · exact ((memPeriodicSobolev_iff (2 * Real.pi) 0 _).1
              (PeriodicSobolev.toLower (Nat.zero_le 1) u).mem).congr fun k ↦ by
              simp [pow_zero]
          · exact ((memPeriodicSobolev_iff (2 * Real.pi) 0 _).1 (derivOp 0 u).mem).congr fun k ↦ by
              simp [pow_zero]
        have hb1 : ‖PeriodicSobolev.toLower (Nat.zero_le 1) fu‖ ≤
            ‖mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) f)‖ *
              ‖PeriodicSobolev.toLower (Nat.zero_le 1) u‖ := by
          rw [hfu1]
          exact ContinuousLinearMap.le_opNorm _ _
        have hb2 : ‖derivOp 0 fu‖ ≤
            ‖mulOp0 (derivOp 2 f)‖ * ‖PeriodicSobolev.toLower (Nat.zero_le 1) u‖ +
              ‖mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) f)‖ * ‖derivOp 0 u‖ := by
          rw [hfu2]
          exact (norm_add_le _ _).trans
            (add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _))
        have hn1 : ‖mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) f)‖ ≤
            agmonConstTwoPi * ‖PeriodicSobolev.toLower (Nat.le_succ 2) f‖ :=
          LinearMap.mkContinuous_norm_le _
            (mul_nonneg agmonConstTwoPi_pos.le (norm_nonneg _)) _
        have hn2 : ‖mulOp0 (derivOp 2 f)‖ ≤ agmonConstTwoPi * ‖derivOp 2 f‖ :=
          LinearMap.mkContinuous_norm_le _
            (mul_nonneg agmonConstTwoPi_pos.le (norm_nonneg _)) _
        have hu0 : ‖PeriodicSobolev.toLower (Nat.zero_le 1) u‖ ≤ ‖u‖ :=
          PeriodicSobolev.norm_toLower_le _ u
        have hdu0 : ‖derivOp 0 u‖ ≤ ‖u‖ := by
          have : ‖derivOp 0 u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
            rw [hsum_u]; linarith [sq_nonneg ‖PeriodicSobolev.toLower (Nat.zero_le 1) u‖]
          nlinarith [norm_nonneg (derivOp 0 u), norm_nonneg u]
        have hA : ‖PeriodicSobolev.toLower (Nat.zero_le 1) fu‖ ≤ (C / 2) * ‖u‖ := by
          have : ‖mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) f)‖ ≤ C / 2 := by
            dsimp only [C]
            have h0 : 0 ≤ agmonConstTwoPi * ‖derivOp 2 f‖ :=
              mul_nonneg agmonConstTwoPi_pos.le (norm_nonneg _)
            linarith
          exact hb1.trans (mul_le_mul this hu0 (norm_nonneg _) (by linarith))
        have hB : ‖derivOp 0 fu‖ ≤ (C / 2) * ‖u‖ := by
          have : ‖mulOp0 (derivOp 2 f)‖ +
              ‖mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) f)‖ ≤ C / 2 := by
            dsimp only [C]; linarith
          calc
            ‖derivOp 0 fu‖ ≤ ‖mulOp0 (derivOp 2 f)‖ * ‖u‖ +
                ‖mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) f)‖ * ‖u‖ :=
              hb2.trans (add_le_add
                (mul_le_mul_of_nonneg_left hu0 (norm_nonneg _))
                (mul_le_mul_of_nonneg_left hdu0 (norm_nonneg _)))
            _ = (‖mulOp0 (derivOp 2 f)‖ +
                  ‖mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) f)‖) * ‖u‖ := by ring
            _ ≤ (C / 2) * ‖u‖ := mul_le_mul_of_nonneg_right this (norm_nonneg u)
        rw [hsum_fu]
        have hA2 : ‖PeriodicSobolev.toLower (Nat.zero_le 1) fu‖ ^ 2 ≤ ((C / 2) * ‖u‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hA 2
        have hB2 : ‖derivOp 0 fu‖ ^ 2 ≤ ((C / 2) * ‖u‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hB 2
        nlinarith [sq_nonneg (C * ‖u‖)]
      change ‖fu‖ ≤ C * ‖u‖
      nlinarith [norm_nonneg fu, mul_nonneg hCpos (norm_nonneg u)]

/-- `toLower (0 ≤ 1) (mulOp1 f u) = mulOp0 (toLower (2 ≤ 3) f) (toLower (0 ≤ 1) u)`. -/
@[simp]
theorem toLower_mulOp1 (f : Hper 3) (u : Hper 1) :
    PeriodicSobolev.toLower (Nat.zero_le 1) (mulOp1 f u) =
      mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) f)
        (PeriodicSobolev.toLower (Nat.zero_le 1) u) := by
  dsimp only [mulOp1, LinearMap.mkContinuous_apply]
  exact (Classical.choose_spec (exists_mulOp1 f u)).1

/-- Leibniz product rule on `Hper 1`: `derivOp 0 (mulOp1 f u)` equals the product derivative. -/
@[simp]
theorem derivOp_mulOp1 (f : Hper 3) (u : Hper 1) :
    derivOp 0 (mulOp1 f u) =
      mulOp0 (derivOp 2 f) (PeriodicSobolev.toLower (Nat.zero_le 1) u) +
        mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) f) (derivOp 0 u) := by
  dsimp only [mulOp1, LinearMap.mkContinuous_apply]
  exact (Classical.choose_spec (exists_mulOp1 f u)).2

end Papers.arxiv_2503_15713
