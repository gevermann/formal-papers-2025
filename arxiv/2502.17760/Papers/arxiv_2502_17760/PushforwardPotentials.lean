module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongwei Chen, "Probabilistic Dual Frames
   and Minimization of Dual Frame Potentials", arXiv:2502.17760,
   https://arxiv.org/abs/2502.17760, DOI: https://doi.org/10.1007/s00041-025-10227-x. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17760.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Support

/-!
# Pushforward Probabilistic Dual Frame Potentials

This module formalizes the finite dual frame potential lower bound, unitary invariance of
probabilistic dual frames and potentials, the least $L^2$-energy characterization of the canonical
dual frame, the sharp minimization of the probabilistic dual frame potential over pushforward dual
frames, and the sharp $2p$-potential and essential-supremum bounds, all under standard Lean axioms.

## Main declarations

- `isUnit_frameOperator_of_isFiniteFrame`, `IsFiniteDualFrame.sum_inner_smul_swap`,
  `finiteDualFrame_sum_inner_eq_finrank`, `finiteDualFrame_sum_norm_inner_sq_ge`,
  `finiteDualFrame_sum_norm_inner_sq_eq_iff`, `finiteFrame_least_energy`,
  `finiteDualFramePotential_ge_finrank`, `finiteDualFramePotential_eq_finrank_iff`.
- `hasProbFrameBounds_map_linearIsometryEquiv`, `isProbFrame_map_linearIsometryEquiv`,
  `isProbDualFrameWrt_map_linearIsometryEquiv`, `isProbDualFrame_map_linearIsometryEquiv`,
  `probDualFramePotential_map_linearIsometryEquiv`.
- `dualEnergy_pythagorean`, `dualEnergy_ge`, `dualEnergy_eq_iff`.
- `probDualFramePotential_canonicalDual`,
  `integrable_inner_probFrameOp_sub_canonicalDualOp`,
  `probDualFramePotential_pushforward_eq_finrank_add`,
  `probDualFramePotential_pushforward_ge_finrank`,
  `probDualFramePotential_pushforward_eq_finrank_iff`.
- `probDualFramePotentialENN_map`, `probDualFramePotentialENN_pushforward_ge`,
  `probDualFramePotentialENN_pushforward_gt`, `essSup_pushforward_gt`,
  `probDualFramePotential_pushforward_rpow_ge`, `probDualFramePotential_pushforward_rpow_gt`.

## Source correspondence

- Section 1 & Section 2 finite dual frame remarks (`JFAA_25034FIN.tex:107-109, 289-300`,
  `arXiv:2502.17760`): `IsFiniteDualFrame.sum_inner_smul_swap`,
  `finiteDualFrame_sum_inner_eq_finrank`, `finiteDualFrame_sum_norm_inner_sq_ge`,
  `finiteDualFrame_sum_norm_inner_sq_eq_iff`.
- Theorem 3.1 (`FiniteDualPotential`, `JFAA_25034FIN.tex:408-432`, `arXiv:2502.17760`):
  `finiteFrame_least_energy`, `finiteDualFramePotential_ge_finrank`,
  `finiteDualFramePotential_eq_finrank_iff`.
- Lemma 3.3 (`JFAA_25034FIN.tex:450-478`, `arXiv:2502.17760`):
  `hasProbFrameBounds_map_linearIsometryEquiv`, `isProbFrame_map_linearIsometryEquiv`,
  `isProbDualFrameWrt_map_linearIsometryEquiv`, `isProbDualFrame_map_linearIsometryEquiv`,
  `probDualFramePotential_map_linearIsometryEquiv`.
- Proposition 3.4 (`DualEnergy`, `JFAA_25034FIN.tex:483-530`, `arXiv:2502.17760`):
  `dualEnergy_pythagorean`, `dualEnergy_ge`, `dualEnergy_eq_iff`.
- Theorem 3.5 (`DualFramePotential`, `JFAA_25034FIN.tex:536-575`, `arXiv:2502.17760`):
  `probDualFramePotential_canonicalDual`, `probDualFramePotential_pushforward_eq_finrank_add`,
  `probDualFramePotential_pushforward_ge_finrank`,
  `probDualFramePotential_pushforward_eq_finrank_iff`.
- Corollary 3.6 (`2pDualPotential`, `JFAA_25034FIN.tex:579-608`, `arXiv:2502.17760`):
  `probDualFramePotentialENN_pushforward_ge`, `probDualFramePotentialENN_pushforward_gt`,
  `essSup_pushforward_gt`, `probDualFramePotential_pushforward_rpow_ge`,
  `probDualFramePotential_pushforward_rpow_gt`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17760

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

section FiniteDualPotential

variable {ι : Type*} [Fintype ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- The frame operator of a finite frame on a finite-dimensional complex inner product space
is an invertible endomorphism. -/
theorem isUnit_frameOperator_of_isFiniteFrame {f : ι → H} (hf : IsFiniteFrame f) :
    IsUnit (TauCeti.frameOperator ℂ f) := by
  rcases (isFiniteFrame_iff f).mp hf with ⟨A, B, hA, _, hbound⟩
  rw [Module.End.isUnit_iff]
  have hinj : Function.Injective (TauCeti.frameOperator ℂ f) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hre : RCLike.re ⟪TauCeti.frameOperator ℂ f x, x⟫_ℂ = ∑ i, ‖⟪f i, x⟫_ℂ‖ ^ 2 :=
      TauCeti.re_inner_frameOperator_apply_self f x
    rw [hx, inner_zero_left, map_zero] at hre
    have hle : A * ‖x‖ ^ 2 ≤ 0 := by linarith [(hbound x).1]
    have hnorm : ‖x‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hA
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm (sq_nonneg ‖x‖)))
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

private theorem frameOperator_ringInverse_apply {f : ι → H} (hf : IsFiniteFrame f) (x : H) :
    TauCeti.frameOperator ℂ f (Ring.inverse (TauCeti.frameOperator ℂ f) x) = x := by
  have hU := isUnit_frameOperator_of_isFiniteFrame hf
  have h := congrArg (fun L : Module.End ℂ H ↦ L x) (Ring.mul_inverse_cancel _ hU)
  simpa [mul_apply_eq_comp] using h

private theorem isSymmetric_ringInverse_frameOperator {f : ι → H} (hf : IsFiniteFrame f) :
    (Ring.inverse (TauCeti.frameOperator ℂ f)).IsSymmetric := by
  intro x y
  set S := TauCeti.frameOperator ℂ f
  set Sinv := Ring.inverse S
  calc
    ⟪Sinv x, y⟫_ℂ = ⟪Sinv x, S (Sinv y)⟫_ℂ := by
      rw [frameOperator_ringInverse_apply hf]
    _ = ⟪S (Sinv x), Sinv y⟫_ℂ :=
      (TauCeti.isSymmetric_frameOperator f (Sinv x) (Sinv y)).symm
    _ = ⟪x, Sinv y⟫_ℂ := by
      rw [frameOperator_ringInverse_apply hf]

/-- Least $\ell^2$-energy Pythagorean decomposition for finite frame representations:
among all coefficient sequences representing `x`, the canonical dual coefficients minimize the
$\ell^2$-energy. -/
theorem finiteFrame_least_energy {f : ι → H} (hf : IsFiniteFrame f) (x : H) (c : ι → ℂ)
    (hrep : ∑ i, c i • f i = x) :
    ∑ i, ‖c i‖ ^ 2 =
      ∑ i, ‖⟪Ring.inverse (TauCeti.frameOperator ℂ f) (f i), x⟫_ℂ‖ ^ 2 +
        ∑ i, ‖c i - ⟪Ring.inverse (TauCeti.frameOperator ℂ f) (f i), x⟫_ℂ‖ ^ 2 := by
  set S := TauCeti.frameOperator ℂ f
  set Sinv := Ring.inverse S
  set a : ι → ℂ := fun i ↦ ⟪Sinv (f i), x⟫_ℂ
  set d : ι → ℂ := fun i ↦ c i - a i
  have ha_rep : ∑ i, a i • f i = x := by
    have h1 : ∑ i, a i • f i = ∑ i, ⟪f i, Sinv x⟫_ℂ • f i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show a i = ⟪Sinv (f i), x⟫_ℂ from rfl, isSymmetric_ringInverse_frameOperator hf]
    rw [h1, ← TauCeti.frameOperator_apply, frameOperator_ringInverse_apply hf]
  have hd_rep : ∑ i, d i • f i = 0 := by
    have h1 : ∑ i, d i • f i = ∑ i, c i • f i - ∑ i, a i • f i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [d, sub_smul]
    rw [h1, hrep, ha_rep, sub_self]
  have horth : ∑ i, ⟪a i, d i⟫_ℂ = 0 := by
    have h1 : ∑ i, ⟪a i, d i⟫_ℂ = ∑ i, ⟪Sinv x, d i • f i⟫_ℂ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.inner_apply, inner_smul_right]
      have hconj : starRingEnd ℂ (a i) = ⟪Sinv x, f i⟫_ℂ := by
        calc
          starRingEnd ℂ (⟪Sinv (f i), x⟫_ℂ) = ⟪x, Sinv (f i)⟫_ℂ := inner_conj_symm _ _
          _ = ⟪Sinv x, f i⟫_ℂ := (isSymmetric_ringInverse_frameOperator hf x (f i)).symm
      rw [hconj, mul_comm]
    rw [h1, ← inner_sum, hd_rep, inner_zero_right]
  have hpt : ∀ i, ‖c i‖ ^ 2 = ‖a i‖ ^ 2 + 2 * (⟪a i, d i⟫_ℂ).re + ‖d i‖ ^ 2 := fun i ↦ by
    have hci : c i = a i + d i := by simp [d]
    rw [hci, norm_add_sq (𝕜 := ℂ)]
    rfl
  calc
    ∑ i, ‖c i‖ ^ 2 = ∑ i, (‖a i‖ ^ 2 + 2 * (⟪a i, d i⟫_ℂ).re + ‖d i‖ ^ 2) :=
      Finset.sum_congr rfl fun i _ ↦ hpt i
    _ = ∑ i, ‖a i‖ ^ 2 + 2 * (∑ i, (⟪a i, d i⟫_ℂ).re) + ∑ i, ‖d i‖ ^ 2 := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = ∑ i, ‖a i‖ ^ 2 + 2 * (∑ i, ⟪a i, d i⟫_ℂ).re + ∑ i, ‖d i‖ ^ 2 := by
      rw [Complex.re_sum]
    _ = ∑ i, ‖a i‖ ^ 2 + ∑ i, ‖d i‖ ^ 2 := by
      rw [horth, Complex.zero_re, mul_zero, add_zero]

private theorem finiteDualFramePotential_canonical {f : ι → H} (hf : IsFiniteFrame f) :
    ∑ i, ∑ j, ‖⟪Ring.inverse (TauCeti.frameOperator ℂ f) (f j), f i⟫_ℂ‖ ^ 2 =
      (Module.finrank ℂ H : ℝ) := by
  set S := TauCeti.frameOperator ℂ f
  set Sinv := Ring.inverse S
  let b := stdOrthonormalBasis ℂ H
  have hinner : ∀ j, ∑ i, ‖⟪Sinv (f j), f i⟫_ℂ‖ ^ 2 = (⟪Sinv (f j), f j⟫_ℂ).re := fun j ↦ by
    have h1 : ∑ i, ‖⟪Sinv (f j), f i⟫_ℂ‖ ^ 2 = ∑ i, ‖⟪f i, Sinv (f j)⟫_ℂ‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_inner_symm]
    rw [h1, ← TauCeti.re_inner_frameOperator_apply_self f (Sinv (f j)),
      frameOperator_ringInverse_apply hf]
    simpa [RCLike.re_to_complex] using (inner_re_symm (𝕜 := ℂ) (f j) (Sinv (f j)))
  have htrace : ∑ j, ⟪Sinv (f j), f j⟫_ℂ = (Module.finrank ℂ H : ℂ) := by
    have hb : ∀ k, ⟪b k, b k⟫_ℂ = ∑ j, ⟪Sinv (f j), b k⟫_ℂ * ⟪b k, f j⟫_ℂ := fun k ↦ by
      calc
        ⟪b k, b k⟫_ℂ = ⟪b k, S (Sinv (b k))⟫_ℂ := by
          rw [frameOperator_ringInverse_apply hf]
        _ = ⟪b k, ∑ j, ⟪f j, Sinv (b k)⟫_ℂ • f j⟫_ℂ := by
          rw [TauCeti.frameOperator_apply]
        _ = ∑ j, ⟪f j, Sinv (b k)⟫_ℂ * ⟪b k, f j⟫_ℂ := by
          rw [inner_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [inner_smul_right]
        _ = ∑ j, ⟪Sinv (f j), b k⟫_ℂ * ⟪b k, f j⟫_ℂ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [isSymmetric_ringInverse_frameOperator hf]
    calc
      ∑ j, ⟪Sinv (f j), f j⟫_ℂ = ∑ j, ∑ k, ⟪Sinv (f j), b k⟫_ℂ * ⟪b k, f j⟫_ℂ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact (b.sum_inner_mul_inner (Sinv (f j)) (f j)).symm
      _ = ∑ k, ∑ j, ⟪Sinv (f j), b k⟫_ℂ * ⟪b k, f j⟫_ℂ := Finset.sum_comm
      _ = ∑ k, ⟪b k, b k⟫_ℂ := Finset.sum_congr rfl fun k _ ↦ (hb k).symm
      _ = ∑ _k : Fin (Module.finrank ℂ H), (1 : ℂ) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one k]
        simp
      _ = (Module.finrank ℂ H : ℂ) := by simp
  calc
    ∑ i, ∑ j, ‖⟪Sinv (f j), f i⟫_ℂ‖ ^ 2 = ∑ j, ∑ i, ‖⟪Sinv (f j), f i⟫_ℂ‖ ^ 2 :=
      Finset.sum_comm
    _ = ∑ j, (⟪Sinv (f j), f j⟫_ℂ).re := Finset.sum_congr rfl fun j _ ↦ hinner j
    _ = (∑ j, ⟪Sinv (f j), f j⟫_ℂ).re := (Complex.re_sum _ _).symm
    _ = (Module.finrank ℂ H : ℝ) := by rw [htrace]; simp

private theorem finiteDualFramePotential_eq_finrank_add {f g : ι → H}
    (hfg : IsFiniteDualFrame f g) :
    finiteDualFramePotential f g =
      (Module.finrank ℂ H : ℝ) +
        ∑ j, ∑ i, ‖⟪f i, g j - Ring.inverse (TauCeti.frameOperator ℂ f) (f j)⟫_ℂ‖ ^ 2 := by
  rcases (isFiniteDualFrame_iff f g).mp hfg with ⟨hf, hrecon⟩
  set S := TauCeti.frameOperator ℂ f
  set Sinv := Ring.inverse S
  have hrow : ∀ i, ∑ j, ‖⟪f i, g j⟫_ℂ‖ ^ 2 =
      ∑ j, ‖⟪Sinv (f j), f i⟫_ℂ‖ ^ 2 + ∑ j, ‖⟪f i, g j - Sinv (f j)⟫_ℂ‖ ^ 2 := fun i ↦ by
    have hle := finiteFrame_least_energy hf (f i) (fun j ↦ ⟪g j, f i⟫_ℂ) (hrecon (f i))
    have hlhs : ∑ j, ‖⟪f i, g j⟫_ℂ‖ ^ 2 = ∑ j, ‖⟪g j, f i⟫_ℂ‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [norm_inner_symm]
    have hrhs : ∑ j, ‖⟪g j, f i⟫_ℂ - ⟪Sinv (f j), f i⟫_ℂ‖ ^ 2 =
        ∑ j, ‖⟪f i, g j - Sinv (f j)⟫_ℂ‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← inner_sub_left, norm_inner_symm]
    rw [hlhs, hle, hrhs]
  calc
    finiteDualFramePotential f g = ∑ i, ∑ j, ‖⟪f i, g j⟫_ℂ‖ ^ 2 :=
      finiteDualFramePotential_def f g
    _ = ∑ i, (∑ j, ‖⟪Sinv (f j), f i⟫_ℂ‖ ^ 2 + ∑ j, ‖⟪f i, g j - Sinv (f j)⟫_ℂ‖ ^ 2) :=
      Finset.sum_congr rfl fun i _ ↦ hrow i
    _ = (∑ i, ∑ j, ‖⟪Sinv (f j), f i⟫_ℂ‖ ^ 2) +
        (∑ i, ∑ j, ‖⟪f i, g j - Sinv (f j)⟫_ℂ‖ ^ 2) := Finset.sum_add_distrib
    _ = (Module.finrank ℂ H : ℝ) + ∑ j, ∑ i, ‖⟪f i, g j - Sinv (f j)⟫_ℂ‖ ^ 2 := by
      rw [finiteDualFramePotential_canonical hf, Finset.sum_comm]

/-- The finite dual frame potential of any dual pair on $H$ is bounded below by
$\dim_{\mathbb{C}} H$. -/
theorem finiteDualFramePotential_ge_finrank {f g : ι → H} (hfg : IsFiniteDualFrame f g) :
    (Module.finrank ℂ H : ℝ) ≤ finiteDualFramePotential f g := by
  rw [finiteDualFramePotential_eq_finrank_add hfg]
  have hnn : 0 ≤ ∑ j, ∑ i, ‖⟪f i, g j - Ring.inverse (TauCeti.frameOperator ℂ f) (f j)⟫_ℂ‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- The finite dual frame potential achieves its minimum $\dim_{\mathbb{C}} H$ if and only if
`g` is the canonical dual frame of `f`. -/
theorem finiteDualFramePotential_eq_finrank_iff {f g : ι → H} (hfg : IsFiniteDualFrame f g) :
    finiteDualFramePotential f g = (Module.finrank ℂ H : ℝ) ↔
      ∀ j, g j = Ring.inverse (TauCeti.frameOperator ℂ f) (f j) := by
  set Sinv := Ring.inverse (TauCeti.frameOperator ℂ f)
  rw [finiteDualFramePotential_eq_finrank_add hfg, add_eq_left]
  constructor
  · intro hsum j
    have hterm : ∑ i, ‖⟪f i, g j - Sinv (f j)⟫_ℂ‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hsum j (Finset.mem_univ j)
    rcases (isFiniteFrame_iff f).mp ((isFiniteDualFrame_iff f g).mp hfg).1 with
      ⟨A, _, hA, _, hbound⟩
    have hle : A * ‖g j - Sinv (f j)‖ ^ 2 ≤ 0 := by
      have := (hbound (g j - Sinv (f j))).1
      linarith
    have hnorm : ‖g j - Sinv (f j)‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hA
    have hzero : g j - Sinv (f j) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm (sq_nonneg _)))
    exact sub_eq_zero.mp hzero
  · intro hg
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hg j, sub_self, inner_zero_right, norm_zero, zero_pow two_ne_zero]

omit [FiniteDimensional ℂ H] in
/-- Symmetric reconstruction identity for finite dual frames: if
$\sum_i \langle g_i, x \rangle f_i = x$ for all $x \in H$, then
$\sum_i \langle f_i, x \rangle g_i = x$ for all $x \in H$. -/
theorem IsFiniteDualFrame.sum_inner_smul_swap {f g : ι → H} (hfg : IsFiniteDualFrame f g)
    (x : H) :
    ∑ i, ⟪f i, x⟫_ℂ • g i = x := by
  apply ext_inner_left ℂ
  intro y
  rw [inner_sum]
  calc
    ∑ i, ⟪y, ⟪f i, x⟫_ℂ • g i⟫_ℂ = ∑ i, ⟪⟪g i, y⟫_ℂ • f i, x⟫_ℂ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_right, inner_smul_left, inner_conj_symm y (g i), mul_comm]
    _ = ⟪∑ i, ⟪g i, y⟫_ℂ • f i, x⟫_ℂ := (sum_inner _ _ _).symm
    _ = ⟪y, x⟫_ℂ := by rw [((isFiniteDualFrame_iff f g).mp hfg).2 y]

/-- Trace identity for finite dual frames:
$\sum_i \langle f_i, g_i \rangle = \dim_{\mathbb{C}} H$. -/
theorem finiteDualFrame_sum_inner_eq_finrank {f g : ι → H} (hfg : IsFiniteDualFrame f g) :
    ∑ i, ⟪f i, g i⟫_ℂ = (Module.finrank ℂ H : ℂ) := by
  let b := stdOrthonormalBasis ℂ H
  have hrec := ((isFiniteDualFrame_iff f g).mp hfg).2
  have hb : ∀ k : Fin (Module.finrank ℂ H),
      ⟪b k, b k⟫_ℂ = ∑ i, ⟪g i, b k⟫_ℂ * ⟪b k, f i⟫_ℂ := fun k ↦ by
    calc
      ⟪b k, b k⟫_ℂ = ⟪b k, ∑ i, ⟪g i, b k⟫_ℂ • f i⟫_ℂ := by rw [hrec (b k)]
      _ = ∑ i, ⟪g i, b k⟫_ℂ * ⟪b k, f i⟫_ℂ := by
        rw [inner_sum]
        exact Finset.sum_congr rfl fun i _ ↦ inner_smul_right _ _ _
  have hgf : ∑ i, ⟪g i, f i⟫_ℂ = (Module.finrank ℂ H : ℂ) := by
    calc
      ∑ i, ⟪g i, f i⟫_ℂ = ∑ i, ∑ k, ⟪g i, b k⟫_ℂ * ⟪b k, f i⟫_ℂ :=
        Finset.sum_congr rfl fun i _ ↦ (b.sum_inner_mul_inner (g i) (f i)).symm
      _ = ∑ k, ∑ i, ⟪g i, b k⟫_ℂ * ⟪b k, f i⟫_ℂ := Finset.sum_comm
      _ = ∑ k, ⟪b k, b k⟫_ℂ := Finset.sum_congr rfl fun k _ ↦ (hb k).symm
      _ = ∑ _k : Fin (Module.finrank ℂ H), (1 : ℂ) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one k]
        simp
      _ = (Module.finrank ℂ H : ℂ) := by simp
  have hconj := congrArg (starRingEnd ℂ) hgf
  simpa only [map_sum, inner_conj_symm, map_natCast] using hconj

private theorem finiteDualFrame_sum_norm_inner_sub_sq {f g : ι → H} [Nonempty ι]
    (hfg : IsFiniteDualFrame f g) :
    ∑ i, ‖⟪f i, g i⟫_ℂ - Complex.ofReal ((Module.finrank ℂ H : ℝ) / (Fintype.card ι : ℝ))‖ ^ 2 =
      ∑ i, ‖⟪f i, g i⟫_ℂ‖ ^ 2 - (Module.finrank ℂ H : ℝ) ^ 2 / (Fintype.card ι : ℝ) := by
  set n : ℝ := (Module.finrank ℂ H : ℝ)
  set N : ℝ := (Fintype.card ι : ℝ)
  set c : ℝ := n / N
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hpt : ∀ i : ι,
      ‖⟪f i, g i⟫_ℂ - Complex.ofReal c‖ ^ 2 =
        ‖⟪f i, g i⟫_ℂ‖ ^ 2 - 2 * c * (⟪f i, g i⟫_ℂ).re + c ^ 2 := fun i ↦ by
    have hsub : ⟪f i, g i⟫_ℂ - Complex.ofReal c = ⟪f i, g i⟫_ℂ + (-Complex.ofReal c) :=
      sub_eq_add_neg _ _
    rw [hsub, norm_add_sq (𝕜 := ℂ), norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hre : RCLike.re ⟪⟪f i, g i⟫_ℂ, -Complex.ofReal c⟫_ℂ = -c * (⟪f i, g i⟫_ℂ).re := by
      rw [RCLike.re_to_complex, RCLike.inner_apply, neg_mul, Complex.neg_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re]
      ring
    rw [hre]
    ring
  have hsum_re : ∑ i, (⟪f i, g i⟫_ℂ).re = n := by
    rw [← Complex.re_sum, finiteDualFrame_sum_inner_eq_finrank hfg]
    simp [n]
  calc
    ∑ i, ‖⟪f i, g i⟫_ℂ - Complex.ofReal c‖ ^ 2
        = ∑ i, (‖⟪f i, g i⟫_ℂ‖ ^ 2 - 2 * c * (⟪f i, g i⟫_ℂ).re + c ^ 2) :=
      Finset.sum_congr rfl fun i _ ↦ hpt i
    _ = ∑ i, ‖⟪f i, g i⟫_ℂ‖ ^ 2 - 2 * c * (∑ i, (⟪f i, g i⟫_ℂ).re) + N * c ^ 2 := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
    _ = ∑ i, ‖⟪f i, g i⟫_ℂ‖ ^ 2 - n ^ 2 / N := by
      rw [hsum_re]
      dsimp only [c]
      field_simp [hN.ne']
      ring

/-- Diagonal cross-inner-product lower bound for finite dual frames:
$\sum_{i=1}^N \lvert \langle f_i, g_i \rangle \rvert^2 \ge (\dim_{\mathbb{C}} H)^2 / N$. -/
theorem finiteDualFrame_sum_norm_inner_sq_ge {f g : ι → H} [Nonempty ι]
    (hfg : IsFiniteDualFrame f g) :
    (Module.finrank ℂ H : ℝ) ^ 2 / (Fintype.card ι : ℝ) ≤ ∑ i, ‖⟪f i, g i⟫_ℂ‖ ^ 2 := by
  have hnn : 0 ≤ ∑ i,
      ‖⟪f i, g i⟫_ℂ - Complex.ofReal ((Module.finrank ℂ H : ℝ) / (Fintype.card ι : ℝ))‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [finiteDualFrame_sum_norm_inner_sub_sq hfg] at hnn
  linarith

/-- Equality holds in the diagonal cross-inner-product bound for finite dual frames if and only if
$\langle f_i, g_i \rangle = (\dim_{\mathbb{C}} H) / N$ for every $i$. -/
theorem finiteDualFrame_sum_norm_inner_sq_eq_iff {f g : ι → H} [Nonempty ι]
    (hfg : IsFiniteDualFrame f g) :
    ∑ i, ‖⟪f i, g i⟫_ℂ‖ ^ 2 = (Module.finrank ℂ H : ℝ) ^ 2 / (Fintype.card ι : ℝ) ↔
      ∀ i, ⟪f i, g i⟫_ℂ = Complex.ofReal ((Module.finrank ℂ H : ℝ) / (Fintype.card ι : ℝ)) := by
  set c : ℂ := Complex.ofReal ((Module.finrank ℂ H : ℝ) / (Fintype.card ι : ℝ))
  have hident := finiteDualFrame_sum_norm_inner_sub_sq hfg
  constructor
  · intro heq i
    have hzero : ∑ j, ‖⟪f j, g j⟫_ℂ - c‖ ^ 2 = 0 := by linarith
    have hi : ‖⟪f i, g i⟫_ℂ - c‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hzero i (Finset.mem_univ i)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hi))
  · intro hall
    have hzero : ∑ j, ‖⟪f j, g j⟫_ℂ - c‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hall j, sub_self, norm_zero, zero_pow two_ne_zero]
    linarith

end FiniteDualPotential

section UnitaryInvariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
/-- Pushing forward a probabilistic frame by a linear isometry equivalence preserves its frame
bounds `(A, B)`. -/
theorem hasProbFrameBounds_map_linearIsometryEquiv {A B : ℝ} {μ : Measure E}
    (hμ : HasProbFrameBounds A B μ) (U : E ≃ₗᵢ[ℝ] E) :
    HasProbFrameBounds A B (μ.map U) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let UL : E →L[ℝ] E := U.toLinearIsometry.toContinuousLinearMap
  have hprob : IsProbabilityMeasure (μ.map U) :=
    (Measure.isProbabilityMeasure_map_iff U.continuous.aemeasurable).2 inferInstance
  have hmom : TauCeti.HasFiniteMoment 2 (μ.map U) :=
    hasFiniteMoment_map_clm hμ.hasFiniteMoment UL
  rw [hasProbFrameBounds_iff]
  refine ⟨hprob, hmom, hμ.lower_pos, hμ.lower_le_upper, fun x ↦ ?_⟩
  have hint : ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂(μ.map U) = ∫ y, ⟪U.symm x, y⟫_ℝ ^ 2 ∂μ := by
    rw [integral_map U.continuous.aemeasurable
      ((continuous_inner.comp (continuous_const.prodMk continuous_id)).pow 2).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have hinner : ⟪x, U y⟫_ℝ = ⟪U.symm x, y⟫_ℝ := by
      conv_lhs => rw [← U.apply_symm_apply x]
      exact U.inner_map_map (U.symm x) y
    rw [hinner]
  rw [hint, ← U.symm.norm_map x]
  exact ⟨hμ.lower_bound (U.symm x), hμ.upper_bound (U.symm x)⟩

omit [FiniteDimensional ℝ E] in
/-- Pushing forward a probabilistic frame by a linear isometry equivalence yields a probabilistic
frame. -/
theorem isProbFrame_map_linearIsometryEquiv {μ : Measure E} (hμ : IsProbFrame μ)
    (U : E ≃ₗᵢ[ℝ] E) :
    IsProbFrame (μ.map U) := by
  rcases (isProbFrame_iff μ).mp hμ with ⟨A, B, hAB⟩
  exact (hasProbFrameBounds_map_linearIsometryEquiv hAB U).isProbFrame

/-- Pushing forward a probabilistic dual frame pair and its witnessing coupling by a linear
isometry equivalence preserves the dual frame relation. -/
theorem isProbDualFrameWrt_map_linearIsometryEquiv {μ ν : Measure E} {γ : Measure (E × E)}
    (h : IsProbDualFrameWrt μ ν γ) (U : E ≃ₗᵢ[ℝ] E) :
    IsProbDualFrameWrt (μ.map U) (ν.map U) (γ.map (Prod.map U U)) := by
  have : IsProbabilityMeasure μ := h.isProbFrame.isProbabilityMeasure
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_right
  let UL : E →L[ℝ] E := U.toLinearIsometry.toContinuousLinearMap
  have hprobμ : IsProbabilityMeasure (μ.map U) :=
    (Measure.isProbabilityMeasure_map_iff U.continuous.aemeasurable).2 inferInstance
  have hprobν : IsProbabilityMeasure (ν.map U) :=
    (Measure.isProbabilityMeasure_map_iff U.continuous.aemeasurable).2 inferInstance
  have hmomμ : TauCeti.HasFiniteMoment 2 (μ.map U) :=
    hasFiniteMoment_map_clm h.isProbFrame.hasFiniteMoment UL
  have hmomν : TauCeti.HasFiniteMoment 2 (ν.map U) :=
    hasFiniteMoment_map_clm h.hasFiniteMoment_right UL
  have hmeasUU : Measurable (Prod.map (U : E → E) (U : E → E)) :=
    (U.continuous.measurable.comp measurable_fst).prodMk
      (U.continuous.measurable.comp measurable_snd)
  have hcoup : TauCeti.IsCoupling (γ.map (Prod.map U U)) (μ.map U) (ν.map U) := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, Measure.map_map measurable_fst hmeasUU]
      have hcomp : Prod.fst ∘ Prod.map (U : E → E) (U : E → E) = (U : E → E) ∘ Prod.fst := rfl
      rw [hcomp, ← Measure.map_map U.continuous.measurable measurable_fst, ← Measure.fst,
        h.isCoupling.fst_eq]
    · rw [Measure.snd, Measure.map_map measurable_snd hmeasUU]
      have hcomp : Prod.snd ∘ Prod.map (U : E → E) (U : E → E) = (U : E → E) ∘ Prod.snd := rfl
      rw [hcomp, ← Measure.map_map U.continuous.measurable measurable_snd, ← Measure.snd,
        h.isCoupling.snd_eq]
  rw [isProbDualFrameWrt_iff]
  refine ⟨isProbFrame_map_linearIsometryEquiv h.isProbFrame U, hprobν, hmomν, hcoup, ?_⟩
  ext f
  apply ext_inner_left ℝ
  intro g
  rw [inner_crossFrameOp_right hmomμ hmomν hcoup g f]
  have hcont : Continuous (fun p : E × E ↦ ⟪p.1, g⟫_ℝ * ⟪p.2, f⟫_ℝ) :=
    (continuous_inner.comp (continuous_fst.prodMk continuous_const)).mul
      (continuous_inner.comp (continuous_snd.prodMk continuous_const))
  rw [integral_map hmeasUU.aemeasurable hcont.aestronglyMeasurable]
  simp_rw [Prod.map_fst, Prod.map_snd]
  have hcongr : ∫ p, ⟪U p.1, g⟫_ℝ * ⟪U p.2, f⟫_ℝ ∂γ =
      ∫ p, ⟪p.1, U.symm g⟫_ℝ * ⟪p.2, U.symm f⟫_ℝ ∂γ := by
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    have h1 : ⟪U p.1, g⟫_ℝ = ⟪p.1, U.symm g⟫_ℝ := by
      conv_lhs => rw [← U.apply_symm_apply g]
      exact U.inner_map_map p.1 (U.symm g)
    have h2 : ⟪U p.2, f⟫_ℝ = ⟪p.2, U.symm f⟫_ℝ := by
      conv_lhs => rw [← U.apply_symm_apply f]
      exact U.inner_map_map p.2 (U.symm f)
    rw [h1, h2]
  rw [hcongr, ← inner_crossFrameOp_right h.isProbFrame.hasFiniteMoment h.hasFiniteMoment_right
    h.isCoupling (U.symm g) (U.symm f), h.crossFrameOp_eq_one, one_apply_eq_self,
    one_apply_eq_self, U.symm.inner_map_map]

/-- Pushing forward a probabilistic dual frame pair by a linear isometry equivalence preserves
probabilistic duality. -/
theorem isProbDualFrame_map_linearIsometryEquiv {μ ν : Measure E} (h : IsProbDualFrame μ ν)
    (U : E ≃ₗᵢ[ℝ] E) :
    IsProbDualFrame (μ.map U) (ν.map U) := by
  rcases (isProbDualFrame_iff μ ν).mp h with ⟨γ, hγ⟩
  exact (isProbDualFrameWrt_map_linearIsometryEquiv hγ U).isProbDualFrame

/-- The probabilistic dual frame potential is invariant under simultaneous pushforward by a
linear isometry equivalence. -/
theorem probDualFramePotential_map_linearIsometryEquiv {μ ν : Measure E}
    [IsFiniteMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ) (U : E ≃ₗᵢ[ℝ] E) :
    probDualFramePotential (μ.map U) (ν.map U) = probDualFramePotential μ ν := by
  let UL : E →L[ℝ] E := U.toLinearIsometry.toContinuousLinearMap
  have : IsFiniteMeasure (μ.map U) := Measure.isFiniteMeasure_map μ U
  have hmomμ : TauCeti.HasFiniteMoment 2 (μ.map U) := hasFiniteMoment_map_clm hμ UL
  rw [probDualFramePotential_eq_integral_inner_probFrameOp hmomμ,
    probDualFramePotential_eq_integral_inner_probFrameOp hμ]
  have hcont : Continuous (fun y : E ↦ ⟪y, probFrameOp (μ.map U) y⟫_ℝ) :=
    continuous_inner.comp (continuous_id.prodMk (probFrameOp (μ.map U)).continuous)
  rw [integral_map U.continuous.aemeasurable hcont.aestronglyMeasurable]
  have hS : probFrameOp (μ.map U) = UL ∘L probFrameOp μ ∘L UL.adjoint :=
    probFrameOp_map_clm hμ UL
  have hadj : ∀ y : E, UL.adjoint (U y) = y := fun y ↦ by
    apply ext_inner_left ℝ
    intro z
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact U.inner_map_map z y
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [hS, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hadj y]
  exact U.inner_map_map y (probFrameOp μ y)

end UnitaryInvariance

section DualEnergy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem integrable_smul_id_of_memLp {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) {ω : E → ℝ} (hω : MemLp ω 2 μ) :
    Integrable (fun x : E ↦ ω x • x) μ := by
  have hω2 : Integrable (fun x : E ↦ (ω x) ^ 2) μ := hω.integrable_sq
  have hnorm2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ := integrable_norm_sq_of_hasFiniteMoment hμ
  have hdom : Integrable (fun x : E ↦ ((ω x) ^ 2 + ‖x‖ ^ 2) / 2) μ :=
    (hω2.add hnorm2).div_const 2
  refine hdom.mono' (hω.aestronglyMeasurable.smul continuous_id.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  nlinarith [sq_nonneg (|ω x| - ‖x‖), sq_abs (ω x)]

private theorem integrable_mul_inner_of_memLp {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) {ω : E → ℝ} (hω : MemLp ω 2 μ) (v : E) :
    Integrable (fun x : E ↦ ω x * ⟪v, x⟫_ℝ) μ := by
  have hint := (innerSL ℝ v).integrable_comp (integrable_smul_id_of_memLp hμ hω)
  refine hint.congr (ae_of_all _ fun x ↦ ?_)
  simp

/-- Pythagorean decomposition of the $L^2(\mu)$-energy for any square-integrable reconstruction
coefficient function $\omega$ representing a vector $f \in E$. -/
theorem dualEnergy_pythagorean {μ : Measure E} (hμ : IsProbFrame μ) (f : E) {ω : E → ℝ}
    (hω : MemLp ω 2 μ) (hrep : f = ∫ x, ω x • x ∂μ) :
    ∫ x, (ω x) ^ 2 ∂μ =
      ∫ x, ⟪canonicalDualOp μ f, x⟫_ℝ ^ 2 ∂μ +
        ∫ x, (ω x - ⟪canonicalDualOp μ f, x⟫_ℝ) ^ 2 ∂μ := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  set v : E := canonicalDualOp μ f
  have hω2 : Integrable (fun x : E ↦ (ω x) ^ 2) μ := hω.integrable_sq
  have hv2 : Integrable (fun x : E ↦ ⟪v, x⟫_ℝ ^ 2) μ :=
    integrable_inner_sq hμ.hasFiniteMoment v
  have hcross : Integrable (fun x : E ↦ ω x * ⟪v, x⟫_ℝ) μ :=
    integrable_mul_inner_of_memLp hμ.hasFiniteMoment hω v
  have hdiff2 : Integrable (fun x : E ↦ (ω x - ⟪v, x⟫_ℝ) ^ 2) μ := by
    have heq : (fun x : E ↦ (ω x - ⟪v, x⟫_ℝ) ^ 2) =
        fun x ↦ (ω x) ^ 2 - 2 * (ω x * ⟪v, x⟫_ℝ) + ⟪v, x⟫_ℝ ^ 2 := by
      ext x; ring
    rw [heq]
    exact (hω2.sub (hcross.const_mul 2)).add hv2
  have horth : ∫ x, (ω x - ⟪v, x⟫_ℝ) * ⟪v, x⟫_ℝ ∂μ = 0 := by
    have heq : (fun x : E ↦ (ω x - ⟪v, x⟫_ℝ) * ⟪v, x⟫_ℝ) =
        fun x ↦ ω x * ⟪v, x⟫_ℝ - ⟪v, x⟫_ℝ ^ 2 := by
      ext x; ring
    rw [heq, integral_sub hcross hv2]
    have h1 : ∫ x, ω x * ⟪v, x⟫_ℝ ∂μ = ⟪v, f⟫_ℝ := by
      have hcomm := ContinuousLinearMap.integral_comp_comm (innerSL ℝ v)
        (integrable_smul_id_of_memLp hμ.hasFiniteMoment hω)
      calc
        ∫ x, ω x * ⟪v, x⟫_ℝ ∂μ = ∫ x, ⟪v, ω x • x⟫_ℝ ∂μ := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [inner_smul_right]
        _ = ⟪v, ∫ x, ω x • x ∂μ⟫_ℝ := by
          simpa only [innerSL_apply_apply] using hcomm
        _ = ⟪v, f⟫_ℝ := by rw [← hrep]
    have h2 : ∫ x, ⟪v, x⟫_ℝ ^ 2 ∂μ = ⟪v, f⟫_ℝ := by
      rw [← inner_probFrameOp_self hμ.hasFiniteMoment v,
        probFrameOp_canonicalDualOp_apply hμ f]
    linarith
  have hdecomp : (fun x : E ↦ (ω x) ^ 2) =
      fun x ↦ ⟪v, x⟫_ℝ ^ 2 + (ω x - ⟪v, x⟫_ℝ) ^ 2 + 2 * ((ω x - ⟪v, x⟫_ℝ) * ⟪v, x⟫_ℝ) := by
    ext x; ring
  have hmul : Integrable (fun x : E ↦ (ω x - ⟪v, x⟫_ℝ) * ⟪v, x⟫_ℝ) μ := by
    have heq : (fun x : E ↦ (ω x - ⟪v, x⟫_ℝ) * ⟪v, x⟫_ℝ) =
        fun x ↦ ω x * ⟪v, x⟫_ℝ - ⟪v, x⟫_ℝ ^ 2 := by
      ext x; ring
    rw [heq]
    exact hcross.sub hv2
  have hvdiff : Integrable (fun x : E ↦ ⟪v, x⟫_ℝ ^ 2 + (ω x - ⟪v, x⟫_ℝ) ^ 2) μ :=
    hv2.add hdiff2
  rw [hdecomp, integral_add hvdiff (hmul.const_mul 2), integral_add hv2 hdiff2,
    integral_const_mul, horth, mul_zero, add_zero]

/-- Among all $L^2(\mu)$ coefficient functions representing `f`, the canonical dual coefficients
`x ↦ ⟪S_μ⁻¹ f, x⟫_ℝ` have minimum $L^2(\mu)$-energy. -/
theorem dualEnergy_ge {μ : Measure E} (hμ : IsProbFrame μ) (f : E) {ω : E → ℝ}
    (hω : MemLp ω 2 μ) (hrep : f = ∫ x, ω x • x ∂μ) :
    ∫ x, ⟪canonicalDualOp μ f, x⟫_ℝ ^ 2 ∂μ ≤ ∫ x, (ω x) ^ 2 ∂μ := by
  rw [dualEnergy_pythagorean hμ f hω hrep]
  have hnn : 0 ≤ ∫ x, (ω x - ⟪canonicalDualOp μ f, x⟫_ℝ) ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  linarith

/-- Equality in the least $L^2(\mu)$-energy bound holds if and only if $\omega$ agrees
$\mu$-almost everywhere with the canonical dual coefficient function. -/
theorem dualEnergy_eq_iff {μ : Measure E} (hμ : IsProbFrame μ) (f : E) {ω : E → ℝ}
    (hω : MemLp ω 2 μ) (hrep : f = ∫ x, ω x • x ∂μ) :
    ∫ x, (ω x) ^ 2 ∂μ = ∫ x, ⟪canonicalDualOp μ f, x⟫_ℝ ^ 2 ∂μ ↔
      ω =ᵐ[μ] fun x ↦ ⟪canonicalDualOp μ f, x⟫_ℝ := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  set v : E := canonicalDualOp μ f
  have hdiff2 : Integrable (fun x : E ↦ (ω x - ⟪v, x⟫_ℝ) ^ 2) μ := by
    have heq : (fun x : E ↦ (ω x - ⟪v, x⟫_ℝ) ^ 2) =
        fun x ↦ (ω x) ^ 2 - 2 * (ω x * ⟪v, x⟫_ℝ) + ⟪v, x⟫_ℝ ^ 2 := by
      ext x; ring
    rw [heq]
    exact (hω.integrable_sq.sub
      ((integrable_mul_inner_of_memLp hμ.hasFiniteMoment hω v).const_mul 2)).add
      (integrable_inner_sq hμ.hasFiniteMoment v)
  rw [dualEnergy_pythagorean hμ f hω hrep, add_eq_left,
    integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hdiff2]
  constructor
  · intro hae
    filter_upwards [hae] with x hx
    dsimp only [Pi.zero_apply] at hx
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
  · intro hae
    filter_upwards [hae] with x hx
    simp [hx]

end DualEnergy

section PushforwardDualPotential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The probabilistic dual frame potential between a probabilistic frame $\mu$ and its canonical
dual $(S_\mu^{-1})_\# \mu$ equals $\dim_{\mathbb{R}} E$. -/
theorem probDualFramePotential_canonicalDual {μ : Measure E} (hμ : IsProbFrame μ) :
    probDualFramePotential μ (canonicalDualProbFrame μ) = (Module.finrank ℝ E : ℝ) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  rw [probDualFramePotential_eq_integral_inner_probFrameOp hμ.hasFiniteMoment,
    canonicalDualProbFrame_def]
  have hcont : Continuous (fun y : E ↦ ⟪y, probFrameOp μ y⟫_ℝ) :=
    continuous_inner.comp (continuous_id.prodMk (probFrameOp μ).continuous)
  rw [integral_map (canonicalDualOp μ).continuous.aemeasurable hcont.aestronglyMeasurable]
  have hcongr : ∫ y, ⟪canonicalDualOp μ y, probFrameOp μ (canonicalDualOp μ y)⟫_ℝ ∂μ =
      ∫ y, ‖(probFrameOp μ).invSqrt y‖ ^ 2 ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [probFrameOp_canonicalDualOp_apply hμ y, canonicalDualOp_eq_invSqrt_comp hμ,
      ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_invSqrt, real_inner_self_eq_norm_sq]
  have hparseval : ∫ y, ‖y‖ ^ 2 ∂(canonicalParsevalProbFrame μ) =
      ∫ y, ‖(probFrameOp μ).invSqrt y‖ ^ 2 ∂μ :=
    integral_canonicalParsevalProbFrame μ (f := fun z : E ↦ ‖z‖ ^ 2)
      (continuous_norm.pow 2).aestronglyMeasurable
  rw [hcongr, ← hparseval]
  exact (isParsevalProbFrame_canonicalParsevalProbFrame hμ).integral_norm_sq_eq

omit [FiniteDimensional ℝ E] in
private theorem integrable_norm_comp_sq_of_pushforward {μ : Measure E} {T : E → E}
    (hT : IsPushforwardProbDualFrame μ T) :
    Integrable (fun y : E ↦ ‖T y‖ ^ 2) μ := by
  rcases (isPushforwardProbDualFrame_iff μ T).mp hT with ⟨hμ, hTm, hT2, _⟩
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : IsProbabilityMeasure (μ.map T) :=
    (Measure.isProbabilityMeasure_map_iff hTm.aemeasurable).2 inferInstance
  have h1 : Integrable (fun z : E ↦ ‖z‖ ^ 2) (μ.map T) :=
    integrable_norm_sq_of_hasFiniteMoment hT2
  exact (integrable_map_measure h1.aestronglyMeasurable hTm.aemeasurable).mp h1

private theorem integrable_inner_sq_pushforward_prod {μ : Measure E} {T : E → E}
    (hT : IsPushforwardProbDualFrame μ T) :
    Integrable (fun z : E × E ↦ ⟪z.1, T z.2⟫_ℝ ^ 2) (μ.prod μ) := by
  rcases (isPushforwardProbDualFrame_iff μ T).mp hT with ⟨hμ, hTm, _, _⟩
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have h1 : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ :=
    integrable_norm_sq_of_hasFiniteMoment hμ.hasFiniteMoment
  have h2 : Integrable (fun y : E ↦ ‖T y‖ ^ 2) μ :=
    integrable_norm_comp_sq_of_pushforward hT
  have hprod : Integrable (fun z : E × E ↦ ‖z.1‖ ^ 2 * ‖T z.2‖ ^ 2) (μ.prod μ) :=
    h1.mul_prod h2
  have hmeas : Measurable (fun z : E × E ↦ ⟪z.1, T z.2⟫_ℝ ^ 2) :=
    ((continuous_inner.measurable.comp
      (measurable_fst.prodMk (hTm.comp measurable_snd))).pow_const 2)
  refine hprod.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hcs : |⟪z.1, T z.2⟫_ℝ| ≤ ‖z.1‖ * ‖T z.2‖ := abs_real_inner_le_norm z.1 (T z.2)
  have hsq : |⟪z.1, T z.2⟫_ℝ| ^ 2 ≤ (‖z.1‖ * ‖T z.2‖) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hcs 2
  rw [sq_abs] at hsq
  nlinarith

private theorem integrable_inner_diff_sq_pushforward_prod {μ : Measure E} {T : E → E}
    (hT : IsPushforwardProbDualFrame μ T) :
    Integrable (fun z : E × E ↦ ⟪z.1, T z.2 - canonicalDualOp μ z.2⟫_ℝ ^ 2) (μ.prod μ) := by
  rcases (isPushforwardProbDualFrame_iff μ T).mp hT with ⟨hμ, hTm, _, _⟩
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have h1 : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ :=
    integrable_norm_sq_of_hasFiniteMoment hμ.hasFiniteMoment
  have hTnorm : Integrable (fun y : E ↦ ‖T y‖ ^ 2) μ :=
    integrable_norm_comp_sq_of_pushforward hT
  have hSnorm : Integrable (fun y : E ↦ ‖canonicalDualOp μ y‖ ^ 2) μ := by
    have : IsProbabilityMeasure (μ.map (canonicalDualOp μ)) :=
      (Measure.isProbabilityMeasure_map_iff (canonicalDualOp μ).continuous.aemeasurable).2
        inferInstance
    have hmap : Integrable (fun z : E ↦ ‖z‖ ^ 2) (μ.map (canonicalDualOp μ)) :=
      integrable_norm_sq_of_hasFiniteMoment
        (hasFiniteMoment_map_clm hμ.hasFiniteMoment (canonicalDualOp μ))
    exact (integrable_map_measure hmap.aestronglyMeasurable
      (canonicalDualOp μ).continuous.aemeasurable).mp hmap
  have hdiff_norm : Integrable (fun y : E ↦ ‖T y - canonicalDualOp μ y‖ ^ 2) μ := by
    have hmeas : Measurable (fun y : E ↦ ‖T y - canonicalDualOp μ y‖ ^ 2) :=
      (continuous_norm.measurable.comp
        (hTm.sub (canonicalDualOp μ).continuous.measurable)).pow_const 2
    refine ((hTnorm.add hSnorm).const_mul 2).mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri : ‖T y - canonicalDualOp μ y‖ ≤ ‖T y‖ + ‖canonicalDualOp μ y‖ := norm_sub_le _ _
    have hsq : ‖T y - canonicalDualOp μ y‖ ^ 2 ≤ (‖T y‖ + ‖canonicalDualOp μ y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖T y‖ - ‖canonicalDualOp μ y‖)]
  have hmeas : Measurable (fun z : E × E ↦ ⟪z.1, T z.2 - canonicalDualOp μ z.2⟫_ℝ ^ 2) :=
    (continuous_inner.measurable.comp (measurable_fst.prodMk
      ((hTm.comp measurable_snd).sub
        ((canonicalDualOp μ).continuous.measurable.comp measurable_snd)))).pow_const 2
  refine (h1.mul_prod hdiff_norm).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hcs : |⟪z.1, T z.2 - canonicalDualOp μ z.2⟫_ℝ| ≤
      ‖z.1‖ * ‖T z.2 - canonicalDualOp μ z.2‖ := abs_real_inner_le_norm _ _
  have hsq : |⟪z.1, T z.2 - canonicalDualOp μ z.2⟫_ℝ| ^ 2 ≤
      (‖z.1‖ * ‖T z.2 - canonicalDualOp μ z.2‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
  rw [sq_abs] at hsq
  nlinarith

/-- Integrability of the $S_\mu$-weighted discrepancy `y ↦ ⟪T y - S_μ⁻¹ y, S_μ (T y - S_μ⁻¹ y)⟫_ℝ`
for any pushforward-type probabilistic dual frame. -/
theorem integrable_inner_probFrameOp_sub_canonicalDualOp {μ : Measure E} {T : E → E}
    (hT : IsPushforwardProbDualFrame μ T) :
    Integrable (fun y : E ↦
      ⟪T y - canonicalDualOp μ y, probFrameOp μ (T y - canonicalDualOp μ y)⟫_ℝ) μ := by
  have hμ : IsProbFrame μ := ((isPushforwardProbDualFrame_iff μ T).mp hT).1
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  refine (integrable_inner_diff_sq_pushforward_prod hT).integral_prod_right.congr
    (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [inner_probFrameOp_self hμ.hasFiniteMoment]
  simp_rw [real_inner_comm]

/-- Exact Pythagorean decomposition of the pushforward probabilistic dual frame potential into
$\dim_{\mathbb{R}} E$ plus the $S_\mu$-weighted $L^2(\mu)$-discrepancy from the canonical dual
operator $S_\mu^{-1}$. -/
theorem probDualFramePotential_pushforward_eq_finrank_add {μ : Measure E} {T : E → E}
    (hT : IsPushforwardProbDualFrame μ T) :
    probDualFramePotential μ (μ.map T) =
      (Module.finrank ℝ E : ℝ) +
        ∫ y, ⟪T y - canonicalDualOp μ y,
          probFrameOp μ (T y - canonicalDualOp μ y)⟫_ℝ ∂μ := by
  rcases (isPushforwardProbDualFrame_iff μ T).mp hT with ⟨hμ, hTm, hT2, _⟩
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hγ := hT.isProbDualFrameWrt_graphPlan
  have : IsProbabilityMeasure (μ.map T) := hγ.isProbabilityMeasure_right
  have hTnorm : Integrable (fun y : E ↦ ‖T y‖ ^ 2) μ :=
    integrable_norm_comp_sq_of_pushforward hT
  have hrep : ∀ x : E, x = ∫ y, ⟪x, T y⟫_ℝ • y ∂μ := fun x ↦ by
    have h1 := crossFrameOp_apply hμ.hasFiniteMoment hT2 hγ.isCoupling x
    rw [hγ.crossFrameOp_eq_one, one_apply_eq_self] at h1
    have hcont : Continuous (fun p : E × E ↦ ⟪p.2, x⟫_ℝ • p.1) :=
      (continuous_inner.comp (continuous_snd.prodMk continuous_const)).smul continuous_fst
    rw [TauCeti.integral_graphPlan hTm.aemeasurable hcont.aestronglyMeasurable] at h1
    conv_lhs => rw [h1]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [real_inner_comm]
  have hmemLp : ∀ x : E, MemLp (fun y : E ↦ ⟪x, T y⟫_ℝ) 2 μ := fun x ↦ by
    have hmeas : Measurable (fun y : E ↦ ⟪x, T y⟫_ℝ) :=
      (continuous_inner.comp (continuous_const.prodMk continuous_id)).measurable.comp hTm
    rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable]
    refine (hTnorm.const_mul (‖x‖ ^ 2)).mono' (hmeas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hcs : |⟪x, T y⟫_ℝ| ≤ ‖x‖ * ‖T y‖ := abs_real_inner_le_norm x (T y)
    have hsq : |⟪x, T y⟫_ℝ| ^ 2 ≤ (‖x‖ * ‖T y‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    rw [sq_abs] at hsq
    nlinarith
  have hpt : ∀ x : E,
      ∫ y, ⟪x, T y⟫_ℝ ^ 2 ∂μ =
        ∫ y, ⟪x, canonicalDualOp μ y⟫_ℝ ^ 2 ∂μ +
          ∫ y, ⟪x, T y - canonicalDualOp μ y⟫_ℝ ^ 2 ∂μ := fun x ↦ by
    have hpyth := dualEnergy_pythagorean hμ x (hmemLp x) (hrep x)
    have hsym : ∀ y : E, ⟪canonicalDualOp μ x, y⟫_ℝ = ⟪x, canonicalDualOp μ y⟫_ℝ := fun y ↦ by
      rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_canonicalDualOp hμ]
    simpa only [hsym, ← inner_sub_right] using hpyth
  have hT_int := integrable_inner_sq_pushforward_prod hT
  have hC_int :=
    integrable_inner_sq_pushforward_prod (isPushforwardProbDualFrame_canonicalDualOp hμ)
  have hD_int := integrable_inner_diff_sq_pushforward_prod hT
  have hLHS : probDualFramePotential μ (μ.map T) = ∫ x, ∫ y, ⟪x, T y⟫_ℝ ^ 2 ∂μ ∂μ := by
    rw [probDualFramePotential_map hμ.hasFiniteMoment hTm,
      (integral_integral_swap hT_int).symm]
  have hC : ∫ x, ∫ y, ⟪x, canonicalDualOp μ y⟫_ℝ ^ 2 ∂μ ∂μ = (Module.finrank ℝ E : ℝ) := by
    rw [← probDualFramePotential_canonicalDual hμ, canonicalDualProbFrame_def,
      probDualFramePotential_map hμ.hasFiniteMoment (canonicalDualOp μ).continuous.measurable]
    exact integral_integral_swap hC_int
  have hD : ∫ x, ∫ y, ⟪x, T y - canonicalDualOp μ y⟫_ℝ ^ 2 ∂μ ∂μ =
      ∫ y, ⟪T y - canonicalDualOp μ y, probFrameOp μ (T y - canonicalDualOp μ y)⟫_ℝ ∂μ := by
    rw [integral_integral_swap hD_int]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [inner_probFrameOp_self hμ.hasFiniteMoment]
    simp_rw [real_inner_comm]
  rw [hLHS, ← hC, ← hD, ← integral_add hC_int.integral_prod_left hD_int.integral_prod_left]
  exact integral_congr_ae (ae_of_all _ fun x ↦ hpt x)

/-- The probabilistic dual frame potential of any pushforward dual frame $T_\# \mu$ is at least
$\dim_{\mathbb{R}} E$. -/
theorem probDualFramePotential_pushforward_ge_finrank {μ : Measure E} {T : E → E}
    (hT : IsPushforwardProbDualFrame μ T) :
    (Module.finrank ℝ E : ℝ) ≤ probDualFramePotential μ (μ.map T) := by
  have hμ : IsProbFrame μ := ((isPushforwardProbDualFrame_iff μ T).mp hT).1
  rw [probDualFramePotential_pushforward_eq_finrank_add hT]
  have hnn : 0 ≤ ∫ y, ⟪T y - canonicalDualOp μ y,
      probFrameOp μ (T y - canonicalDualOp μ y)⟫_ℝ ∂μ := by
    refine integral_nonneg fun y ↦ ?_
    have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
    rw [inner_probFrameOp_self hμ.hasFiniteMoment]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  linarith

/-- Among pushforward dual frames $T_\# \mu$, the probabilistic dual frame potential attains its
minimum $\dim_{\mathbb{R}} E$ if and only if $T = S_\mu^{-1}$ holds $\mu$-almost everywhere. -/
theorem probDualFramePotential_pushforward_eq_finrank_iff {μ : Measure E} {T : E → E}
    (hT : IsPushforwardProbDualFrame μ T) :
    probDualFramePotential μ (μ.map T) = (Module.finrank ℝ E : ℝ) ↔
      T =ᵐ[μ] canonicalDualOp μ := by
  have hμ : IsProbFrame μ := ((isPushforwardProbDualFrame_iff μ T).mp hT).1
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hD_int := integrable_inner_diff_sq_pushforward_prod hT
  have hq_int : Integrable (fun y : E ↦
      ⟪T y - canonicalDualOp μ y, probFrameOp μ (T y - canonicalDualOp μ y)⟫_ℝ) μ :=
    integrable_inner_probFrameOp_sub_canonicalDualOp hT
  have hq_nn : ∀ y : E,
      0 ≤ ⟪T y - canonicalDualOp μ y, probFrameOp μ (T y - canonicalDualOp μ y)⟫_ℝ := fun y ↦ by
    rw [inner_probFrameOp_self hμ.hasFiniteMoment]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  rw [probDualFramePotential_pushforward_eq_finrank_add hT, add_eq_left,
    integral_eq_zero_iff_of_nonneg hq_nn hq_int]
  rcases (isProbFrame_iff μ).mp hμ with ⟨A, B, hAB⟩
  constructor
  · intro hae
    filter_upwards [hae] with y hy
    dsimp only [Pi.zero_apply] at hy
    have hlow : A * ‖T y - canonicalDualOp μ y‖ ^ 2 ≤ 0 := by
      have h1 := hAB.lower_bound (T y - canonicalDualOp μ y)
      rw [← inner_probFrameOp_self hAB.hasFiniteMoment] at h1
      linarith
    have hnorm : ‖T y - canonicalDualOp μ y‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hlow hAB.lower_pos
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm (sq_nonneg _))))
  · intro hae
    filter_upwards [hae] with y hy
    simp [hy]

end PushforwardDualPotential

section HigherOrderAndEssSup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Pushforward formula for the extended-nonnegative $q$-dual frame potential. -/
theorem probDualFramePotentialENN_map {μ : Measure E} [IsFiniteMeasure μ]
    {T : E → E} (hT : Measurable T) (q : ℝ) :
    probDualFramePotentialENN q μ (μ.map T) =
      ∫⁻ z, ENNReal.ofReal (|⟪z.1, T z.2⟫_ℝ| ^ q) ∂(μ.prod μ) := by
  rw [probDualFramePotentialENN_def]
  have hprod : μ.prod (μ.map T) = (μ.prod μ).map (Prod.map id T) := by
    have h := Measure.map_prod_map μ μ measurable_id hT
    simpa [Measure.map_id] using h
  rw [hprod]
  have hmeas : Measurable (fun z : E × E ↦ ENNReal.ofReal (|⟪z.1, z.2⟫_ℝ| ^ q)) :=
    (ENNReal.continuous_ofReal.measurable.comp
      ((continuous_abs.comp (continuous_inner.comp
        (continuous_fst.prodMk continuous_snd))).measurable.pow_const q))
  have hmap : Measurable (Prod.map (id : E → E) T) :=
    measurable_fst.prodMk (hT.comp measurable_snd)
  rw [lintegral_map hmeas hmap]
  rfl

private theorem rpow_tangent_ge {p m t : ℝ} (hp : 1 < p) (hm : 0 < m) (ht : 0 ≤ t) :
    m ^ p + p * m ^ (p - 1) * (t - m) ≤ t ^ p := by
  have hp0 : 0 < p := by linarith
  have hw1 : 0 ≤ 1 / p := by positivity
  have hw2 : 0 ≤ 1 - 1 / p := by
    rw [sub_nonneg, div_le_one hp0]
    exact hp.le
  have hw : 1 / p + (1 - 1 / p) = 1 := by ring
  have h := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
    (Real.rpow_nonneg ht p) (Real.rpow_nonneg hm.le p) hw
  have h1 : (t ^ p) ^ (1 / p) = t := by
    rw [← Real.rpow_mul ht, mul_one_div_cancel hp0.ne', Real.rpow_one]
  have h2 : (m ^ p) ^ (1 - 1 / p) = m ^ (p - 1) := by
    rw [← Real.rpow_mul hm.le]
    congr 1
    field_simp [hp0.ne']
  rw [h1, h2] at h
  have hmul := mul_le_mul_of_nonneg_left h hp0.le
  have hmp : m ^ (p - 1) * m = m ^ p := by
    rw [← Real.rpow_add_one hm.ne', sub_add_cancel]
  have hrhs : p * (1 / p * t ^ p + (1 - 1 / p) * m ^ p) = t ^ p + (p - 1) * m ^ p := by
    field_simp [hp0.ne']
  rw [hrhs] at hmul
  nlinarith [hmp]

private theorem rpow_tangent_eq_iff {p m t : ℝ} (hp : 1 < p) (hm : 0 < m) (ht : 0 ≤ t) :
    m ^ p + p * m ^ (p - 1) * (t - m) = t ^ p ↔ t = m := by
  have hp0 : 0 < p := by linarith
  have hw1 : 0 < 1 / p := by positivity
  have hw2 : 0 < 1 - 1 / p := by
    rw [sub_pos, div_lt_one hp0]
    exact hp
  have hw : 1 / p + (1 - 1 / p) = 1 := by ring
  have hiff := Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hw1 hw2
    (Real.rpow_nonneg ht p) (Real.rpow_nonneg hm.le p) hw
  have h1 : (t ^ p) ^ (1 / p) = t := by
    rw [← Real.rpow_mul ht, mul_one_div_cancel hp0.ne', Real.rpow_one]
  have h2 : (m ^ p) ^ (1 - 1 / p) = m ^ (p - 1) := by
    rw [← Real.rpow_mul hm.le]
    congr 1
    field_simp [hp0.ne']
  rw [h1, h2] at hiff
  have hmp : m ^ (p - 1) * m = m ^ p := by
    rw [← Real.rpow_add_one hm.ne', sub_add_cancel]
  have hrhs : p * (1 / p * t ^ p + (1 - 1 / p) * m ^ p) = t ^ p + (p - 1) * m ^ p := by
    field_simp [hp0.ne']
  constructor
  · intro heq
    have hmul : p * (t * m ^ (p - 1)) = p * (1 / p * t ^ p + (1 - 1 / p) * m ^ p) := by
      rw [hrhs]
      nlinarith [hmp]
    have htp : t ^ p = m ^ p := hiff.mp (mul_left_cancel₀ hp0.ne' hmul)
    exact (Real.rpow_left_inj ht hm.le hp0.ne').mp htp
  · intro htm
    subst htm
    ring

omit [BorelSpace E] in
private theorem finrank_pos_of_support_or_finrank {μ : Measure E}
    (hcond : 2 ≤ Module.finrank ℝ E ∨ 3 ≤ (Measure.support μ).encard) :
    0 < Module.finrank ℝ E := by
  by_contra h0
  have hfr : Module.finrank ℝ E = 0 := Nat.eq_zero_of_not_pos h0
  rcases hcond with h2 | h3
  · omega
  · have : Subsingleton E := Module.finrank_zero_iff.mp hfr
    have hle : (Measure.support μ).encard ≤ 1 := by
      calc
        (Measure.support μ).encard ≤ (Set.univ : Set E).encard :=
          Set.encard_le_encard (Set.subset_univ _)
        _ ≤ 1 := Set.encard_le_one_iff_subsingleton.mpr Set.subsingleton_univ
    have hlt : (1 : ℕ∞) < 3 := by decide
    exact not_lt_of_ge (hle.trans' h3) hlt

private theorem not_ae_inner_canonicalDualOp_sq_eq_finrank {μ : Measure E} (hμ : IsProbFrame μ)
    (hcond : 2 ≤ Module.finrank ℝ E ∨ 3 ≤ (Measure.support μ).encard)
    (hae : ∀ᵐ z ∂(μ.prod μ),
      ⟪z.1, canonicalDualOp μ z.2⟫_ℝ ^ 2 = (Module.finrank ℝ E : ℝ)) :
    False := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  set n : ℕ := Module.finrank ℝ E
  set φ : E × E → ℝ := fun z ↦ ⟪z.1, canonicalDualOp μ z.2⟫_ℝ ^ 2
  have hφ_cont : Continuous φ :=
    (continuous_inner.comp
      (continuous_fst.prodMk ((canonicalDualOp μ).continuous.comp continuous_snd))).pow 2
  have hsup_eq : ∀ x ∈ Measure.support μ, ∀ y ∈ Measure.support μ, φ (x, y) = (n : ℝ) := by
    intro x hx y hy
    by_contra hne
    have hopen : IsOpen (φ ⁻¹' {(n : ℝ)}ᶜ) := isOpen_compl_singleton.preimage hφ_cont
    have hmem : (x, y) ∈ φ ⁻¹' {(n : ℝ)}ᶜ := hne
    rcases mem_nhds_prod_iff.mp (hopen.mem_nhds hmem) with ⟨U, hU, V, hV, hUV⟩
    have hx' : μ (interior U) ≠ 0 :=
      (Measure.mem_support_iff_forall x).mp hx (interior U) (interior_mem_nhds.mpr hU) |>.ne'
    have hy' : μ (interior V) ≠ 0 :=
      (Measure.mem_support_iff_forall y).mp hy (interior V) (interior_mem_nhds.mpr hV) |>.ne'
    have hpos : (μ.prod μ) (interior U ×ˢ interior V) ≠ 0 := by
      rw [Measure.prod_prod]
      exact mul_ne_zero hx' hy'
    have hsub : interior U ×ˢ interior V ⊆ {z : E × E | φ z ≠ (n : ℝ)} :=
      (Set.prod_mono interior_subset interior_subset).trans hUV
    have hzero : (μ.prod μ) {z : E × E | φ z ≠ (n : ℝ)} = 0 := by
      simpa [ae_iff] using hae
    exact hpos (measure_mono_null hsub hzero)
  set u : E →L[ℝ] E := (probFrameOp μ).invSqrt
  have hu_inner : ∀ x y : E, ⟪x, canonicalDualOp μ y⟫_ℝ = ⟪u x, u y⟫_ℝ := fun x y ↦ by
    rw [canonicalDualOp_eq_invSqrt_comp hμ, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_invSqrt]
  have hu_inj : Function.Injective u := fun a b hab ↦ by
    have h1 : canonicalDualOp μ a = canonicalDualOp μ b := by
      rw [canonicalDualOp_eq_invSqrt_comp hμ, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, hab]
    calc
      a = probFrameOp μ (canonicalDualOp μ a) := (probFrameOp_canonicalDualOp_apply hμ a).symm
      _ = probFrameOp μ (canonicalDualOp μ b) := by rw [h1]
      _ = b := probFrameOp_canonicalDualOp_apply hμ b
  have hnorm_u : ∀ x ∈ Measure.support μ, ‖u x‖ ^ 2 = Real.sqrt (n : ℝ) := fun x hx ↦ by
    have h1 : ⟪u x, u x⟫_ℝ ^ 2 = (n : ℝ) := by
      have := hsup_eq x hx x hx
      simpa only [φ, hu_inner] using this
    rw [real_inner_self_eq_norm_sq] at h1
    rw [← h1, Real.sqrt_sq (sq_nonneg _)]
  have hpair : ∀ x ∈ Measure.support μ, ∀ y ∈ Measure.support μ, y = x ∨ y = -x := by
    intro x hx y hy
    have h1 : ⟪u x, u y⟫_ℝ ^ 2 = (n : ℝ) := by
      have := hsup_eq x hx y hy
      simpa only [φ, hu_inner] using this
    have habs : |⟪u x, u y⟫_ℝ| = Real.sqrt (n : ℝ) := by
      rw [← h1, Real.sqrt_sq_eq_abs]
    rcases eq_or_eq_neg_of_abs_eq habs with hpos | hneg
    · left
      have hsq : ‖u y - u x‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hnorm_u y hy, hnorm_u x hx, real_inner_comm, hpos]
        ring
      exact hu_inj (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)))
    · right
      have hsq : ‖u y + u x‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, hnorm_u y hy, hnorm_u x hx, real_inner_comm, hneg]
        ring
      have heq : u y = u (-x) := by
        rw [map_neg]
        exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
      exact hu_inj heq
  have hspan : Submodule.span ℝ (Measure.support μ) = ⊤ :=
    (isProbFrame_iff_span_support_eq_top.mp hμ).2.2
  have hne : (Measure.support μ).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Submodule.span_empty] at hspan
    have hfr0 : Module.finrank ℝ E = 0 := by
      rw [← finrank_top, ← hspan, finrank_bot]
    have hpos := finrank_pos_of_support_or_finrank hcond
    omega
  rcases hne with ⟨x₀, hx₀⟩
  have hsub : Measure.support μ ⊆ ({x₀, -x₀} : Set E) := fun y hy ↦ by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hpair x₀ hx₀ y hy
  rcases hcond with h2 | h3
  · have hle_span : (⊤ : Submodule ℝ E) ≤ Submodule.span ℝ ({x₀} : Set E) := by
      rw [← hspan, Submodule.span_le]
      intro y hy
      rcases hpair x₀ hx₀ y hy with hyx | hyx
      · rw [hyx]
        exact Submodule.subset_span (Set.mem_singleton x₀)
      · rw [hyx]
        exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_singleton x₀))
    have hspan_le1 : Module.finrank ℝ (Submodule.span ℝ ({x₀} : Set E)) ≤ 1 := by
      have hrange : Submodule.span ℝ ({x₀} : Set E) =
          LinearMap.range (LinearMap.toSpanSingleton ℝ E x₀) :=
        LinearMap.span_singleton_eq_range ℝ E x₀
      rw [hrange]
      simpa using LinearMap.finrank_range_le (LinearMap.toSpanSingleton ℝ E x₀)
    have hfr1 : Module.finrank ℝ E ≤ 1 := by
      calc
        Module.finrank ℝ E = Module.finrank ℝ (⊤ : Submodule ℝ E) := (finrank_top ℝ E).symm
        _ ≤ Module.finrank ℝ (Submodule.span ℝ ({x₀} : Set E)) := Submodule.finrank_mono hle_span
        _ ≤ 1 := hspan_le1
    omega
  · have hcard : (Measure.support μ).encard ≤ 2 := by
      calc
        (Measure.support μ).encard ≤ ({x₀, -x₀} : Set E).encard := Set.encard_le_encard hsub
        _ ≤ ({-x₀} : Set E).encard + 1 := Set.encard_insert_le _ _
        _ = 2 := by norm_num
    have hlt : (2 : ℕ∞) < 3 := by decide
    exact not_lt_of_ge (hcard.trans' h3) hlt

private theorem lintegral_rpow_pushforward_ge_and_eq {μ : Measure E} {T : E → E}
    (hT : IsPushforwardProbDualFrame μ T) {p : ℝ} (hp : 1 < p) :
    ENNReal.ofReal ((Module.finrank ℝ E : ℝ) ^ p) ≤
      probDualFramePotentialENN (2 * p) μ (μ.map T) ∧
    (probDualFramePotentialENN (2 * p) μ (μ.map T) =
        ENNReal.ofReal ((Module.finrank ℝ E : ℝ) ^ p) →
      ∀ᵐ z ∂(μ.prod μ), ⟪z.1, canonicalDualOp μ z.2⟫_ℝ ^ 2 = (Module.finrank ℝ E : ℝ)) := by
  rcases (isPushforwardProbDualFrame_iff μ T).mp hT with ⟨hμ, hTm, _, _⟩
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  set n : ℕ := Module.finrank ℝ E
  set g : E × E → ℝ := fun z ↦ ⟪z.1, T z.2⟫_ℝ ^ 2
  set m : ℝ := probDualFramePotential μ (μ.map T)
  have hg_nn : ∀ z : E × E, 0 ≤ g z := fun _ ↦ sq_nonneg _
  have hg_rpow : ∀ z : E × E, |⟪z.1, T z.2⟫_ℝ| ^ (2 * p) = (g z) ^ p := fun z ↦ by
    rw [Real.rpow_mul (abs_nonneg _), Real.rpow_two, sq_abs]
  have hmap : probDualFramePotentialENN (2 * p) μ (μ.map T) =
      ∫⁻ z, ENNReal.ofReal ((g z) ^ p) ∂(μ.prod μ) := by
    rw [probDualFramePotentialENN_map hTm (2 * p)]
    exact lintegral_congr fun z ↦ by rw [hg_rpow z]
  have hm_ge : (n : ℝ) ≤ m := probDualFramePotential_pushforward_ge_finrank hT
  have hm_eq : m = ∫ z, g z ∂(μ.prod μ) := by
    have hγ := hT.isProbDualFrameWrt_graphPlan
    have : IsProbabilityMeasure (μ.map T) := hγ.isProbabilityMeasure_right
    rw [show m = probDualFramePotential μ (μ.map T) from rfl,
      probDualFramePotential_map hμ.hasFiniteMoment hTm,
      integral_prod_symm _ (integrable_inner_sq_pushforward_prod hT)]
  have hg_int : Integrable g (μ.prod μ) := integrable_inner_sq_pushforward_prod hT
  by_cases hm0 : m = 0
  · have hn0 : n = 0 :=
      Nat.cast_eq_zero.mp (le_antisymm (hm0 ▸ hm_ge) (Nat.cast_nonneg n))
    have : Subsingleton E := Module.finrank_zero_iff.mp hn0
    refine ⟨?_, fun _ ↦ ae_of_all _ fun z ↦ ?_⟩
    · rw [hn0, Nat.cast_zero, Real.zero_rpow (by linarith), ENNReal.ofReal_zero]
      exact zero_le
    · rw [hn0, Nat.cast_zero, Subsingleton.elim z.1 0, inner_zero_left, zero_pow two_ne_zero]
  · have hm_pos : 0 < m := lt_of_le_of_ne (le_trans (Nat.cast_nonneg n) hm_ge) (Ne.symm hm0)
    by_cases htop : ∫⁻ z, ENNReal.ofReal ((g z) ^ p) ∂(μ.prod μ) = ⊤
    · refine ⟨by rw [hmap, htop]; exact le_top, fun heq ↦ ?_⟩
      rw [hmap, htop] at heq
      exact False.elim (ENNReal.top_ne_ofReal heq)
    · have hmeas_gp : Measurable (fun z : E × E ↦ (g z) ^ p) :=
        ((continuous_inner.measurable.comp
          (measurable_fst.prodMk (hTm.comp measurable_snd))).pow_const 2).pow_const p
      have hgp_nn : ∀ z : E × E, 0 ≤ (g z) ^ p := fun z ↦ Real.rpow_nonneg (hg_nn z) p
      have hgp_int : Integrable (fun z : E × E ↦ (g z) ^ p) (μ.prod μ) := by
        refine ⟨hmeas_gp.aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral]
        have heq_enorm : ∫⁻ z, ‖(g z) ^ p‖ₑ ∂(μ.prod μ) =
            ∫⁻ z, ENNReal.ofReal ((g z) ^ p) ∂(μ.prod μ) := by
          refine lintegral_congr fun z ↦ ?_
          rw [Real.eNorm_eq_ofReal (hgp_nn z)]
        rw [heq_enorm]
        exact lt_top_iff_ne_top.mpr htop
      have hofReal : probDualFramePotentialENN (2 * p) μ (μ.map T) =
          ENNReal.ofReal (∫ z, (g z) ^ p ∂(μ.prod μ)) := by
        rw [hmap, ofReal_integral_eq_lintegral_ofReal hgp_int (ae_of_all _ hgp_nn)]
      set h : E × E → ℝ := fun z ↦ (g z) ^ p - (m ^ p + p * m ^ (p - 1) * (g z - m))
      have hh_nn : ∀ z : E × E, 0 ≤ h z := fun z ↦
        sub_nonneg.mpr (rpow_tangent_ge hp hm_pos (hg_nn z))
      have hh_int : Integrable h (μ.prod μ) := by
        have hlin : Integrable (fun z : E × E ↦ m ^ p + p * m ^ (p - 1) * (g z - m)) (μ.prod μ) :=
          (integrable_const _).add ((hg_int.sub (integrable_const _)).const_mul _)
        exact hgp_int.sub hlin
      have hh_eval : ∫ z, h z ∂(μ.prod μ) = (∫ z, (g z) ^ p ∂(μ.prod μ)) - m ^ p := by
        have hlin2 : Integrable (fun z : E × E ↦ p * m ^ (p - 1) * (g z - m)) (μ.prod μ) :=
          (hg_int.sub (integrable_const _)).const_mul _
        have hlin : Integrable (fun z : E × E ↦ m ^ p + p * m ^ (p - 1) * (g z - m)) (μ.prod μ) :=
          (integrable_const _).add hlin2
        rw [integral_sub hgp_int hlin, integral_add (integrable_const _) hlin2,
          integral_const, integral_const_mul, integral_sub hg_int (integrable_const _),
          integral_const]
        simp only [probReal_univ, one_smul, ← hm_eq, sub_self, mul_zero, add_zero]
      have hjensen : m ^ p ≤ ∫ z, (g z) ^ p ∂(μ.prod μ) := by
        have h0 : 0 ≤ ∫ z, h z ∂(μ.prod μ) := integral_nonneg hh_nn
        linarith
      have hnp_le : (n : ℝ) ^ p ≤ m ^ p :=
        Real.rpow_le_rpow (Nat.cast_nonneg n) hm_ge (by linarith)
      have hle_real : (n : ℝ) ^ p ≤ ∫ z, (g z) ^ p ∂(μ.prod μ) := le_trans hnp_le hjensen
      refine ⟨by rw [hofReal]; exact ENNReal.ofReal_le_ofReal hle_real, fun heq ↦ ?_⟩
      rw [hofReal] at heq
      have hreal_eq : ∫ z, (g z) ^ p ∂(μ.prod μ) = (n : ℝ) ^ p :=
        (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hgp_nn)
          (Real.rpow_nonneg (Nat.cast_nonneg n) p)).mp heq
      have hmp_eq : m ^ p = (n : ℝ) ^ p := le_antisymm (by linarith) hnp_le
      have hm_eq_n : m = (n : ℝ) :=
        (Real.rpow_left_inj hm_pos.le (Nat.cast_nonneg n) (by linarith)).mp hmp_eq
      have hTae : T =ᵐ[μ] canonicalDualOp μ :=
        (probDualFramePotential_pushforward_eq_finrank_iff hT).mp hm_eq_n
      have hh0 : ∫ z, h z ∂(μ.prod μ) = 0 := by linarith
      have hhae : h =ᵐ[μ.prod μ] 0 :=
        (integral_eq_zero_iff_of_nonneg hh_nn hh_int).mp hh0
      have hTprod : ∀ᵐ z ∂(μ.prod μ), T z.2 = canonicalDualOp μ z.2 :=
        (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hTae
      filter_upwards [hhae, hTprod] with z hz hTz
      dsimp only [Pi.zero_apply] at hz
      have hg_eq : g z = m := (rpow_tangent_eq_iff hp hm_pos (hg_nn z)).mp (sub_eq_zero.mp hz).symm
      rw [← hTz]
      simpa only [g, hm_eq_n] using hg_eq

/-- For every $p > 1$, the extended-nonnegative probabilistic $2p$-dual frame potential of a
pushforward dual frame $T_\# \mu$ is at least $(\dim_{\mathbb{R}} E)^p$. -/
theorem probDualFramePotentialENN_pushforward_ge {μ : Measure E} {T : E → E}
    (hT : IsPushforwardProbDualFrame μ T) {p : ℝ} (hp : 1 < p) :
    ENNReal.ofReal ((Module.finrank ℝ E : ℝ) ^ p) ≤
      probDualFramePotentialENN (2 * p) μ (μ.map T) :=
  (lintegral_rpow_pushforward_ge_and_eq hT hp).1

/-- For $p > 1$, if $\dim_{\mathbb{R}} E \ge 2$ or $|\mathrm{supp}(\mu)| \ge 3$, then the
probabilistic $2p$-dual frame potential of any pushforward dual frame $T_\# \mu$ is strictly
greater than $(\dim_{\mathbb{R}} E)^p$. -/
theorem probDualFramePotentialENN_pushforward_gt {μ : Measure E} {T : E → E}
    (hT : IsPushforwardProbDualFrame μ T) {p : ℝ} (hp : 1 < p)
    (hcond : 2 ≤ Module.finrank ℝ E ∨ 3 ≤ (Measure.support μ).encard) :
    ENNReal.ofReal ((Module.finrank ℝ E : ℝ) ^ p) <
      probDualFramePotentialENN (2 * p) μ (μ.map T) := by
  have hμ : IsProbFrame μ := ((isPushforwardProbDualFrame_iff μ T).mp hT).1
  have h := lintegral_rpow_pushforward_ge_and_eq hT hp
  refine lt_of_le_of_ne h.1 fun heq ↦ ?_
  exact not_ae_inner_canonicalDualOp_sq_eq_finrank hμ hcond (h.2 heq.symm)

/-- For $p \ge 1$, if $\dim_{\mathbb{R}} E \ge 2$ or $|\mathrm{supp}(\mu)| \ge 3$, then the
$(\mu \otimes \mu)$-essential supremum of $|\langle x, T(y) \rangle|^{2p}$ is strictly greater
than $(\dim_{\mathbb{R}} E)^p$. -/
theorem essSup_pushforward_gt {μ : Measure E} {T : E → E}
    (hT : IsPushforwardProbDualFrame μ T) {p : ℝ} (hp : 1 ≤ p)
    (hcond : 2 ≤ Module.finrank ℝ E ∨ 3 ≤ (Measure.support μ).encard) :
    ENNReal.ofReal ((Module.finrank ℝ E : ℝ) ^ p) <
      essSup (fun z : E × E ↦ ENNReal.ofReal (|⟪z.1, T z.2⟫_ℝ| ^ (2 * p))) (μ.prod μ) := by
  rcases (isPushforwardProbDualFrame_iff μ T).mp hT with ⟨hμ, hTm, hT2, _⟩
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  set f : E × E → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (|⟪z.1, T z.2⟫_ℝ| ^ (2 * p))
  have hle_ess : probDualFramePotentialENN (2 * p) μ (μ.map T) ≤ essSup f (μ.prod μ) := by
    rw [probDualFramePotentialENN_map hTm (2 * p)]
    calc
      ∫⁻ z, f z ∂(μ.prod μ) ≤ ∫⁻ _z, essSup f (μ.prod μ) ∂(μ.prod μ) :=
        lintegral_mono_ae (ae_le_essSup (f := f))
      _ = essSup f (μ.prod μ) := by rw [lintegral_const, measure_univ, mul_one]
  rcases eq_or_lt_of_le hp with rfl | hgt
  · set n : ℕ := Module.finrank ℝ E
    have hγ := hT.isProbDualFrameWrt_graphPlan
    have : IsProbabilityMeasure (μ.map T) := hγ.isProbabilityMeasure_right
    have hpot2 : probDualFramePotentialENN (2 * (1 : ℝ)) μ (μ.map T) =
        ENNReal.ofReal (probDualFramePotential μ (μ.map T)) := by
      rw [mul_one]
      exact probDualFramePotentialENN_two_eq hμ.hasFiniteMoment hT2
    have hge : ENNReal.ofReal ((n : ℝ) ^ (1 : ℝ)) ≤ essSup f (μ.prod μ) := by
      rw [Real.rpow_one]
      exact (ENNReal.ofReal_le_ofReal (probDualFramePotential_pushforward_ge_finrank hT)).trans
        (hpot2 ▸ hle_ess)
    refine lt_of_le_of_ne hge fun heq ↦ ?_
    have hne_top : essSup f (μ.prod μ) = ENNReal.ofReal (n : ℝ) := by
      simpa [Real.rpow_one] using heq.symm
    have hpot_eq : probDualFramePotential μ (μ.map T) = (n : ℝ) := by
      have h1 : ENNReal.ofReal (probDualFramePotential μ (μ.map T)) ≤ ENNReal.ofReal (n : ℝ) := by
        rw [← hpot2, ← hne_top]
        exact hle_ess
      have h2 : probDualFramePotential μ (μ.map T) ≤ (n : ℝ) :=
        (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg n)).mp h1
      exact le_antisymm h2 (probDualFramePotential_pushforward_ge_finrank hT)
    have hTae : T =ᵐ[μ] canonicalDualOp μ :=
      (probDualFramePotential_pushforward_eq_finrank_iff hT).mp hpot_eq
    have hae_le : ∀ᵐ z ∂(μ.prod μ), ⟪z.1, T z.2⟫_ℝ ^ 2 ≤ (n : ℝ) := by
      filter_upwards [ae_le_essSup (f := f)] with z hz
      rw [hne_top] at hz
      have hz' : ENNReal.ofReal (⟪z.1, T z.2⟫_ℝ ^ 2) ≤ ENNReal.ofReal (n : ℝ) := by
        simpa [f, mul_one, Real.rpow_two, sq_abs] using hz
      exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg n)).mp hz'
    have hg_int := integrable_inner_sq_pushforward_prod hT
    have hint_diff : ∫ z, ((n : ℝ) - ⟪z.1, T z.2⟫_ℝ ^ 2) ∂(μ.prod μ) = 0 := by
      rw [integral_sub (integrable_const _) hg_int, integral_const, probReal_univ, one_smul]
      have hprod_eq : ∫ z, ⟪z.1, T z.2⟫_ℝ ^ 2 ∂(μ.prod μ) =
          probDualFramePotential μ (μ.map T) := by
        rw [probDualFramePotential_map hμ.hasFiniteMoment hTm,
          integral_prod_symm _ hg_int]
      rw [hprod_eq, hpot_eq, sub_self]
    have hae_diff : (fun z : E × E ↦ (n : ℝ) - ⟪z.1, T z.2⟫_ℝ ^ 2) =ᵐ[μ.prod μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (by
        filter_upwards [hae_le] with z hz
        dsimp only [Pi.sub_apply, Pi.zero_apply]
        linarith) ((integrable_const _).sub hg_int)).mp hint_diff
    have hTprod : ∀ᵐ z ∂(μ.prod μ), T z.2 = canonicalDualOp μ z.2 :=
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hTae
    have hae_can : ∀ᵐ z ∂(μ.prod μ), ⟪z.1, canonicalDualOp μ z.2⟫_ℝ ^ 2 = (n : ℝ) := by
      filter_upwards [hae_diff, hTprod] with z hz hTz
      dsimp only [Pi.zero_apply] at hz
      rw [← hTz]
      exact (sub_eq_zero.mp hz).symm
    exact not_ae_inner_canonicalDualOp_sq_eq_finrank hμ hcond hae_can
  · exact lt_of_lt_of_le (probDualFramePotentialENN_pushforward_gt hT hgt hcond) hle_ess

/-- Real Bochner-integral $2p$-dual frame potential lower bound under explicit integrability. -/
theorem probDualFramePotential_pushforward_rpow_ge {μ : Measure E} {T : E → E}
    (hT : IsPushforwardProbDualFrame μ T) {p : ℝ} (hp : 1 < p)
    (hint : Integrable (fun z : E × E ↦ |⟪z.1, T z.2⟫_ℝ| ^ (2 * p)) (μ.prod μ)) :
    (Module.finrank ℝ E : ℝ) ^ p ≤ ∫ z, |⟪z.1, T z.2⟫_ℝ| ^ (2 * p) ∂(μ.prod μ) := by
  rcases (isPushforwardProbDualFrame_iff μ T).mp hT with ⟨hμ, hTm, _, _⟩
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hge := probDualFramePotentialENN_pushforward_ge hT hp
  rw [probDualFramePotentialENN_map hTm (2 * p),
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)] at hge
  exact (ENNReal.ofReal_le_ofReal_iff
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).mp hge

/-- Strict real Bochner-integral $2p$-dual frame potential lower bound under explicit integrability
when $\dim_{\mathbb{R}} E \ge 2$ or $|\mathrm{supp}(\mu)| \ge 3$. -/
theorem probDualFramePotential_pushforward_rpow_gt {μ : Measure E} {T : E → E}
    (hT : IsPushforwardProbDualFrame μ T) {p : ℝ} (hp : 1 < p)
    (hcond : 2 ≤ Module.finrank ℝ E ∨ 3 ≤ (Measure.support μ).encard)
    (hint : Integrable (fun z : E × E ↦ |⟪z.1, T z.2⟫_ℝ| ^ (2 * p)) (μ.prod μ)) :
    (Module.finrank ℝ E : ℝ) ^ p < ∫ z, |⟪z.1, T z.2⟫_ℝ| ^ (2 * p) ∂(μ.prod μ) := by
  rcases (isPushforwardProbDualFrame_iff μ T).mp hT with ⟨hμ, hTm, _, _⟩
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hgt := probDualFramePotentialENN_pushforward_gt hT hp hcond
  rw [probDualFramePotentialENN_map hTm (2 * p),
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)] at hgt
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg _) p)).mp hgt

end HigherOrderAndEssSup

end Papers.arxiv_2502_17760
