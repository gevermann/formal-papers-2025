module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julián López-Gómez, Eduardo
   Muñoz-Hernández, Fabio Zanolin, "Global multiplicity results in a Moore–Nehari type problem
   with a spectral parameter", arXiv:2505.00431, https://arxiv.org/abs/2505.00431, DOI:
   https://doi.org/10.1016/j.jde.2025.113628. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00431.Components
public import Papers.arxiv_2505_00431.SymmetricUnique

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Connected.Basic
import Papers.arxiv_2505_00431.BlowUp
import TauCeti.Topology.ContinuousMap.Ascoli
import TauCeti.Topology.Order.ProjIcc

/-!
# Symmetric Positive Solution `𝒞¹` Bounds and Bifurcation Asymptotics

Establishes the half-interval mixed Dirichlet–Neumann correspondence, sharp a priori `𝒞¹` bounds,
blow-up as $\lambda \to -\infty$, and bifurcation asymptotics at $\lambda = \pi^2$ for the unique
symmetric positive solutions of the Moore–Nehari Dirichlet problem
$-u'' = \lambda u + a_h(x) u^p$ on $(0, 1)$ with $u(0) = u(1) = 0$ under standard Lean axioms:
1. **Half-interval mixed BVP equivalence**: canonical correspondence between positive solutions of
   the mixed Dirichlet–Neumann problem on $[0, 1 / 2]$ and symmetric positive solutions on $[0, 1]$
   via restriction and even reflection (`evenReflect01`).
2. **A priori `𝒞¹` bounds and blow-up as $\lambda \to -\infty$**: sharp lower bound
   $(-\lambda)^{1/(p-1)} \le \|u\|_\infty$ for $\lambda < 0$, Wronskian-concavity bound near
   $\lambda = \pi^2$, phase-plane time bound for $\lambda < 0$, and boundedness of
   $\{u_\lambda : \lambda \in [\lambda_0, \pi^2)\}$ in `C1UnitInterval`.
3. **Bifurcation limit at $\pi^2$ and non-degeneracy below $\pi^2$**: convergence
   $\lim_{\lambda \to (\pi^2)^-} u_\lambda = 0$ in `C1UnitInterval` and `C([0, 1], ℝ)`, together
   with sequential separation from `0` for $\lambda_n \to \mu < \pi^2$. Global continuity,
   component parameterization, and subcomponent inclusion are proved in
   `Papers.arxiv_2505_00431.SymmetricComponent`.

## Main declarations

* **Half-interval BVP correspondence**: `IsHalfMooreNehariSol`, `IsPosHalfMooreNehariSol`,
  `evenReflect01`, `isPosHalfMooreNehariSol_of_isSymmPosMooreNehariSol`,
  `isSymmPosMooreNehariSol_evenReflect01`,
  `isPosHalfMooreNehariSol_iff_exists_isSymmPosMooreNehariSol`.
* **`𝒞¹` lift, a priori bounds & blow-up**: `symmPosSolC1`, `norm_symmPosSol_pos`,
  `neg_lam_rpow_le_norm_of_isPosMooreNehariSolC0`, `tendsto_norm_symmPosSol_atBot`,
  `wronskian_concavity_norm_rpow_le`, `norm_rpow_le_of_neg_lam_isPosMooreNehariSolC0`,
  `isBounded_image_symmPosSolC1_Ico`, `isBounded_image_symmPosSol_Ico`.
* **Bifurcation at $\pi^2$ & interior non-vanishing**: `tendsto_symmPosSol_nhdsLT_pi_sq`,
  `tendsto_symmPosSolC1_nhdsLT_pi_sq`, `not_tendsto_zero_symmPosSol_of_lt_pi_sq`.

## Source correspondence

Source: `LGMHZ_25.tex` (`arXiv:2505.00431`):
- `\label{ii.25}`: `IsHalfMooreNehariSol`, `IsPosHalfMooreNehariSol`,
  `isPosHalfMooreNehariSol_iff_exists_isSymmPosMooreNehariSol`.
- `\label{th2.2}` (b)–(c): `tendsto_symmPosSol_nhdsLT_pi_sq`,
  `tendsto_symmPosSolC1_nhdsLT_pi_sq`, `not_tendsto_zero_symmPosSol_of_lt_pi_sq`,
  `isBounded_image_symmPosSolC1_Ico`, `isBounded_image_symmPosSol_Ico`.
- `\label{ii.28}`: `neg_lam_rpow_le_norm_of_isPosMooreNehariSolC0`,
  `tendsto_norm_symmPosSol_atBot`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped ContDiff intervalIntegral

namespace Papers.arxiv_2505_00431

/-! ### 1. Half-Interval Mixed BVP Correspondence -/

/-- Weak `C¹([0, 1 / 2])` integral formulation of the half-interval mixed Dirichlet–Neumann
Moore–Nehari problem `-u'' = λ u + a_h(x) |u|^{p - 1} u` on `(0, 1 / 2)` with `u(0) = 0` and
`u'(1 / 2) = 0`. -/
def IsHalfMooreNehariSol (p lam h : ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 u (Set.Icc 0 (1 / 2)) ∧ u 0 = 0 ∧
    derivWithin u (Set.Icc 0 (1 / 2)) (1 / 2) = 0 ∧
    ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
      derivWithin u (Set.Icc 0 (1 / 2)) x - derivWithin u (Set.Icc 0 (1 / 2)) 0 =
        -∫ t in (0 : ℝ)..x, (lam * u t + mooreNehariWeight h t * superlinearPow p (u t))

/-- Definitional unfolding of `IsHalfMooreNehariSol`. -/
theorem isHalfMooreNehariSol_def (p lam h : ℝ) (u : ℝ → ℝ) :
    IsHalfMooreNehariSol p lam h u =
      (ContDiffOn ℝ 1 u (Set.Icc 0 (1 / 2)) ∧ u 0 = 0 ∧
        derivWithin u (Set.Icc 0 (1 / 2)) (1 / 2) = 0 ∧
        ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
          derivWithin u (Set.Icc 0 (1 / 2)) x - derivWithin u (Set.Icc 0 (1 / 2)) 0 =
            -∫ t in (0 : ℝ)..x,
              (lam * u t + mooreNehariWeight h t * superlinearPow p (u t))) := by rfl

@[simp, grind =]
theorem isHalfMooreNehariSol_iff {p lam h : ℝ} {u : ℝ → ℝ} :
    IsHalfMooreNehariSol p lam h u ↔
      ContDiffOn ℝ 1 u (Set.Icc 0 (1 / 2)) ∧ u 0 = 0 ∧
        derivWithin u (Set.Icc 0 (1 / 2)) (1 / 2) = 0 ∧
        ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
          derivWithin u (Set.Icc 0 (1 / 2)) x - derivWithin u (Set.Icc 0 (1 / 2)) 0 =
            -∫ t in (0 : ℝ)..x,
              (lam * u t + mooreNehariWeight h t * superlinearPow p (u t)) := by rfl

/-- Positive solution predicate for the half-interval mixed Dirichlet–Neumann Moore–Nehari BVP
on `[0, 1 / 2]`. -/
def IsPosHalfMooreNehariSol (p lam h : ℝ) (u : ℝ → ℝ) : Prop :=
  IsHalfMooreNehariSol p lam h u ∧ (∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ u x) ∧
    ∃ x ∈ Set.Icc (0 : ℝ) (1 / 2), 0 < u x

/-- Definitional unfolding of `IsPosHalfMooreNehariSol`. -/
theorem isPosHalfMooreNehariSol_def (p lam h : ℝ) (u : ℝ → ℝ) :
    IsPosHalfMooreNehariSol p lam h u =
      (IsHalfMooreNehariSol p lam h u ∧ (∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ u x) ∧
        ∃ x ∈ Set.Icc (0 : ℝ) (1 / 2), 0 < u x) := by rfl

@[simp, grind =]
theorem isPosHalfMooreNehariSol_iff {p lam h : ℝ} {u : ℝ → ℝ} :
    IsPosHalfMooreNehariSol p lam h u ↔
      IsHalfMooreNehariSol p lam h u ∧ (∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ u x) ∧
        ∃ x ∈ Set.Icc (0 : ℝ) (1 / 2), 0 < u x := by rfl

/-- Even reflection about `x = 1 / 2`, extending a function `u` on `[0, 1 / 2]` to `[0, 1]` via
`u(x)` for `x ≤ 1 / 2` and `u(1 - x)` for `x > 1 / 2`. -/
def evenReflect01 (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then u x else u (1 - x)

/-- Definitional unfolding of `evenReflect01`. -/
theorem evenReflect01_def (u : ℝ → ℝ) (x : ℝ) :
    evenReflect01 u x = if x ≤ 1 / 2 then u x else u (1 - x) := by rfl

@[grind =]
theorem evenReflect01_of_le {u : ℝ → ℝ} {x : ℝ} (hx : x ≤ 1 / 2) :
    evenReflect01 u x = u x := by
  rw [evenReflect01_def]; split_ifs; rfl

@[grind =]
theorem evenReflect01_of_gt {u : ℝ → ℝ} {x : ℝ} (hx : 1 / 2 < x) :
    evenReflect01 u x = u (1 - x) := by
  rw [evenReflect01_def]; split_ifs with h <;> [linarith; rfl]

/-- `evenReflect01 u` is symmetric about `x = 1 / 2` on `[0, 1]`. -/
theorem isSymmetricIcc01_evenReflect01 (u : ℝ → ℝ) : IsSymmetricIcc01 (evenReflect01 u) := by
  intro x hx
  rcases lt_trichotomy x (1 / 2) with hlt | rfl | hgt
  · rw [evenReflect01_of_le hlt.le, evenReflect01_of_gt (by linarith), sub_sub_cancel]
  · norm_num
  · rw [evenReflect01_of_gt hgt, evenReflect01_of_le (by linarith)]

private lemma derivWithin_midpoint_zero_of_symm {u : ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (Set.Icc 0 1))
    (hsym : IsSymmetricIcc01 u) :
    derivWithin u (Set.Icc 0 1) (1 / 2) = 0 := by
  have hmid : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
  have hd_u : HasDerivWithinAt u (derivWithin u (Set.Icc 0 1) (1 / 2))
      (Set.Icc 0 1) ((fun t : ℝ ↦ 1 - t) (1 / 2)) := by
    dsimp only; rw [h12]
    exact (hu.differentiableOn one_ne_zero (1 / 2) hmid).hasDerivWithinAt
  have hd_sub : HasDerivWithinAt (fun t : ℝ ↦ 1 - t) (-1) (Set.Icc 0 1) (1 / 2) := by
    simpa using ((hasDerivAt_id (1 / 2 : ℝ)).const_sub (1 : ℝ)).hasDerivWithinAt
  have hd_comp : HasDerivWithinAt (fun t ↦ u (1 - t))
      (-derivWithin u (Set.Icc 0 1) (1 / 2)) (Set.Icc 0 1) (1 / 2) :=
    (hd_u.comp (1 / 2) hd_sub
      fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩).congr_deriv (by ring)
  have heq : EqOn (fun t ↦ u (1 - t)) u (Set.Icc 0 1) := fun t ht ↦ hsym t ht
  have hd_eq := (hd_comp.congr heq.symm (heq hmid).symm).derivWithin
    (uniqueDiffOn_Icc zero_lt_one (1 / 2) hmid)
  linarith

/-- Restricting any symmetric weak Moore–Nehari solution on `[0, 1]` to `[0, 1 / 2]` yields a
half-interval mixed Dirichlet–Neumann solution. -/
theorem isHalfMooreNehariSol_of_isMooreNehariSol_symm {p lam h : ℝ} {u : ℝ → ℝ}
    (hu : IsMooreNehariSol p lam h u) (hsym : IsSymmetricIcc01 u) :
    IsHalfMooreNehariSol p lam h u := by
  have hsub : Set.Icc (0 : ℝ) (1 / 2) ⊆ Set.Icc 0 1 := Icc_subset_Icc_right (by norm_num)
  have hd_eq : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
      derivWithin u (Set.Icc 0 (1 / 2)) x = derivWithin u (Set.Icc 0 1) x := fun x hx ↦
    (((hu.contDiffOn.differentiableOn one_ne_zero x (hsub hx)).hasDerivWithinAt).mono
      hsub).derivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1 / 2) x hx)
  rw [isHalfMooreNehariSol_iff]
  refine ⟨hu.contDiffOn.mono hsub, hu.eq_zero_left, ?_, fun x hx ↦ ?_⟩
  · rw [hd_eq (1 / 2) ⟨by norm_num, le_rfl⟩]
    exact derivWithin_midpoint_zero_of_symm hu.contDiffOn hsym
  · rw [hd_eq x hx, hd_eq 0 ⟨le_rfl, by norm_num⟩]
    exact hu.derivWithin_sub (hsub hx)

/-- Restricting any symmetric positive Moore–Nehari solution on `[0, 1]` to `[0, 1 / 2]` yields a
positive solution of the half-interval mixed BVP. -/
theorem isPosHalfMooreNehariSol_of_isSymmPosMooreNehariSol {p lam h : ℝ} {u : ℝ → ℝ}
    (hu : IsSymmPosMooreNehariSol p lam h u) :
    IsPosHalfMooreNehariSol p lam h u := by
  have hsub : Set.Icc (0 : ℝ) (1 / 2) ⊆ Set.Icc 0 1 := Icc_subset_Icc_right (by norm_num)
  obtain ⟨x₀, hx₀, hpos⟩ := hu.1.exists_pos
  rw [isPosHalfMooreNehariSol_iff]
  refine ⟨isHalfMooreNehariSol_of_isMooreNehariSol_symm hu.1.isSol hu.2,
    fun x hx ↦ hu.1.nonneg (hsub hx), ?_⟩
  rcases le_or_gt x₀ (1 / 2) with hle | hgt
  · exact ⟨x₀, ⟨hx₀.1, hle⟩, hpos⟩
  · exact ⟨1 - x₀, ⟨by linarith [hx₀.2], by linarith⟩, by rwa [hu.2 x₀ hx₀]⟩

private lemma exists_contDiff_eqOn_Icc_half {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Set.Icc 0 (1 / 2))) :
    ∃ uL : ℝ → ℝ, ContDiff ℝ 1 uL ∧ EqOn uL u (Set.Icc 0 (1 / 2)) ∧
      EqOn (deriv uL) (derivWithin u (Set.Icc 0 (1 / 2))) (Set.Icc 0 (1 / 2)) := by
  have hud := uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1 / 2)
  have hdu := ContDiffOn.continuousOn_derivWithin hu hud le_rfl
  obtain ⟨dg, hdg_c, hdg_eq⟩ := ContinuousOn.exists_continuous_eqOn_Icc hdu
  let uL : ℝ → ℝ := fun x ↦ u 0 + ∫ t in (0 : ℝ)..x, dg t
  have hderiv : ∀ x, HasDerivAt uL (dg x) x := fun x ↦
    (intervalIntegral.integral_hasDerivAt_right (hdg_c.intervalIntegrable 0 x)
      hdg_c.aestronglyMeasurable.stronglyMeasurableAtFilter hdg_c.continuousAt).const_add _
  have huL_c1 : ContDiff ℝ 1 uL :=
    contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hderiv x).differentiableAt,
      by rwa [show deriv uL = dg from funext fun x ↦ (hderiv x).deriv]⟩
  refine ⟨uL, huL_c1, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hint : ∫ t in (0 : ℝ)..x, dg t =
        ∫ t in (0 : ℝ)..x, derivWithin u (Set.Icc 0 (1 / 2)) t :=
      intervalIntegral.integral_congr (hdg_eq.mono (uIcc_of_le hx.1 ▸ Icc_subset_Icc_right hx.2))
    have hftc : u x - u 0 = ∫ t in (0 : ℝ)..x, derivWithin u (Set.Icc 0 (1 / 2)) t :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
        (hu.continuousOn.mono (Icc_subset_Icc_right hx.2))
        (fun t ht ↦ ((hu.differentiableOn one_ne_zero t
          ⟨ht.1.le, ht.2.le.trans hx.2⟩).hasDerivWithinAt).hasDerivAt
          (Icc_mem_nhds ht.1 (ht.2.trans_le hx.2)))
        (hdu.mono (uIcc_of_le hx.1 ▸ Icc_subset_Icc_right hx.2)).intervalIntegrable).symm
    dsimp only [uL]; linarith
  · rw [(hderiv x).deriv, hdg_eq hx]

/-- Evenly reflecting a half-interval mixed BVP solution across `x = 1 / 2` produces a weak
Moore–Nehari solution on `[0, 1]`. -/
theorem isMooreNehariSol_evenReflect01 {p lam h : ℝ} (hp : 1 ≤ p) {u : ℝ → ℝ}
    (hu : IsHalfMooreNehariSol p lam h u) :
    IsMooreNehariSol p lam h (evenReflect01 u) := by
  rw [isHalfMooreNehariSol_iff] at hu
  rcases hu with ⟨hc1, hu0, hd_half, h_int_eq⟩
  obtain ⟨uL, huL_c1, huL_eq, hduL_eq⟩ := exists_contDiff_eqOn_Icc_half hc1
  let uR : ℝ → ℝ := fun x ↦ uL (1 - x)
  have huR_c1 : ContDiff ℝ 1 uR := huL_c1.comp (contDiff_const.sub contDiff_id)
  have hduR : ∀ x, deriv uR x = -deriv uL (1 - x) := fun x ↦ by
    have hd : HasDerivAt uR (-deriv uL (1 - x)) x :=
      ((huL_c1.differentiable one_ne_zero (1 - x)).hasDerivAt.comp x
        ((hasDerivAt_id x).const_sub (1 : ℝ))).congr_deriv (by ring)
    exact hd.deriv
  have ha_val : uL (1 / 2) = uR (1 / 2) := by dsimp [uR]; norm_num
  have hda_zero : deriv uL (1 / 2) = 0 := by
    rw [hduL_eq ⟨by norm_num, le_rfl⟩, hd_half]
  have ha_der : deriv uL (1 / 2) = deriv uR (1 / 2) := by
    rw [hduR, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, hda_zero, neg_zero]
  let g : ℝ → ℝ := ODE.glueTwoPiece (1 / 2) uL uR
  have hg_c1 : ContDiff ℝ 1 g := ODE.contDiff_one_glueTwoPiece huL_c1 huR_c1 ha_val ha_der
  have hdg : deriv g = ODE.glueTwoPiece (1 / 2) (deriv uL) (deriv uR) :=
    ODE.deriv_glueTwoPiece huL_c1 huR_c1 ha_val ha_der
  have heq_on : EqOn (evenReflect01 u) g (Set.Icc 0 1) := fun x hx ↦ by
    rcases le_or_gt x (1 / 2) with hle | hgt
    · rw [evenReflect01_of_le hle, ← huL_eq ⟨hx.1, hle⟩]
      exact (ODE.glueTwoPiece_of_le ha_val hle).symm
    · rw [evenReflect01_of_gt hgt, ← huL_eq ⟨by linarith [hx.2], by linarith⟩]
      exact (ODE.glueTwoPiece_of_ge hgt.le uL uR).symm
  have hv_c1 : ContDiffOn ℝ 1 (evenReflect01 u) (Set.Icc 0 1) := hg_c1.contDiffOn.congr heq_on
  have hdv_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      derivWithin (evenReflect01 u) (Set.Icc 0 1) x = deriv g x := fun x hx ↦ by
    rw [derivWithin_congr heq_on (heq_on hx)]
    exact (hg_c1.differentiable one_ne_zero x).hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one x hx)
  let rhs : ℝ → ℝ := fun t ↦
    lam * evenReflect01 u t + mooreNehariWeight h t * superlinearPow p (evenReflect01 u t)
  have hrhs_int : IntervalIntegrable rhs volume 0 1 :=
    IsMooreNehariSol.intervalIntegrable_rhs hp hv_c1.continuousOn
  have hrhs_half : ∀ y ∈ Set.Icc (0 : ℝ) (1 / 2),
      ∫ t in (0 : ℝ)..y, rhs t =
        ∫ t in (0 : ℝ)..y, (lam * u t + mooreNehariWeight h t * superlinearPow p (u t)) :=
    fun y hy ↦ intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hy.1] at ht
      simp [rhs, evenReflect01_of_le (ht.2.trans hy.2)]
  have hd0_eq : deriv g 0 = derivWithin u (Set.Icc 0 (1 / 2)) 0 := by
    rw [hdg, ODE.glueTwoPiece_of_lt (by norm_num : (0 : ℝ) < 1 / 2), hduL_eq ⟨le_rfl, by norm_num⟩]
  rw [isMooreNehariSol_def]
  refine ⟨hv_c1, by rw [evenReflect01_of_le (by norm_num), hu0],
    by rw [evenReflect01_of_gt (by norm_num), sub_self, hu0], fun x hx ↦ ?_⟩
  rw [hdv_eq x hx, hdv_eq 0 zero_mem_Icc01, hd0_eq]
  rcases le_or_gt x (1 / 2) with hle | hgt
  · have hx_half : x ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hx.1, hle⟩
    rw [hdg, ODE.glueTwoPiece_of_le ha_der hle, hduL_eq hx_half, hrhs_half x hx_half]
    exact h_int_eq x hx_half
  · have h1x_half : 1 - x ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hx.2], by linarith⟩
    have hmid01 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h1x01 : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rw [hdg, ODE.glueTwoPiece_of_ge hgt.le, hduR, hduL_eq h1x_half]
    have hsplit1 : ∫ t in (0 : ℝ)..x, rhs t =
        (∫ t in (0 : ℝ)..(1 / 2), rhs t) + ∫ t in (1 / 2)..x, rhs t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hrhs_int.mono_set (uIcc_subset_Icc (by simp) (by simpa using hmid01)))
        (hrhs_int.mono_set (uIcc_subset_Icc (by simpa using hmid01) (by simpa using hx)))).symm
    have hsym_rhs : EqOn rhs (fun t ↦ rhs (1 - t)) (uIcc (1 / 2) x) := fun t ht ↦ by
      rw [uIcc_of_le hgt.le] at ht
      have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2.trans hx.2⟩
      dsimp only [rhs]
      rw [isSymmetricIcc01_evenReflect01 u t ht01, mooreNehariWeight_one_sub]
    have href : ∫ t in (1 / 2)..x, rhs t = ∫ s in (1 - x)..(1 / 2), rhs s := by
      have hc := intervalIntegral.integral_comp_sub_left rhs (1 : ℝ) (a := (1 / 2 : ℝ)) (b := x)
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring] at hc
      exact (intervalIntegral.integral_congr hsym_rhs).trans hc
    have hsplit2 : ∫ s in (0 : ℝ)..(1 / 2), rhs s =
        (∫ s in (0 : ℝ)..(1 - x), rhs s) + ∫ s in (1 - x)..(1 / 2), rhs s :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hrhs_int.mono_set (uIcc_subset_Icc (by simp) (by simpa using h1x01)))
        (hrhs_int.mono_set (uIcc_subset_Icc (by simpa using h1x01) (by simpa using hmid01)))).symm
    have hi_half := h_int_eq (1 / 2) ⟨by norm_num, le_rfl⟩
    have hi_1x := h_int_eq (1 - x) h1x_half
    rw [hd_half, zero_sub, ← hrhs_half (1 / 2) ⟨by norm_num, le_rfl⟩] at hi_half
    rw [← hrhs_half (1 - x) h1x_half] at hi_1x
    linarith [hsplit1, href, hsplit2, hi_half, hi_1x]

/-- Evenly reflecting a positive half-interval mixed BVP solution across `x = 1 / 2` yields a
symmetric positive Moore–Nehari solution on `[0, 1]` that agrees with `u` on `[0, 1 / 2]`. -/
theorem isSymmPosMooreNehariSol_evenReflect01 {p lam h : ℝ} (hp : 1 ≤ p) {u : ℝ → ℝ}
    (hu : IsPosHalfMooreNehariSol p lam h u) :
    IsSymmPosMooreNehariSol p lam h (evenReflect01 u) ∧
      EqOn (evenReflect01 u) u (Set.Icc 0 (1 / 2)) := by
  rw [isPosHalfMooreNehariSol_iff] at hu
  rcases hu with ⟨hsol, hnn, x₀, hx₀, hpos⟩
  refine ⟨⟨⟨isMooreNehariSol_evenReflect01 hp hsol, fun x hx ↦ ?_,
    ⟨x₀, ⟨hx₀.1, hx₀.2.trans (by norm_num)⟩, by rwa [evenReflect01_of_le hx₀.2]⟩⟩,
    isSymmetricIcc01_evenReflect01 u⟩, fun x hx ↦ evenReflect01_of_le hx.2⟩
  rcases le_or_gt x (1 / 2) with hle | hgt
  · rw [evenReflect01_of_le hle]; exact hnn x ⟨hx.1, hle⟩
  · rw [evenReflect01_of_gt hgt]; exact hnn (1 - x) ⟨by linarith [hx.2], by linarith⟩

/-- Canonical equivalence between positive solutions of the half-interval mixed BVP on `[0, 1 / 2]`
and symmetric positive Moore–Nehari solutions on `[0, 1]`. -/
theorem isPosHalfMooreNehariSol_iff_exists_isSymmPosMooreNehariSol {p lam h : ℝ} (hp : 1 ≤ p)
    {u : ℝ → ℝ} :
    IsPosHalfMooreNehariSol p lam h u ↔
      ∃ v : ℝ → ℝ, IsSymmPosMooreNehariSol p lam h v ∧ EqOn v u (Set.Icc 0 (1 / 2)) := by
  constructor
  · intro hu
    exact ⟨evenReflect01 u, isSymmPosMooreNehariSol_evenReflect01 hp hu⟩
  · rintro ⟨v, hv, heq⟩
    have hv_half := isPosHalfMooreNehariSol_of_isSymmPosMooreNehariSol hv
    rw [isPosHalfMooreNehariSol_iff, isHalfMooreNehariSol_iff] at hv_half ⊢
    rcases hv_half with ⟨⟨hc1, hv0, hd_mid, hint⟩, hnn, x₀, hx₀, hpos⟩
    have hd_congr : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
        derivWithin u (Set.Icc 0 (1 / 2)) x = derivWithin v (Set.Icc 0 (1 / 2)) x :=
      fun x hx ↦ derivWithin_congr heq.symm (heq hx).symm
    refine ⟨⟨hc1.congr heq.symm, by rw [← heq ⟨le_rfl, by norm_num⟩, hv0],
      by rw [hd_congr (1 / 2) ⟨by norm_num, le_rfl⟩, hd_mid], fun x hx ↦ ?_⟩,
      fun x hx ↦ heq hx ▸ hnn x hx, x₀, hx₀, heq hx₀ ▸ hpos⟩
    rw [hd_congr x hx, hd_congr 0 ⟨le_rfl, by norm_num⟩, hint x hx]
    congr 1
    exact intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hx.1] at ht
      rw [heq ⟨ht.1, ht.2.trans hx.2⟩]

/-! ### 2. `𝒞¹` Lift, Blow-Up as `λ → -∞`, and A Priori `𝒞¹` Bounds -/

/-- Canonical `𝒞¹([0, 1]; ℝ)` lift of `symmPosSol p lam h`, equal to `0` outside the active
parameter domain `1 < p ∧ h ∈ [0, 1) ∧ lam < π²`. -/
def symmPosSolC1 (p lam h : ℝ) : C1UnitInterval :=
  if hdom : 1 < p ∧ h ∈ Set.Ico (0 : ℝ) 1 ∧ lam < Real.pi ^ 2 then
    toC1UnitInterval (fun x ↦ symmPosSol p lam h (Set.projIcc 0 1 zero_le_one x))
      (isPosMooreNehariSolC0_symmPosSol hdom.1 hdom.2.1 hdom.2.2).isSol.contDiffOn
  else 0

/-- Definitional unfolding of `symmPosSolC1`. -/
theorem symmPosSolC1_def (p lam h : ℝ) :
    symmPosSolC1 p lam h =
      if hdom : 1 < p ∧ h ∈ Set.Ico (0 : ℝ) 1 ∧ lam < Real.pi ^ 2 then
        toC1UnitInterval (fun x ↦ symmPosSol p lam h (Set.projIcc 0 1 zero_le_one x))
          (isPosMooreNehariSolC0_symmPosSol hdom.1 hdom.2.1 hdom.2.2).isSol.contDiffOn
      else 0 := by rfl

@[grind =]
theorem toC0CLM_symmPosSolC1 (p lam h : ℝ) :
    toC0CLM (symmPosSolC1 p lam h) = symmPosSol p lam h := by
  rw [symmPosSolC1_def]; split_ifs with hdom
  · ext x; simp [Set.projIcc_of_mem zero_le_one x.2]
  · rw [map_zero, symmPosSol_def]; split_ifs; rfl

@[simp, grind =]
theorem symmPosSolC1_of_ge_pi_sq {p lam h : ℝ} (hlam : Real.pi ^ 2 ≤ lam) :
    symmPosSolC1 p lam h = 0 := by
  rw [symmPosSolC1_def]; split_ifs with hdom <;> [linarith [hdom.2.2]; rfl]

@[simp, grind =]
theorem symmPosSolC1_of_le_one {p lam h : ℝ} (hp : p ≤ 1) :
    symmPosSolC1 p lam h = 0 := by
  rw [symmPosSolC1_def]; split_ifs with hdom <;> [linarith [hdom.1]; rfl]

@[simp, grind =]
theorem symmPosSolC1_of_notMem_Ico {p lam h : ℝ} (hh : h ∉ Set.Ico (0 : ℝ) 1) :
    symmPosSolC1 p lam h = 0 := by
  rw [symmPosSolC1_def]; split_ifs with hdom <;> [exact False.elim (hh hdom.2.1); rfl]

/-- Explicit `toC1UnitInterval` representation of `symmPosSolC1` in the active parameter domain
`1 < p`, `h ∈ [0, 1)`, and `lam < π²`. -/
theorem symmPosSolC1_of_lt_pi_sq {p lam h : ℝ} (hp : 1 < p) (hh : h ∈ Set.Ico (0 : ℝ) 1)
    (hlam : lam < Real.pi ^ 2) :
    symmPosSolC1 p lam h =
      toC1UnitInterval (fun x ↦ symmPosSol p lam h (Set.projIcc 0 1 zero_le_one x))
        (isPosMooreNehariSolC0_symmPosSol hp hh hlam).isSol.contDiffOn := by
  rw [symmPosSolC1_def]; split_ifs with hdom <;> [rfl; exact False.elim (hdom ⟨hp, hh, hlam⟩)]

private lemma exists_max_Ioo_eq_norm_of_isPosMooreNehariSolC0 {p lam h : ℝ} (hp : 1 < p)
    {u : C(Set.Icc (0 : ℝ) 1, ℝ)} (hu : IsPosMooreNehariSolC0 p lam h u) :
    let uext := fun x ↦ u (Set.projIcc 0 1 zero_le_one x)
    ∃ xm ∈ Set.Ioo (0 : ℝ) 1, IsMaxOn uext (Set.Icc 0 1) xm ∧ uext xm = ‖u‖ ∧ 0 < ‖u‖ ∧
      derivWithin uext (Set.Icc 0 1) xm = 0 := by
  let uext : ℝ → ℝ := fun x ↦ u (Set.projIcc 0 1 zero_le_one x)
  have hu_pos : IsPosMooreNehariSol p lam h uext := by rwa [isPosMooreNehariSolC0_def] at hu
  have hstr := (isPosMooreNehariSol_iff_strong hp).mp hu_pos
  obtain ⟨xm, hxm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨1 / 2, by norm_num, by norm_num⟩
    hu_pos.isSol.contDiffOn.continuousOn
  have huxm_pos : 0 < uext xm :=
    (hstr.2.1 (1 / 2) ⟨by norm_num, by norm_num⟩).trans_le (hmax ⟨by norm_num, by norm_num⟩)
  have hxm_ioo : xm ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hxm.1 fun h0 ↦ ?_, lt_of_le_of_ne hxm.2 fun h1 ↦ ?_⟩
    · rw [← h0, hu_pos.isSol.eq_zero_left] at huxm_pos; exact lt_irrefl 0 huxm_pos
    · rw [h1, hu_pos.isSol.eq_zero_right] at huxm_pos; exact lt_irrefl 0 huxm_pos
  have hnorm_le : ‖u‖ ≤ uext xm := (ContinuousMap.norm_le _ huxm_pos.le).mpr fun y ↦ by
    have hy : u y = uext y.1 := by simp [uext, Set.projIcc_of_mem zero_le_one y.2]
    rw [hy, Real.norm_eq_abs, abs_of_nonneg (hu_pos.nonneg y.2)]
    exact hmax y.2
  have hle_norm : uext xm ≤ ‖u‖ := by
    have hxm_eq : uext xm = u ⟨xm, hxm⟩ := by simp [uext, Set.projIcc_of_mem zero_le_one hxm]
    exact hxm_eq ▸ (le_abs_self _).trans (ContinuousMap.norm_coe_le_norm u ⟨xm, hxm⟩)
  have hnorm_eq : uext xm = ‖u‖ := le_antisymm hle_norm hnorm_le
  have hd_xm : derivWithin uext (Set.Icc 0 1) xm = 0 :=
    (hmax.isLocalMax (Icc_mem_nhds hxm_ioo.1 hxm_ioo.2)).hasDerivAt_eq_zero
      (((hu_pos.isSol.contDiffOn.differentiableOn one_ne_zero xm hxm).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds hxm_ioo.1 hxm_ioo.2))
  exact ⟨xm, hxm_ioo, hmax, hnorm_eq, hnorm_eq ▸ huxm_pos, hd_xm⟩

private lemma not_forall_rhs_neg_on_Ioo_of_isMaxOn {p lam h xm y : ℝ} (hp : 1 ≤ p)
    {u : ℝ → ℝ} (hu : IsMooreNehariSol p lam h u) (hxm : xm ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (hlt : xm < y) (hmax : IsMaxOn u (Set.Icc 0 1) xm)
    (hd_xm : derivWithin u (Set.Icc 0 1) xm = 0)
    (qf : ℝ → ℝ) (hqf_cont : ContinuousOn qf (Set.Icc xm y))
    (hqf_eq : EqOn (fun t ↦ lam * u t + mooreNehariWeight h t * superlinearPow p (u t))
      qf (Set.Ioo xm y))
    (hqf_neg : ∀ t ∈ Set.Ioo xm y, qf t < 0) : False := by
  let v : ℝ → ℝ := derivWithin u (Set.Icc 0 1)
  have hvc : ContinuousOn v (Set.Icc 0 1) :=
    ContDiffOn.continuousOn_derivWithin hu.contDiffOn (uniqueDiffOn_Icc zero_lt_one) le_rfl
  let rhs : ℝ → ℝ := fun t ↦ lam * u t + mooreNehariWeight h t * superlinearPow p (u t)
  have hrhs_int : IntervalIntegrable rhs volume 0 1 :=
    IsMooreNehariSol.intervalIntegrable_rhs hp hu.contDiffOn.continuousOn
  have hv_pos : ∀ s ∈ Set.Ioo xm y, 0 < v s := fun s hs ↦ by
    have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hxm.1.le.trans hs.1.le, hs.2.le.trans hy.2⟩
    have h0xm : IntervalIntegrable rhs volume 0 xm :=
      hrhs_int.mono_set ((uIcc_subset_Icc zero_mem_Icc01 (Ioo_subset_Icc_self hxm)).trans (by simp))
    have hxms : IntervalIntegrable rhs volume xm s :=
      hrhs_int.mono_set ((uIcc_subset_Icc (Ioo_subset_Icc_self hxm) hs01).trans (by simp))
    have hv_eq : v s = ∫ t in xm..s, (-rhs t) := by
      have hneg := intervalIntegral.integral_neg (a := xm) (b := s) (μ := volume) (f := rhs)
      have h1 := hu.derivWithin_sub (Ioo_subset_Icc_self hxm)
      have h2 := hu.derivWithin_sub hs01
      have h3 := intervalIntegral.integral_add_adjacent_intervals h0xm hxms
      dsimp only [v] at hd_xm ⊢
      linarith
    have hcongr : ∫ t in xm..s, (-rhs t) = ∫ t in xm..s, (-qf t) := by
      rw [intervalIntegral.integral_of_le hs.1.le, intervalIntegral.integral_of_le hs.1.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
        congrArg Neg.neg (hqf_eq ⟨ht.1, ht.2.trans hs.2⟩)
    rw [hv_eq, hcongr]
    refine intervalIntegral.integral_pos hs.1
      (hqf_cont.neg.mono (Icc_subset_Icc_right hs.2.le))
      (fun t ht ↦ ?_) ⟨(xm + s) / 2, ⟨by linarith [hs.1], by linarith [hs.1]⟩,
        neg_pos.mpr (hqf_neg _ ⟨by linarith [hs.1], by linarith [hs.1, hs.2]⟩)⟩
    rcases eq_or_lt_of_le ht.2 with hts_eq | hts
    · rw [hts_eq]
      have hne : (𝓝[Set.Ioo xm s] s).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ioo hs.1.ne]; exact ⟨hs.1.le, le_rfl⟩)
      refine ge_of_tendsto ((hqf_cont.neg s ⟨hs.1.le, hs.2.le⟩).mono_left
        (nhdsWithin_mono s fun z (hz : z ∈ Set.Ioo xm s) ↦ ⟨hz.1.le, hz.2.le.trans hs.2.le⟩)) ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (neg_pos.mpr (hqf_neg z ⟨hz.1, hz.2.trans hs.2⟩)).le
    · exact (neg_pos.mpr (hqf_neg t ⟨ht.1, hts.trans hs.2⟩)).le
  have hftc : u y - u xm = ∫ s in xm..y, v s :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le
      (hu.contDiffOn.continuousOn.mono (Icc_subset_Icc hxm.1.le hy.2))
      (fun s hs ↦ ((hu.contDiffOn.differentiableOn one_ne_zero s
        ⟨hxm.1.le.trans hs.1.le, hs.2.le.trans hy.2⟩).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds (hxm.1.trans hs.1) (hs.2.trans_le hy.2)))
      (hvc.mono (uIcc_of_le hlt.le ▸ Icc_subset_Icc hxm.1.le hy.2)).intervalIntegrable).symm
  have hint_pos : 0 < ∫ s in xm..y, v s := by
    refine intervalIntegral.integral_pos hlt
      (hvc.mono (Icc_subset_Icc hxm.1.le hy.2))
      (fun s hs ↦ ?_)
      ⟨(xm + y) / 2, ⟨by linarith, by linarith⟩, hv_pos _ ⟨by linarith, by linarith⟩⟩
    rcases eq_or_lt_of_le hs.2 with hsy_eq | hsy
    · rw [hsy_eq]
      have hne : (𝓝[Set.Ioo xm y] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ioo hlt.ne]; exact ⟨hlt.le, le_rfl⟩)
      refine ge_of_tendsto ((hvc y hy).mono_left
        (nhdsWithin_mono y fun z (hz : z ∈ Set.Ioo xm y) ↦
          ⟨hxm.1.le.trans hz.1.le, hz.2.le.trans hy.2⟩)) ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (hv_pos z hz).le
    · exact (hv_pos s ⟨hs.1, hsy⟩).le
  have hmax_y : u y ≤ u xm := hmax hy
  linarith [hmax_y, hftc, hint_pos]

private lemma max_notMem_mid_of_neg_lam {p lam h xm : ℝ} (hp : 1 < p)
    (hh : h ∈ Set.Ioo (0 : ℝ) 1) (hlam : lam < 0) {u : ℝ → ℝ}
    (hu : IsPosMooreNehariSol p lam h u) (hxm : xm ∈ Set.Ioo (0 : ℝ) 1)
    (hmax : IsMaxOn u (Set.Icc 0 1) xm) :
    xm ∉ Set.Icc ((1 - h) / 2) ((1 + h) / 2) := by
  intro hmem
  have hstr := (isPosMooreNehariSol_iff_strong hp).mp hu
  rcases hmem.2.eq_or_lt with heq | hlt
  · let w : ℝ → ℝ := fun x ↦ u (1 - x)
    have hw_sol : IsPosMooreNehariSol p lam h w :=
      ⟨(isMooreNehariSol_comp_one_sub hp.le).mpr hu.isSol,
        fun x hx ↦ hu.nonneg ⟨by linarith [hx.2], by linarith [hx.1]⟩,
        1 / 2, ⟨by norm_num, by norm_num⟩,
        by
          dsimp only [w]
          rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring]
          exact hstr.2.1 (1 / 2) ⟨by norm_num, by norm_num⟩⟩
    have hw_max : IsMaxOn w (Set.Icc 0 1) ((1 - h) / 2) := fun x hx ↦ by
      dsimp only [w]
      rw [show 1 - (1 - h) / 2 = (1 + h) / 2 by ring, ← heq]
      exact hmax ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have ha_ioo : (1 - h) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hh.2], by linarith [hh.1]⟩
    have hdw_a : derivWithin w (Set.Icc 0 1) ((1 - h) / 2) = 0 :=
      (hw_max.isLocalMax (Icc_mem_nhds ha_ioo.1 ha_ioo.2)).hasDerivAt_eq_zero
        (((hw_sol.isSol.contDiffOn.differentiableOn one_ne_zero _
          (Ioo_subset_Icc_self ha_ioo)).hasDerivWithinAt).hasDerivAt
          (Icc_mem_nhds ha_ioo.1 ha_ioo.2))
    exact not_forall_rhs_neg_on_Ioo_of_isMaxOn (y := (1 + h) / 2) hp.le hw_sol.isSol ha_ioo
      ⟨by linarith [hh.1, hh.2], by linarith [hh.2]⟩ (by linarith [hh.1]) hw_max hdw_a
      (fun t ↦ lam * w t)
      (continuousOn_const.mul (hw_sol.isSol.contDiffOn.continuousOn.mono
        (Icc_subset_Icc (by linarith [hh.2]) (by linarith [hh.2]))))
      (fun t ht ↦ by simp [mooreNehariWeight_of_mem_mid ht])
      fun t ht ↦ mul_neg_of_neg_of_pos hlam
        (((isPosMooreNehariSol_iff_strong hp).mp hw_sol).2.1 t
          ⟨by linarith [hh.2, ht.1], by linarith [hh.2, ht.2]⟩)
  · have hd_xm : derivWithin u (Set.Icc 0 1) xm = 0 :=
      (hmax.isLocalMax (Icc_mem_nhds hxm.1 hxm.2)).hasDerivAt_eq_zero
        (((hu.isSol.contDiffOn.differentiableOn one_ne_zero xm
          (Ioo_subset_Icc_self hxm)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hxm.1 hxm.2))
    exact not_forall_rhs_neg_on_Ioo_of_isMaxOn (y := (1 + h) / 2) hp.le hu.isSol hxm
      ⟨by linarith [hh.1, hh.2], by linarith [hh.2]⟩ hlt hmax hd_xm
      (fun t ↦ lam * u t)
      (continuousOn_const.mul (hu.isSol.contDiffOn.continuousOn.mono
        (Icc_subset_Icc hxm.1.le (by linarith [hh.2]))))
      (fun t ht ↦ by simp [mooreNehariWeight_of_mem_mid ⟨hmem.1.trans_lt ht.1, ht.2⟩])
      fun t ht ↦ mul_neg_of_neg_of_pos hlam
        (hstr.2.1 t ⟨hxm.1.trans ht.1, ht.2.trans_le (by linarith [hh.2])⟩)

/-- For `1 < p`, `h ∈ [0, 1)`, and `lam < 0`, every positive solution `u` of the Moore–Nehari BVP
satisfies `(-lam) ^ (1 / (p - 1)) ≤ ‖u‖`. -/
theorem neg_lam_rpow_le_norm_of_isPosMooreNehariSolC0 {p lam h : ℝ} (hp : 1 < p)
    (hh : h ∈ Set.Ico (0 : ℝ) 1) (hlam : lam < 0) {u : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hu : IsPosMooreNehariSolC0 p lam h u) :
    (-lam) ^ (1 / (p - 1)) ≤ ‖u‖ := by
  let uext : ℝ → ℝ := fun x ↦ u (Set.projIcc 0 1 zero_le_one x)
  have hu_pos : IsPosMooreNehariSol p lam h uext := by rwa [isPosMooreNehariSolC0_def] at hu
  obtain ⟨xm, hxm_ioo, hmax, hnorm_eq, hnorm_pos, hd_xm⟩ :=
    exists_max_Ioo_eq_norm_of_isPosMooreNehariSolC0 hp hu
  change uext xm = ‖u‖ at hnorm_eq
  have hex_b : ∃ b : ℝ, xm < b ∧ b ≤ 1 ∧ ∀ t ∈ Set.Ioo xm b, mooreNehariWeight h t = 1 := by
    rcases eq_or_lt_of_le hh.1 with rfl | hh_pos
    · refine ⟨1, hxm_ioo.2, le_rfl, fun t ht ↦ ?_⟩
      rcases le_or_gt t (1 / 2) with hL | hR
      · exact mooreNehariWeight_of_mem_left ⟨(hxm_ioo.1.trans ht.1).le, by linarith⟩
      · exact mooreNehariWeight_of_mem_right ⟨by linarith, ht.2.le⟩
    · have hnot_mid := max_notMem_mid_of_neg_lam hp ⟨hh_pos, hh.2⟩ hlam hu_pos hxm_ioo hmax
      rcases lt_or_ge xm ((1 - h) / 2) with hlt_a | hge_a
      · exact ⟨(1 - h) / 2, hlt_a, by linarith [hh.1], fun t ht ↦
          mooreNehariWeight_of_mem_left ⟨(hxm_ioo.1.trans ht.1).le, ht.2.le⟩⟩
      · have hgt_b : (1 + h) / 2 < xm := lt_of_not_ge fun hle_b ↦ hnot_mid ⟨hge_a, hle_b⟩
        exact ⟨1, hxm_ioo.2, le_rfl, fun t ht ↦
          mooreNehariWeight_of_mem_right ⟨(hgt_b.trans ht.1).le, ht.2.le⟩⟩
  obtain ⟨b, hxm_lt_b, hb_le_one, hw_one⟩ := hex_b
  have hrhs_nn : 0 ≤ lam * uext xm + superlinearPow p (uext xm) := by
    by_contra hneg; push Not at hneg
    let qf : ℝ → ℝ := fun t ↦ lam * uext t + superlinearPow p (uext t)
    have hqf_cont : ContinuousOn qf (Set.Icc 0 1) :=
      (continuousOn_const.mul hu_pos.isSol.contDiffOn.continuousOn).add
        ((continuous_superlinearPow hp.le).comp_continuousOn hu_pos.isSol.contDiffOn.continuousOn)
    have hev : ∀ᶠ z in 𝓝 xm, qf z < 0 := by
      have hc : ContinuousWithinAt qf (Set.Icc 0 1) xm := hqf_cont xm (Ioo_subset_Icc_self hxm_ioo)
      exact (hc.continuousAt (Icc_mem_nhds hxm_ioo.1 hxm_ioo.2)).eventually (gt_mem_nhds hneg)
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp hev
    let y : ℝ := min b (xm + δ / 2)
    have hxm_lt_y : xm < y := lt_min hxm_lt_b (by linarith)
    have hy_le_b : y ≤ b := min_le_left _ _
    exact not_forall_rhs_neg_on_Ioo_of_isMaxOn (y := y) hp.le hu_pos.isSol hxm_ioo
      ⟨(hxm_ioo.1.trans hxm_lt_y).le, hy_le_b.trans hb_le_one⟩ hxm_lt_y hmax hd_xm qf
      (hqf_cont.mono (Icc_subset_Icc hxm_ioo.1.le (hy_le_b.trans hb_le_one)))
      (fun t ht ↦ by simp [qf, hw_one t ⟨ht.1, ht.2.trans_le hy_le_b⟩])
      fun t ht ↦ hball (by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
        have ht_lt : t < xm + δ / 2 := ht.2.trans_le (min_le_right _ _)
        linarith)
  rw [hnorm_eq, superlinearPow_def, abs_of_pos hnorm_pos,
    show lam * ‖u‖ + ‖u‖ ^ (p - 1) * ‖u‖ = (lam + ‖u‖ ^ (p - 1)) * ‖u‖ by ring] at hrhs_nn
  have hsum_nn : 0 ≤ lam + ‖u‖ ^ (p - 1) := nonneg_of_mul_nonneg_left hrhs_nn hnorm_pos
  have hpow_ge : -lam ≤ ‖u‖ ^ (p - 1) := by linarith
  have hexp_pos : 0 < 1 / (p - 1) := div_pos one_pos (sub_pos.mpr hp)
  calc (-lam) ^ (1 / (p - 1))
      ≤ (‖u‖ ^ (p - 1)) ^ (1 / (p - 1)) :=
        Real.rpow_le_rpow (neg_pos.mpr hlam).le hpow_ge hexp_pos.le
    _ = ‖u‖ := by
        rw [← Real.rpow_mul hnorm_pos.le, mul_one_div_cancel (sub_pos.mpr hp).ne', Real.rpow_one]

/-- Sup-norm blow-up `lim_{λ → -∞} ‖symmPosSol p lam h‖ = +∞` for `1 < p` and `h ∈ [0, 1)`. -/
theorem tendsto_norm_symmPosSol_atBot {p h : ℝ} (hp : 1 < p) (hh : h ∈ Set.Ico (0 : ℝ) 1) :
    Tendsto (fun lam ↦ ‖symmPosSol p lam h‖) atBot atTop := by
  have hrpow : Tendsto (fun lam : ℝ ↦ (-lam) ^ (1 / (p - 1))) atBot atTop :=
    (tendsto_rpow_atTop (div_pos one_pos (sub_pos.mpr hp))).comp tendsto_neg_atBot_atTop
  refine tendsto_atTop_mono' atBot ?_ hrpow
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with lam hlam
  exact neg_lam_rpow_le_norm_of_isPosMooreNehariSolC0 hp hh hlam
    (isPosMooreNehariSolC0_symmPosSol hp hh (hlam.trans (by positivity)))

/-- Sharp Wronskian-concavity bound for nonnegative spectral parameters: if `1 < p`, `h ∈ [0, 1)`,
and `0 ≤ lam`, then any positive Moore–Nehari solution `u` satisfies
`((1 - h) / 4) ^ (p + 1) * sin (π * (1 - h) / 4) * ‖u‖ ^ (p - 1) ≤ π² - lam`. -/
theorem wronskian_concavity_norm_rpow_le {p lam h : ℝ} (hp : 1 < p) (hh : h ∈ Set.Ico (0 : ℝ) 1)
    (hlam : 0 ≤ lam) {u : C(Set.Icc (0 : ℝ) 1, ℝ)} (hu : IsPosMooreNehariSolC0 p lam h u) :
    ((1 - h) / 4) ^ (p + 1) * Real.sin (Real.pi * ((1 - h) / 4)) * ‖u‖ ^ (p - 1) ≤
      Real.pi ^ 2 - lam := by
  let uext : ℝ → ℝ := fun x ↦ u (Set.projIcc 0 1 zero_le_one x)
  have hu_pos : IsPosMooreNehariSol p lam h uext := by rwa [isPosMooreNehariSolC0_def] at hu
  have hlam_lt : lam < Real.pi ^ 2 := lt_pi_sq_of_isPosMooreNehariSol hp hh hu_pos
  obtain ⟨xm, hxm_ioo, _, hnorm_eq, hnorm_pos, _⟩ :=
    exists_max_Ioo_eq_norm_of_isPosMooreNehariSolC0 hp hu
  change uext xm = ‖u‖ at hnorm_eq
  have hxm : xm ∈ Set.Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hxm_ioo
  have hwron := integral_mooreNehariWeight_wronskian_eq_zero hp.le hu_pos.isSol
  have hlhs_le : (Real.pi ^ 2 - lam) * ∫ x in (0 : ℝ)..1, uext x * Real.sin (Real.pi * x) ≤
      (Real.pi ^ 2 - lam) * ‖u‖ := by
    refine mul_le_mul_of_nonneg_left ?_ (sub_pos.mpr hlam_lt).le
    have hint : IntervalIntegrable (fun x ↦ uext x * Real.sin (Real.pi * x)) volume 0 1 :=
      ((hu_pos.isSol.contDiffOn.continuousOn.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn).mono
        (by simp)).intervalIntegrable
    calc ∫ x in (0 : ℝ)..1, uext x * Real.sin (Real.pi * x)
        ≤ ∫ _ in (0 : ℝ)..1, ‖u‖ :=
          intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const fun x hx ↦ by
            have hux : uext x ≤ ‖u‖ := by
              have hev : uext x = u ⟨x, hx⟩ := by simp [uext, Set.projIcc_of_mem zero_le_one hx]
              exact hev ▸ (le_abs_self _).trans (ContinuousMap.norm_coe_le_norm u ⟨x, hx⟩)
            have hsin_nn : 0 ≤ Real.sin (Real.pi * x) :=
              Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx.1)
                (by nlinarith [Real.pi_pos, hx.2])
            calc uext x * Real.sin (Real.pi * x)
                ≤ ‖u‖ * Real.sin (Real.pi * x) := mul_le_mul_of_nonneg_right hux hsin_nn
              _ ≤ ‖u‖ * 1 := mul_le_mul_of_nonneg_left (Real.sin_le_one _) hnorm_pos.le
              _ = ‖u‖ := mul_one _
      _ = ‖u‖ := by simp
  let a₁ : ℝ := (1 - h) / 4
  let a₂ : ℝ := (1 - h) / 2
  have ha₁_pos : 0 < a₁ := by dsimp [a₁]; linarith [hh.2]
  have ha₁₂ : a₁ ≤ a₂ := by dsimp [a₁, a₂]; linarith [hh.2]
  have ha₂_le_half : a₂ ≤ 1 / 2 := by dsimp [a₂]; linarith [hh.1]
  let F : ℝ → ℝ :=
    fun x ↦ mooreNehariWeight h x * superlinearPow p (uext x) * Real.sin (Real.pi * x)
  have hF_int : IntervalIntegrable F volume 0 1 := by
    have hs : IntervalIntegrable (fun x ↦ superlinearPow p (uext x) * Real.sin (Real.pi * x))
        volume 0 1 :=
      ((((continuous_superlinearPow hp.le).comp_continuousOn
        hu_pos.isSol.contDiffOn.continuousOn).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn).mono
        (by simp)).intervalIntegrable
    have hm := intervalIntegrable_mooreNehariWeight_mul (h := h) hs
    simpa [F, mul_assoc] using hm
  have hF_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ F x := fun x hx ↦ by
    dsimp only [F]
    rw [superlinearPow_of_nonneg hp (hu_pos.nonneg hx)]
    exact mul_nonneg (mul_nonneg (mooreNehariWeight_nonneg h x)
      (Real.rpow_nonneg (hu_pos.nonneg hx) p))
      (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx.1)
        (by nlinarith [Real.pi_pos, hx.2]))
  have ha₁_01 : a₁ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ha₁_pos.le, ha₁₂.trans (ha₂_le_half.trans (by norm_num))⟩
  have ha₂_01 : a₂ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ha₁_pos.le.trans ha₁₂, ha₂_le_half.trans (by norm_num)⟩
  have hsplit : ∫ x in (0 : ℝ)..1, F x =
      (∫ x in (0 : ℝ)..a₁, F x) + ((∫ x in a₁..a₂, F x) + ∫ x in a₂..1, F x) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
        (hF_int.mono_set (uIcc_subset_Icc (by simpa using ha₁_01) (by simpa using ha₂_01)))
        (hF_int.mono_set (uIcc_subset_Icc (by simpa using ha₂_01) (by simp))),
      intervalIntegral.integral_add_adjacent_intervals
        (hF_int.mono_set (uIcc_subset_Icc (by simp) (by simpa using ha₁_01)))
        (hF_int.mono_set (uIcc_subset_Icc (by simpa using ha₁_01) (by simp)))]
  have h_left_nn : 0 ≤ ∫ x in (0 : ℝ)..a₁, F x :=
    intervalIntegral.integral_nonneg ha₁_pos.le fun x hx ↦
      hF_nn x ⟨hx.1, hx.2.trans ha₁_01.2⟩
  have h_right_nn : 0 ≤ ∫ x in a₂..1, F x :=
    intervalIntegral.integral_nonneg ha₂_01.2 fun x hx ↦
      hF_nn x ⟨ha₂_01.1.trans hx.1, hx.2⟩
  let sh : ℝ := Real.sin (Real.pi * a₁)
  have hsh_pos : 0 < sh := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ha₁_pos)
    (by have : a₁ ≤ 1 / 4 := by dsimp [a₁]; linarith [hh.1]
        nlinarith [Real.pi_pos])
  have h_mid_lb : a₁ ^ (p + 1) * sh * (‖u‖ ^ (p - 1) * ‖u‖) ≤ ∫ x in a₁..a₂, F x := by
    have hconst : a₁ ^ (p + 1) * sh * (‖u‖ ^ (p - 1) * ‖u‖) =
        ∫ _ in a₁..a₂, (a₁ * ‖u‖) ^ p * sh := by
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show a₂ - a₁ = a₁ by dsimp [a₁, a₂]; ring,
        Real.mul_rpow ha₁_pos.le hnorm_pos.le,
        show a₁ ^ (p + 1) = a₁ * a₁ ^ p by
          rw [show p + 1 = 1 + p by ring, Real.rpow_add ha₁_pos, Real.rpow_one],
        show ‖u‖ ^ p = ‖u‖ ^ (p - 1) * ‖u‖ by
          conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add hnorm_pos, Real.rpow_one]]
      ring
    rw [hconst]
    refine intervalIntegral.integral_mono_on ha₁₂ intervalIntegrable_const
      (hF_int.mono_set (uIcc_subset_Icc (by simpa using ha₁_01) (by simpa using ha₂_01)))
      fun x hx ↦ ?_
    have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨ha₁_01.1.trans hx.1, hx.2.trans ha₂_01.2⟩
    have htent := min_mul_le_of_isPosMooreNehariSol_of_nonneg hp hlam hu_pos hxm hx01
    rw [hnorm_eq, min_eq_left (by linarith [hx.2, ha₂_le_half])] at htent
    have hu_lb : a₁ * ‖u‖ ≤ uext x :=
      (mul_le_mul_of_nonneg_right hx.1 hnorm_pos.le).trans htent
    have hsin_lb : sh ≤ Real.sin (Real.pi * x) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos, mul_nonneg Real.pi_pos.le ha₁_pos.le])
        (by nlinarith [Real.pi_pos, hx.2, ha₂_le_half])
        (mul_le_mul_of_nonneg_left hx.1 Real.pi_pos.le)
    dsimp only [F]
    rw [mooreNehariWeight_of_mem_left ⟨hx01.1, hx.2⟩, one_mul,
      superlinearPow_of_nonneg hp (hu_pos.nonneg hx01)]
    exact mul_le_mul (Real.rpow_le_rpow (by positivity) hu_lb (by positivity)) hsin_lb hsh_pos.le
      (Real.rpow_nonneg (hu_pos.nonneg hx01) p)
  have hprod_le : (a₁ ^ (p + 1) * sh * ‖u‖ ^ (p - 1)) * ‖u‖ ≤ (Real.pi ^ 2 - lam) * ‖u‖ := by
    have : a₁ ^ (p + 1) * sh * (‖u‖ ^ (p - 1) * ‖u‖) ≤ ∫ x in (0 : ℝ)..1, F x := by
      linarith [hsplit, h_left_nn, h_right_nn, h_mid_lb]
    linarith [hwron]
  exact le_of_mul_le_mul_right hprod_le hnorm_pos

private lemma peak_bound_of_max_left {p lam h xm : ℝ} (hp : 1 < p) (hh : h ∈ Set.Ico (0 : ℝ) 1)
    {u : ℝ → ℝ} (hu : IsPosMooreNehariSol p lam h u)
    (hxm : xm ∈ Set.Ioc (0 : ℝ) ((1 - h) / 2)) (hmax : IsMaxOn u (Set.Icc 0 1) xm) :
    u xm ^ (p - 1) ≤ (p + 1) / 2 * (-lam + (2 * Real.pi / (1 - h)) ^ 2) := by
  have hstr := (isPosMooreNehariSol_iff_strong hp).mp hu
  let ah : ℝ := (1 - h) / 2
  have hah_pos : 0 < ah := by dsimp [ah]; linarith [hh.2]
  have hah_le_half : ah ≤ 1 / 2 := by dsimp [ah]; linarith [hh.1]
  have hah_lt_one : ah < 1 := hah_le_half.trans_lt (by norm_num)
  let M : ℝ := u xm
  have hxm_ioo : xm ∈ Set.Ioo (0 : ℝ) 1 := ⟨hxm.1, hxm.2.trans_lt hah_lt_one⟩
  have hM_pos : 0 < M := hstr.2.1 xm hxm_ioo
  let v : ℝ → ℝ := derivWithin u (Set.Icc 0 1)
  have huc : ContinuousOn u (Set.Icc 0 ah) :=
    hu.isSol.contDiffOn.continuousOn.mono (Icc_subset_Icc_right hah_lt_one.le)
  have hvc : ContinuousOn v (Set.Icc 0 ah) :=
    (ContDiffOn.continuousOn_derivWithin hu.isSol.contDiffOn (uniqueDiffOn_Icc zero_lt_one)
      le_rfl).mono (Icc_subset_Icc_right hah_lt_one.le)
  have hv_xm : v xm = 0 :=
    (hmax.isLocalMax (Icc_mem_nhds hxm_ioo.1 hxm_ioo.2)).hasDerivAt_eq_zero
      (((hu.isSol.contDiffOn.differentiableOn one_ne_zero xm
        (Ioo_subset_Icc_self hxm_ioo)).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds hxm_ioo.1 hxm_ioo.2))
  have hode_ah : ∀ t ∈ Set.Ioo 0 ah,
      HasDerivAt u (v t) t ∧ HasDerivAt v (-lam * u t - u t ^ p) t := by
    intro t ht
    have ht01 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hah_lt_one⟩
    have hdu : HasDerivAt u (v t) t :=
      ((hu.isSol.contDiffOn.differentiableOn one_ne_zero t
        (Ioo_subset_Icc_self ht01)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds ht01.1 ht01.2)
    let f : ℝ → ℝ := fun s ↦ lam * u s + mooreNehariWeight h s * superlinearPow p (u s)
    have hf_int : IntervalIntegrable f volume 0 1 :=
      IsMooreNehariSol.intervalIntegrable_rhs hp.le hu.isSol.contDiffOn.continuousOn
    have hfc : ContinuousOn f (Set.Ioo 0 ah) := by
      have heq : EqOn f (fun s ↦ lam * u s + superlinearPow p (u s)) (Set.Ioo 0 ah) :=
        fun s hs ↦ by simp [f, mooreNehariWeight_of_mem_left ⟨hs.1.le, hs.2.le⟩]
      exact ((continuousOn_const.mul (huc.mono Ioo_subset_Icc_self)).add
        ((continuous_superlinearPow hp.le).comp_continuousOn
          (huc.mono Ioo_subset_Icc_self))).congr heq
    have hsm : StronglyMeasurableAtFilter f (𝓝 t) volume :=
      hfc.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo t ht
    have hf_0t : IntervalIntegrable f volume 0 t :=
      hf_int.mono_set
        ((uIcc_subset_Icc zero_mem_Icc01 (Ioo_subset_Icc_self ht01)).trans (by simp))
    have hprim := (intervalIntegral.integral_hasDerivAt_right hf_0t
      hsm (hfc.continuousAt (isOpen_Ioo.mem_nhds ht))).const_sub (v 0)
    have hv_eq : v =ᶠ[𝓝 t] fun z ↦ v 0 - ∫ s in (0 : ℝ)..z, f s :=
      Eventually.mono (isOpen_Ioo.mem_nhds ht01) fun z hz ↦ by
        linarith [hu.isSol.derivWithin_sub (Ioo_subset_Icc_self hz)]
    have hft : -f t = -lam * u t - u t ^ p := by
      simp only [f, mooreNehariWeight_of_mem_left ⟨ht.1.le, ht.2.le⟩, one_mul,
        superlinearPow_of_nonneg hp (hu.nonneg (Ioo_subset_Icc_self ht01))]
      ring
    exact ⟨hdu, (hprim.congr_of_eventuallyEq hv_eq).congr_deriv hft⟩
  have hE := nonlinearEnergy_eq_const_of_ode hp hode_ah huc hvc
  let C : ℝ := lam + 2 / (p + 1) * M ^ (p - 1)
  have hM_p1 : M ^ (p + 1) = M ^ 2 * M ^ (p - 1) := by
    conv_lhs => rw [show p + 1 = (2 : ℝ) + (p - 1) by ring]
    rw [Real.rpow_add hM_pos, Real.rpow_two]
  have hC_pos : 0 < C := by
    have hE0 := hE 0 ⟨le_rfl, hah_pos.le⟩ xm ⟨hxm.1.le, hxm.2⟩
    rw [nonlinearEnergy_apply, nonlinearEnergy_apply, hu.isSol.eq_zero_left, hv_xm,
      Real.zero_rpow (by linarith : p + 1 ≠ 0),
      show u xm = M from rfl] at hE0
    simp only [zero_pow two_ne_zero, mul_zero, zero_div, add_zero, zero_add] at hE0
    have hv0_pos : 0 < v 0 ^ 2 / 2 := div_pos (sq_pos_of_pos hstr.2.2.1) (by norm_num)
    have hrhs_eq : lam * M ^ 2 / 2 + M ^ (p + 1) / (p + 1) = (M ^ 2 / 2) * C := by
      rw [hM_p1]; dsimp only [C]; ring
    have hmul_pos : 0 < (M ^ 2 / 2) * C := by linarith
    exact (mul_pos_iff_of_pos_left (by positivity)).mp hmul_pos
  have hv_sq_lb : ∀ x ∈ Set.Icc 0 ah,
      C * (1 - (u x / M) ^ 2) ≤ (v x / M) ^ 2 := fun x hx ↦ by
    have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hah_lt_one.le⟩
    let s : ℝ := u x / M
    have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (hu.nonneg hx01) hM_pos.le, (div_le_one hM_pos).mpr (hmax hx01)⟩
    have hux_eq : u x = M * s := by dsimp [s]; exact (mul_div_cancel₀ _ hM_pos.ne').symm
    have hEx := hE x hx xm ⟨hxm.1.le, hxm.2⟩
    rw [nonlinearEnergy_apply, nonlinearEnergy_apply, hv_xm, show u xm = M from rfl, hux_eq,
      Real.mul_rpow hM_pos.le hs_mem.1, hM_p1] at hEx
    have hkern : (v x / M) ^ 2 = nonlinearKernel p lam M s := by
      have hp1 : p + 1 ≠ 0 := by linarith
      rw [nonlinearKernel_apply]
      field_simp [hM_pos.ne', hp1] at hEx ⊢
      linarith
    rw [hkern]
    exact nonlinearKernel_lb_of_one_lt hp hM_pos hs_mem
  have hv_ne_of_lt : ∀ x ∈ Set.Icc 0 ah, u x < M → v x ≠ 0 := fun x hx hlt hv0 ↦ by
    have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hah_lt_one.le⟩
    have hs_lt : u x / M < 1 := (div_lt_one hM_pos).mpr hlt
    have hs_nn : 0 ≤ u x / M := div_nonneg (hu.nonneg hx01) hM_pos.le
    have hlb := hv_sq_lb x hx
    rw [hv0, zero_div, zero_pow two_ne_zero] at hlb
    linarith [mul_pos hC_pos (show 0 < 1 - (u x / M) ^ 2 by nlinarith)]
  let S₁ : Set ℝ := { x ∈ Set.Icc 0 xm | u x = M }
  have hxm_S₁ : xm ∈ S₁ := ⟨⟨hxm.1.le, le_rfl⟩, rfl⟩
  have hS₁_bdd : BddBelow S₁ := ⟨0, fun x hx ↦ hx.1.1⟩
  let xm₁ : ℝ := sInf S₁
  have hxm₁_mem_Icc : xm₁ ∈ Set.Icc 0 xm :=
    ⟨le_csInf ⟨xm, hxm_S₁⟩ fun x hx ↦ hx.1.1, csInf_le hS₁_bdd hxm_S₁⟩
  have hS₁_closed : IsClosed S₁ := by
    let uext : ℝ → ℝ := fun x ↦ u (Set.projIcc (0 : ℝ) 1 zero_le_one x)
    have huext_cont : Continuous uext :=
      hu.isSol.contDiffOn.continuousOn.comp_continuous
        (continuous_subtype_val.comp
          (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)))
        fun x ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one x).2
    have heq : S₁ = Set.Icc 0 xm ∩ uext ⁻¹' {M} := by
      ext x
      simp only [S₁, mem_inter_iff, mem_Icc, mem_preimage, mem_singleton_iff, mem_ofPred_eq]
      refine ⟨fun ⟨hx, hu_eq⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hu_eq⟩ ↦ ⟨hx, ?_⟩⟩
      · dsimp only [uext]
        rwa [Set.projIcc_of_mem zero_le_one ⟨hx.1, hx.2.trans hxm_ioo.2.le⟩]
      · dsimp only [uext] at hu_eq
        rwa [Set.projIcc_of_mem zero_le_one ⟨hx.1, hx.2.trans hxm_ioo.2.le⟩] at hu_eq
    rw [heq]
    exact isClosed_Icc.inter (isClosed_singleton.preimage huext_cont)
  have hxm₁_S₁ : xm₁ ∈ S₁ := hS₁_closed.csInf_mem ⟨xm, hxm_S₁⟩ hS₁_bdd
  have huxm₁ : u xm₁ = M := hxm₁_S₁.2
  have hxm₁_pos : 0 < xm₁ := lt_of_le_of_ne hxm₁_mem_Icc.1 fun h0 ↦ by
    have : u 0 = M := h0 ▸ huxm₁
    linarith [hu.isSol.eq_zero_left]
  have hu_lt_before : ∀ x ∈ Set.Ico 0 xm₁, u x < M := fun x hx ↦ by
    have hx01 : x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨hx.1, (hx.2.le.trans hxm₁_mem_Icc.2).trans hxm_ioo.2.le⟩
    exact lt_of_le_of_ne (hmax hx01) fun heq ↦
      hx.2.not_ge (csInf_le hS₁_bdd ⟨⟨hx.1, hx.2.le.trans hxm₁_mem_Icc.2⟩, heq⟩)
  have hv_pos_before : ∀ x ∈ Set.Ico 0 xm₁, 0 < v x := fun x hx ↦ by
    by_contra hle; push Not at hle
    rcases hx.1.eq_or_lt with rfl | hx_pos
    · linarith [hstr.2.2.1]
    · obtain ⟨z, hz, hvz⟩ := intermediate_value_Icc' hx_pos.le
        (hvc.mono (Icc_subset_Icc_right (hx.2.le.trans (hxm₁_mem_Icc.2.trans hxm.2))))
        ⟨hle, hstr.2.2.1.le⟩
      exact hv_ne_of_lt z ⟨hz.1, hz.2.trans (hx.2.le.trans (hxm₁_mem_Icc.2.trans hxm.2))⟩
        (hu_lt_before z ⟨hz.1, hz.2.trans_lt hx.2⟩) hvz
  have h_arcsin_left : Real.sqrt C * xm₁ ≤ Real.pi / 2 := by
    let φ : ℝ → ℝ := fun x ↦ Real.arcsin (u x / M)
    have hφ_cont : ContinuousOn φ (Set.Icc 0 xm₁) :=
      Real.continuous_arcsin.comp_continuousOn
        ((huc.mono (Icc_subset_Icc_right (hxm₁_mem_Icc.2.trans hxm.2))).div_const M)
    have hφ_deriv : ∀ t ∈ Set.Ioo 0 xm₁,
        HasDerivAt φ ((v t / M) / Real.sqrt (1 - (u t / M) ^ 2)) t := fun t ht ↦ by
      have ht_ah : t ∈ Set.Ioo 0 ah := ⟨ht.1, ht.2.trans_le (hxm₁_mem_Icc.2.trans hxm.2)⟩
      have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht_ah.2.le.trans hah_lt_one.le⟩
      have hs_lt : u t / M < 1 := (div_lt_one hM_pos).mpr (hu_lt_before t ⟨ht.1.le, ht.2⟩)
      have hs_gt : -1 < u t / M := by linarith [div_nonneg (hu.nonneg ht01) hM_pos.le]
      refine ((Real.hasDerivAt_arcsin hs_gt.ne' hs_lt.ne).comp t
        ((hode_ah t ht_ah).1.div_const M)).congr_deriv ?_
      ring
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ
      (fun t ↦ (v t / M) / Real.sqrt (1 - (u t / M) ^ 2)) hxm₁_pos hφ_cont hφ_deriv
    have hξ_ah : ξ ∈ Set.Icc 0 ah :=
      ⟨hξ.1.le, hξ.2.le.trans (hxm₁_mem_Icc.2.trans hxm.2)⟩
    have hs_lt : u ξ / M < 1 := (div_lt_one hM_pos).mpr (hu_lt_before ξ ⟨hξ.1.le, hξ.2⟩)
    have hs_nn : 0 ≤ u ξ / M :=
      div_nonneg (hu.nonneg ⟨hξ.1.le, hξ_ah.2.trans hah_lt_one.le⟩) hM_pos.le
    have hden_pos : 0 < Real.sqrt (1 - (u ξ / M) ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith)
    have hvξ_nn : 0 ≤ v ξ / M := div_nonneg (hv_pos_before ξ ⟨hξ.1.le, hξ.2⟩).le hM_pos.le
    have hsq_ge := Real.sqrt_le_sqrt (hv_sq_lb ξ hξ_ah)
    rw [Real.sqrt_mul hC_pos.le, Real.sqrt_sq hvξ_nn] at hsq_ge
    have hquot_ge : Real.sqrt C ≤ (v ξ / M) / Real.sqrt (1 - (u ξ / M) ^ 2) :=
      (le_div_iff₀ hden_pos).mpr hsq_ge
    have hφ0 : φ 0 = 0 := by simp [φ, hu.isSol.eq_zero_left]
    have hφ1 : φ xm₁ = Real.pi / 2 := by simp [φ, huxm₁, div_self hM_pos.ne']
    rw [hφ0, hφ1, sub_zero, sub_zero, eq_div_iff hxm₁_pos.ne'] at hslope
    nlinarith [mul_le_mul_of_nonneg_right hquot_ge hxm₁_pos.le]
  have hsqC_ah : Real.sqrt C * (ah / 2) ≤ Real.pi / 2 := by
    rcases le_or_gt (ah / 2) xm₁ with hge | hlt
    · exact (mul_le_mul_of_nonneg_left hge (Real.sqrt_nonneg C)).trans h_arcsin_left
    · have hxm₁_lt_ah : xm₁ < ah := by linarith
      have hxm₁_ioo_ah : xm₁ ∈ Set.Ioo 0 ah := ⟨hxm₁_pos, hxm₁_lt_ah⟩
      have hxm₁_ioo01 : xm₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hxm₁_pos, hxm₁_lt_ah.trans hah_lt_one⟩
      have hmax₁ : IsMaxOn u (Set.Icc 0 1) xm₁ := fun x hx ↦ by rw [huxm₁]; exact hmax hx
      have hv_xm₁ : v xm₁ = 0 :=
        (hmax₁.isLocalMax (Icc_mem_nhds hxm₁_ioo01.1 hxm₁_ioo01.2)).hasDerivAt_eq_zero
          (hode_ah xm₁ hxm₁_ioo_ah).1
      have hd2_neg : -lam * u xm₁ - u xm₁ ^ p < 0 := by
        rw [huxm₁, show M ^ p = M * M ^ (p - 1) by
          conv_lhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add hM_pos, Real.rpow_one]]
        have hlt_c : 2 / (p + 1) * M ^ (p - 1) < M ^ (p - 1) := by
          have h2p : 2 / (p + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          exact (mul_lt_mul_of_pos_right h2p (Real.rpow_pos_of_pos hM_pos _)).trans_eq (one_mul _)
        have hsum_pos : 0 < lam + M ^ (p - 1) := by dsimp only [C] at hC_pos; linarith
        nlinarith [mul_pos hM_pos hsum_pos]
      have hslope_r := (hasDerivAt_iff_tendsto_slope.mp (hode_ah xm₁ hxm₁_ioo_ah).2).mono_left
        (nhdsWithin_mono xm₁ fun y (hy : y ∈ Set.Ioi xm₁) ↦ hy.ne')
      have hev_neg : ∀ᶠ y in 𝓝[>] xm₁, v y < 0 := by
        filter_upwards [hslope_r.eventually (gt_mem_nhds hd2_neg), self_mem_nhdsWithin]
          with y hy hy_gt
        rw [slope_def_field, hv_xm₁, sub_zero] at hy
        exact ((div_neg_iff.mp hy).resolve_left
          fun hbad ↦ not_le.mpr (sub_pos.mpr hy_gt) hbad.2.le).1
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp
        (eventually_nhdsWithin_iff.mp hev_neg)
      let y₁ : ℝ := min ((xm₁ + ah) / 2) (xm₁ + δ / 2)
      have hy₁_gt : xm₁ < y₁ := lt_min (by linarith) (by linarith)
      have hy₁_lt : y₁ < ah := (min_le_left _ _).trans_lt (by linarith)
      have hv_neg_init : ∀ y ∈ Set.Ioo xm₁ y₁, v y < 0 := fun y hy ↦
        hball (by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
          have : y < xm₁ + δ / 2 := hy.2.trans_le (min_le_right _ _)
          linarith) hy.1
      have hvy₁_neg : v y₁ < 0 :=
        hball (by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy₁_gt)]
          have : y₁ ≤ xm₁ + δ / 2 := min_le_right _ _
          linarith) hy₁_gt
      have hv_neg_after : ∀ y ∈ Set.Ioc xm₁ ah, v y < 0 := by
        intro y hy
        rcases lt_or_ge y y₁ with hlt_y₁ | hge_y₁
        · exact hv_neg_init y ⟨hy.1, hlt_y₁⟩
        by_contra hnn; push Not at hnn
        let S₂ : Set ℝ := { z ∈ Set.Icc y₁ ah | 0 ≤ v z }
        have hy_S₂ : y ∈ S₂ := ⟨⟨hge_y₁, hy.2⟩, hnn⟩
        have hS₂_bdd : BddBelow S₂ := ⟨y₁, fun z hz ↦ hz.1.1⟩
        let x₂ : ℝ := sInf S₂
        have hx₂_Icc : x₂ ∈ Set.Icc y₁ ah :=
          ⟨le_csInf ⟨y, hy_S₂⟩ fun z hz ↦ hz.1.1, (csInf_le hS₂_bdd hy_S₂).trans hy.2⟩
        have hS₂_closed : IsClosed S₂ := by
          let vext : ℝ → ℝ := fun z ↦ v (Set.projIcc 0 1 zero_le_one z)
          have hvext_cont : Continuous vext :=
            (ContDiffOn.continuousOn_derivWithin hu.isSol.contDiffOn
              (uniqueDiffOn_Icc zero_lt_one) le_rfl).comp_continuous
              (continuous_subtype_val.comp
                (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)))
              fun z ↦ (Set.projIcc 0 1 zero_le_one z).2
          have heq : S₂ = Set.Icc y₁ ah ∩ vext ⁻¹' Set.Ici 0 := by
            ext z
            simp only [S₂, mem_inter_iff, mem_Icc, mem_preimage, mem_Ici, mem_ofPred_eq]
            refine ⟨fun ⟨hz, hvz⟩ ↦ ⟨hz, ?_⟩, fun ⟨hz, hvz⟩ ↦ ⟨hz, ?_⟩⟩
            · dsimp only [vext]
              rwa [Set.projIcc_of_mem zero_le_one
                ⟨(hxm₁_pos.trans hy₁_gt).le.trans hz.1, hz.2.trans hah_lt_one.le⟩]
            · dsimp only [vext] at hvz
              rwa [Set.projIcc_of_mem zero_le_one
                ⟨(hxm₁_pos.trans hy₁_gt).le.trans hz.1, hz.2.trans hah_lt_one.le⟩] at hvz
          rw [heq]
          exact isClosed_Icc.inter (isClosed_Ici.preimage hvext_cont)
        have hx₂_S₂ : x₂ ∈ S₂ := hS₂_closed.csInf_mem ⟨y, hy_S₂⟩ hS₂_bdd
        have hy₁_lt_x₂ : y₁ < x₂ := lt_of_le_of_ne hx₂_Icc.1 fun heq ↦ by
          have : 0 ≤ v y₁ := heq ▸ hx₂_S₂.2
          linarith
        have hv_neg_seg : ∀ z ∈ Set.Ioo xm₁ x₂, v z < 0 := fun z hz ↦ by
          rcases lt_or_ge z y₁ with hz1 | hz2
          · exact hv_neg_init z ⟨hz.1, hz1⟩
          · by_contra hnn_z; push Not at hnn_z
            exact hz.2.not_ge (csInf_le hS₂_bdd ⟨⟨hz2, hz.2.le.trans hx₂_Icc.2⟩, hnn_z⟩)
        have hvx₂_np : v x₂ ≤ 0 := by
          have hne : (𝓝[Set.Ioo xm₁ x₂] x₂).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
            (by rw [closure_Ioo (hy₁_gt.trans hy₁_lt_x₂).ne]
                exact ⟨(hy₁_gt.trans hy₁_lt_x₂).le, le_rfl⟩)
          refine le_of_tendsto ((hvc x₂ ⟨(hxm₁_pos.trans (hy₁_gt.trans hy₁_lt_x₂)).le,
              hx₂_Icc.2⟩).mono_left
            (nhdsWithin_mono x₂ fun z (hz : z ∈ Set.Ioo xm₁ x₂) ↦
              ⟨(hxm₁_pos.trans hz.1).le, hz.2.le.trans hx₂_Icc.2⟩)) ?_
          filter_upwards [self_mem_nhdsWithin] with z hz
          exact (hv_neg_seg z hz).le
        have hvx₂_zero : v x₂ = 0 := le_antisymm hvx₂_np hx₂_S₂.2
        obtain ⟨ξ₂, hξ₂, hslope_u⟩ := exists_hasDerivAt_eq_slope u v
          (hy₁_gt.trans hy₁_lt_x₂)
          (huc.mono (Icc_subset_Icc hxm₁_pos.le hx₂_Icc.2))
          fun z hz ↦ (hode_ah z ⟨hxm₁_pos.trans hz.1, hz.2.trans_le hx₂_Icc.2⟩).1
        have hux₂_lt : u x₂ < M := by
          have hvξ₂ : v ξ₂ < 0 := hv_neg_seg ξ₂ hξ₂
          have hpos_dx : 0 < x₂ - xm₁ := sub_pos.mpr (hy₁_gt.trans hy₁_lt_x₂)
          rw [huxm₁, eq_div_iff hpos_dx.ne'] at hslope_u
          nlinarith
        exact hv_ne_of_lt x₂ ⟨(hxm₁_pos.trans (hy₁_gt.trans hy₁_lt_x₂)).le, hx₂_Icc.2⟩
          hux₂_lt hvx₂_zero
      have hu_lt_after : ∀ y ∈ Set.Ioc xm₁ ah, u y < M := fun y hy ↦ by
        obtain ⟨ξ₂, hξ₂, hslope_u⟩ := exists_hasDerivAt_eq_slope u v hy.1
          (huc.mono (Icc_subset_Icc hxm₁_pos.le hy.2))
          fun z hz ↦ (hode_ah z ⟨hxm₁_pos.trans hz.1, hz.2.trans_le hy.2⟩).1
        have hvξ₂ : v ξ₂ < 0 := hv_neg_after ξ₂ ⟨hξ₂.1, (hξ₂.2.trans_le hy.2).le⟩
        have hpos_dx : 0 < y - xm₁ := sub_pos.mpr hy.1
        rw [huxm₁, eq_div_iff hpos_dx.ne'] at hslope_u
        nlinarith
      let ψ : ℝ → ℝ := fun x ↦ -Real.arcsin (u x / M)
      have hψ_cont : ContinuousOn ψ (Set.Icc xm₁ ah) :=
        (Real.continuous_arcsin.comp_continuousOn
          ((huc.mono (Icc_subset_Icc_left hxm₁_pos.le)).div_const M)).neg
      have hψ_deriv : ∀ t ∈ Set.Ioo xm₁ ah,
          HasDerivAt ψ (-(v t / M) / Real.sqrt (1 - (u t / M) ^ 2)) t := fun t ht ↦ by
        have ht_ah : t ∈ Set.Ioo 0 ah := ⟨hxm₁_pos.trans ht.1, ht.2⟩
        have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_ah.1.le, ht.2.le.trans hah_lt_one.le⟩
        have hs_lt : u t / M < 1 := (div_lt_one hM_pos).mpr (hu_lt_after t ⟨ht.1, ht.2.le⟩)
        have hs_gt : -1 < u t / M := by linarith [div_nonneg (hu.nonneg ht01) hM_pos.le]
        refine (((Real.hasDerivAt_arcsin hs_gt.ne' hs_lt.ne).comp t
          ((hode_ah t ht_ah).1.div_const M)).neg).congr_deriv ?_
        ring
      obtain ⟨ξ₃, hξ₃, hslope_ψ⟩ := exists_hasDerivAt_eq_slope ψ
        (fun t ↦ -(v t / M) / Real.sqrt (1 - (u t / M) ^ 2)) hxm₁_lt_ah hψ_cont hψ_deriv
      have hξ₃_ah : ξ₃ ∈ Set.Icc 0 ah := ⟨(hxm₁_pos.trans hξ₃.1).le, hξ₃.2.le⟩
      have hs_lt : u ξ₃ / M < 1 := (div_lt_one hM_pos).mpr (hu_lt_after ξ₃ ⟨hξ₃.1, hξ₃.2.le⟩)
      have hs_nn : 0 ≤ u ξ₃ / M :=
        div_nonneg (hu.nonneg ⟨hξ₃_ah.1, hξ₃_ah.2.trans hah_lt_one.le⟩) hM_pos.le
      have hden_pos : 0 < Real.sqrt (1 - (u ξ₃ / M) ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
      have hvξ₃_neg : v ξ₃ < 0 := hv_neg_after ξ₃ ⟨hξ₃.1, hξ₃.2.le⟩
      have hnv_nn : 0 ≤ -(v ξ₃ / M) :=
        neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hvξ₃_neg.le hM_pos.le)
      have hsq_ge := Real.sqrt_le_sqrt (hv_sq_lb ξ₃ hξ₃_ah)
      rw [Real.sqrt_mul hC_pos.le, ← neg_sq (v ξ₃ / M), Real.sqrt_sq hnv_nn] at hsq_ge
      have hquot_ge : Real.sqrt C ≤ -(v ξ₃ / M) / Real.sqrt (1 - (u ξ₃ / M) ^ 2) :=
        (le_div_iff₀ hden_pos).mpr hsq_ge
      have hψ1 : ψ xm₁ = -Real.pi / 2 := by
        simp only [ψ, huxm₁, div_self hM_pos.ne', Real.arcsin_one]; ring
      have hψ_ah_le : ψ ah ≤ 0 := neg_nonpos.mpr (Real.arcsin_nonneg.mpr
        (div_nonneg (hu.nonneg ⟨hah_pos.le, hah_lt_one.le⟩) hM_pos.le))
      have hdx_pos : 0 < ah - xm₁ := sub_pos.mpr hxm₁_lt_ah
      rw [hψ1, eq_div_iff hdx_pos.ne'] at hslope_ψ
      have h1 : Real.sqrt C * (ah - xm₁) ≤ Real.pi / 2 := by
        nlinarith [mul_le_mul_of_nonneg_right hquot_ge hdx_pos.le]
      exact (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg C)).trans h1
  have hsqC_le : Real.sqrt C ≤ 2 * Real.pi / (1 - h) := by
    rw [le_div_iff₀ (sub_pos.mpr hh.2)]
    dsimp [ah] at hsqC_ah
    linarith
  have hC_le : C ≤ (2 * Real.pi / (1 - h)) ^ 2 :=
    Real.sq_sqrt hC_pos.le ▸ pow_le_pow_left₀ (Real.sqrt_nonneg C) hsqC_le 2
  have hp1 : 0 < p + 1 := by linarith
  have hmul : (p + 1) / 2 * (2 / (p + 1) * M ^ (p - 1)) ≤
      (p + 1) / 2 * (-lam + (2 * Real.pi / (1 - h)) ^ 2) :=
    mul_le_mul_of_nonneg_left (by dsimp [C] at hC_le; linarith) (by positivity)
  have hid : (p + 1) / 2 * (2 / (p + 1) * M ^ (p - 1)) = M ^ (p - 1) := by field_simp [hp1.ne']
  rwa [hid] at hmul

/-- Phase-plane upper bound on `‖u‖ ^ (p - 1)` for `lam < 0`: if `1 < p`, `h ∈ [0, 1)`, and
`lam < 0`, every positive Moore–Nehari solution `u` satisfies
`‖u‖ ^ (p - 1) ≤ (p + 1) / 2 * (-lam + (2 * π / (1 - h)) ^ 2)`. -/
theorem norm_rpow_le_of_neg_lam_isPosMooreNehariSolC0 {p lam h : ℝ} (hp : 1 < p)
    (hh : h ∈ Set.Ico (0 : ℝ) 1) (hlam : lam < 0) {u : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hu : IsPosMooreNehariSolC0 p lam h u) :
    ‖u‖ ^ (p - 1) ≤ (p + 1) / 2 * (-lam + (2 * Real.pi / (1 - h)) ^ 2) := by
  let uext : ℝ → ℝ := fun x ↦ u (Set.projIcc 0 1 zero_le_one x)
  have hu_pos : IsPosMooreNehariSol p lam h uext := by rwa [isPosMooreNehariSolC0_def] at hu
  obtain ⟨xm, hxm_ioo, hmax, hnorm_eq, _, _⟩ :=
    exists_max_Ioo_eq_norm_of_isPosMooreNehariSolC0 hp hu
  rw [← hnorm_eq]
  rcases eq_or_lt_of_le hh.1 with rfl | hh_pos
  · rcases le_or_gt xm (1 / 2) with hle | hgt
    · exact peak_bound_of_max_left hp ⟨le_rfl, zero_lt_one⟩ hu_pos
        ⟨hxm_ioo.1, by linarith⟩ hmax
    · let w : ℝ → ℝ := fun x ↦ uext (1 - x)
      have hw_pos : IsPosMooreNehariSol p lam 0 w :=
        ⟨(isMooreNehariSol_comp_one_sub hp.le).mpr hu_pos.isSol,
          fun x hx ↦ hu_pos.nonneg ⟨by linarith [hx.2], by linarith [hx.1]⟩,
          1 - xm, ⟨by linarith [hxm_ioo.2], by linarith [hxm_ioo.1]⟩, by
            dsimp only [w]; rw [sub_sub_cancel]
            exact ((isPosMooreNehariSol_iff_strong hp).mp hu_pos).2.1 xm hxm_ioo⟩
      have hw_max : IsMaxOn w (Set.Icc 0 1) (1 - xm) := fun x hx ↦ by
        dsimp only [w]; rw [sub_sub_cancel]; exact hmax ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have hb := peak_bound_of_max_left hp ⟨le_rfl, zero_lt_one⟩ hw_pos
        ⟨by linarith [hxm_ioo.2], by linarith⟩ hw_max
      simpa [w, sub_sub_cancel] using hb
  · have hnot_mid := max_notMem_mid_of_neg_lam hp ⟨hh_pos, hh.2⟩ hlam hu_pos hxm_ioo hmax
    rcases lt_or_ge xm ((1 - h) / 2) with hlt | hge
    · exact peak_bound_of_max_left hp hh hu_pos ⟨hxm_ioo.1, hlt.le⟩ hmax
    · have hgt : (1 + h) / 2 < xm := lt_of_not_ge fun hle ↦ hnot_mid ⟨hge, hle⟩
      let w : ℝ → ℝ := fun x ↦ uext (1 - x)
      have hw_pos : IsPosMooreNehariSol p lam h w :=
        ⟨(isMooreNehariSol_comp_one_sub hp.le).mpr hu_pos.isSol,
          fun x hx ↦ hu_pos.nonneg ⟨by linarith [hx.2], by linarith [hx.1]⟩,
          1 - xm, ⟨by linarith [hxm_ioo.2], by linarith [hxm_ioo.1]⟩, by
            dsimp only [w]; rw [sub_sub_cancel]
            exact ((isPosMooreNehariSol_iff_strong hp).mp hu_pos).2.1 xm hxm_ioo⟩
      have hw_max : IsMaxOn w (Set.Icc 0 1) (1 - xm) := fun x hx ↦ by
        dsimp only [w]; rw [sub_sub_cancel]; exact hmax ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have hb := peak_bound_of_max_left hp hh hw_pos
        ⟨by linarith [hxm_ioo.2], by linarith⟩ hw_max
      simpa [w, sub_sub_cancel] using hb

private lemma norm_symmPosSolC1_le {p lam h : ℝ} (hp : 1 < p) (hh : h ∈ Set.Ico (0 : ℝ) 1)
    (hlam : lam < Real.pi ^ 2) :
    let M := ‖symmPosSol p lam h‖
    ‖symmPosSolC1 p lam h‖ ≤ max M (2 * (|lam| + M ^ (p - 1)) * M) := by
  dsimp only
  let u := symmPosSol p lam h
  let M := ‖u‖
  have hM_nn : 0 ≤ M := norm_nonneg u
  let B : ℝ := max M (2 * (|lam| + M ^ (p - 1)) * M)
  have hB_nn : 0 ≤ B := hM_nn.trans (le_max_left _ _)
  rw [symmPosSolC1_of_lt_pi_sq hp hh hlam]
  let uext : ℝ → ℝ := fun x ↦ u (Set.projIcc 0 1 zero_le_one x)
  have hu_pos : IsPosMooreNehariSol p lam h uext := isPosMooreNehariSolC0_symmPosSol hp hh hlam
  have hgreen := (isMooreNehariSol_iff_dirichletGreen01 hp.le).mp hu_pos.isSol
  let rhs : ℝ → ℝ := fun y ↦ lam * uext y + mooreNehariWeight h y * superlinearPow p (uext y)
  have hrhs_int : IntervalIntegrable rhs volume 0 1 :=
    IsMooreNehariSol.intervalIntegrable_rhs hp.le hgreen.1
  have hrhs_le : ∀ y ∈ Set.Icc (0 : ℝ) 1, |rhs y| ≤ (|lam| + M ^ (p - 1)) * M := fun y hy ↦ by
    have huy : |uext y| ≤ M := by
      have hev : uext y = u ⟨y, hy⟩ := by simp [uext, Set.projIcc_of_mem zero_le_one hy]
      rw [hev, ← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm u ⟨y, hy⟩
    have h1 : |lam * uext y| ≤ |lam| * M := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left huy (abs_nonneg _)
    have h2 : |mooreNehariWeight h y * superlinearPow p (uext y)| ≤ M ^ (p - 1) * M := by
      rw [abs_mul, abs_superlinearPow]
      calc |mooreNehariWeight h y| * (|uext y| ^ (p - 1) * |uext y|)
          ≤ 1 * (M ^ (p - 1) * M) := mul_le_mul (abs_mooreNehariWeight_le_one h y)
            (mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) huy (sub_pos.mpr hp).le) huy
              (abs_nonneg _) (Real.rpow_nonneg hM_nn _))
            (by positivity) zero_le_one
        _ = M ^ (p - 1) * M := one_mul _
    calc |rhs y| ≤ |lam * uext y| + |mooreNehariWeight h y * superlinearPow p (uext y)| :=
          abs_add_le _ _
      _ ≤ |lam| * M + M ^ (p - 1) * M := add_le_add h1 h2
      _ = (|lam| + M ^ (p - 1)) * M := by ring
  rw [norm_le_iff_c1UnitInterval hB_nn]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [toC1UnitInterval_fst_apply]
    have hev : uext x.1 = u x := by simp [uext, Set.projIcc_of_mem zero_le_one x.2]
    exact (hev ▸ (Real.norm_eq_abs _ ▸ ContinuousMap.norm_coe_le_norm u x)).trans (le_max_left _ _)
  · rw [toC1UnitInterval_snd_apply, derivWithin_congr hgreen.2 (hgreen.2 x.1 x.2)]
    exact (abs_derivWithin_dirichletGreen01_le hrhs_int hrhs_le x.2).trans
      (by rw [← mul_assoc]; exact le_max_right _ _)

/-- A priori boundedness in `𝒞¹([0, 1]; ℝ)`: for every `1 < p`, `h ∈ [0, 1)`, and `lam₀ : ℝ`,
the family `{symmPosSolC1 p lam h : lam ∈ [lam₀, π²)}` is bounded in `C1UnitInterval`. -/
theorem isBounded_image_symmPosSolC1_Ico {p h : ℝ} (hp : 1 < p) (hh : h ∈ Set.Ico (0 : ℝ) 1)
    (lam₀ : ℝ) :
    Bornology.IsBounded ((fun lam ↦ symmPosSolC1 p lam h) '' Set.Ico lam₀ (Real.pi ^ 2)) := by
  let ch : ℝ := ((1 - h) / 4) ^ (p + 1) * Real.sin (Real.pi * ((1 - h) / 4))
  have ha₁_pos : 0 < (1 - h) / 4 := by linarith [hh.2]
  have hch_pos : 0 < ch := mul_pos (Real.rpow_pos_of_pos ha₁_pos _)
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ha₁_pos)
      (by have : (1 - h) / 4 ≤ 1 / 4 := by linarith [hh.1]
          nlinarith [Real.pi_pos]))
  let P₁ : ℝ := Real.pi ^ 2 / ch
  let P₂ : ℝ := (p + 1) / 2 * (max (-lam₀) 0 + (2 * Real.pi / (1 - h)) ^ 2)
  let Rpow : ℝ := max P₁ P₂
  have hRpow_nn : 0 ≤ Rpow := (by positivity : 0 ≤ P₁).trans (le_max_left _ _)
  let M₀ : ℝ := Rpow ^ (1 / (p - 1))
  have hM₀_nn : 0 ≤ M₀ := Real.rpow_nonneg hRpow_nn _
  let L : ℝ := max |lam₀| (Real.pi ^ 2)
  let B : ℝ := max M₀ (2 * (L + M₀ ^ (p - 1)) * M₀)
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨B, ?_⟩
  rintro _ ⟨lam, hlam_mem, rfl⟩
  rw [mem_closedBall_zero_iff]
  have hlam_abs : |lam| ≤ L := by
    rw [abs_le]
    exact ⟨by linarith [hlam_mem.1, neg_abs_le lam₀, le_max_left |lam₀| (Real.pi ^ 2)],
      hlam_mem.2.le.trans (le_max_right _ _)⟩
  have hu_sol := isPosMooreNehariSolC0_symmPosSol hp hh hlam_mem.2
  have hpow_le : ‖symmPosSol p lam h‖ ^ (p - 1) ≤ Rpow := by
    rcases lt_or_ge lam 0 with hneg | hnn
    · refine (norm_rpow_le_of_neg_lam_isPosMooreNehariSolC0 hp hh hneg hu_sol).trans
        ((mul_le_mul_of_nonneg_left (add_le_add_left (le_max_left (-lam₀) 0 |>.trans'
          (by linarith [hlam_mem.1])) _) (by positivity)).trans (le_max_right _ _))
    · have hw := wronskian_concavity_norm_rpow_le hp hh hnn hu_sol
      have hdiv : ‖symmPosSol p lam h‖ ^ (p - 1) ≤ (Real.pi ^ 2 - lam) / ch :=
        (le_div_iff₀' hch_pos).mpr hw
      exact hdiv.trans ((div_le_div_of_nonneg_right (by linarith) hch_pos.le).trans
        (le_max_left _ _))
  have hM_le : ‖symmPosSol p lam h‖ ≤ M₀ := by
    have hnn_u : 0 ≤ ‖symmPosSol p lam h‖ := norm_nonneg _
    calc ‖symmPosSol p lam h‖
        = (‖symmPosSol p lam h‖ ^ (p - 1)) ^ (1 / (p - 1)) := by
          rw [← Real.rpow_mul hnn_u, mul_one_div_cancel (sub_pos.mpr hp).ne', Real.rpow_one]
      _ ≤ M₀ := Real.rpow_le_rpow (Real.rpow_nonneg hnn_u _) hpow_le
          (div_pos one_pos (sub_pos.mpr hp)).le
  refine (norm_symmPosSolC1_le hp hh hlam_mem.2).trans (max_le (hM_le.trans (le_max_left _ _)) ?_)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hlam_abs
    (Real.rpow_le_rpow (norm_nonneg _) hM_le (sub_pos.mpr hp).le)) zero_le_two)
    hM_le (norm_nonneg _) (by positivity)).trans (le_max_right _ _)

/-- A priori boundedness in `𝒞([0, 1]; ℝ)`: for every `1 < p`, `h ∈ [0, 1)`, and `lam₀ : ℝ`,
the family `{symmPosSol p lam h : lam ∈ [lam₀, π²)}` is bounded in `C([0, 1], ℝ)`. -/
theorem isBounded_image_symmPosSol_Ico {p h : ℝ} (hp : 1 < p) (hh : h ∈ Set.Ico (0 : ℝ) 1)
    (lam₀ : ℝ) :
    Bornology.IsBounded ((fun lam ↦ symmPosSol p lam h) '' Set.Ico lam₀ (Real.pi ^ 2)) := by
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
    (isBounded_image_symmPosSolC1_Ico hp hh lam₀)
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨max B 0, ?_⟩
  rintro _ ⟨lam, hlam_mem, rfl⟩
  rw [mem_closedBall_zero_iff]
  have hq : ‖symmPosSolC1 p lam h‖ ≤ max B 0 :=
    (mem_closedBall_zero_iff.mp (hB ⟨lam, hlam_mem, rfl⟩)).trans (le_max_left B 0)
  dsimp only; rw [← toC0CLM_symmPosSolC1]
  refine (ContinuousMap.norm_le _ (le_max_right B 0)).mpr fun x ↦ ?_
  rw [toC0CLM_apply, Real.norm_eq_abs]
  exact ((norm_le_iff_c1UnitInterval (le_max_right B 0)).mp hq).1 x

/-! ### 3. Bifurcation at `π²`, Global Continuity of `λ ↦ u_λ`, and Spectral Limit Equivalence -/

/-- Bifurcation from `0` at `λ = π²` in `C([0, 1], ℝ)`:
`lim_{λ → (π²)⁻} symmPosSol p lam h = 0`. -/
theorem tendsto_symmPosSol_nhdsLT_pi_sq {p h : ℝ} (hp : 1 < p) (hh : h ∈ Set.Ico (0 : ℝ) 1) :
    Tendsto (fun lam ↦ symmPosSol p lam h) (𝓝[<] (Real.pi ^ 2)) (𝓝 0) := by
  let ch : ℝ := ((1 - h) / 4) ^ (p + 1) * Real.sin (Real.pi * ((1 - h) / 4))
  have ha₁_pos : 0 < (1 - h) / 4 := by linarith [hh.2]
  have hch_pos : 0 < ch := mul_pos (Real.rpow_pos_of_pos ha₁_pos _)
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ha₁_pos)
      (by have : (1 - h) / 4 ≤ 1 / 4 := by linarith [hh.1]
          nlinarith [Real.pi_pos]))
  have hsub_tend : Tendsto (fun lam : ℝ ↦ ((Real.pi ^ 2 - lam) / ch) ^ (1 / (p - 1)))
      (𝓝[<] (Real.pi ^ 2)) (𝓝 0) := by
    have h0 : Tendsto (fun lam : ℝ ↦ (Real.pi ^ 2 - lam) / ch) (𝓝 (Real.pi ^ 2)) (𝓝 0) := by
      simpa using ((tendsto_const_nhds.sub tendsto_id).div_const ch :
        Tendsto (fun lam : ℝ ↦ (Real.pi ^ 2 - lam) / ch) (𝓝 (Real.pi ^ 2))
          (𝓝 ((Real.pi ^ 2 - Real.pi ^ 2) / ch)))
    have hrpow : Tendsto (fun t : ℝ ↦ t ^ (1 / (p - 1))) (𝓝 0) (𝓝 0) := by
      have hc := (Real.continuousAt_rpow_const 0 (1 / (p - 1))
        (Or.inr (div_pos one_pos (sub_pos.mpr hp)).le)).tendsto
      rwa [Real.zero_rpow (div_pos one_pos (sub_pos.mpr hp)).ne'] at hc
    exact hrpow.comp (h0.mono_left nhdsWithin_le_nhds)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsub_tend
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by positivity : (0 : ℝ) < Real.pi ^ 2)),
    self_mem_nhdsWithin] with lam hlam_pos hlam_lt
  have hw := wronskian_concavity_norm_rpow_le hp hh hlam_pos.le
    (isPosMooreNehariSolC0_symmPosSol hp hh hlam_lt)
  have hdiv : ‖symmPosSol p lam h‖ ^ (p - 1) ≤ (Real.pi ^ 2 - lam) / ch :=
    (le_div_iff₀' hch_pos).mpr hw
  calc ‖symmPosSol p lam h‖
      = (‖symmPosSol p lam h‖ ^ (p - 1)) ^ (1 / (p - 1)) := by
        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel (sub_pos.mpr hp).ne', Real.rpow_one]
    _ ≤ ((Real.pi ^ 2 - lam) / ch) ^ (1 / (p - 1)) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hdiv
          (div_pos one_pos (sub_pos.mpr hp)).le

/-- Bifurcation from `0` at `λ = π²` in `𝒞¹([0, 1]; ℝ)`:
`lim_{λ → (π²)⁻} symmPosSolC1 p lam h = 0`. -/
theorem tendsto_symmPosSolC1_nhdsLT_pi_sq {p h : ℝ} (hp : 1 < p) (hh : h ∈ Set.Ico (0 : ℝ) 1) :
    Tendsto (fun lam ↦ symmPosSolC1 p lam h) (𝓝[<] (Real.pi ^ 2)) (𝓝 0) := by
  have hM := (tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_symmPosSol_nhdsLT_pi_sq hp hh))
  have hMp : Tendsto (fun lam ↦ ‖symmPosSol p lam h‖ ^ (p - 1)) (𝓝[<] (Real.pi ^ 2)) (𝓝 0) := by
    have hrpow : Tendsto (fun t : ℝ ↦ t ^ (p - 1)) (𝓝 0) (𝓝 0) := by
      have hc := (Real.continuousAt_rpow_const 0 (p - 1)
        (Or.inr (sub_pos.mpr hp).le)).tendsto
      rwa [Real.zero_rpow (sub_pos.mpr hp).ne'] at hc
    exact hrpow.comp hM
  have hlam_abs : Tendsto (fun lam : ℝ ↦ |lam|) (𝓝[<] (Real.pi ^ 2)) (𝓝 |Real.pi ^ 2|) :=
    (continuous_abs.tendsto (Real.pi ^ 2)).mono_left nhdsWithin_le_nhds
  have hub : Tendsto
      (fun lam ↦ max ‖symmPosSol p lam h‖
        (2 * (|lam| + ‖symmPosSol p lam h‖ ^ (p - 1)) * ‖symmPosSol p lam h‖))
      (𝓝[<] (Real.pi ^ 2)) (𝓝 0) := by
    simpa using hM.max (((hlam_abs.add hMp).const_mul 2).mul hM)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hub
  filter_upwards [self_mem_nhdsWithin] with lam hlam_lt
  exact norm_symmPosSolC1_le hp hh hlam_lt

/-- Every symmetric positive solution for `λ < π²` has strictly positive supremum norm. -/
theorem norm_symmPosSol_pos {p lam h : ℝ} (hp : 1 < p) (hh : h ∈ Set.Ico (0 : ℝ) 1)
    (hlam : lam < Real.pi ^ 2) : 0 < ‖symmPosSol p lam h‖ := by
  obtain ⟨_, _, _, _, hpos, _⟩ := exists_max_Ioo_eq_norm_of_isPosMooreNehariSolC0 hp
    (isPosMooreNehariSolC0_symmPosSol hp hh hlam)
  exact hpos

/-- Non-degeneracy below the principal eigenvalue: if `λₙ < π²` converges to `μ < π²`, then
`symmPosSol p (λₙ) h` cannot converge to `0` in `C([0, 1], ℝ)`. -/
theorem not_tendsto_zero_symmPosSol_of_lt_pi_sq {p h μ : ℝ} (hp : 1 < p)
    (hh : h ∈ Set.Ico (0 : ℝ) 1) (hμ : μ < Real.pi ^ 2) {lam : ℕ → ℝ}
    (hlam_tend : Tendsto lam atTop (𝓝 μ)) (hlam_lt : ∀ n, lam n < Real.pi ^ 2)
    (hu_zero : Tendsto (fun n ↦ symmPosSol p (lam n) h) atTop (𝓝 0)) : False := by
  let u : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ) := fun n ↦ symmPosSol p (lam n) h
  let uext : ℕ → ℝ → ℝ := fun n x ↦ u n (Set.projIcc 0 1 zero_le_one x)
  have hu_pos : ∀ n, IsPosMooreNehariSol p (lam n) h (uext n) := fun n ↦
    isPosMooreNehariSolC0_symmPosSol hp hh (hlam_lt n)
  let α : ℕ → ℝ := fun n ↦ ‖u n‖
  have hα_pos : ∀ n, 0 < α n := fun n ↦ norm_symmPosSol_pos hp hh (hlam_lt n)
  have hα_tend : Tendsto α atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mp hu_zero
  have hαp_tend : Tendsto (fun n ↦ α n ^ (p - 1)) atTop (𝓝 0) := by
    have hrpow : Tendsto (fun t : ℝ ↦ t ^ (p - 1)) (𝓝 0) (𝓝 0) := by
      have hc := (Real.continuousAt_rpow_const 0 (p - 1)
        (Or.inr (sub_pos.mpr hp).le)).tendsto
      rwa [Real.zero_rpow (sub_pos.mpr hp).ne'] at hc
    exact hrpow.comp hα_tend
  obtain ⟨L₁, hL₁⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp
    (isBounded_range_of_tendsto lam hlam_tend)
  obtain ⟨L₂, hL₂⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp
    (isBounded_range_of_tendsto (fun n ↦ α n ^ (p - 1)) hαp_tend)
  let L : ℝ := max L₁ 0 + max L₂ 0
  have hL_nn : 0 ≤ L := add_nonneg (le_max_right _ _) (le_max_right _ _)
  let w : ℕ → ℝ → ℝ := fun n x ↦ (α n)⁻¹ * uext n x
  let nl : ℕ → ℝ → ℝ := fun n x ↦ mooreNehariWeight h x * ((α n)⁻¹ * superlinearPow p (uext n x))
  have hw_c1 : ∀ n, ContDiffOn ℝ 1 (w n) (Set.Icc 0 1) := fun n ↦
    contDiffOn_const.mul (hu_pos n).isSol.contDiffOn
  have hw_nn : ∀ n, ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w n x := fun n x hx ↦
    mul_nonneg (inv_nonneg.mpr (hα_pos n).le) ((hu_pos n).nonneg hx)
  have hw_le_one : ∀ n, ∀ x ∈ Set.Icc (0 : ℝ) 1, |w n x| ≤ 1 := fun n x hx ↦ by
    rw [abs_of_nonneg (hw_nn n x hx)]
    have hev : uext n x = u n ⟨x, hx⟩ := by simp [uext, Set.projIcc_of_mem zero_le_one hx]
    exact (inv_mul_le_iff₀ (hα_pos n)).mpr
      ((hev ▸ (le_abs_self _).trans (ContinuousMap.norm_coe_le_norm (u n) ⟨x, hx⟩)).trans_eq
        (mul_one _).symm)
  have hnl_le : ∀ n, ∀ x ∈ Set.Icc (0 : ℝ) 1, |nl n x| ≤ α n ^ (p - 1) := fun n x hx ↦ by
    have hev : uext n x = u n ⟨x, hx⟩ := by simp [uext, Set.projIcc_of_mem zero_le_one hx]
    have hu_le : |uext n x| ≤ α n := by
      rw [hev, ← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm (u n) ⟨x, hx⟩
    dsimp only [nl]
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (hα_pos n)), abs_superlinearPow]
    calc |mooreNehariWeight h x| * ((α n)⁻¹ * (|uext n x| ^ (p - 1) * |uext n x|))
        = |mooreNehariWeight h x| * (|uext n x| ^ (p - 1) * ((α n)⁻¹ * |uext n x|)) := by ring
      _ ≤ 1 * (α n ^ (p - 1) * 1) := mul_le_mul (abs_mooreNehariWeight_le_one h x)
          (mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) hu_le (sub_pos.mpr hp).le)
            ((inv_mul_le_iff₀ (hα_pos n)).mpr (by linarith)) (by positivity)
            (Real.rpow_nonneg (hα_pos n).le _)) (by positivity) zero_le_one
      _ = α n ^ (p - 1) := by ring
  let rhs : ℕ → ℝ → ℝ := fun n y ↦ lam n * w n y + nl n y
  have hrhs_int : ∀ n, IntervalIntegrable (rhs n) volume 0 1 := fun n ↦ by
    have h1 : IntervalIntegrable (fun y ↦ lam n * w n y) volume 0 1 :=
      ((continuousOn_const.mul (hw_c1 n).continuousOn).mono (by simp)).intervalIntegrable
    have h2 : IntervalIntegrable (nl n) volume 0 1 :=
      intervalIntegrable_mooreNehariWeight_mul
        ((continuous_const.mul ((continuous_superlinearPow hp.le).comp
          ((u n).continuous.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1)
            (h := zero_le_one))))).intervalIntegrable 0 1)
    exact h1.add h2
  have hrhs_le : ∀ n, ∀ y ∈ Set.Icc (0 : ℝ) 1, |rhs n y| ≤ L := fun n y hy ↦ by
    have hl_le : |lam n| ≤ max L₁ 0 := by
      have hmem : ‖lam n‖ ≤ L₁ := mem_closedBall_zero_iff.mp (hL₁ (mem_range_self n))
      rw [Real.norm_eq_abs] at hmem
      exact hmem.trans (le_max_left _ _)
    have ha_le : α n ^ (p - 1) ≤ max L₂ 0 := by
      have hmem : ‖α n ^ (p - 1)‖ ≤ L₂ :=
        mem_closedBall_zero_iff.mp (hL₂ (mem_range_self n))
      rw [Real.norm_eq_abs] at hmem
      exact ((le_abs_self _).trans hmem).trans (le_max_left _ _)
    have h1 : |lam n * w n y| ≤ max L₁ 0 := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hw_le_one n y hy) (abs_nonneg _)).trans
        (by rw [mul_one]; exact hl_le)
    exact (abs_add_le _ _).trans ((add_le_add h1 ((hnl_le n y hy).trans ha_le)))
  have hw_green : ∀ n, EqOn (w n) (dirichletGreen01 (rhs n)) (Set.Icc 0 1) := fun n x hx ↦ by
    have hsol := ((isMooreNehariSol_iff_dirichletGreen01 hp.le).mp (hu_pos n).isSol).2 x hx
    dsimp only [w]; rw [hsol, ← dirichletGreen01_smul]; congr 1; ext y; dsimp [rhs, w, nl]; ring
  have hw_deriv_le : ∀ n, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |derivWithin (w n) (Set.Icc 0 1) x| ≤ 2 * L := fun n x hx ↦ by
    rw [derivWithin_congr (hw_green n) (hw_green n hx)]
    exact abs_derivWithin_dirichletGreen01_le (hrhs_int n) (hrhs_le n) hx
  let W : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ) := fun n ↦ (α n)⁻¹ • u n
  have hequi : Equicontinuous (fun n ↦ ⇑(W n)) := fun x₀ ↦
    Metric.equicontinuousAt_iff_right.mpr fun ε hε ↦ Metric.eventually_nhds_iff.mpr
      ⟨ε / (2 * L + 1), div_pos hε (by positivity), fun {y} hy n ↦ by
        have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := w n) (f' := derivWithin (w n) (Set.Icc 0 1)) (C := 2 * L)
          (fun z hz ↦ ((hw_c1 n).differentiableOn one_ne_zero z hz).hasDerivWithinAt)
          (fun z hz ↦ by simpa [Real.norm_eq_abs] using hw_deriv_le n z hz)
          (convex_Icc (0 : ℝ) 1) y.2 x₀.2
        have hd : dist (W n x₀) (W n y) ≤ 2 * L * dist x₀ y := by
          rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq]
          simpa [W, w, uext, Set.projIcc_of_mem zero_le_one x₀.2,
            Set.projIcc_of_mem zero_le_one y.2, Real.norm_eq_abs] using hmv
        rw [dist_comm] at hy
        exact (hd.trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)).trans_lt
          ((mul_lt_mul_of_pos_left hy (by positivity)).trans_eq
            (mul_div_cancel₀ ε (by positivity)))⟩
  have hKc : IsCompact (closure (range W)) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi
      fun x ↦ ⟨Metric.closedBall 0 1, isCompact_closedBall 0 1, fun n ↦
        mem_closedBall_zero_iff.mpr (by
          simpa [W, w, uext, Set.projIcc_of_mem zero_le_one x.2, Real.norm_eq_abs] using
            hw_le_one n x.1 x.2)⟩
  obtain ⟨φ, -, σ, hσ, hlim⟩ := hKc.tendsto_subseq fun n ↦ subset_closure (mem_range_self n)
  let φext : ℝ → ℝ := fun y ↦ φ (Set.projIcc 0 1 zero_le_one y)
  have hφ_cont : Continuous φext :=
    φ.continuous.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one))
  have hunif :
      TendstoUniformly (fun k (x : Set.Icc (0 : ℝ) 1) ↦ w (σ k) x.1) (fun x ↦ φ x) atTop := by
    have heq : (fun k (x : Set.Icc (0 : ℝ) 1) ↦ w (σ k) x.1) = fun k x ↦ W (σ k) x := by
      ext k x; simp [W, w, uext, Set.projIcc_of_mem zero_le_one x.2]
    rw [heq]; exact ContinuousMap.tendsto_iff_tendstoUniformly.mp hlim
  have hφ_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ φext x := fun x hx ↦ by
    have hev : φext x = φ ⟨x, hx⟩ := by simp [φext, Set.projIcc_of_mem zero_le_one hx]
    exact hev ▸ ge_of_tendsto' (hunif.tendsto_at ⟨x, hx⟩) fun k ↦ hw_nn (σ k) x hx
  have hφ_pos : ∃ x ∈ Set.Icc (0 : ℝ) 1, 0 < φext x := by
    have hW_norm : ∀ k, ‖W (σ k)‖ = 1 := fun k ↦ by
      dsimp only [W]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hα_pos (σ k))),
        inv_mul_cancel₀ (hα_pos (σ k)).ne']
    have hφ_norm : ‖φ‖ = 1 :=
      tendsto_nhds_unique hlim.norm
        (by simpa only [Function.comp_def, hW_norm] using tendsto_const_nhds (x := (1 : ℝ)))
    have hφ_ne : φ ≠ 0 := fun h0 ↦ by simp [h0] at hφ_norm
    obtain ⟨x₀, hx₀_ne⟩ : ∃ x₀ : Set.Icc (0 : ℝ) 1, φ x₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hφ_ne (ContinuousMap.ext hall)
    have hev : φext x₀.1 = φ x₀ := by simp [φext, Set.projIcc_of_mem zero_le_one x₀.2]
    exact ⟨x₀.1, x₀.2, lt_of_le_of_ne (hφ_nn x₀.1 x₀.2) (hev ▸ hx₀_ne.symm)⟩
  have hφ_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      φext x = dirichletGreen01 (fun y ↦ μ * φext y) x := fun x hx ↦ by
    have hμ_int : IntervalIntegrable (fun y ↦ μ * φext y) volume 0 1 :=
      (continuous_const.mul hφ_cont).intervalIntegrable 0 1
    have h_diff_tend : Tendsto
        (fun k ↦ dirichletGreen01 (rhs (σ k)) x - dirichletGreen01 (fun y ↦ μ * φext y) x)
        atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      let c₂ : ℝ := |μ| + 1
      have h1 : ∀ᶠ k in atTop, |lam (σ k) - μ| < ε / 4 := by
        simpa [Real.dist_eq] using Metric.tendsto_nhds.mp (hlam_tend.comp hσ.tendsto_atTop)
          (ε / 4) (by positivity)
      have h2 : ∀ᶠ k in atTop, ∀ y ∈ Set.Icc (0 : ℝ) 1, |w (σ k) y - φext y| < ε / (4 * c₂) := by
        filter_upwards [Metric.tendstoUniformly_iff.mp hunif (ε / (4 * c₂)) (by positivity)]
          with k hk y hy
        have hky := hk ⟨y, hy⟩
        rw [dist_comm, Real.dist_eq] at hky
        simpa [φext, Set.projIcc_of_mem zero_le_one hy] using hky
      have h3 : ∀ᶠ k in atTop, α (σ k) ^ (p - 1) < ε / 4 := by
        filter_upwards [Metric.tendsto_nhds.mp (hαp_tend.comp hσ.tendsto_atTop)
          (ε / 4) (by positivity)] with k hk
        dsimp only [Function.comp_def] at hk
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (hα_pos (σ k)).le _)] at hk
        exact hk
      filter_upwards [h1, h2, h3] with k hk1 hk2 hk3
      rw [dist_zero_right, Real.norm_eq_abs,
        ← dirichletGreen01_sub (hrhs_int (σ k)) hμ_int hx]
      have hbnd : ∀ y ∈ Set.Icc (0 : ℝ) 1,
          |rhs (σ k) y - μ * φext y| ≤ 3 * ε / 4 := fun y hy ↦ by
        have hsplit : rhs (σ k) y - μ * φext y =
            (lam (σ k) - μ) * w (σ k) y + μ * (w (σ k) y - φext y) + nl (σ k) y := by
          dsimp [rhs]; ring
        have hb1 : |(lam (σ k) - μ) * w (σ k) y| ≤ ε / 4 := by
          rw [abs_mul]
          exact (mul_le_mul hk1.le (hw_le_one (σ k) y hy) (abs_nonneg _) (by positivity)).trans_eq
            (mul_one _)
        have hb2 : |μ * (w (σ k) y - φext y)| ≤ ε / 4 := by
          rw [abs_mul]
          calc |μ| * |w (σ k) y - φext y|
              ≤ c₂ * (ε / (4 * c₂)) := mul_le_mul (by dsimp [c₂]; linarith) (hk2 y hy).le
                (abs_nonneg _) (by positivity)
            _ = ε / 4 := by field_simp [show c₂ ≠ 0 by positivity]
        have hb3 : |nl (σ k) y| ≤ ε / 4 := (hnl_le (σ k) y hy).trans hk3.le
        rw [hsplit]
        linarith [abs_add_three ((lam (σ k) - μ) * w (σ k) y)
          (μ * (w (σ k) y - φext y)) (nl (σ k) y)]
      exact (abs_dirichletGreen01_le ((hrhs_int (σ k)).sub hμ_int) hbnd hx).trans_lt (by linarith)
    have hw_tend : Tendsto (fun k ↦ w (σ k) x) atTop (𝓝 (φext x)) := by
      have hev : φext x = φ ⟨x, hx⟩ := by simp [φext, Set.projIcc_of_mem zero_le_one hx]
      exact hev ▸ hunif.tendsto_at ⟨x, hx⟩
    have hg_tend : Tendsto (fun k ↦ dirichletGreen01 (rhs (σ k)) x) atTop
        (𝓝 (dirichletGreen01 (fun y ↦ μ * φext y) x)) :=
      tendsto_sub_nhds_zero_iff.mp h_diff_tend
    exact tendsto_nhds_unique hw_tend
      (hg_tend.congr fun k ↦ (hw_green (σ k) hx).symm)
  exact not_forall_lt_of_linear_dirichletGreen01 hμ hφ_cont.continuousOn hφ_nn hφ_pos hφ_eq

end Papers.arxiv_2505_00431

end
