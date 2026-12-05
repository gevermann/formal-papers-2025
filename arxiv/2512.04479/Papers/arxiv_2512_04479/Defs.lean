module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnav Gupta, "Irreversibility condition and
   stability of equilibria in the inverse-deformation approach to fracture", arXiv:2512.04479
   (v2), https://arxiv.org/abs/2512.04479. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace

import PaperLib.Analysis.Sobolev.IntervalWirtinger
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Constitutive Laws, Inverse-Deformation Carrier, and Variational Definitions

Foundational carriers, constitutive potentials, Sobolev operators, fracture sets, equilibria, and
local stability notions for the 1D inverse-deformation fracture model on
$\Omega = [0, 1] \to \Omega^* = [0, \lambda]$ (`arXiv:2512.04479v2`, `1D_Dissipation.tex`),
formalized under standard Lean axioms.

## Main definitions

* Constitutive laws and Shield transform: `IsBrittlePotential`, `invPotential`,
  `IsSmoothInversePotential`, `invStress`, `invModulus`, `lennardJonesPotential`,
  `benchmarkPotential`, `benchmarkInvPotential`, `forwardEnergy`, `unregInvEnergy`.
* Sobolev carrier and admissible set: `BarH2`, `invDefVal`, `invDefStrain`, `invDefCurv`,
  `invEnergy`, `admissibleSet` (using $h(\lambda) = 1$ from `\eqref{hbc}` rather than
  $h(1) = \lambda$ in `\eqref{defk}`), `homogeneousBar`.
* Fracture loci, equilibria, and stability spaces: `brokenSet`, `goodSet`, `crackFaces`,
  `HasNondegenerateCracks`, `jumpAt`, `crackSet`, `testSubmodule`, `firstVariation`,
  `IsEquilibrium`, `IsMeasureEquilibrium`, `admissibleVariationsOne`, `admissibleVariations`,
  `reducedVariations`, `secondVariation`, `IsLocallyStable`, `IsUnrestrictedLocalMin`.

## Main results

* `invStress_zero_eq_gamma`, `tendsto_mul_deriv_lennardJonesPotential_atTop`,
  `isBrittlePotential_benchmark`, `isSmoothInversePotential_benchmark`,
  `shield_change_of_variables`, `admissibleSet_typo_empty_of_one_lt`,
  `finite_crackFaces_of_hasNondegenerateCracks`, `mem_reducedVariations_of_strain_zero`,
  `admissibleVariations_eq_reducedVariations`,
  `admissibleVariations_subset_admissibleVariationsOne`,
  `reducedVariations_subset_admissibleVariationsOne`.

## Source correspondence

* `1D_Dissipation.tex`:
  * Section 2.1 (`\eqref{hypo}`, `\eqref{E}`, `\eqref{Es}`, `\eqref{hbc}`, `\eqref{energyse}`):
    `IsBrittlePotential`, `invPotential`, `IsSmoothInversePotential`, `forwardEnergy`,
    `unregInvEnergy`, `shield_change_of_variables`, `invEnergy`, `lennardJonesPotential`.
  * Section 2.2 (`\eqref{defk}`, `\eqref{ELineq}`, `\eqref{EL}`): `BarH2`, `invDefVal`,
    `invDefStrain`, `invDefCurv`, `admissibleSet`, `admissibleSet_typo_empty_of_one_lt`,
    `brokenSet`, `goodSet`, `crackFaces`, `HasNondegenerateCracks`, `jumpAt`, `invStress`,
    `invModulus`, `invStress_zero_eq_gamma`, `testSubmodule`, `firstVariation`, `IsEquilibrium`,
    `IsMeasureEquilibrium`.
  * Section 3.4 (`\eqref{irre}`): `crackSet`.
  * Sections 4.1 & 4.3 (`\eqref{sv}`, `\eqref{vh1}`, `\eqref{admis}`, $\mathcal{S}_h^2$):
    `secondVariation`, `admissibleVariationsOne`, `admissibleVariations`, `reducedVariations`,
    `IsLocallyStable`, `IsUnrestrictedLocalMin`.
  * Section 5.3: `benchmarkPotential`, `benchmarkInvPotential`, `homogeneousBar`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2512_04479

/-! ### 1. Constitutive Potentials, Shield Transformation, Lennard-Jones & Benchmark Law -/

/-- A brittle stored-energy potential `W` with fracture surface-energy asymptote `γ > 0`: `W` is
`C²` on `(0, ∞)`, strictly positive away from its stress-free minimum `W(1) = 0`, antitone on
`(0, 1]` with `W(F) → +∞` as `F → 0⁺`, and monotone on `[1, ∞)` with `W(F) → γ` as `F → +∞`. -/
def IsBrittlePotential (W : ℝ → ℝ) (γ : ℝ) : Prop :=
  0 < γ ∧ ContDiffOn ℝ 2 W (Ioi 0) ∧ Tendsto W (𝓝[>] 0) atTop ∧ Tendsto W atTop (𝓝 γ) ∧
    AntitoneOn W (Ioc 0 1) ∧ MonotoneOn W (Ici 1) ∧ W 1 = 0 ∧ ∀ F > 0, F ≠ 1 → 0 < W F

theorem isBrittlePotential_def (W : ℝ → ℝ) (γ : ℝ) :
    IsBrittlePotential W γ ↔
      0 < γ ∧ ContDiffOn ℝ 2 W (Ioi 0) ∧ Tendsto W (𝓝[>] 0) atTop ∧ Tendsto W atTop (𝓝 γ) ∧
        AntitoneOn W (Ioc 0 1) ∧ MonotoneOn W (Ici 1) ∧ W 1 = 0 ∧ ∀ F > 0, F ≠ 1 → 0 < W F := by
  rfl

/-- Shield's inverse stored-energy potential `W*(H) = H W(1 / H)` for `H > 0`, extended by `0`
for `H ≤ 0`. -/
def invPotential (W : ℝ → ℝ) (H : ℝ) : ℝ := if 0 < H then H * W (1 / H) else 0

theorem invPotential_def (W : ℝ → ℝ) (H : ℝ) :
    invPotential W H = if 0 < H then H * W (1 / H) else 0 := by rfl

@[simp, grind =]
theorem invPotential_zero (W : ℝ → ℝ) : invPotential W 0 = 0 := by simp [invPotential_def]

theorem invPotential_of_nonpos (W : ℝ → ℝ) {H : ℝ} (hH : H ≤ 0) : invPotential W H = 0 := by
  rw [invPotential_def]; exact ite_eq_right_iff.mpr fun hpos ↦ absurd hpos (not_lt.mpr hH)

theorem invPotential_of_pos (W : ℝ → ℝ) {H : ℝ} (hH : 0 < H) :
    invPotential W H = H * W (1 / H) := by
  rw [invPotential_def]; exact ite_eq_left_iff.mpr fun hnot ↦ absurd hH hnot

/-- If `W(F) → γ` as `F → +∞`, then `invPotential W H → 0` as `H → 0⁺`. -/
theorem tendsto_invPotential_nhdsGT_zero {W : ℝ → ℝ} {γ : ℝ} (hW : Tendsto W atTop (𝓝 γ)) :
    Tendsto (invPotential W) (𝓝[>] 0) (𝓝 0) := by
  have hcomp : Tendsto (fun H : ℝ ↦ W (1 / H)) (𝓝[>] 0) (𝓝 γ) :=
    (hW.comp tendsto_inv_nhdsGT_zero).congr fun _ ↦ by simp [one_div]
  have hmul : Tendsto (fun H : ℝ ↦ H * W (1 / H)) (𝓝[>] 0) (𝓝 0) := by
    have h0 := (tendsto_id.mono_left nhdsWithin_le_nhds).mul hcomp
    rw [zero_mul] at h0; exact h0.congr fun _ ↦ rfl
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with H (hH : 0 < H); exact (invPotential_of_pos W hH).symm

/-- Predicate stating that `W_star : ℝ → ℝ` is a `C²(ℝ)` extension of Shield's inverse potential
`H ↦ H W(1 / H)` with `W_star 0 = 0`. -/
def IsSmoothInversePotential (W W_star : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 W_star ∧ W_star 0 = 0 ∧ ∀ H > 0, W_star H = H * W (1 / H)

theorem isSmoothInversePotential_def (W W_star : ℝ → ℝ) :
    IsSmoothInversePotential W W_star ↔
      ContDiff ℝ 2 W_star ∧ W_star 0 = 0 ∧ ∀ H > 0, W_star H = H * W (1 / H) := by rfl

/-- Inverse stress `S*(H) = dW*/dH`. -/
def invStress (W_star : ℝ → ℝ) : ℝ → ℝ := deriv W_star

theorem invStress_def (W_star : ℝ → ℝ) : invStress W_star = deriv W_star := by rfl

/-- Inverse tangent modulus `M*(H) = d²W*/dH²`. -/
def invModulus (W_star : ℝ → ℝ) : ℝ → ℝ := iteratedDeriv 2 W_star

theorem invModulus_def (W_star : ℝ → ℝ) : invModulus W_star = iteratedDeriv 2 W_star := by rfl

theorem invModulus_eq_deriv_invStress (W_star : ℝ → ℝ) :
    invModulus W_star = deriv (invStress W_star) := by
  ext H; rw [invModulus_def, invStress_def, iteratedDeriv_succ, iteratedDeriv_one]

theorem continuous_invStress {W_star : ℝ → ℝ} (hW_star : ContDiff ℝ 2 W_star) :
    Continuous (invStress W_star) := by
  rw [invStress_def]; exact (ContDiff.deriv' (n := 1) hW_star).continuous

theorem continuous_invModulus {W_star : ℝ → ℝ} (hW_star : ContDiff ℝ 2 W_star) :
    Continuous (invModulus W_star) := by
  rw [invModulus_eq_deriv_invStress, invStress_def]
  exact (ContDiff.deriv' (n := 1) hW_star).continuous_deriv le_rfl

theorem hasDerivAt_W_star_invStress {W_star : ℝ → ℝ} (hW_star : ContDiff ℝ 2 W_star) (H : ℝ) :
    HasDerivAt W_star (invStress W_star H) H := by
  rw [invStress_def]; exact (hW_star.differentiable (by norm_num) H).hasDerivAt

theorem hasDerivAt_invStress_invModulus {W_star : ℝ → ℝ} (hW_star : ContDiff ℝ 2 W_star)
    (H : ℝ) : HasDerivAt (invStress W_star) (invModulus W_star H) H := by
  rw [congrFun (invModulus_eq_deriv_invStress W_star) H, invStress_def]
  exact ((ContDiff.deriv' (n := 1) hW_star).differentiable one_ne_zero H).hasDerivAt

/-- Explicit Shield stress identity `S*(H) = W(1 / H) - W'(1 / H) / H` for `H > 0`. -/
theorem invStress_of_pos {W W_star : ℝ → ℝ} (hWs : IsSmoothInversePotential W W_star)
    {H : ℝ} (hH : 0 < H) (hDiff : DifferentiableAt ℝ W (1 / H)) :
    invStress W_star H = W (1 / H) - deriv W (1 / H) / H := by
  have hnhds : W_star =ᶠ[𝓝 H] fun t ↦ t * W t⁻¹ := by
    filter_upwards [Ioi_mem_nhds hH] with t (ht : 0 < t)
    simpa only [one_div] using hWs.2.2 t ht
  have hDiff' : DifferentiableAt ℝ W H⁻¹ := by simpa only [one_div] using hDiff
  have hd_prod : HasDerivAt (fun t : ℝ ↦ t * W t⁻¹)
      (1 * W H⁻¹ + H * (deriv W H⁻¹ * -(H ^ 2)⁻¹)) H :=
    (hasDerivAt_id H).mul (hDiff'.hasDerivAt.comp H (hasDerivAt_inv hH.ne'))
  rw [invStress_def, hnhds.deriv_eq, hd_prod.deriv, one_div]
  have hHne : H ≠ 0 := hH.ne'
  field_simp [hHne]; ring

/-- For any smooth inverse potential `W_star` of `W` with `lim_{F → +∞} W(F) = γ`, the vacuum-phase
inverse stress satisfies `S*(0) = γ`. -/
theorem invStress_zero_eq_gamma {W W_star : ℝ → ℝ} {γ : ℝ}
    (hWs : IsSmoothInversePotential W W_star) (hW : Tendsto W atTop (𝓝 γ)) :
    invStress W_star 0 = γ := by
  have hslope := (hasDerivAt_W_star_invStress hWs.1 0).tendsto_slope_zero_right
  have hlimW : Tendsto (fun t : ℝ ↦ W (1 / t)) (𝓝[>] 0) (𝓝 γ) :=
    (hW.comp tendsto_inv_nhdsGT_zero).congr fun _ ↦ by simp [one_div]
  refine tendsto_nhds_unique hslope (hlimW.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [zero_add, hWs.2.1, sub_zero, smul_eq_mul, hWs.2.2 t ht, inv_mul_cancel_left₀ ht.ne']

/-- Lennard-Jones stored-energy potential `W_{LJ}(F) = A / F^m - B / F^n + C`. -/
def lennardJonesPotential (A B C : ℝ) (m n : ℕ) (F : ℝ) : ℝ :=
  A / F ^ m - B / F ^ n + C

theorem lennardJonesPotential_def (A B C : ℝ) (m n : ℕ) (F : ℝ) :
    lennardJonesPotential A B C m n F = A / F ^ m - B / F ^ n + C := by rfl

private lemma hasDerivAt_const_div_pow (c : ℝ) {k : ℕ} (hk : 0 < k) {F : ℝ} (hF : 0 < F) :
    HasDerivAt (fun x : ℝ ↦ c / x ^ k) (-(c * k) / F ^ (k + 1)) F := by
  have hd : HasDerivAt (fun x : ℝ ↦ c * (x ^ k)⁻¹)
      (c * (-(↑k * F ^ (k - 1)) / (F ^ k) ^ 2)) F :=
    ((hasDerivAt_pow k F).inv (pow_ne_zero k hF.ne')).const_mul c
  rw [show (fun x : ℝ ↦ c / x ^ k) = fun x : ℝ ↦ c * (x ^ k)⁻¹ by ext x; exact div_eq_mul_inv _ _]
  refine hd.congr_deriv ?_
  have hFk : F ^ (k - 1) * F = F ^ k := by rw [← pow_succ, Nat.sub_add_cancel hk]
  have hden : (F ^ k) ^ 2 = F ^ (k + 1) * F ^ (k - 1) := by
    calc (F ^ k) ^ 2 = F ^ k * (F ^ (k - 1) * F) := by rw [sq, hFk]
      _ = F ^ (k + 1) * F ^ (k - 1) := by rw [← pow_succ]; ring
  have hFkm1_ne : F ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) hF.ne'
  have hFkp1_ne : F ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hF.ne'
  rw [hden]; field_simp [hFkm1_ne, hFkp1_ne]

/-- Derivative of `lennardJonesPotential A B C m n` on `(0, ∞)` for `m, n > 0`. -/
theorem deriv_lennardJonesPotential (A B C : ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {F : ℝ} (hF : 0 < F) :
    deriv (lennardJonesPotential A B C m n) F =
      -(A * m) / F ^ (m + 1) + (B * n) / F ^ (n + 1) := by
  have hd := ((hasDerivAt_const_div_pow A hm hF).sub
    (hasDerivAt_const_div_pow B hn hF)).add (hasDerivAt_const F C)
  have heq : lennardJonesPotential A B C m n =
      ((fun x ↦ A / x ^ m) - fun x ↦ B / x ^ n) + fun _ ↦ C := rfl
  rw [heq, hd.deriv]; ring

/-- For every Lennard-Jones potential `A / F^m - B / F^n + C` with positive integer exponents
`m, n > 0`, `lim_{F → +∞} F * W'_{LJ}(F) = 0`. -/
theorem tendsto_mul_deriv_lennardJonesPotential_atTop (A B C : ℝ) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) :
    Tendsto (fun F : ℝ ↦ F * deriv (lennardJonesPotential A B C m n) F) atTop (𝓝 0) := by
  have hterm1 : Tendsto (fun F : ℝ ↦ -(A * m) / F ^ m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop hm.ne')
  have hterm2 : Tendsto (fun F : ℝ ↦ (B * n) / F ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop hn.ne')
  have hsum : Tendsto (fun F : ℝ ↦ -(A * m) / F ^ m + (B * n) / F ^ n) atTop (𝓝 0) := by
    simpa only [add_zero] using hterm1.add hterm2
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with F hF
  rw [deriv_lennardJonesPotential A B C hm hn hF, pow_succ, pow_succ]
  have hFm : F ^ m ≠ 0 := pow_ne_zero m hF.ne'
  have hFn : F ^ n ≠ 0 := pow_ne_zero n hF.ne'
  have hFne : F ≠ 0 := hF.ne'
  field_simp [hFm, hFn, hFne]

/-- The benchmark Lennard-Jones-type stored-energy potential `W(F) = (1 - 1 / F)^2`. -/
def benchmarkPotential (F : ℝ) : ℝ := (1 - 1 / F) ^ 2

theorem benchmarkPotential_def (F : ℝ) : benchmarkPotential F = (1 - 1 / F) ^ 2 := by rfl

/-- The smooth Shield inverse potential `W*(H) = H (1 - H)^2` associated with
`benchmarkPotential`. -/
def benchmarkInvPotential (H : ℝ) : ℝ := H * (1 - H) ^ 2

theorem benchmarkInvPotential_def (H : ℝ) : benchmarkInvPotential H = H * (1 - H) ^ 2 := by rfl

/-- `benchmarkPotential` satisfies all brittle-potential hypotheses with fracture energy `γ = 1`. -/
theorem isBrittlePotential_benchmark : IsBrittlePotential benchmarkPotential 1 := by
  refine ⟨zero_lt_one,
    (contDiffOn_const.sub (contDiffOn_const.div contDiffOn_id fun F (hF : 0 < F) ↦ hF.ne')).pow 2,
    ?_, ?_, ?_, ?_, by norm_num [benchmarkPotential_def], fun F _ hne ↦ ?_⟩
  · refine ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      (tendsto_inv_nhdsGT_zero.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))).congr fun F ↦ ?_
    simp only [Function.comp_apply, benchmarkPotential_def, one_div]; ring
  · have hsq := ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)).pow 2
    rw [sub_zero, one_pow] at hsq
    exact hsq.congr fun F ↦ (benchmarkPotential_def F).symm
  · intro x hx y hy hxy; rw [benchmarkPotential_def, benchmarkPotential_def]
    have hyinv : 1 ≤ 1 / y := (one_le_div hy.1).2 hy.2
    have hinv_le : 1 / y ≤ 1 / x := one_div_le_one_div_of_le hx.1 hxy
    rw [show (1 - 1 / y) ^ 2 = (1 / y - 1) ^ 2 by ring,
      show (1 - 1 / x) ^ 2 = (1 / x - 1) ^ 2 by ring]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  · intro x (hx : 1 ≤ x) y (_ : 1 ≤ y) hxy; rw [benchmarkPotential_def, benchmarkPotential_def]
    have hxpos : 0 < x := zero_lt_one.trans_le hx
    exact pow_le_pow_left₀ (by linarith [div_le_one_of_le₀ hx hxpos.le])
      (by linarith [one_div_le_one_div_of_le hxpos hxy]) 2
  · rw [benchmarkPotential_def]
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr fun heq ↦
      hne (inv_eq_one.mp (by simpa only [one_div] using heq.symm)))

/-- `benchmarkInvPotential` is a `C²(ℝ)` Shield inverse potential for `benchmarkPotential`. -/
theorem isSmoothInversePotential_benchmark :
    IsSmoothInversePotential benchmarkPotential benchmarkInvPotential :=
  ⟨by change ContDiff ℝ 2 fun H : ℝ ↦ H * (1 - H) ^ 2; fun_prop,
    by norm_num [benchmarkInvPotential_def],
    fun H _ ↦ by rw [benchmarkInvPotential_def, benchmarkPotential_def, one_div_one_div]⟩

@[simp, grind =]
theorem invStress_benchmarkInvPotential (H : ℝ) :
    invStress benchmarkInvPotential H = (1 - H) * (1 - 3 * H) := by
  have hd : HasDerivAt benchmarkInvPotential (1 - 2 * (↑2 * H ^ (2 - 1)) + ↑3 * H ^ (3 - 1)) H :=
    (((hasDerivAt_id H).sub ((hasDerivAt_pow 2 H).const_mul 2)).add
      (hasDerivAt_pow 3 H)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simp [benchmarkInvPotential_def]; ring)
  rw [invStress_def, hd.deriv]; ring

@[simp, grind =]
theorem invModulus_benchmarkInvPotential (H : ℝ) :
    invModulus benchmarkInvPotential H = 6 * H - 4 := by
  rw [congrFun (invModulus_eq_deriv_invStress benchmarkInvPotential) H]
  have hd : HasDerivAt (invStress benchmarkInvPotential) (3 * (↑2 * H ^ (2 - 1)) - 4 * 1 + 0) H :=
    ((((hasDerivAt_pow 2 H).const_mul 3).sub ((hasDerivAt_id H).const_mul 4)).add
      (hasDerivAt_const H 1)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simp [invStress_benchmarkInvPotential]; ring)
  rw [hd.deriv]; ring

/-! ### 2. Forward and Unregularized Inverse Energies & Shield's Change of Variables -/

/-- Forward total elastic energy `E[f] = ∫_0^1 W(f'(x)) dx` on the reference bar `[0, 1]`. -/
def forwardEnergy (W : ℝ → ℝ) (f : ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..1, W (derivWithin f (Icc 0 1) x)

theorem forwardEnergy_def (W : ℝ → ℝ) (f : ℝ → ℝ) :
    forwardEnergy W f = ∫ x in (0 : ℝ)..1, W (derivWithin f (Icc 0 1) x) := by rfl

/-- Unregularized inverse elastic energy `E*[lam, h] = ∫_0^lam W*(h'(y)) dy` on `[0, lam]`. -/
def unregInvEnergy (W_star : ℝ → ℝ) (lam : ℝ) (h : ℝ → ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..lam, W_star (derivWithin h (Icc 0 lam) y)

theorem unregInvEnergy_def (W_star : ℝ → ℝ) (lam : ℝ) (h : ℝ → ℝ) :
    unregInvEnergy W_star lam h =
      ∫ y in (0 : ℝ)..lam, W_star (derivWithin h (Icc 0 lam) y) := by rfl

/-- **Shield's change of variables** (`E*[lam, h] = E[f]`): for mutually inverse `C¹` deformations
`f : [0, 1] → [0, lam]` and `h : [0, lam] → [0, 1]` with `f(0) = 0`, `f(1) = lam`, and `f' > 0` on
`[0, 1]`, `unregInvEnergy (invPotential W) lam h = forwardEnergy W f`. -/
theorem shield_change_of_variables (W : ℝ → ℝ) {lam : ℝ}
    {f h : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = lam)
    (hf' : ∀ x ∈ Icc 0 1, 0 < derivWithin f (Icc 0 1) x)
    (hh : ContDiffOn ℝ 1 h (Icc 0 lam)) (hinv : InvOn h f (Icc 0 1) (Icc 0 lam)) :
    unregInvEnergy (invPotential W) lam h = forwardEnergy W f := by
  let g : ℝ → ℝ := fun y ↦ invPotential W (derivWithin h (Icc 0 lam) y)
  have hf_cont : ContinuousOn f [[(0 : ℝ), 1]] := by
    rw [uIcc_of_le zero_le_one]; exact hf.continuousOn
  have hf_diff : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (deriv f x) x := fun x hx ↦
    ((hf x (Ioo_subset_Icc_self hx)).contDiffAt
      (Icc_mem_nhds hx.1 hx.2)).differentiableAt one_ne_zero |>.hasDerivAt
  have hf_deriv_eq : ∀ x ∈ Ioo (0 : ℝ) 1, derivWithin f (Icc 0 1) x = deriv f x := fun x hx ↦
    derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
  have hf_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < deriv f x := fun x hx ↦
    hf_deriv_eq x hx ▸ hf' x (Ioo_subset_Icc_self hx)
  have hf_strictMono : StrictMonoOn f (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hf.continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx; exact hf_pos x hx
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a := (0 : ℝ)) (b := 1)
    (g := g) hf_cont
    (fun x hx ↦ hf_diff x (by simpa [min_eq_left zero_le_one, max_eq_right zero_le_one] using hx))
    (fun x hx ↦ (hf_pos x
      (by simpa [min_eq_left zero_le_one, max_eq_right zero_le_one] using hx)).le)
  rw [hf0, hf1] at hsub
  change (∫ x in (0 : ℝ)..1, g (f x) * deriv f x) =
    ∫ y in (0 : ℝ)..lam, invPotential W (derivWithin h (Icc 0 lam) y) at hsub
  rw [unregInvEnergy_def, ← hsub, forwardEnergy_def]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume (1 : ℝ)] with x hne hx
  rw [uIoc_of_le zero_le_one] at hx
  have hxIoo : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, lt_of_le_of_ne hx.2 hne⟩
  have hfx_mem : f x ∈ Ioo 0 lam :=
    ⟨hf0 ▸ hf_strictMono (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self hxIoo) hxIoo.1,
      hf1 ▸ hf_strictMono (Ioo_subset_Icc_self hxIoo) (right_mem_Icc.2 zero_le_one) hxIoo.2⟩
  have hh_diff : HasDerivAt h (deriv h (f x)) (f x) :=
    ((hh (f x) (Ioo_subset_Icc_self hfx_mem)).contDiffAt
      (Icc_mem_nhds hfx_mem.1 hfx_mem.2)).differentiableAt one_ne_zero |>.hasDerivAt
  have hcomp_id : (h ∘ f) =ᶠ[𝓝 x] id :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds hxIoo.1 hxIoo.2) fun t ht ↦
      hinv.1 (Ioo_subset_Icc_self ht)
  have hprod_eq_one : deriv h (f x) * deriv f x = 1 :=
    (hh_diff.comp x (hf_diff x hxIoo)).unique ((hasDerivAt_id x).congr_of_eventuallyEq hcomp_id)
  have hdfx_pos : 0 < deriv f x := hf_pos x hxIoo
  have hdh_eq : derivWithin h (Icc 0 lam) (f x) = 1 / deriv f x := by
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hfx_mem.1 hfx_mem.2)]
    exact eq_one_div_of_mul_eq_one_left hprod_eq_one
  dsimp only [g]
  rw [hdh_eq, invPotential_of_pos W (one_div_pos.mpr hdfx_pos), one_div_one_div,
    hf_deriv_eq x hxIoo]
  have hdfx_ne : deriv f x ≠ 0 := hdfx_pos.ne'
  field_simp [hdfx_ne]

/-! ### 3. Canonical `H²(0, lam)` Sobolev Carrier, Representatives & Admissible Set -/

/-- The canonical Sobolev space `H²(0, lam) = W^{2,2}(0, lam)` of inverse deformations. -/
abbrev BarH2 (lam : ℝ) : Type :=
  TauCeti.Wkp volume ⟨Ioo 0 lam, isOpen_Ioo⟩ 2 2

section SobolevCarrier

variable {lam : ℝ}

private local instance instIsFiniteMeasureIooDefs : IsFiniteMeasure (volume.restrict
    ((⟨Ioo 0 lam, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩

private lemma firstOrderL_one_eq_lowerOrder (h : BarH2 lam) :
    TauCeti.Wkp.firstOrderL 1 h = TauCeti.Wkp.lowerOrder 1 h :=
  (TauCeti.Wkp.firstOrderL_apply 1 h).trans
    ((TauCeti.Wkp.firstOrder_succ 0 h).trans
      (TauCeti.Wkp.firstOrder_zero (TauCeti.Wkp.lowerOrder 1 h)))

/-- Continuous representative of the inverse deformation `h ∈ H²(0, lam)` on `ℝ` (constant outside
`[0, lam]`). -/
def invDefVal (hlam : 0 < lam) (h : BarH2 lam) : ℝ → ℝ :=
  fun y ↦ TauCeti.W1p.intervalRepresentativeL hlam (TauCeti.Wkp.firstOrderL 1 h)
    (projIcc 0 lam hlam.le y)

theorem invDefVal_def (hlam : 0 < lam) (h : BarH2 lam) (y : ℝ) :
    invDefVal hlam h y =
      TauCeti.W1p.intervalRepresentativeL hlam (TauCeti.Wkp.lowerOrder 1 h)
        (projIcc 0 lam hlam.le y) := by
  rw [invDefVal, firstOrderL_one_eq_lowerOrder]

/-- Continuous representative of the inverse strain `h' ∈ H¹(0, lam)` on `ℝ` (constant outside
`[0, lam]`). -/
def invDefStrain (hlam : 0 < lam) (h : BarH2 lam) : ℝ → ℝ :=
  fun y ↦ TauCeti.Wkp.derivIntervalRepresentativeL hlam h (projIcc 0 lam hlam.le y)

theorem invDefStrain_def (hlam : 0 < lam) (h : BarH2 lam) (y : ℝ) :
    invDefStrain hlam h y =
      TauCeti.Wkp.derivIntervalRepresentativeL hlam h (projIcc 0 lam hlam.le y) := by rfl

/-- Scalar `L²(0, lam)` weak second derivative `h''` of `h ∈ H²(0, lam)`. -/
def invDefCurv (h : BarH2 lam) : ℝ → ℝ :=
  fun y ↦ TauCeti.Wkp.iteratedGradient 1 h y 1

theorem invDefCurv_def (h : BarH2 lam) (y : ℝ) :
    invDefCurv h y = TauCeti.Wkp.iteratedGradient 1 h y 1 := by rfl

theorem invDefVal_of_mem_Icc (hlam : 0 < lam) (h : BarH2 lam) {y : ℝ} (hy : y ∈ Icc 0 lam) :
    invDefVal hlam h y =
      TauCeti.W1p.intervalRepresentativeL hlam (TauCeti.Wkp.lowerOrder 1 h) ⟨y, hy⟩ := by
  rw [invDefVal_def, projIcc_of_mem hlam.le hy]

theorem invDefStrain_of_mem_Icc (hlam : 0 < lam) (h : BarH2 lam) {y : ℝ} (hy : y ∈ Icc 0 lam) :
    invDefStrain hlam h y = TauCeti.Wkp.derivIntervalRepresentativeL hlam h ⟨y, hy⟩ := by
  rw [invDefStrain_def, projIcc_of_mem hlam.le hy]

@[simp, grind =]
theorem invDefVal_zero (hlam : 0 < lam) (y : ℝ) : invDefVal hlam 0 y = 0 := by
  simp only [invDefVal, map_zero, ContinuousMap.zero_apply]

@[grind =]
theorem invDefVal_add (hlam : 0 < lam) (g h : BarH2 lam) (y : ℝ) :
    invDefVal hlam (g + h) y = invDefVal hlam g y + invDefVal hlam h y := by
  simp only [invDefVal, map_add, ContinuousMap.add_apply]

@[grind =]
theorem invDefVal_smul (hlam : 0 < lam) (c : ℝ) (h : BarH2 lam) (y : ℝ) :
    invDefVal hlam (c • h) y = c * invDefVal hlam h y := by
  simp only [invDefVal, map_smul, ContinuousMap.smul_apply, smul_eq_mul]

@[grind =]
theorem invDefVal_neg (hlam : 0 < lam) (h : BarH2 lam) (y : ℝ) :
    invDefVal hlam (-h) y = -invDefVal hlam h y := by
  simp only [invDefVal, map_neg, ContinuousMap.neg_apply]

@[grind =]
theorem invDefVal_sub (hlam : 0 < lam) (g h : BarH2 lam) (y : ℝ) :
    invDefVal hlam (g - h) y = invDefVal hlam g y - invDefVal hlam h y := by
  simp only [invDefVal, map_sub, ContinuousMap.sub_apply]

@[simp, grind =]
theorem invDefStrain_zero (hlam : 0 < lam) (y : ℝ) : invDefStrain hlam 0 y = 0 := by
  rw [invDefStrain_def, map_zero, ContinuousMap.zero_apply]

@[grind =]
theorem invDefStrain_add (hlam : 0 < lam) (g h : BarH2 lam) (y : ℝ) :
    invDefStrain hlam (g + h) y = invDefStrain hlam g y + invDefStrain hlam h y := by
  simp only [invDefStrain_def, map_add, ContinuousMap.add_apply]

@[grind =]
theorem invDefStrain_smul (hlam : 0 < lam) (c : ℝ) (h : BarH2 lam) (y : ℝ) :
    invDefStrain hlam (c • h) y = c * invDefStrain hlam h y := by
  simp only [invDefStrain_def, map_smul, ContinuousMap.smul_apply, smul_eq_mul]

@[grind =]
theorem invDefStrain_neg (hlam : 0 < lam) (h : BarH2 lam) (y : ℝ) :
    invDefStrain hlam (-h) y = -invDefStrain hlam h y := by
  simp only [invDefStrain_def, map_neg, ContinuousMap.neg_apply]

@[grind =]
theorem invDefStrain_sub (hlam : 0 < lam) (g h : BarH2 lam) (y : ℝ) :
    invDefStrain hlam (g - h) y = invDefStrain hlam g y - invDefStrain hlam h y := by
  simp only [invDefStrain_def, map_sub, ContinuousMap.sub_apply]

theorem invDefCurv_add_ae (g h : BarH2 lam) :
    invDefCurv (g + h) =ᵐ[volume.restrict (Ioo 0 lam)] fun y ↦ invDefCurv g y + invDefCurv h y := by
  have hadd : TauCeti.Wkp.iteratedGradient 1 (g + h) =
      TauCeti.Wkp.iteratedGradient 1 g + TauCeti.Wkp.iteratedGradient 1 h := by
    rw [← TauCeti.Wkp.iteratedGradientL_apply, ← TauCeti.Wkp.iteratedGradientL_apply,
      ← TauCeti.Wkp.iteratedGradientL_apply, map_add]
  filter_upwards [hadd ▸ Lp.coeFn_add (TauCeti.Wkp.iteratedGradient 1 g)
    (TauCeti.Wkp.iteratedGradient 1 h)] with y hy; simp [invDefCurv_def, hy]

theorem invDefCurv_smul_ae (c : ℝ) (h : BarH2 lam) :
    invDefCurv (c • h) =ᵐ[volume.restrict (Ioo 0 lam)] fun y ↦ c * invDefCurv h y := by
  have hsmul : TauCeti.Wkp.iteratedGradient 1 (c • h) = c • TauCeti.Wkp.iteratedGradient 1 h := by
    rw [← TauCeti.Wkp.iteratedGradientL_apply, ← TauCeti.Wkp.iteratedGradientL_apply, map_smul]
  filter_upwards [hsmul ▸ Lp.coeFn_smul c (TauCeti.Wkp.iteratedGradient 1 h)] with y hy
  simp [invDefCurv_def, hy]

theorem memLp_invDefCurv (h : BarH2 lam) :
    MemLp (invDefCurv h) 2 (volume.restrict (Ioo 0 lam)) :=
  (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp_memLp' (Lp.memLp (TauCeti.Wkp.iteratedGradient 1 h))

theorem intervalIntegrable_invDefCurv_sq (hlam : 0 < lam) (h : BarH2 lam) :
    IntervalIntegrable (fun y ↦ invDefCurv h y ^ 2) volume 0 lam :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hlam.le).2 (memLp_invDefCurv h).integrable_sq

theorem intervalIntegrable_invDefCurv_mul (hlam : 0 < lam) (g h : BarH2 lam) :
    IntervalIntegrable (fun y ↦ invDefCurv g y * invDefCurv h y) volume 0 lam :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hlam.le).2
    ((memLp_invDefCurv g).integrable_mul (memLp_invDefCurv h))

theorem value_ae_eq_invDefVal (hlam : 0 < lam) (h : BarH2 lam) :
    (TauCeti.Wkp.value 2 h : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)] invDefVal hlam h := by
  rw [← TauCeti.Wkp.value_lowerOrder_one h]
  exact (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hlam (TauCeti.Wkp.lowerOrder 1 h)).trans
    (Eventually.of_forall fun y ↦ (invDefVal_def hlam h y).symm)

theorem gradient_lowerOrder_ae_eq_invDefStrain (hlam : 0 < lam) (h : BarH2 lam) :
    (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 h) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)]
      invDefStrain hlam h :=
  TauCeti.Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hlam h

/-- Two elements of `BarH2 lam` whose continuous representatives agree on `[0, lam]` are equal. -/
theorem invDefVal_injective (hlam : 0 < lam) {g h : BarH2 lam}
    (heq : EqOn (invDefVal hlam g) (invDefVal hlam h) (Icc 0 lam)) : g = h := by
  have hrep : TauCeti.W1p.intervalRepresentativeL hlam (TauCeti.Wkp.lowerOrder 1 g) =
      TauCeti.W1p.intervalRepresentativeL hlam (TauCeti.Wkp.lowerOrder 1 h) := by
    ext t; simpa only [invDefVal_of_mem_Icc hlam _ t.2] using heq t.2
  have hlo := TauCeti.W1p.intervalRepresentativeL_injective hlam hrep
  apply TauCeti.Wkp.ext 2
  rw [← TauCeti.Wkp.value_lowerOrder_one g, ← TauCeti.Wkp.value_lowerOrder_one h, hlo]

theorem continuous_invDefVal (hlam : 0 < lam) (h : BarH2 lam) : Continuous (invDefVal hlam h) :=
  (TauCeti.W1p.intervalRepresentativeL hlam (TauCeti.Wkp.firstOrderL 1 h)).continuous.comp
    continuous_projIcc

theorem continuous_invDefStrain (hlam : 0 < lam) (h : BarH2 lam) :
    Continuous (invDefStrain hlam h) :=
  (TauCeti.Wkp.derivIntervalRepresentativeL hlam h).continuous.comp continuous_projIcc

/-- Classical differentiability of `invDefVal hlam h` on `(0, lam)`. -/
theorem hasDerivAt_invDefVal (hlam : 0 < lam) (h : BarH2 lam) {y : ℝ} (hy : y ∈ Ioo 0 lam) :
    HasDerivAt (invDefVal hlam h) (invDefStrain hlam h y) y := by
  have heq : invDefVal hlam h = fun t ↦ TauCeti.W1p.intervalRepresentativeL hlam
      (TauCeti.Wkp.lowerOrder 1 h) (projIcc 0 lam hlam.le t) := funext (invDefVal_def hlam h)
  rw [heq, invDefStrain_of_mem_Icc hlam h (Ioo_subset_Icc_self hy)]
  exact TauCeti.Wkp.hasDerivAt_intervalRepresentativeL hlam h hy

/-- Fundamental theorem of calculus for `invDefVal` and `invDefStrain` on `[0, lam]`. -/
theorem integral_invDefStrain_eq_sub (hlam : 0 < lam) (h : BarH2 lam) {a b : ℝ}
    (ha : a ∈ Icc 0 lam) (hb : b ∈ Icc 0 lam) :
    ∫ y in a..b, invDefStrain hlam h y = invDefVal hlam h b - invDefVal hlam h a := by
  have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hlam
    (TauCeti.Wkp.lowerOrder 1 h) ⟨a, ha⟩ ⟨b, hb⟩
  rw [invDefVal_of_mem_Icc hlam h hb, invDefVal_of_mem_Icc hlam h ha, ← hftc]
  refine intervalIntegral.integral_congr_ae ?_
  have hae := (ae_restrict_iff' measurableSet_Ioo).1 (gradient_lowerOrder_ae_eq_invDefStrain hlam h)
  filter_upwards [hae, Measure.ae_ne volume (0 : ℝ), Measure.ae_ne volume lam] with y hy hne0 hnel
    hyIoc
  have hyIcc : y ∈ Icc 0 lam :=
    uIoc_subset_uIcc hyIoc |> Icc_subset_Icc (le_min ha.1 hb.1) (max_le ha.2 hb.2)
  exact (hy ⟨lt_of_le_of_ne hyIcc.1 hne0.symm, lt_of_le_of_ne hyIcc.2 hnel⟩).symm

/-- `invDefVal hlam h` has within-derivative `invDefStrain hlam h y` at every `y ∈ [0, lam]`. -/
theorem hasDerivWithinAt_invDefVal_Icc (hlam : 0 < lam) (h : BarH2 lam) {y : ℝ}
    (hy : y ∈ Icc 0 lam) :
    HasDerivWithinAt (invDefVal hlam h) (invDefStrain hlam h y) (Icc 0 lam) y := by
  let P : ℝ → ℝ := fun t ↦ invDefVal hlam h 0 + ∫ s in (0 : ℝ)..t, invDefStrain hlam h s
  have hcont : Continuous (invDefStrain hlam h) := continuous_invDefStrain hlam h
  have hdP : HasDerivAt P (invDefStrain hlam h y) y := by
    have h1 := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 y)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 y)) hcont.continuousAt
    simpa [P] using h1.const_add (invDefVal hlam h 0)
  have heq : EqOn (invDefVal hlam h) P (Icc 0 lam) := fun t ht ↦ by
    dsimp only [P]; rw [integral_invDefStrain_eq_sub hlam h (left_mem_Icc.2 hlam.le) ht]; ring
  exact hdP.hasDerivWithinAt.congr heq (heq hy)

theorem derivWithin_invDefVal_Icc (hlam : 0 < lam) (h : BarH2 lam) {y : ℝ} (hy : y ∈ Icc 0 lam) :
    derivWithin (invDefVal hlam h) (Icc 0 lam) y = invDefStrain hlam h y :=
  (hasDerivWithinAt_invDefVal_Icc hlam h hy).derivWithin (uniqueDiffOn_Icc hlam y hy)

theorem continuous_eval_invDefVal (hlam : 0 < lam) (y : ℝ) :
    Continuous (fun h : BarH2 lam ↦ invDefVal hlam h y) :=
  ((ContinuousMap.evalCLM ℝ (projIcc 0 lam hlam.le y)).comp
    ((TauCeti.W1p.intervalRepresentativeL (p := 2) hlam).comp
      (TauCeti.Wkp.firstOrderL 1))).continuous

theorem continuous_eval_invDefStrain (hlam : 0 < lam) (y : ℝ) :
    Continuous (fun h : BarH2 lam ↦ invDefStrain hlam h y) :=
  ((ContinuousMap.evalCLM ℝ (projIcc 0 lam hlam.le y)).comp
    (TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) hlam)).continuous

theorem norm_invDefVal_le (hlam : 0 < lam) (h : BarH2 lam) (y : ℝ) :
    ‖invDefVal hlam h y‖ ≤
      ‖(TauCeti.W1p.intervalRepresentativeL (p := 2) hlam).comp
        (TauCeti.Wkp.firstOrderL (mu := volume) (Omega := ⟨Ioo 0 lam, isOpen_Ioo⟩) (p := 2) 1)‖ *
        ‖h‖ := by
  let L := (TauCeti.W1p.intervalRepresentativeL (p := 2) hlam).comp
    (TauCeti.Wkp.firstOrderL (mu := volume) (Omega := ⟨Ioo 0 lam, isOpen_Ioo⟩) (p := 2) 1)
  exact (ContinuousMap.norm_coe_le_norm (L h) (projIcc 0 lam hlam.le y)).trans (L.le_opNorm h)

theorem norm_invDefStrain_le (hlam : 0 < lam) (h : BarH2 lam) (y : ℝ) :
    ‖invDefStrain hlam h y‖ ≤ ‖TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) hlam‖ * ‖h‖ :=
  (ContinuousMap.norm_coe_le_norm _ _).trans
    ((TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) hlam).le_opNorm h)

/-- Classical `C²([0, lam])` constructor for `BarH2 lam`. -/
theorem exists_barH2_of_contDiffOn_Icc (hlam : 0 < lam) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Icc 0 lam)) :
    ∃ h : BarH2 lam,
      (∀ y ∈ Icc 0 lam, invDefVal hlam h y = g y) ∧
      (∀ y ∈ Icc 0 lam, invDefStrain hlam h y = derivWithin g (Icc 0 lam) y) ∧
      invDefCurv h =ᵐ[volume.restrict (Ioo 0 lam)] iteratedDeriv 2 g := by
  have hg_c0 : ContinuousOn g (Icc 0 lam) := hg.continuousOn
  let dg := derivWithin g (Icc 0 lam)
  have hdg_c1 : ContDiffOn ℝ 1 dg (Icc 0 lam) :=
    hg.derivWithin (uniqueDiffOn_Icc hlam) (m := 1) (show (1 + 1 : ℕ∞ω) ≤ 2 from le_rfl)
  have hdg_c0 : ContinuousOn dg (Icc 0 lam) := hdg_c1.continuousOn
  have hdg_ae : deriv g =ᵐ[volume.restrict (Ioo 0 lam)] dg := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact (derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)).symm
  have hddg_c0 : ContinuousOn (derivWithin dg (Icc 0 lam)) (Icc 0 lam) :=
    hdg_c1.continuousOn_derivWithin (uniqueDiffOn_Icc hlam) le_rfl
  have hddg_ae : iteratedDeriv 2 g =ᵐ[volume.restrict (Ioo 0 lam)] derivWithin dg (Icc 0 lam) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hnhds : deriv g =ᶠ[𝓝 y] dg :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦
        (derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)).symm
    rw [iteratedDeriv_succ, iteratedDeriv_one, hnhds.deriv_eq,
      derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)]
  obtain ⟨h, hval, _, hcurv⟩ := TauCeti.Wkp.exists_two_of_contDiffOn (hg.mono Ioo_subset_Icc_self)
    (hg_c0.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2)
    ((hdg_c0.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2).ae_eq hdg_ae.symm)
    ((hddg_c0.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2).ae_eq hddg_ae.symm)
  have hval_lo : (TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 h) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo 0 lam)] g := by rwa [TauCeti.Wkp.value_lowerOrder_one]
  have hval_eq : ∀ y ∈ Icc 0 lam, invDefVal hlam h y = g y := fun y hy ↦ by
    rw [invDefVal_of_mem_Icc hlam h hy]
    exact TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn hlam
      (TauCeti.Wkp.lowerOrder 1 h) hg_c0 hval_lo hy
  exact ⟨h, hval_eq, fun y hy ↦
    (derivWithin_invDefVal_Icc hlam h hy).symm.trans (derivWithin_congr hval_eq (hval_eq y hy)),
    hcurv⟩

/-- Regularized inverse-deformation energy
`E*_ε[lam, h] = ∫_0^lam (ε^2 / 2 * (h''(y))^2 + W*(h'(y))) dy` on `BarH2 lam`. -/
def invEnergy (ε : ℝ) (W_star : ℝ → ℝ) (hlam : 0 < lam) (h : BarH2 lam) : ℝ :=
  ∫ y in (0 : ℝ)..lam, (ε ^ 2 / 2 * (invDefCurv h y) ^ 2 + W_star (invDefStrain hlam h y))

theorem invEnergy_def (ε : ℝ) (W_star : ℝ → ℝ) (hlam : 0 < lam) (h : BarH2 lam) :
    invEnergy ε W_star hlam h =
      ∫ y in (0 : ℝ)..lam,
        (ε ^ 2 / 2 * (invDefCurv h y) ^ 2 + W_star (invDefStrain hlam h y)) := by rfl

/-- If `h ∈ BarH2 lam` agrees a.e. on `(0, lam)` with a `C²([0, lam])` function `g`, then
`invEnergy` evaluates to the classical second-order integral of `g` on `[0, lam]`. -/
theorem invEnergy_eq_of_contDiffOn_Icc (ε : ℝ) (W_star : ℝ → ℝ) (hlam : 0 < lam)
    (h : BarH2 lam) {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Icc 0 lam))
    (hae : (TauCeti.Wkp.value 2 h : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)] g) :
    invEnergy ε W_star hlam h =
      ∫ y in (0 : ℝ)..lam,
        (ε ^ 2 / 2 * (iteratedDerivWithin 2 g (Icc 0 lam) y) ^ 2 +
          W_star (derivWithin g (Icc 0 lam) y)) := by
  have hae1 : (TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 h) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo 0 lam)] g := by rwa [TauCeti.Wkp.value_lowerOrder_one]
  have hval : ∀ y ∈ Icc 0 lam, invDefVal hlam h y = g y := fun y hy ↦ by
    rw [invDefVal_of_mem_Icc hlam h hy]
    exact TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn hlam
      (TauCeti.Wkp.lowerOrder 1 h) hg.continuousOn hae1 hy
  have hcurv_ae :=
    (TauCeti.Wkp.iteratedDeriv_two_ae_eq_iteratedGradient_of_continuousOn hlam h hg.continuousOn
      hae).symm
  rw [invEnergy_def]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hcurv_ae,
    Measure.ae_ne volume lam] with y hcy hne hy
  rw [uIoc_of_le hlam.le] at hy
  have hyIoo : y ∈ Ioo 0 lam := ⟨hy.1, lt_of_le_of_ne hy.2 hne⟩
  have hstrain : invDefStrain hlam h y = derivWithin g (Icc 0 lam) y :=
    (derivWithin_invDefVal_Icc hlam h (Ioo_subset_Icc_self hyIoo)).symm.trans
      (derivWithin_congr hval (hval y (Ioo_subset_Icc_self hyIoo)))
  have hiter : iteratedDerivWithin 2 g (Icc 0 lam) y = iteratedDeriv 2 g y := by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, iteratedDeriv_succ, iteratedDeriv_one]
    have hnhds : derivWithin g (Icc 0 lam) =ᶠ[𝓝 y] deriv g :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hyIoo.1 hyIoo.2) fun t ht ↦
        derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hyIoo.1 hyIoo.2), hnhds.deriv_eq]
  rw [invDefCurv_def, hcy hyIoo, hiter, hstrain]

/-- The admissible convex set `K = {h ∈ H²(0, lam) : h(0) = 0, h(lam) = 1, h' ≥ 0 on [0, lam]}`. -/
def admissibleSet (hlam : 0 < lam) : Set (BarH2 lam) :=
  {h | invDefVal hlam h 0 = 0 ∧ invDefVal hlam h lam = 1 ∧
    ∀ y ∈ Icc 0 lam, 0 ≤ invDefStrain hlam h y}

theorem admissibleSet_def (hlam : 0 < lam) :
    admissibleSet hlam =
      {h | invDefVal hlam h 0 = 0 ∧ invDefVal hlam h lam = 1 ∧
        ∀ y ∈ Icc 0 lam, 0 ≤ invDefStrain hlam h y} := by rfl

@[grind =]
theorem mem_admissibleSet_iff (hlam : 0 < lam) (h : BarH2 lam) :
    h ∈ admissibleSet hlam ↔
      invDefVal hlam h 0 = 0 ∧ invDefVal hlam h lam = 1 ∧
        ∀ y ∈ Icc 0 lam, 0 ≤ invDefStrain hlam h y := by rfl

/-- `admissibleSet hlam` is convex in `BarH2 lam`. -/
theorem convex_admissibleSet (hlam : 0 < lam) : Convex ℝ (admissibleSet hlam) := by
  intro g hg h hh a b ha hb hab
  refine ⟨?_, ?_, fun y hy ↦ ?_⟩
  · rw [invDefVal_add, invDefVal_smul, invDefVal_smul, hg.1, hh.1]; ring
  · rw [invDefVal_add, invDefVal_smul, invDefVal_smul, hg.2.1, hh.2.1]; linarith
  · rw [invDefStrain_add, invDefStrain_smul, invDefStrain_smul]
    exact add_nonneg (mul_nonneg ha (hg.2.2 y hy)) (mul_nonneg hb (hh.2.2 y hy))

/-- `admissibleSet hlam` is closed in `BarH2 lam`. -/
theorem isClosed_admissibleSet (hlam : 0 < lam) : IsClosed (admissibleSet hlam) := by
  rw [admissibleSet_def]
  have h3 : IsClosed {h : BarH2 lam | ∀ y ∈ Icc 0 lam, 0 ≤ invDefStrain hlam h y} := by
    rw [show {h : BarH2 lam | ∀ y ∈ Icc 0 lam, 0 ≤ invDefStrain hlam h y} =
      ⋂ y ∈ Icc 0 lam, {h : BarH2 lam | 0 ≤ invDefStrain hlam h y} by ext; simp]
    exact isClosed_biInter fun y _ ↦
      isClosed_le continuous_const (continuous_eval_invDefStrain hlam y)
  exact (isClosed_eq (continuous_eval_invDefVal hlam 0) continuous_const).inter
    ((isClosed_eq (continuous_eval_invDefVal hlam lam) continuous_const).inter h3)

/-- Every `h ∈ admissibleSet hlam` maps `[0, lam]` into `[0, 1]`. -/
theorem invDefVal_mem_Icc_zero_one_of_mem_admissibleSet (hlam : 0 < lam) {h : BarH2 lam}
    (hh : h ∈ admissibleSet hlam) {y : ℝ} (hy : y ∈ Icc 0 lam) :
    invDefVal hlam h y ∈ Icc 0 1 := by
  have hmono : MonotoneOn (invDefVal hlam h) (Icc 0 lam) := fun a ha b hb hab ↦ by
    have hftc := integral_invDefStrain_eq_sub hlam h ha hb
    have hnn := intervalIntegral.integral_nonneg (μ := volume) hab fun t ht ↦
      hh.2.2 t ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
    linarith
  exact ⟨hh.1 ▸ hmono (left_mem_Icc.2 hlam.le) hy hy.1,
    hh.2.1 ▸ hmono hy (right_mem_Icc.2 hlam.le) hy.2⟩

private theorem exists_homogeneousBar (hlam : 0 < lam) :
    ∃ h : BarH2 lam,
      (∀ y ∈ Icc 0 lam, invDefVal hlam h y = y / lam) ∧
      (∀ y ∈ Icc 0 lam, invDefStrain hlam h y = 1 / lam) ∧
      invDefCurv h =ᵐ[volume.restrict (Ioo 0 lam)] fun _ ↦ 0 := by
  obtain ⟨h, hval, hstrain, hcurv⟩ :=
    exists_barH2_of_contDiffOn_Icc hlam (contDiff_id.div_const lam).contDiffOn
  have hd : ∀ y ∈ Icc 0 lam, derivWithin (fun t : ℝ ↦ t / lam) (Icc 0 lam) y = 1 / lam :=
    fun y hy ↦ ((hasDerivWithinAt_id y (Icc 0 lam)).div_const lam).derivWithin
      (uniqueDiffOn_Icc hlam y hy)
  have hd2 : iteratedDeriv 2 (fun t : ℝ ↦ t / lam) = fun _ ↦ 0 := by
    ext y; rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hd1 : deriv (fun t : ℝ ↦ t / lam) = fun _ ↦ 1 / lam :=
      funext fun t ↦ ((hasDerivAt_id t).div_const lam).deriv
    rw [hd1, deriv_const]
  exact ⟨h, hval, fun y hy ↦ (hstrain y hy).trans (hd y hy), hd2 ▸ hcurv⟩

/-- The homogeneous inverse deformation `h(y) = y / lam` in `BarH2 lam`. -/
def homogeneousBar (hlam : 0 < lam) : BarH2 lam :=
  (exists_homogeneousBar hlam).choose

@[simp, grind =]
theorem invDefVal_homogeneousBar (hlam : 0 < lam) {y : ℝ} (hy : y ∈ Icc 0 lam) :
    invDefVal hlam (homogeneousBar hlam) y = y / lam :=
  (exists_homogeneousBar hlam).choose_spec.1 y hy

@[simp, grind =]
theorem invDefStrain_homogeneousBar (hlam : 0 < lam) (y : ℝ) :
    invDefStrain hlam (homogeneousBar hlam) y = 1 / lam := by
  have hproj : (projIcc 0 lam hlam.le y : ℝ) ∈ Icc 0 lam := (projIcc 0 lam hlam.le y).2
  have h1 := (exists_homogeneousBar hlam).choose_spec.2.1 (projIcc 0 lam hlam.le y) hproj
  rw [invDefStrain_of_mem_Icc hlam _ hproj] at h1
  exact h1

theorem invDefCurv_homogeneousBar_ae (hlam : 0 < lam) :
    invDefCurv (homogeneousBar hlam) =ᵐ[volume.restrict (Ioo 0 lam)] fun _ ↦ 0 :=
  (exists_homogeneousBar hlam).choose_spec.2.2

/-- The homogeneous bar `y ↦ y / lam` belongs to `admissibleSet hlam`. -/
theorem homogeneousBar_mem_admissibleSet (hlam : 0 < lam) :
    homogeneousBar hlam ∈ admissibleSet hlam :=
  ⟨by rw [invDefVal_homogeneousBar hlam (left_mem_Icc.2 hlam.le), zero_div],
    by rw [invDefVal_homogeneousBar hlam (right_mem_Icc.2 hlam.le), div_self hlam.ne'],
    fun y _ ↦ by rw [invDefStrain_homogeneousBar]; exact (one_div_pos.mpr hlam).le⟩

theorem admissibleSet_nonempty (hlam : 0 < lam) : (admissibleSet hlam).Nonempty :=
  ⟨homogeneousBar hlam, homogeneousBar_mem_admissibleSet hlam⟩

/-- Note on `\eqref{defk}` vs. `\eqref{hbc}`: `\eqref{defk}` writes `h(1) = lam`, whereas
`\eqref{hbc}` states `h(lam) = 1`; for `1 < lam`, no `h ∈ BarH2 lam` mapping `[0, lam]` into
`[0, 1]` satisfies `h(1) = lam`. (`admissibleSet` uses `h(lam) = 1` from `\eqref{hbc}`.) -/
theorem admissibleSet_typo_empty_of_one_lt (hlam : 0 < lam) (h1 : 1 < lam) :
    {h : BarH2 lam | (∀ y ∈ Icc 0 lam, invDefVal hlam h y ∈ Icc 0 1) ∧
      invDefVal hlam h 1 = lam} = ∅ := by
  ext h
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  intro hcod heq
  linarith [(hcod 1 ⟨zero_le_one, h1.le⟩).2]

end SobolevCarrier

/-! ### 4. Fracture Loci, Test Space, Equilibria, Admissible Variations & Stability -/

section FractureAndStability

variable {lam : ℝ}

/-- The broken (vacuum) set `B_h = {y ∈ [0, lam] : h'(y) = 0}`. -/
def brokenSet (hlam : 0 < lam) (h : BarH2 lam) : Set ℝ :=
  {y ∈ Icc 0 lam | invDefStrain hlam h y = 0}

theorem brokenSet_def (hlam : 0 < lam) (h : BarH2 lam) :
    brokenSet hlam h = {y ∈ Icc 0 lam | invDefStrain hlam h y = 0} := by rfl

@[simp, grind =]
theorem mem_brokenSet_iff (hlam : 0 < lam) (h : BarH2 lam) (y : ℝ) :
    y ∈ brokenSet hlam h ↔ y ∈ Icc 0 lam ∧ invDefStrain hlam h y = 0 := by rfl

theorem brokenSet_subset_Icc (hlam : 0 < lam) (h : BarH2 lam) :
    brokenSet hlam h ⊆ Icc 0 lam := fun _ hy ↦ hy.1

theorem isClosed_brokenSet (hlam : 0 < lam) (h : BarH2 lam) : IsClosed (brokenSet hlam h) :=
  isClosed_Icc.inter (isClosed_eq (continuous_invDefStrain hlam h) continuous_const)

theorem isCompact_brokenSet (hlam : 0 < lam) (h : BarH2 lam) : IsCompact (brokenSet hlam h) :=
  isCompact_Icc.of_isClosed_subset (isClosed_brokenSet hlam h) (brokenSet_subset_Icc hlam h)

theorem measurableSet_brokenSet (hlam : 0 < lam) (h : BarH2 lam) :
    MeasurableSet (brokenSet hlam h) := (isClosed_brokenSet hlam h).measurableSet

/-- The unbroken (material/good) set `G_h = [0, lam] \ B_h`. -/
def goodSet (hlam : 0 < lam) (h : BarH2 lam) : Set ℝ := Icc 0 lam \ brokenSet hlam h

theorem goodSet_def (hlam : 0 < lam) (h : BarH2 lam) :
    goodSet hlam h = Icc 0 lam \ brokenSet hlam h := by rfl

@[simp, grind =]
theorem mem_goodSet_iff (hlam : 0 < lam) (h : BarH2 lam) (y : ℝ) :
    y ∈ goodSet hlam h ↔ y ∈ Icc 0 lam ∧ invDefStrain hlam h y ≠ 0 := by
  simp only [goodSet_def, Set.mem_sdiff, mem_brokenSet_iff, not_and]
  exact ⟨fun ⟨hy, h0⟩ ↦ ⟨hy, h0 hy⟩, fun ⟨hy, hne⟩ ↦ ⟨hy, fun _ ↦ hne⟩⟩

theorem mem_goodSet_iff_pos_of_mem_admissibleSet (hlam : 0 < lam) {h : BarH2 lam}
    (hh : h ∈ admissibleSet hlam) (y : ℝ) :
    y ∈ goodSet hlam h ↔ y ∈ Icc 0 lam ∧ 0 < invDefStrain hlam h y := by
  rw [mem_goodSet_iff]
  exact ⟨fun ⟨hy, hne⟩ ↦ ⟨hy, lt_of_le_of_ne (hh.2.2 y hy) hne.symm⟩, fun ⟨hy, hp⟩ ↦ ⟨hy, hp.ne'⟩⟩

theorem disjoint_brokenSet_goodSet (hlam : 0 < lam) (h : BarH2 lam) :
    Disjoint (brokenSet hlam h) (goodSet hlam h) := by rw [goodSet_def]; exact disjoint_sdiff_right

/-- For any `h ∈ admissibleSet hlam`, `brokenSet hlam h ≠ [0, lam]` since `∫_0^lam h' = 1`. -/
theorem brokenSet_ne_Icc_of_mem_admissibleSet (hlam : 0 < lam) {h : BarH2 lam}
    (hh : h ∈ admissibleSet hlam) : brokenSet hlam h ≠ Icc 0 lam := by
  intro hall
  have hftc :=
    integral_invDefStrain_eq_sub hlam h (left_mem_Icc.2 hlam.le) (right_mem_Icc.2 hlam.le)
  rw [hh.1, hh.2.1, sub_zero] at hftc
  have hzero : ∫ y in (0 : ℝ)..lam, invDefStrain hlam h y = 0 := by
    rw [intervalIntegral.integral_congr fun y hy ↦
      ((hall.symm ▸ (uIcc_of_le hlam.le ▸ hy) : y ∈ brokenSet hlam h).2),
      intervalIntegral.integral_zero]
  linarith

/-- Every `h ∈ admissibleSet hlam` has a nonempty unbroken region `goodSet hlam h`. -/
theorem goodSet_nonempty_of_mem_admissibleSet (hlam : 0 < lam) {h : BarH2 lam}
    (hh : h ∈ admissibleSet hlam) : (goodSet hlam h).Nonempty := by
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  refine brokenSet_ne_Icc_of_mem_admissibleSet hlam hh
    (Subset.antisymm (brokenSet_subset_Icc hlam h) fun y hy ↦ ?_)
  by_contra hyB
  have hyG : y ∈ goodSet hlam h := by rw [goodSet_def]; exact ⟨hy, hyB⟩
  rw [hemp] at hyG; exact hyG

/-- The set `C_h` of crack faces: points `y_c ∈ [0, lam]` with `h'(y_c) = 0` having no neighborhood
in `[0, lam]` on which `h'` vanishes identically. -/
def crackFaces (hlam : 0 < lam) (h : BarH2 lam) : Set ℝ :=
  {y_c ∈ Icc 0 lam | invDefStrain hlam h y_c = 0 ∧
    ¬ ∃ α > 0, ∀ y ∈ Icc (y_c - α) (y_c + α) ∩ Icc 0 lam, invDefStrain hlam h y = 0}

theorem crackFaces_def (hlam : 0 < lam) (h : BarH2 lam) :
    crackFaces hlam h = {y_c ∈ Icc 0 lam | invDefStrain hlam h y_c = 0 ∧
      ¬ ∃ α > 0, ∀ y ∈ Icc (y_c - α) (y_c + α) ∩ Icc 0 lam, invDefStrain hlam h y = 0} := by rfl

@[simp, grind =]
theorem mem_crackFaces_iff (hlam : 0 < lam) (h : BarH2 lam) (y_c : ℝ) :
    y_c ∈ crackFaces hlam h ↔ y_c ∈ Icc 0 lam ∧ invDefStrain hlam h y_c = 0 ∧
      ¬ ∃ α > 0, ∀ y ∈ Icc (y_c - α) (y_c + α) ∩ Icc 0 lam, invDefStrain hlam h y = 0 := by rfl

theorem crackFaces_subset_brokenSet (hlam : 0 < lam) (h : BarH2 lam) :
    crackFaces hlam h ⊆ brokenSet hlam h := fun _ hy ↦ ⟨hy.1, hy.2.1⟩

/-- Topological characterization of crack faces as `brokenSet hlam h ∩ closure (goodSet hlam h)`. -/
theorem crackFaces_eq_brokenSet_inter_closure_goodSet (hlam : 0 < lam) (h : BarH2 lam) :
    crackFaces hlam h = brokenSet hlam h ∩ closure (goodSet hlam h) := by
  ext y_c; constructor
  · rintro ⟨hyIcc, hy0, hno⟩; refine ⟨⟨hyIcc, hy0⟩, ?_⟩; by_contra hnotcl
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl y_c hnotcl
    refine hno ⟨r / 2, half_pos hr, fun y ⟨hy1, hy2⟩ ↦ ?_⟩
    have hy_ball : y ∈ Metric.ball y_c r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hy1.1], by linarith [hy1.2]⟩
    by_contra hne
    exact hball hy_ball (subset_closure ((mem_goodSet_iff hlam h y).2 ⟨hy2, hne⟩))
  · rintro ⟨⟨hyIcc, hy0⟩, hycl⟩; refine ⟨hyIcc, hy0, fun ⟨α, hα, hall⟩ ↦ ?_⟩
    obtain ⟨y, hyIoo, hyG⟩ := mem_closure_iff_nhds.mp hycl (Ioo (y_c - α) (y_c + α))
      (Ioo_mem_nhds (by linarith) (by linarith))
    exact ((mem_goodSet_iff hlam h y).1 hyG).2
      (hall y ⟨Ioo_subset_Icc_self hyIoo, ((mem_goodSet_iff hlam h y).1 hyG).1⟩)

theorem isClosed_crackFaces (hlam : 0 < lam) (h : BarH2 lam) : IsClosed (crackFaces hlam h) := by
  rw [crackFaces_eq_brokenSet_inter_closure_goodSet]
  exact (isClosed_brokenSet hlam h).inter isClosed_closure

theorem isCompact_crackFaces (hlam : 0 < lam) (h : BarH2 lam) : IsCompact (crackFaces hlam h) :=
  (isCompact_brokenSet hlam h).of_isClosed_subset (isClosed_crackFaces hlam h)
    (crackFaces_subset_brokenSet hlam h)

/-- Non-degeneracy of crack faces: every `y_c ∈ crackFaces hlam h` lies inside `(0, lam)` and
separates an open one-sided interval in `goodSet` from a half-open interval in `brokenSet`. -/
def HasNondegenerateCracks (hlam : 0 < lam) (h : BarH2 lam) : Prop :=
  ∀ y_c ∈ crackFaces hlam h, ∃ α > 0, Ioo (y_c - α) (y_c + α) ⊆ Icc 0 lam ∧
    ((Ico y_c (y_c + α) ⊆ brokenSet hlam h ∧ Ioo (y_c - α) y_c ⊆ goodSet hlam h) ∨
      (Ioc (y_c - α) y_c ⊆ brokenSet hlam h ∧ Ioo y_c (y_c + α) ⊆ goodSet hlam h))

theorem hasNondegenerateCracks_def (hlam : 0 < lam) (h : BarH2 lam) :
    HasNondegenerateCracks hlam h ↔
      ∀ y_c ∈ crackFaces hlam h, ∃ α > 0, Ioo (y_c - α) (y_c + α) ⊆ Icc 0 lam ∧
        ((Ico y_c (y_c + α) ⊆ brokenSet hlam h ∧ Ioo (y_c - α) y_c ⊆ goodSet hlam h) ∨
          (Ioc (y_c - α) y_c ⊆ brokenSet hlam h ∧
            Ioo y_c (y_c + α) ⊆ goodSet hlam h)) := by rfl

/-- Under `HasNondegenerateCracks`, every crack face lies strictly inside `(0, lam)`. -/
theorem crackFaces_subset_Ioo (hlam : 0 < lam) {h : BarH2 lam}
    (hnd : HasNondegenerateCracks hlam h) : crackFaces hlam h ⊆ Ioo 0 lam := fun y_c hy_c ↦
  let ⟨α, _, hsub, _⟩ := hnd y_c hy_c
  ⟨by linarith [(hsub ⟨by linarith, by linarith⟩ : y_c - α / 2 ∈ Icc 0 lam).1],
    by linarith [(hsub ⟨by linarith, by linarith⟩ : y_c + α / 2 ∈ Icc 0 lam).2]⟩

/-- Any deformation `h ∈ BarH2 lam` satisfying `HasNondegenerateCracks` has only finitely many
crack faces. -/
theorem finite_crackFaces_of_hasNondegenerateCracks (hlam : 0 < lam) {h : BarH2 lam}
    (hnd : HasNondegenerateCracks hlam h) : (crackFaces hlam h).Finite := by
  classical
  have hiso : ∀ y : crackFaces hlam h, ∃ α > 0,
      ∀ z ∈ crackFaces hlam h, z ∈ Ioo (y.1 - α) (y.1 + α) → z = y.1 := fun ⟨y_c, hy_c⟩ ↦ by
    obtain ⟨α, hα, _, hor⟩ := hnd y_c hy_c
    refine ⟨α, hα, fun z hzC hzIoo ↦ ?_⟩
    have hzcl : z ∈ closure (goodSet hlam h) := by
      have hz' := hzC; rw [crackFaces_eq_brokenSet_inter_closure_goodSet] at hz'; exact hz'.2
    by_contra hne
    rcases lt_trichotomy z y_c with hlt | rfl | hgt
    · rcases hor with ⟨_, hGL⟩ | ⟨hBL, _⟩
      · exact (disjoint_left.mp (disjoint_brokenSet_goodSet hlam h)
          (crackFaces_subset_brokenSet hlam h hzC)) (hGL ⟨hzIoo.1, hlt⟩)
      · obtain ⟨w, hwIoo, hwG⟩ := mem_closure_iff_nhds.mp hzcl _ (Ioo_mem_nhds hzIoo.1 hlt)
        exact (disjoint_left.mp (disjoint_brokenSet_goodSet hlam h)
          (hBL (Ioo_subset_Ioc_self hwIoo))) hwG
    · exact hne rfl
    · rcases hor with ⟨hBR, _⟩ | ⟨_, hGR⟩
      · obtain ⟨w, hwIoo, hwG⟩ := mem_closure_iff_nhds.mp hzcl _ (Ioo_mem_nhds hgt hzIoo.2)
        exact (disjoint_left.mp (disjoint_brokenSet_goodSet hlam h)
          (hBR (Ioo_subset_Ico_self hwIoo))) hwG
      · exact (disjoint_left.mp (disjoint_brokenSet_goodSet hlam h)
          (crackFaces_subset_brokenSet hlam h hzC)) (hGR ⟨hgt, hzIoo.2⟩)
  choose α hα huniq using hiso
  let U : crackFaces hlam h → Set ℝ := fun y ↦ Ioo (y.1 - α y) (y.1 + α y)
  have hcov : crackFaces hlam h ⊆ ⋃ y : crackFaces hlam h, U y := fun z hz ↦
    mem_iUnion.2 ⟨⟨z, hz⟩, by dsimp [U]; exact ⟨by linarith [hα ⟨z, hz⟩], by linarith [hα ⟨z, hz⟩]⟩⟩
  obtain ⟨t, ht⟩ := (isCompact_crackFaces hlam h).elim_finite_subcover U (fun _ ↦ isOpen_Ioo) hcov
  refine (t.image Subtype.val).finite_toSet.subset fun z hz ↦ ?_
  obtain ⟨y, hy_mem, hzU⟩ := mem_iUnion₂.mp (ht hz)
  rw [Finset.coe_image]; exact ⟨y, hy_mem, (huniq y z hz hzU).symm⟩

/-- Interface jump `⟦φ⟧(y_c) = lim_{y → y_c⁺} φ(y) - lim_{y → y_c⁻} φ(y)`. -/
def jumpAt (φ : ℝ → ℝ) (y_c : ℝ) : ℝ := limUnder (𝓝[>] y_c) φ - limUnder (𝓝[<] y_c) φ

theorem jumpAt_def (φ : ℝ → ℝ) (y_c : ℝ) :
    jumpAt φ y_c = limUnder (𝓝[>] y_c) φ - limUnder (𝓝[<] y_c) φ := by rfl

/-- Guarded evaluation of `jumpAt φ y_c` when both one-sided limits exist. -/
theorem jumpAt_eq_of_tendsto {φ : ℝ → ℝ} {y_c R L : ℝ}
    (hR : Tendsto φ (𝓝[>] y_c) (𝓝 R)) (hL : Tendsto φ (𝓝[<] y_c) (𝓝 L)) :
    jumpAt φ y_c = R - L := by rw [jumpAt_def, hR.limUnder_eq, hL.limUnder_eq]

theorem jumpAt_eq_zero_of_continuousAt {φ : ℝ → ℝ} {y_c : ℝ} (hc : ContinuousAt φ y_c) :
    jumpAt φ y_c = 0 := by
  rw [jumpAt_eq_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds)
    (hc.tendsto.mono_left nhdsWithin_le_nhds), sub_self]

/-- The material crack set `Γ(h) = h(B_h)` in the reference domain `[0, 1]`. -/
def crackSet (hlam : 0 < lam) (h : BarH2 lam) : Set ℝ := invDefVal hlam h '' brokenSet hlam h

theorem crackSet_def (hlam : 0 < lam) (h : BarH2 lam) :
    crackSet hlam h = invDefVal hlam h '' brokenSet hlam h := by rfl

@[simp, grind =]
theorem mem_crackSet_iff (hlam : 0 < lam) (h : BarH2 lam) (x : ℝ) :
    x ∈ crackSet hlam h ↔ ∃ y ∈ brokenSet hlam h, invDefVal hlam h y = x := by rfl

/-- The zero-trace test submodule `H²(0, lam) ∩ H¹_0(0, lam)` of `BarH2 lam`. -/
def testSubmodule (hlam : 0 < lam) : Submodule ℝ (BarH2 lam) :=
  LinearMap.ker (((TauCeti.W1p.intervalTraceL (p := 2) hlam).comp
    (TauCeti.Wkp.firstOrderL (mu := volume) (Omega := ⟨Ioo 0 lam, isOpen_Ioo⟩)
      (p := 2) 1)).toLinearMap)

theorem testSubmodule_def (hlam : 0 < lam) :
    testSubmodule hlam = LinearMap.ker (((TauCeti.W1p.intervalTraceL (p := 2) hlam).comp
      (TauCeti.Wkp.firstOrderL (mu := volume) (Omega := ⟨Ioo 0 lam, isOpen_Ioo⟩)
        (p := 2) 1)).toLinearMap) := by rfl

theorem mem_testSubmodule_iff_lowerOrder_mem_w1p0Submodule (hlam : 0 < lam) (ψ : BarH2 lam) :
    ψ ∈ testSubmodule hlam ↔
      (TauCeti.Wkp.lowerOrder 1 ψ : TauCeti.W1p volume ⟨Ioo 0 lam, isOpen_Ioo⟩ 2) ∈
        TauCeti.w1p0Submodule volume ⟨Ioo 0 lam, isOpen_Ioo⟩ 2 := by
  rw [testSubmodule_def, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply,
    ← TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hlam,
    firstOrderL_one_eq_lowerOrder ψ]
  rfl

/-- Endpoint characterization: `ψ ∈ testSubmodule hlam ↔ ψ(0) = 0 ∧ ψ(lam) = 0`. -/
@[grind =]
theorem mem_testSubmodule_iff (hlam : 0 < lam) (ψ : BarH2 lam) :
    ψ ∈ testSubmodule hlam ↔ invDefVal hlam ψ 0 = 0 ∧ invDefVal hlam ψ lam = 0 := by
  rw [testSubmodule_def, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply, TauCeti.W1p.intervalTraceL_apply, Prod.ext_iff, Prod.fst_zero,
    Prod.snd_zero]
  simp only [invDefVal, projIcc_of_mem hlam.le (left_mem_Icc.2 hlam.le),
    projIcc_of_mem hlam.le (right_mem_Icc.2 hlam.le)]

/-- `testSubmodule hlam` is closed in `BarH2 lam`. -/
theorem isClosed_testSubmodule (hlam : 0 < lam) :
    IsClosed (testSubmodule hlam : Set (BarH2 lam)) :=
  ContinuousLinearMap.isClosed_ker
    ((TauCeti.W1p.intervalTraceL (p := 2) hlam).comp (TauCeti.Wkp.firstOrderL 1))

theorem sub_mem_testSubmodule_of_mem_admissibleSet (hlam : 0 < lam) {g h : BarH2 lam}
    (hg : g ∈ admissibleSet hlam) (hh : h ∈ admissibleSet hlam) :
    g - h ∈ testSubmodule hlam := by
  rw [mem_testSubmodule_iff, invDefVal_sub, invDefVal_sub, hg.1, hh.1, hg.2.1, hh.2.1]
  exact ⟨sub_self _, sub_self _⟩

/-- First variation `δE*_ε[lam, h; ψ] = ∫_0^lam (ε^2 h''(y) ψ''(y) + S*(h'(y)) ψ'(y)) dy`. -/
def firstVariation (ε : ℝ) (W_star : ℝ → ℝ) (hlam : 0 < lam) (h ψ : BarH2 lam) : ℝ :=
  ∫ y in (0 : ℝ)..lam,
    (ε ^ 2 * invDefCurv h y * invDefCurv ψ y +
      invStress W_star (invDefStrain hlam h y) * invDefStrain hlam ψ y)

theorem firstVariation_def (ε : ℝ) (W_star : ℝ → ℝ) (hlam : 0 < lam) (h ψ : BarH2 lam) :
    firstVariation ε W_star hlam h ψ =
      ∫ y in (0 : ℝ)..lam,
        (ε ^ 2 * invDefCurv h y * invDefCurv ψ y +
          invStress W_star (invDefStrain hlam h y) * invDefStrain hlam ψ y) := by rfl

theorem firstVariation_add_right (ε : ℝ) {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star)
    (hlam : 0 < lam) (h ψ₁ ψ₂ : BarH2 lam) :
    firstVariation ε W_star hlam h (ψ₁ + ψ₂) =
      firstVariation ε W_star hlam h ψ₁ + firstVariation ε W_star hlam h ψ₂ := by
  have hint : ∀ ψ : BarH2 lam, IntervalIntegrable
      (fun y ↦ ε ^ 2 * invDefCurv h y * invDefCurv ψ y +
        invStress W_star (invDefStrain hlam h y) * invDefStrain hlam ψ y) volume 0 lam := fun ψ ↦
    ((intervalIntegrable_invDefCurv_mul hlam h ψ).const_mul (ε ^ 2) |>.congr fun _ _ ↦ by ring).add
      ((((continuous_invStress hWs).comp (continuous_invDefStrain hlam h)).mul
        (continuous_invDefStrain hlam ψ)).intervalIntegrable 0 lam)
  rw [firstVariation_def, firstVariation_def, firstVariation_def,
    ← intervalIntegral.integral_add (hint ψ₁) (hint ψ₂)]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 (invDefCurv_add_ae ψ₁ ψ₂),
    Measure.ae_ne volume lam] with y hy hne hyIoc
  rw [uIoc_of_le hlam.le] at hyIoc
  rw [hy ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hne⟩, invDefStrain_add]; ring

theorem firstVariation_smul_right (ε : ℝ) (W_star : ℝ → ℝ) (hlam : 0 < lam) (c : ℝ)
    (h ψ : BarH2 lam) :
    firstVariation ε W_star hlam h (c • ψ) = c * firstVariation ε W_star hlam h ψ := by
  rw [firstVariation_def, firstVariation_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 (invDefCurv_smul_ae c ψ),
    Measure.ae_ne volume lam] with y hy hne hyIoc
  rw [uIoc_of_le hlam.le] at hyIoc
  rw [hy ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hne⟩, invDefStrain_smul]; ring

/-- Equilibrium variational inequality on `admissibleSet hlam`. -/
def IsEquilibrium (ε : ℝ) (W_star : ℝ → ℝ) (hlam : 0 < lam) (h : BarH2 lam) : Prop :=
  h ∈ admissibleSet hlam ∧ ∀ g ∈ admissibleSet hlam, 0 ≤ firstVariation ε W_star hlam h (g - h)

theorem isEquilibrium_def (ε : ℝ) (W_star : ℝ → ℝ) (hlam : 0 < lam) (h : BarH2 lam) :
    IsEquilibrium ε W_star hlam h ↔
      h ∈ admissibleSet hlam ∧
        ∀ g ∈ admissibleSet hlam, 0 ≤ firstVariation ε W_star hlam h (g - h) := by rfl

/-- Directional derivative of `invEnergy` along `t ↦ h + t • ψ` at `t = 0`. -/
theorem hasDerivAt_invEnergy_line (ε : ℝ) {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star)
    (hlam : 0 < lam) (h ψ : BarH2 lam) :
    HasDerivAt (fun t : ℝ ↦ invEnergy ε W_star hlam (h + t • ψ))
      (firstVariation ε W_star hlam h ψ) 0 := by
  let H := invDefStrain hlam h
  let η' := invDefStrain hlam ψ
  have hH_cont : Continuous H := continuous_invDefStrain hlam h
  have hη'_cont : Continuous η' := continuous_invDefStrain hlam ψ
  have hWs_cont : Continuous W_star := hWs.continuous
  have hS_cont : Continuous (invStress W_star) := continuous_invStress hWs
  let M : ℝ := ‖TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) hlam h‖ +
    ‖TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) hlam ψ‖
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
    hS_cont.continuousOn
  have hF_deriv : HasDerivAt (fun t : ℝ ↦ ∫ y in (0 : ℝ)..lam, W_star (H y + t * η' y))
      (∫ y in (0 : ℝ)..lam, invStress W_star (H y) * η' y) 0 := by
    have hdom := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (a := (0 : ℝ)) (b := lam)
      (F := fun t y ↦ W_star (H y + t * η' y))
      (F' := fun t y ↦ invStress W_star (H y + t * η' y) * η' y)
      (bound := fun _ ↦ |K| * ‖TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) hlam ψ‖)
      (s := Metric.ball (0 : ℝ) 1) (Metric.ball_mem_nhds 0 zero_lt_one)
      (Eventually.of_forall fun _ ↦
        (by fun_prop : Continuous fun y ↦ W_star (H y + _ * η' y)).aestronglyMeasurable)
      ((by fun_prop : Continuous fun y ↦ W_star (H y + 0 * η' y)).intervalIntegrable 0 lam)
      ((by fun_prop : Continuous fun y ↦ invStress W_star (H y + 0 * η' y) * η' y)
        |>.aestronglyMeasurable) ?_ intervalIntegrable_const ?_
    · simpa only [zero_mul, add_zero] using hdom.2
    · refine Eventually.of_forall fun y _ t ht ↦ ?_
      have ht_norm : ‖t‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using ht
      have hHy : ‖H y‖ ≤ ‖TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) hlam h‖ :=
        ContinuousMap.norm_coe_le_norm (TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) hlam h)
          (projIcc 0 lam hlam.le y)
      have hηy : ‖η' y‖ ≤ ‖TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) hlam ψ‖ :=
        ContinuousMap.norm_coe_le_norm (TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) hlam ψ)
          (projIcc 0 lam hlam.le y)
      have harg_norm : ‖H y + t * η' y‖ ≤ M := by
        calc ‖H y + t * η' y‖ ≤ ‖H y‖ + ‖t‖ * ‖η' y‖ :=
              (norm_add_le _ _).trans (by rw [norm_mul])
          _ ≤ ‖H y‖ + 1 * ‖η' y‖ :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_right ht_norm.le (norm_nonneg _))
          _ = ‖H y‖ + ‖η' y‖ := by rw [one_mul]
          _ ≤ M := add_le_add hHy hηy
      rw [norm_mul]
      exact mul_le_mul ((hK _ (abs_le.mp (Real.norm_eq_abs _ ▸ harg_norm))).trans (le_abs_self K))
        hηy (norm_nonneg _) (abs_nonneg K)
    · refine Eventually.of_forall fun y _ t _ ↦ ?_
      have hin : HasDerivAt (fun x : ℝ ↦ H y + x * η' y) (0 + 1 * η' y) t :=
        ((hasDerivAt_const t (H y)).add ((hasDerivAt_id t).mul_const (η' y))).congr_of_eventuallyEq
          (Eventually.of_forall fun x ↦ by simp only [Pi.add_apply, id_eq])
      rw [zero_add, one_mul] at hin
      exact (hasDerivAt_W_star_invStress hWs (H y + t * η' y)).comp t hin
  let C₀ : ℝ := ε ^ 2 / 2 * ∫ y in (0 : ℝ)..lam, invDefCurv h y ^ 2
  let C₁ : ℝ := ∫ y in (0 : ℝ)..lam, ε ^ 2 * invDefCurv h y * invDefCurv ψ y
  let C₂ : ℝ := ε ^ 2 / 2 * ∫ y in (0 : ℝ)..lam, invDefCurv ψ y ^ 2
  have hQ_deriv : HasDerivAt (fun t : ℝ ↦ C₀ + t * C₁ + t ^ 2 * C₂) C₁ 0 := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ C₀ + t * C₁ + t ^ 2 * C₂)
        ((0 + 1 * C₁) + ↑2 * (0 : ℝ) ^ (2 - 1) * C₂) 0 :=
      (((hasDerivAt_const (0 : ℝ) C₀).add ((hasDerivAt_id (0 : ℝ)).mul_const C₁)).add
        ((hasDerivAt_pow 2 (0 : ℝ)).mul_const C₂)).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by simp only [Pi.add_apply, id_eq])
    simpa using hd1
  have hfn_eq : (fun t : ℝ ↦ invEnergy ε W_star hlam (h + t • ψ)) =
      fun t : ℝ ↦ (C₀ + t * C₁ + t ^ 2 * C₂) +
        ∫ y in (0 : ℝ)..lam, W_star (H y + t * η' y) := by
    ext t
    have hWint : IntervalIntegrable (fun y ↦ W_star (invDefStrain hlam (h + t • ψ) y))
        volume 0 lam :=
      (by have := continuous_invDefStrain hlam (h + t • ψ); fun_prop :
        Continuous fun y ↦ W_star (invDefStrain hlam (h + t • ψ) y)).intervalIntegrable 0 lam
    rw [invEnergy_def, intervalIntegral.integral_add
      ((intervalIntegrable_invDefCurv_sq hlam (h + t • ψ)).const_mul (ε ^ 2 / 2)) hWint,
      intervalIntegral.integral_const_mul]
    have hc : ∫ y in (0 : ℝ)..lam, invDefCurv (h + t • ψ) y ^ 2 =
        (∫ y in (0 : ℝ)..lam, invDefCurv h y ^ 2) +
          2 * t * (∫ y in (0 : ℝ)..lam, invDefCurv h y * invDefCurv ψ y) +
          t ^ 2 * ∫ y in (0 : ℝ)..lam, invDefCurv ψ y ^ 2 := by
      have hcongr : ∫ y in (0 : ℝ)..lam, invDefCurv (h + t • ψ) y ^ 2 =
          ∫ y in (0 : ℝ)..lam, (invDefCurv h y ^ 2 + 2 * t * (invDefCurv h y * invDefCurv ψ y) +
            t ^ 2 * invDefCurv ψ y ^ 2) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 (invDefCurv_add_ae h (t • ψ)),
          (ae_restrict_iff' measurableSet_Ioo).1 (invDefCurv_smul_ae t ψ),
          Measure.ae_ne volume lam] with y hy1 hy2 hne hyIoc
        rw [uIoc_of_le hlam.le] at hyIoc
        rw [hy1 ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hne⟩,
          hy2 ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hne⟩]; ring
      rw [hcongr, intervalIntegral.integral_add
        ((intervalIntegrable_invDefCurv_sq hlam h).add
          ((intervalIntegrable_invDefCurv_mul hlam h ψ).const_mul (2 * t)))
        ((intervalIntegrable_invDefCurv_sq hlam ψ).const_mul (t ^ 2)),
        intervalIntegral.integral_add (intervalIntegrable_invDefCurv_sq hlam h)
          ((intervalIntegrable_invDefCurv_mul hlam h ψ).const_mul (2 * t)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hC₁ : C₁ = ε ^ 2 * ∫ y in (0 : ℝ)..lam, invDefCurv h y * invDefCurv ψ y := by
      dsimp [C₁]; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have hstrain_eq : ∀ y, invDefStrain hlam (h + t • ψ) y = H y + t * η' y := fun y ↦ by
      rw [invDefStrain_add, invDefStrain_smul]
    simp only [hc, hstrain_eq, C₀, C₂, hC₁]; ring
  have hfv : C₁ + (∫ y in (0 : ℝ)..lam, invStress W_star (H y) * η' y) =
      firstVariation ε W_star hlam h ψ := by
    have hint1 : IntervalIntegrable (fun y ↦ ε ^ 2 * invDefCurv h y * invDefCurv ψ y)
        volume 0 lam :=
      (intervalIntegrable_invDefCurv_mul hlam h ψ).const_mul (ε ^ 2) |>.congr fun _ _ ↦ by ring
    have hint2 : IntervalIntegrable (fun y ↦ invStress W_star (H y) * η' y) volume 0 lam :=
      (by fun_prop : Continuous fun y ↦ invStress W_star (H y) * η' y).intervalIntegrable 0 lam
    dsimp only [C₁]
    rw [firstVariation_def, intervalIntegral.integral_add hint1 hint2]
  rw [hfn_eq, ← hfv]
  exact hQ_deriv.add hF_deriv

/-- Directional derivative of `e_lam(t) = E*_ε[lam, (1 - t) h + t g]` at `t = 0`. -/
theorem hasDerivAt_invEnergy_convexCombo (ε : ℝ) {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star)
    (hlam : 0 < lam) (h g : BarH2 lam) :
    HasDerivAt (fun t : ℝ ↦ invEnergy ε W_star hlam ((1 - t) • h + t • g))
      (firstVariation ε W_star hlam h (g - h)) 0 := by
  have heq : (fun t : ℝ ↦ invEnergy ε W_star hlam ((1 - t) • h + t • g)) =
      fun t : ℝ ↦ invEnergy ε W_star hlam (h + t • (g - h)) := by
    ext t; congr 1; rw [sub_smul, one_smul, smul_sub]; abel
  rw [heq]; exact hasDerivAt_invEnergy_line ε hWs hlam h (g - h)

/-- Equivalence between `IsEquilibrium` and `[d/dt E*_ε[lam, (1 - t) h + t g]]_{t=0} ≥ 0`. -/
theorem isEquilibrium_iff_deriv_nonneg (ε : ℝ) {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star)
    (hlam : 0 < lam) (h : BarH2 lam) :
    IsEquilibrium ε W_star hlam h ↔ h ∈ admissibleSet hlam ∧ ∀ g ∈ admissibleSet hlam,
      0 ≤ deriv (fun t : ℝ ↦ invEnergy ε W_star hlam ((1 - t) • h + t • g)) 0 := by
  rw [isEquilibrium_def]
  exact and_congr_right fun _ ↦ forall₂_congr fun g _ ↦ by
    rw [(hasDerivAt_invEnergy_convexCombo ε hWs hlam h g).deriv]

/-- Measure-valued Euler-Lagrange equilibrium `(h, μ)`: `h ∈ admissibleSet hlam`, `μ` is a finite
regular Borel measure supported in `brokenSet hlam h`, and
`firstVariation ε W_star hlam h ψ = ∫_{B_h} ψ' dμ` for all `ψ ∈ testSubmodule hlam`. -/
def IsMeasureEquilibrium (ε : ℝ) (W_star : ℝ → ℝ) (hlam : 0 < lam)
    (h : BarH2 lam) (μ : Measure ℝ) : Prop :=
  h ∈ admissibleSet hlam ∧ IsFiniteMeasure μ ∧ μ.Regular ∧ μ.support ⊆ brokenSet hlam h ∧
    ∀ ψ ∈ testSubmodule hlam,
      firstVariation ε W_star hlam h ψ = ∫ y in brokenSet hlam h, invDefStrain hlam ψ y ∂μ

theorem isMeasureEquilibrium_def (ε : ℝ) (W_star : ℝ → ℝ) (hlam : 0 < lam)
    (h : BarH2 lam) (μ : Measure ℝ) :
    IsMeasureEquilibrium ε W_star hlam h μ ↔
      h ∈ admissibleSet hlam ∧ IsFiniteMeasure μ ∧ μ.Regular ∧ μ.support ⊆ brokenSet hlam h ∧
        ∀ ψ ∈ testSubmodule hlam, firstVariation ε W_star hlam h ψ =
          ∫ y in brokenSet hlam h, invDefStrain hlam ψ y ∂μ := by rfl

/-- Every solution `(h, μ)` of `IsMeasureEquilibrium` satisfies `IsEquilibrium`. -/
theorem IsMeasureEquilibrium.isEquilibrium {ε : ℝ} {W_star : ℝ → ℝ} {hlam : 0 < lam}
    {h : BarH2 lam} {μ : Measure ℝ} (hm : IsMeasureEquilibrium ε W_star hlam h μ) :
    IsEquilibrium ε W_star hlam h := by
  refine ⟨hm.1, fun g hg ↦ ?_⟩
  rw [hm.2.2.2.2 _ (sub_mem_testSubmodule_of_mem_admissibleSet hlam hg hm.1)]
  refine setIntegral_nonneg (measurableSet_brokenSet hlam h) fun y hy ↦ ?_
  rw [invDefStrain_sub, hy.2, sub_zero]; exact hg.2.2 y hy.1

/-- Criterion 1 admissible variations `V_h^1` (`\eqref{vh1}`): test functions `η` with `η' ≥ 0`
on `brokenSet hlam h`. -/
def admissibleVariationsOne (hlam : 0 < lam) (h : BarH2 lam) : Set (BarH2 lam) :=
  {η | η ∈ testSubmodule hlam ∧ ∀ y ∈ brokenSet hlam h, 0 ≤ invDefStrain hlam η y}

/-- Membership characterization for `admissibleVariationsOne` (`\eqref{vh1}`). -/
@[grind =]
theorem mem_admissibleVariationsOne_iff (hlam : 0 < lam) (h η : BarH2 lam) :
    η ∈ admissibleVariationsOne hlam h ↔
      η ∈ testSubmodule hlam ∧ ∀ y ∈ brokenSet hlam h, 0 ≤ invDefStrain hlam η y := by rfl

/-- Space of admissible variations `V_h`: test functions `η` with `η' ≥ 0` on `brokenSet hlam h`
and `η(y_c) = 0` at every crack face `y_c ∈ crackFaces hlam h`. -/
def admissibleVariations (hlam : 0 < lam) (h : BarH2 lam) : Set (BarH2 lam) :=
  {η | η ∈ testSubmodule hlam ∧ (∀ y ∈ brokenSet hlam h, 0 ≤ invDefStrain hlam η y) ∧
    ∀ y_c ∈ crackFaces hlam h, invDefVal hlam η y_c = 0}

theorem admissibleVariations_def (hlam : 0 < lam) (h : BarH2 lam) :
    admissibleVariations hlam h = {η | η ∈ testSubmodule hlam ∧
      (∀ y ∈ brokenSet hlam h, 0 ≤ invDefStrain hlam η y) ∧
      ∀ y_c ∈ crackFaces hlam h, invDefVal hlam η y_c = 0} := by rfl

@[grind =]
theorem mem_admissibleVariations_iff (hlam : 0 < lam) (h η : BarH2 lam) :
    η ∈ admissibleVariations hlam h ↔ η ∈ testSubmodule hlam ∧
      (∀ y ∈ brokenSet hlam h, 0 ≤ invDefStrain hlam η y) ∧
      ∀ y_c ∈ crackFaces hlam h, invDefVal hlam η y_c = 0 := by rfl

/-- Every irreversibility-constrained variation belongs to `admissibleVariationsOne`. -/
theorem admissibleVariations_subset_admissibleVariationsOne (hlam : 0 < lam) (h : BarH2 lam) :
    admissibleVariations hlam h ⊆ admissibleVariationsOne hlam h :=
  fun _ hη ↦ ⟨hη.1, hη.2.1⟩

/-- Space of reduced stability variations `S_h`: variations `η ∈ V_h` with `η' = 0` and `η = 0` on
`brokenSet hlam h`. -/
def reducedVariations (hlam : 0 < lam) (h : BarH2 lam) : Set (BarH2 lam) :=
  {η ∈ admissibleVariations hlam h |
    (∀ y ∈ brokenSet hlam h, invDefStrain hlam η y = 0) ∧
    ∀ y ∈ brokenSet hlam h, invDefVal hlam η y = 0}

theorem reducedVariations_def (hlam : 0 < lam) (h : BarH2 lam) :
    reducedVariations hlam h = {η ∈ admissibleVariations hlam h |
      (∀ y ∈ brokenSet hlam h, invDefStrain hlam η y = 0) ∧
      ∀ y ∈ brokenSet hlam h, invDefVal hlam η y = 0} := by rfl

@[grind =]
theorem mem_reducedVariations_iff (hlam : 0 < lam) (h η : BarH2 lam) :
    η ∈ reducedVariations hlam h ↔ η ∈ admissibleVariations hlam h ∧
      (∀ y ∈ brokenSet hlam h, invDefStrain hlam η y = 0) ∧
      ∀ y ∈ brokenSet hlam h, invDefVal hlam η y = 0 := by rfl

/-- Every reduced stability variation belongs to `admissibleVariationsOne`. -/
theorem reducedVariations_subset_admissibleVariationsOne (hlam : 0 < lam) (h : BarH2 lam) :
    reducedVariations hlam h ⊆ admissibleVariationsOne hlam h :=
  fun _ hη ↦ admissibleVariations_subset_admissibleVariationsOne hlam h hη.1

private lemma right_endpoint_broken_component (hlam : 0 < lam) (h : BarH2 lam)
    {y₀ : ℝ} (hy₀ : y₀ ∈ brokenSet hlam h) :
    ∃ b ∈ Icc y₀ lam, Icc y₀ b ⊆ brokenSet hlam h ∧
      (∀ r ∈ Icc y₀ lam, Icc y₀ r ⊆ brokenSet hlam h → r ≤ b) ∧
      (b = lam ∨ b ∈ crackFaces hlam h) := by
  let R : Set ℝ := {b ∈ Icc y₀ lam | Icc y₀ b ⊆ brokenSet hlam h}
  have hy₀R : y₀ ∈ R := ⟨⟨le_rfl, hy₀.1.2⟩, by simp [Icc_self, hy₀]⟩
  have hbdd : BddAbove R := ⟨lam, fun _ hb ↦ hb.1.2⟩
  let bStar := sSup R
  have hb_ge : y₀ ≤ bStar := le_csSup hbdd hy₀R
  have hb_le : bStar ≤ lam := csSup_le ⟨y₀, hy₀R⟩ fun _ hb ↦ hb.1.2
  have hIco : Ico y₀ bStar ⊆ brokenSet hlam h := fun z hz ↦
    let ⟨_, hbR, hzb⟩ := (lt_csSup_iff hbdd ⟨y₀, hy₀R⟩).1 hz.2; hbR.2 ⟨hz.1, hzb.le⟩
  have hIcc : Icc y₀ bStar ⊆ brokenSet hlam h := by
    rcases eq_or_lt_of_le hb_ge with heq | hlt
    · rw [← heq, Icc_self]; exact singleton_subset_iff.2 hy₀
    · rw [← closure_Ico hlt.ne]
      exact (closure_mono hIco).trans (isClosed_brokenSet hlam h).closure_eq.subset
  refine ⟨bStar, ⟨hb_ge, hb_le⟩, hIcc, fun r hr1 hr2 ↦ le_csSup hbdd ⟨hr1, hr2⟩, ?_⟩
  rcases eq_or_lt_of_le hb_le with hblam | hlt
  · exact Or.inl hblam
  · refine Or.inr ⟨(hIcc ⟨hb_ge, le_rfl⟩).1, (hIcc ⟨hb_ge, le_rfl⟩).2, fun ⟨α, hα, hall⟩ ↦ ?_⟩
    have hb₁_gt : bStar < min lam (bStar + α) := lt_min hlt (by linarith)
    refine hb₁_gt.not_ge (le_csSup hbdd ⟨⟨hb_ge.trans hb₁_gt.le, min_le_left _ _⟩, fun y hy ↦ ?_⟩)
    rcases le_or_gt y bStar with hyle | hygt
    · exact hIcc ⟨hy.1, hyle⟩
    · have hyIcc : y ∈ Icc 0 lam := ⟨hy₀.1.1.trans hy.1, hy.2.trans (min_le_left _ _)⟩
      exact ⟨hyIcc, hall y ⟨⟨by linarith, hy.2.trans (min_le_right _ _)⟩, hyIcc⟩⟩

private lemma left_endpoint_broken_component (hlam : 0 < lam) (h : BarH2 lam)
    {y₀ : ℝ} (hy₀ : y₀ ∈ brokenSet hlam h) :
    ∃ a ∈ Icc 0 y₀, Icc a y₀ ⊆ brokenSet hlam h ∧
      (∀ l ∈ Icc 0 y₀, Icc l y₀ ⊆ brokenSet hlam h → a ≤ l) ∧
      (a = 0 ∨ a ∈ crackFaces hlam h) := by
  let L : Set ℝ := {a ∈ Icc 0 y₀ | Icc a y₀ ⊆ brokenSet hlam h}
  have hy₀L : y₀ ∈ L := ⟨⟨hy₀.1.1, le_rfl⟩, by simp [Icc_self, hy₀]⟩
  have hbdd : BddBelow L := ⟨0, fun _ ha ↦ ha.1.1⟩
  let aStar := sInf L
  have ha_le : aStar ≤ y₀ := csInf_le hbdd hy₀L
  have ha_ge : 0 ≤ aStar := le_csInf ⟨y₀, hy₀L⟩ fun _ ha ↦ ha.1.1
  have hIoc : Ioc aStar y₀ ⊆ brokenSet hlam h := fun z hz ↦
    let ⟨_, haL, haz⟩ := (csInf_lt_iff hbdd ⟨y₀, hy₀L⟩).1 hz.1; haL.2 ⟨haz.le, hz.2⟩
  have hIcc : Icc aStar y₀ ⊆ brokenSet hlam h := by
    rcases eq_or_lt_of_le ha_le with heq | hlt
    · rw [heq, Icc_self]; exact singleton_subset_iff.2 hy₀
    · rw [← closure_Ioc hlt.ne]
      exact (closure_mono hIoc).trans (isClosed_brokenSet hlam h).closure_eq.subset
  refine ⟨aStar, ⟨ha_ge, ha_le⟩, hIcc, fun l hl1 hl2 ↦ csInf_le hbdd ⟨hl1, hl2⟩, ?_⟩
  rcases eq_or_lt_of_le ha_ge with heq | hgt
  · exact Or.inl heq.symm
  · refine Or.inr ⟨(hIcc ⟨le_rfl, ha_le⟩).1, (hIcc ⟨le_rfl, ha_le⟩).2, fun ⟨α, hα, hall⟩ ↦ ?_⟩
    have ha₁_lt : max 0 (aStar - α) < aStar := max_lt hgt (by linarith)
    refine ha₁_lt.not_ge (csInf_le hbdd ⟨⟨le_max_left _ _, ha₁_lt.le.trans ha_le⟩, fun y hy ↦ ?_⟩)
    rcases lt_or_ge y aStar with hylt | hyge
    · have hyIcc : y ∈ Icc 0 lam := ⟨(le_max_left _ _).trans hy.1, hy.2.trans hy₀.1.2⟩
      exact ⟨hyIcc, hall y ⟨⟨(le_max_right _ _).trans hy.1, by linarith⟩, hyIcc⟩⟩
    · exact hIcc ⟨hyge, hy.2⟩

/-- **Condition (A) implies Condition (B)**: any `η ∈ admissibleVariations hlam h` with `η' = 0` on
`brokenSet hlam h` vanishes everywhere on `brokenSet hlam h`. -/
theorem mem_reducedVariations_of_strain_zero (hlam : 0 < lam) (h : BarH2 lam) {η : BarH2 lam}
    (hη : η ∈ admissibleVariations hlam h)
    (hη' : ∀ y ∈ brokenSet hlam h, invDefStrain hlam η y = 0) :
    η ∈ reducedVariations hlam h := by
  refine ⟨hη, hη', fun y₀ hy₀ ↦ ?_⟩
  obtain ⟨b, hbIcc, hsub, _, hbend⟩ := right_endpoint_broken_component hlam h hy₀
  have hηb : invDefVal hlam η b = 0 :=
    hbend.elim (fun hblam ↦ hblam ▸ ((mem_testSubmodule_iff hlam η).1 hη.1).2) (hη.2.2 b)
  have hftc := integral_invDefStrain_eq_sub hlam η hy₀.1 ⟨hy₀.1.1.trans hbIcc.1, hbIcc.2⟩
  have hint0 : ∫ y in y₀..b, invDefStrain hlam η y = 0 := by
    rw [intervalIntegral.integral_congr fun y hy ↦ hη' y (hsub (uIcc_of_le hbIcc.1 ▸ hy)),
      intervalIntegral.integral_zero]
  linarith

/-- Under `HasNondegenerateCracks`, every admissible variation already belongs to the reduced
space: `admissibleVariations hlam h = reducedVariations hlam h`. -/
theorem admissibleVariations_eq_reducedVariations (hlam : 0 < lam) {h : BarH2 lam}
    (hnd : HasNondegenerateCracks hlam h) :
    admissibleVariations hlam h = reducedVariations hlam h := by
  refine Subset.antisymm (fun η hη ↦ ?_) fun _ hη ↦ hη.1
  refine mem_reducedVariations_of_strain_zero hlam h hη fun y₀ hy₀ ↦ ?_
  obtain ⟨a, haIcc, haSub, haMin, haEnd⟩ := left_endpoint_broken_component hlam h hy₀
  obtain ⟨b, hbIcc, hbSub, hbMax, hbEnd⟩ := right_endpoint_broken_component hlam h hy₀
  have habSub : Icc a b ⊆ brokenSet hlam h := fun y hy ↦
    (le_or_gt y y₀).elim (fun hle ↦ haSub ⟨hy.1, hle⟩) fun hgt ↦ hbSub ⟨hgt.le, hy.2⟩
  have hab_lt : a < b := by
    by_contra hnotlt
    have hab_eq : a = b := le_antisymm (haIcc.2.trans hbIcc.1) (not_lt.mp hnotlt)
    have hay₀ : a = y₀ := le_antisymm haIcc.2 (hab_eq ▸ hbIcc.1)
    have hby₀ : b = y₀ := hab_eq.symm.trans hay₀
    rcases haEnd with ha0 | haFace
    · rcases hbEnd with hblam | hbFace
      · linarith [hby₀, hay₀, ha0, hblam, hlam]
      · exact lt_irrefl 0 (crackFaces_subset_Ioo hlam hnd
          (Set.mem_of_eq_of_mem (ha0.symm.trans (hay₀.trans hby₀.symm)) hbFace)).1
    · rcases hbEnd with hblam | _
      · exact lt_irrefl lam (crackFaces_subset_Ioo hlam hnd
          (Set.mem_of_eq_of_mem (hblam.symm.trans (hby₀.trans hay₀.symm)) haFace)).2
      · obtain ⟨α, hα, hαIcc, hor⟩ := hnd y₀ (Set.mem_of_eq_of_mem hay₀.symm haFace)
        rcases hor with ⟨hBR, _⟩ | ⟨hBL, _⟩
        · linarith [hby₀, hbMax (y₀ + α / 2) ⟨by linarith, (hαIcc ⟨by linarith, by linarith⟩).2⟩
            fun z hz ↦ hBR ⟨hz.1, by linarith [hz.2]⟩]
        · linarith [hay₀, haMin (y₀ - α / 2) ⟨(hαIcc ⟨by linarith, by linarith⟩).1, by linarith⟩
            fun z hz ↦ hBL ⟨by linarith [hz.1], hz.2⟩]
  have hηa : invDefVal hlam η a = 0 :=
    haEnd.elim (fun ha0 ↦ ha0 ▸ ((mem_testSubmodule_iff hlam η).1 hη.1).1) (hη.2.2 a)
  have hηb : invDefVal hlam η b = 0 :=
    hbEnd.elim (fun hblam ↦ hblam ▸ ((mem_testSubmodule_iff hlam η).1 hη.1).2) (hη.2.2 b)
  have hftc := integral_invDefStrain_eq_sub hlam η ⟨haIcc.1, haIcc.2.trans hy₀.1.2⟩
    ⟨hy₀.1.1.trans hbIcc.1, hbIcc.2⟩
  rw [hηb, hηa, sub_self] at hftc
  by_contra hne
  have hpos : 0 < invDefStrain hlam η y₀ := lt_of_le_of_ne (hη.2.1 y₀ hy₀) (Ne.symm hne)
  linarith [intervalIntegral.integral_pos hab_lt (continuous_invDefStrain hlam η).continuousOn
    (fun y hy ↦ hη.2.1 y (habSub (Ioc_subset_Icc_self hy))) ⟨y₀, ⟨haIcc.2, hbIcc.1⟩, hpos⟩]

/-- Second variation `δ²E*_ε[lam, h; η, η] = ∫_0^lam (ε^2 (η''(y))^2 + M*(h'(y)) (η'(y))^2) dy`. -/
def secondVariation (ε : ℝ) (W_star : ℝ → ℝ) (hlam : 0 < lam) (h η : BarH2 lam) : ℝ :=
  ∫ y in (0 : ℝ)..lam,
    (ε ^ 2 * (invDefCurv η y) ^ 2 + invModulus W_star (invDefStrain hlam h y) *
      (invDefStrain hlam η y) ^ 2)

theorem secondVariation_def (ε : ℝ) (W_star : ℝ → ℝ) (hlam : 0 < lam) (h η : BarH2 lam) :
    secondVariation ε W_star hlam h η =
      ∫ y in (0 : ℝ)..lam,
        (ε ^ 2 * (invDefCurv η y) ^ 2 + invModulus W_star (invDefStrain hlam h y) *
          (invDefStrain hlam η y) ^ 2) := by rfl

theorem secondVariation_smul_right (ε : ℝ) (W_star : ℝ → ℝ) (hlam : 0 < lam) (c : ℝ)
    (h η : BarH2 lam) :
    secondVariation ε W_star hlam h (c • η) = c ^ 2 * secondVariation ε W_star hlam h η := by
  rw [secondVariation_def, secondVariation_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 (invDefCurv_smul_ae c η),
    Measure.ae_ne volume lam] with y hy hne hyIoc
  rw [uIoc_of_le hlam.le] at hyIoc
  rw [hy ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hne⟩, invDefStrain_smul]; ring

/-- **Irreversibility-constrained local stability**: `h ∈ admissibleSet hlam` minimizes `invEnergy`
on `U ∩ admissibleSet hlam` (for an open convex neighborhood `U` of `h` in `BarH2 lam`) among all
competitors `g` satisfying the irreversibility constraint `crackSet hlam h ⊆ crackSet hlam g`. -/
def IsLocallyStable (ε : ℝ) (W_star : ℝ → ℝ) (hlam : 0 < lam) (h : BarH2 lam) : Prop :=
  h ∈ admissibleSet hlam ∧ ∃ U : Set (BarH2 lam), IsOpen U ∧ Convex ℝ U ∧ h ∈ U ∧
    ∀ g ∈ U ∩ admissibleSet hlam, crackSet hlam h ⊆ crackSet hlam g →
      invEnergy ε W_star hlam h ≤ invEnergy ε W_star hlam g

theorem isLocallyStable_def (ε : ℝ) (W_star : ℝ → ℝ) (hlam : 0 < lam) (h : BarH2 lam) :
    IsLocallyStable ε W_star hlam h ↔
      h ∈ admissibleSet hlam ∧ ∃ U : Set (BarH2 lam), IsOpen U ∧ Convex ℝ U ∧ h ∈ U ∧
        ∀ g ∈ U ∩ admissibleSet hlam, crackSet hlam h ⊆ crackSet hlam g →
          invEnergy ε W_star hlam h ≤ invEnergy ε W_star hlam g := by rfl

/-- **Unrestricted local minimality** on `admissibleSet hlam` without the irreversibility
constraint `crackSet hlam h ⊆ crackSet hlam g`. -/
def IsUnrestrictedLocalMin (ε : ℝ) (W_star : ℝ → ℝ) (hlam : 0 < lam) (h : BarH2 lam) : Prop :=
  h ∈ admissibleSet hlam ∧ ∃ U : Set (BarH2 lam), IsOpen U ∧ Convex ℝ U ∧ h ∈ U ∧
    ∀ g ∈ U ∩ admissibleSet hlam, invEnergy ε W_star hlam h ≤ invEnergy ε W_star hlam g

theorem isUnrestrictedLocalMin_def (ε : ℝ) (W_star : ℝ → ℝ) (hlam : 0 < lam) (h : BarH2 lam) :
    IsUnrestrictedLocalMin ε W_star hlam h ↔
      h ∈ admissibleSet hlam ∧ ∃ U : Set (BarH2 lam), IsOpen U ∧ Convex ℝ U ∧ h ∈ U ∧
        ∀ g ∈ U ∩ admissibleSet hlam, invEnergy ε W_star hlam h ≤ invEnergy ε W_star hlam g := by
  rfl

/-- Every unrestricted local minimizer on `admissibleSet hlam` is locally stable under
irreversibility. -/
theorem IsUnrestrictedLocalMin.isLocallyStable {ε : ℝ} {W_star : ℝ → ℝ} {hlam : 0 < lam}
    {h : BarH2 lam} (hm : IsUnrestrictedLocalMin ε W_star hlam h) :
    IsLocallyStable ε W_star hlam h := by
  obtain ⟨hh, U, hUo, hUc, hhU, hmin⟩ := hm
  exact ⟨hh, U, hUo, hUc, hhU, fun g hg _ ↦ hmin g hg⟩

end FractureAndStability

end Papers.arxiv_2512_04479

end
