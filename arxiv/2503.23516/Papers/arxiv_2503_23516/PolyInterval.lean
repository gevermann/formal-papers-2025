module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natasha S. Sharma, Giordano Tierra,
   "Unconditionally Energy Stable Second-Order Numerical Scheme for a Microemulsion Model",
   arXiv:2503.23516v1, https://arxiv.org/abs/2503.23516v1, DOI: https://doi.org/10.1137/24m168060x.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralSteklovRegularity.SobolevScale
public import PaperLib.Analysis.Sobolev.PoincareQuotient.Domains
public import Papers.arxiv_2503_23516.FullyDiscreteScheme
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Polynomial Sobolev Subspaces and Weak Calculus on `(0, 1)`

Reuses canonical `TauCeti.unitIntervalOpens = (0, 1) ⊆ ℝ` (from
`PaperLib.Analysis.PolyhedralSteklovRegularity.SobolevScale`) and constructs the polynomial
embedding `w1pOfPoly` (and its linear map `w1pOfPolyL`) into `W^{1,2}((0, 1))`, the full
polynomial Sobolev subspace `polySubmodule`, the finite-dimensional degree-`≤ k` Lagrange
finite-element subspaces `polyLeSubmodule k` (`\mathbb{P}_k` in the paper), and exact
integration-by-parts and testing identities on `(0, 1)` under standard Lean axioms.

## Main declarations

All public declarations below live in `namespace Papers.«arxiv-2503.23516»`:
- **Interval domain `(0, 1)` helpers on `TauCeti.unitIntervalOpens`**:
  `unitIntervalOpens_real_vol`, `unitIntervalOpens_convex`, `unitIntervalOpens_nonempty`,
  `unitIntervalOpens_measure_ne_zero`.
- **Polynomial Sobolev classes & linear map**: `w1pOfPoly`, `w1pOfPoly_spec`,
  `value_w1pOfPoly_ae`, `gradient_w1pOfPoly_ae`, `w1pOfPoly_eq_iff`, `w1pOfPoly_const`,
  `w1pOfPoly_zero`, `w1pOfPoly_add`, `w1pOfPoly_neg`, `w1pOfPoly_sub`, `w1pOfPoly_smul`,
  `w1pOfPolyL`, `w1pOfPolyL_def`, `w1pOfPolyL_apply`.
- **Full polynomial Sobolev subspace**: `polySubmodule`, `polySubmodule_def`,
  `mem_polySubmodule_iff`, `w1pOfPoly_mem_polySubmodule`, `const_mem_polySubmodule`,
  `polySubmodule_memLp_top`, `polySubmodule_mem_and_notMem_witness`,
  `exists_poly_repr_of_mem_polySubmodule`.
- **Degree-`≤ k` finite-element subspaces**: `polyLeSubmodule`, `polyLeSubmodule_def`,
  `mem_polyLeSubmodule_iff`, `w1pOfPoly_mem_polyLeSubmodule`, `const_mem_polyLeSubmodule`,
  `polyLeSubmodule_mono`, `polyLeSubmodule_le_polySubmodule`, `polyLeSubmodule_memLp_top`,
  `instFiniteDimensionalPolyLeSubmodule`, `polyLeSubmodule_one_nonconst_witness`.
- **Polynomial integration and weak PDE identities on `(0, 1)`**:
  `integral_unitInterval_eq_intervalIntegral`, `l2Inner_w1pOfPoly`, `l2GradInner_w1pOfPoly`,
  `meanL_w1pOfPoly`, `integral_poly_add`, `integral_poly_sub`, `integral_poly_C_mul`,
  `poly_integration_by_parts_general`, `poly_eq_zero_of_integral_mul_X_sub_sq_eq_zero`,
  `poly_eq3_forces_sigma`, `poly_eq1_forces_phi_diff`, `intervalIntegral_poly_sub_half`,
  `unitInterval_integral_poly6`.

## Source correspondence

`ME_GTCNSS.tex` (`arXiv:2503.23516`):
- **Section 3.3, Remark 3.11 on `\mathbb{P}_k` discrete spaces (lines 1090--1098)**:
  `polyLeSubmodule`, `const_mem_polyLeSubmodule`, `polyLeSubmodule_memLp_top`,
  `instFiniteDimensionalPolyLeSubmodule`, and `polyLeSubmodule_one_nonconst_witness` realize the
  conforming spaces `\mathbb{P}_k ⊆ H¹((0, 1))` containing constants, with `L^∞` closure and
  finite dimension for every `k : ℕ`.
- **Section 3.2–3.3 polynomial test calculus**: `polySubmodule`, `l2Inner_w1pOfPoly`,
  `l2GradInner_w1pOfPoly`, `meanL_w1pOfPoly`, `poly_integration_by_parts_general`,
  `poly_eq3_forces_sigma`, `poly_eq1_forces_phi_diff`, and `unitInterval_integral_poly6`.

## Formalization notes

None for the polynomial Sobolev framework on `(0, 1)`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Sobolev.PoincareQuotient TauCeti TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2503_23516

local instance instIsFiniteMeasureUnitIntervalPolyInterval :
    IsFiniteMeasure (volume.restrict (unitIntervalOpens : Set ℝ)) :=
  unitIntervalOpens_coe.symm ▸ Real.isFiniteMeasure_restrict_Ioo 0 1

/-! ### Geometric and measure properties of `TauCeti.unitIntervalOpens = (0, 1) ⊆ ℝ` -/

section IntervalDomain

/-- Real Lebesgue volume of `unitIntervalOpens` equals `1`. -/
theorem unitIntervalOpens_real_vol :
    volume.real (unitIntervalOpens : Set ℝ) = 1 := by
  rw [unitIntervalOpens_coe, measureReal_def, Real.volume_Ioo]
  norm_num

/-- Convexity of `unitIntervalOpens = (0, 1)`. -/
theorem unitIntervalOpens_convex : Convex ℝ (unitIntervalOpens : Set ℝ) := by
  rw [unitIntervalOpens_coe]
  exact convex_Ioo 0 1

/-- Nonemptiness of `unitIntervalOpens = (0, 1)`. -/
theorem unitIntervalOpens_nonempty : (unitIntervalOpens : Set ℝ).Nonempty :=
  ⟨1 / 2, by rw [unitIntervalOpens_coe]; norm_num⟩

/-- Positivity (non-vanishing) of Lebesgue measure on `unitIntervalOpens = (0, 1)`. -/
theorem unitIntervalOpens_measure_ne_zero :
    volume (unitIntervalOpens : Set ℝ) ≠ 0 :=
  (unitIntervalOpens.isOpen.measure_pos volume unitIntervalOpens_nonempty).ne'

end IntervalDomain

/-! ### Polynomial Sobolev classes on `(0, 1)` -/

section PolySobolevMap

private lemma contDiff_poly_eval (p : Polynomial ℝ) :
    ContDiff ℝ 1 (fun x : ℝ ↦ p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
  | monomial n a =>
    simpa only [Polynomial.eval_monomial] using
      (by fun_prop : ContDiff ℝ 1 (fun x : ℝ ↦ a * x ^ n))

private lemma exists_w1p_poly (p : Polynomial ℝ) :
    ∃ u : W1p volume unitIntervalOpens 2,
      W1p.value u =ᵐ[volume.restrict (unitIntervalOpens : Set ℝ)] (fun x ↦ p.eval x) ∧
      W1p.gradient u =ᵐ[volume.restrict (unitIntervalOpens : Set ℝ)]
        (fun x ↦ p.derivative.eval x) := by
  obtain ⟨u, huv, hug⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := unitIntervalOpens) (p := 2) isOpen_univ
    (contDiff_poly_eval p).contDiffOn isCompact_Icc
    (by rw [unitIntervalOpens_coe]; exact Ioo_subset_Icc_self) (subset_univ _)
  have hgrad (x : ℝ) : ∇ (fun y : ℝ ↦ p.eval y) x = p.derivative.eval x :=
    (p.hasDerivAt x).hasGradientAt.gradient
  refine ⟨u, huv, hug.trans (Filter.Eventually.of_forall fun x ↦ hgrad x)⟩

/-- Canonical Sobolev class in `W^{1,2}((0, 1))` represented by a real polynomial `p`. -/
def w1pOfPoly (p : Polynomial ℝ) : W1p volume unitIntervalOpens 2 :=
  (by
    have hcd : ContDiff ℝ 1 (fun x : ℝ ↦ p.eval x) := by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
      | monomial n a =>
        simpa only [Polynomial.eval_monomial] using
          (by fun_prop : ContDiff ℝ 1 (fun x : ℝ ↦ a * x ^ n))
    obtain ⟨u, huv, hug⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := unitIntervalOpens) (p := 2) isOpen_univ
      hcd.contDiffOn isCompact_Icc
      (by rw [unitIntervalOpens_coe]; exact Ioo_subset_Icc_self) (subset_univ _)
    exact ⟨u, huv, hug.trans (Filter.Eventually.of_forall fun x ↦
      (p.hasDerivAt x).hasGradientAt.gradient)⟩ :
    ∃ u : W1p volume unitIntervalOpens 2,
      W1p.value u =ᵐ[volume.restrict (unitIntervalOpens : Set ℝ)] (fun x ↦ p.eval x) ∧
      W1p.gradient u =ᵐ[volume.restrict (unitIntervalOpens : Set ℝ)]
        (fun x ↦ p.derivative.eval x)).choose

/-- Value and weak-gradient specification for `w1pOfPoly`. -/
theorem w1pOfPoly_spec (p : Polynomial ℝ) :
    W1p.value (w1pOfPoly p) =ᵐ[volume.restrict (unitIntervalOpens : Set ℝ)]
        (fun x ↦ p.eval x) ∧
      W1p.gradient (w1pOfPoly p) =ᵐ[volume.restrict (unitIntervalOpens : Set ℝ)]
        (fun x ↦ p.derivative.eval x) :=
  (exists_w1p_poly p).choose_spec

/-- Almost-everywhere value formula for `w1pOfPoly`. -/
theorem value_w1pOfPoly_ae (p : Polynomial ℝ) :
    W1p.value (w1pOfPoly p) =ᵐ[volume.restrict (unitIntervalOpens : Set ℝ)]
      fun x ↦ p.eval x :=
  (w1pOfPoly_spec p).1

/-- Almost-everywhere weak-gradient formula for `w1pOfPoly`. -/
theorem gradient_w1pOfPoly_ae (p : Polynomial ℝ) :
    W1p.gradient (w1pOfPoly p) =ᵐ[volume.restrict (unitIntervalOpens : Set ℝ)]
      fun x ↦ p.derivative.eval x :=
  (w1pOfPoly_spec p).2

/-- Uniqueness characterization of `w1pOfPoly p` via its almost-everywhere value. -/
theorem w1pOfPoly_eq_iff (p : Polynomial ℝ) (u : W1p volume unitIntervalOpens 2) :
    w1pOfPoly p = u ↔
      W1p.value u =ᵐ[volume.restrict (unitIntervalOpens : Set ℝ)] fun x ↦ p.eval x := by
  refine ⟨fun h ↦ h ▸ value_w1pOfPoly_ae p, fun h ↦ ?_⟩
  exact W1p.ext_value (Lp.ext ((value_w1pOfPoly_ae p).trans h.symm))

/-- Constant polynomials map to `W1p.const` under `w1pOfPoly`. -/
@[simp, grind =]
theorem w1pOfPoly_const (c : ℝ) : w1pOfPoly (Polynomial.C c) = W1p.const c := by
  rw [w1pOfPoly_eq_iff, W1p.value_const]
  filter_upwards [Lp.coeFn_const 2 (volume.restrict (unitIntervalOpens : Set ℝ)) c] with x hx
  rw [hx, Function.const_apply, Polynomial.eval_C]

/-- The zero polynomial maps to `0` under `w1pOfPoly`. -/
@[simp]
theorem w1pOfPoly_zero : w1pOfPoly (0 : Polynomial ℝ) = 0 := by
  rw [← Polynomial.C_0, w1pOfPoly_const, const_zero]

/-- Additivity of `w1pOfPoly`. -/
@[simp, grind =]
theorem w1pOfPoly_add (p q : Polynomial ℝ) :
    w1pOfPoly (p + q) = w1pOfPoly p + w1pOfPoly q := by
  rw [w1pOfPoly_eq_iff]
  filter_upwards [W1p.value_add_ae (w1pOfPoly p) (w1pOfPoly q),
    value_w1pOfPoly_ae p, value_w1pOfPoly_ae q] with x ha hp hq
  rw [ha, Pi.add_apply, hp, hq, Polynomial.eval_add]

/-- Scalar homogeneity of `w1pOfPoly`. -/
@[simp, grind =]
theorem w1pOfPoly_smul (c : ℝ) (p : Polynomial ℝ) :
    w1pOfPoly (c • p) = c • w1pOfPoly p := by
  rw [w1pOfPoly_eq_iff]
  filter_upwards [W1p.value_smul_ae c (w1pOfPoly p), value_w1pOfPoly_ae p] with x hs hp
  rw [hs, Pi.smul_apply, smul_eq_mul, hp, Polynomial.eval_smul, smul_eq_mul]

/-- Bundled `ℝ`-linear map `p ↦ w1pOfPoly p` from `Polynomial ℝ` into `W^{1,2}((0, 1))`. -/
def w1pOfPolyL : Polynomial ℝ →ₗ[ℝ] W1p volume unitIntervalOpens 2 where
  toFun := w1pOfPoly
  map_add' := w1pOfPoly_add
  map_smul' c p := by simpa only [RingHom.id_apply] using w1pOfPoly_smul c p

/-- Definitional unfolding of `w1pOfPolyL`. -/
theorem w1pOfPolyL_def :
    (w1pOfPolyL : Polynomial ℝ → W1p volume unitIntervalOpens 2) = w1pOfPoly :=
  rfl

/-- Evaluation formula for the bundled linear map `w1pOfPolyL`. -/
@[simp, grind =]
theorem w1pOfPolyL_apply (p : Polynomial ℝ) : w1pOfPolyL p = w1pOfPoly p :=
  rfl

/-- Negation compatibility of `w1pOfPoly`. -/
@[simp, grind =]
theorem w1pOfPoly_neg (p : Polynomial ℝ) : w1pOfPoly (-p) = -w1pOfPoly p :=
  map_neg w1pOfPolyL p

/-- Subtractivity of `w1pOfPoly`. -/
@[simp, grind =]
theorem w1pOfPoly_sub (p q : Polynomial ℝ) :
    w1pOfPoly (p - q) = w1pOfPoly p - w1pOfPoly q :=
  map_sub w1pOfPolyL p q

end PolySobolevMap

/-! ### Polynomial Sobolev subspaces `polySubmodule` and `polyLeSubmodule k` -/

section PolySubmodules

/-- Submodule of `W^{1,2}((0, 1))` consisting of polynomial Sobolev classes. -/
def polySubmodule : Submodule ℝ (W1p volume unitIntervalOpens 2) where
  carrier := {u | ∃ p : Polynomial ℝ,
    W1p.value u =ᵐ[volume.restrict (unitIntervalOpens : Set ℝ)] fun x ↦ p.eval x}
  zero_mem' := ⟨0, by
    rw [← W1p.valueL_apply, map_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (unitIntervalOpens : Set ℝ))] with x hx
    rw [hx, Pi.zero_apply, Polynomial.eval_zero]⟩
  add_mem' := by
    rintro u v ⟨p, hp⟩ ⟨q, hq⟩
    refine ⟨p + q, ?_⟩
    filter_upwards [W1p.value_add_ae u v, hp, hq] with x ha hp' hq'
    rw [ha, Pi.add_apply, hp', hq', Polynomial.eval_add]
  smul_mem' := by
    rintro c u ⟨p, hp⟩
    refine ⟨c • p, ?_⟩
    filter_upwards [W1p.value_smul_ae c u, hp] with x hs hp'
    rw [hs, Pi.smul_apply, smul_eq_mul, hp', Polynomial.eval_smul, smul_eq_mul]

/-- Definitional carrier characterization of `polySubmodule`. -/
theorem polySubmodule_def :
    (polySubmodule : Set (W1p volume unitIntervalOpens 2)) =
      {u | ∃ p : Polynomial ℝ,
        W1p.value u =ᵐ[volume.restrict (unitIntervalOpens : Set ℝ)] fun x ↦ p.eval x} :=
  rfl

/-- Membership characterization for `polySubmodule`. -/
@[simp, grind =]
theorem mem_polySubmodule_iff (u : W1p volume unitIntervalOpens 2) :
    u ∈ polySubmodule ↔ ∃ p : Polynomial ℝ,
      W1p.value u =ᵐ[volume.restrict (unitIntervalOpens : Set ℝ)] fun x ↦ p.eval x :=
  Iff.rfl

/-- Every polynomial class `w1pOfPoly p` lies in `polySubmodule`. -/
theorem w1pOfPoly_mem_polySubmodule (p : Polynomial ℝ) : w1pOfPoly p ∈ polySubmodule :=
  ⟨p, value_w1pOfPoly_ae p⟩

/-- Every constant Sobolev function lies in `polySubmodule`. -/
theorem const_mem_polySubmodule (c : ℝ) :
    (W1p.const c : W1p volume unitIntervalOpens 2) ∈ polySubmodule := by
  rw [← w1pOfPoly_const c]
  exact w1pOfPoly_mem_polySubmodule _

/-- Every element of `polySubmodule` is essentially bounded (`L^∞((0, 1))`). -/
theorem polySubmodule_memLp_top (u : W1p volume unitIntervalOpens 2) (hu : u ∈ polySubmodule) :
    MemLp (W1p.value u) ∞ (volume.restrict (unitIntervalOpens : Set ℝ)) := by
  obtain ⟨p, hp⟩ := (mem_polySubmodule_iff u).mp hu
  have hmem : MemLp (fun x : ℝ ↦ p.eval x) ∞ (volume.restrict (unitIntervalOpens : Set ℝ)) :=
    p.continuous.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
      (unitIntervalOpens.isOpen.measurableSet)
      (by rw [unitIntervalOpens_coe]; exact Ioo_subset_Icc_self) ∞
  exact hmem.ae_eq hp.symm

/-- Non-vacuity and separation witness for `polySubmodule`: `w1pOfPoly X` lies in
`polySubmodule` and is nonzero, whereas the smooth class representing `x ↦ (x + 1)⁻¹` lies in
`W^{1,2}((0, 1)) \ polySubmodule`. -/
theorem polySubmodule_mem_and_notMem_witness :
    w1pOfPoly Polynomial.X ∈ polySubmodule ∧ w1pOfPoly Polynomial.X ≠ 0 ∧
      ∃ u : W1p volume unitIntervalOpens 2, u ∉ polySubmodule := by
  have hmem : w1pOfPoly Polynomial.X ∈ polySubmodule := w1pOfPoly_mem_polySubmodule _
  have hne : w1pOfPoly Polynomial.X ≠ 0 := fun h0 ↦ by
    have hv := value_w1pOfPoly_ae Polynomial.X
    have hv0 : W1p.value (w1pOfPoly Polynomial.X) =ᵐ[volume.restrict (unitIntervalOpens : Set ℝ)]
        fun _ ↦ (0 : ℝ) := by
      rw [h0, ← W1p.valueL_apply, map_zero]; exact Lp.coeFn_zero ℝ 2 _
    have hae : (fun x : ℝ ↦ x) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ (0 : ℝ) := by
      rw [← unitIntervalOpens_coe]
      filter_upwards [hv, hv0] with x hx1 hx2; simpa using hx1.symm.trans hx2
    have hhalf := (Measure.eqOn_Ioo_of_ae_eq (μ := volume) hae continuousOn_id
      continuousOn_const) (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)
    norm_num at hhalf
  have hf_cd : ContDiffOn ℝ 1 (fun x : ℝ ↦ (x + 1)⁻¹) (Ioo (-1 / 2 : ℝ) 2) :=
    (contDiffOn_id.add contDiffOn_const).inv (fun x hx ↦ by dsimp; linarith [hx.1])
  have hIcc : Icc (0 : ℝ) 1 ⊆ Ioo (-1 / 2 : ℝ) 2 :=
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨u, hu_val, -⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := unitIntervalOpens) (p := 2) isOpen_Ioo hf_cd isCompact_Icc
    (by rw [unitIntervalOpens_coe]; exact Ioo_subset_Icc_self) hIcc
  refine ⟨hmem, hne, u, fun hu ↦ ?_⟩
  obtain ⟨p, hp⟩ := (mem_polySubmodule_iff u).mp hu
  have heq := Measure.eqOn_Ioo_of_ae_eq (μ := volume)
    (by rw [← unitIntervalOpens_coe]; exact hu_val.symm.trans hp :
      (fun x : ℝ ↦ (x + 1)⁻¹) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ p.eval x)
    ((hf_cd.continuousOn).mono (fun x hx ↦ hIcc (Ioo_subset_Icc_self hx)))
    p.continuous.continuousOn
  have hzero : ((Polynomial.X + 1) * p - 1 : Polynomial ℝ) = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot _ ((Set.Ioo_infinite (zero_lt_one)).mono fun x hx ↦ by
      have hpt : (x + 1)⁻¹ = p.eval x := heq hx
      simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      rw [← hpt, mul_inv_cancel₀ (by linarith [hx.1]), sub_self])
  have hev := congrArg (Polynomial.eval (-1 : ℝ)) hzero; norm_num at hev

/-- Extract a representing polynomial for any class in `polySubmodule`. -/
theorem exists_poly_repr_of_mem_polySubmodule {u : W1p volume unitIntervalOpens 2}
    (hu : u ∈ polySubmodule) : ∃ p : Polynomial ℝ, u = w1pOfPoly p := by
  obtain ⟨p, hp⟩ := (mem_polySubmodule_iff u).mp hu
  exact ⟨p, ((w1pOfPoly_eq_iff p u).mpr hp).symm⟩

/-- Finite-element subspace of `W^{1,2}((0, 1))` consisting of polynomial classes of degree
at most `k`. -/
def polyLeSubmodule (k : ℕ) : Submodule ℝ (W1p volume unitIntervalOpens 2) :=
  (Polynomial.degreeLE ℝ k).map w1pOfPolyL

/-- Definitional range characterization of `polyLeSubmodule k`. -/
theorem polyLeSubmodule_def (k : ℕ) :
    polyLeSubmodule k = (Polynomial.degreeLE ℝ k).map w1pOfPolyL :=
  rfl

/-- Membership characterization for `polyLeSubmodule k`. -/
@[simp]
theorem mem_polyLeSubmodule_iff (k : ℕ) (u : W1p volume unitIntervalOpens 2) :
    u ∈ polyLeSubmodule k ↔ ∃ p ∈ Polynomial.degreeLE ℝ k, w1pOfPoly p = u :=
  Iff.rfl

/-- Every polynomial of degree at most `k` maps into `polyLeSubmodule k`. -/
theorem w1pOfPoly_mem_polyLeSubmodule {k : ℕ} {p : Polynomial ℝ}
    (hp : p ∈ Polynomial.degreeLE ℝ k) : w1pOfPoly p ∈ polyLeSubmodule k :=
  (mem_polyLeSubmodule_iff k _).mpr ⟨p, hp, rfl⟩

/-- Every constant Sobolev function belongs to `polyLeSubmodule k` for every `k : ℕ`. -/
theorem const_mem_polyLeSubmodule (k : ℕ) (c : ℝ) :
    (W1p.const c : W1p volume unitIntervalOpens 2) ∈ polyLeSubmodule k := by
  rw [← w1pOfPoly_const c]
  exact w1pOfPoly_mem_polyLeSubmodule
    (Polynomial.mem_degreeLE.mpr
      (Polynomial.degree_C_le.trans (WithBot.coe_le_coe.2 (Nat.zero_le k))))

/-- Monotonicity of `polyLeSubmodule k` in the polynomial degree bound `k`. -/
theorem polyLeSubmodule_mono {k m : ℕ} (h : k ≤ m) :
    polyLeSubmodule k ≤ polyLeSubmodule m := by
  rw [polyLeSubmodule_def, polyLeSubmodule_def]
  exact Submodule.map_mono (Polynomial.degreeLE_mono (WithBot.coe_le_coe.2 h))

/-- Every degree-bounded polynomial subspace `polyLeSubmodule k` lies in `polySubmodule`. -/
theorem polyLeSubmodule_le_polySubmodule (k : ℕ) :
    polyLeSubmodule k ≤ polySubmodule := by
  intro u hu
  obtain ⟨p, _, rfl⟩ := (mem_polyLeSubmodule_iff k u).mp hu
  exact w1pOfPoly_mem_polySubmodule p

/-- Every element of `polyLeSubmodule k` is essentially bounded (`L^∞((0, 1))`). -/
theorem polyLeSubmodule_memLp_top (k : ℕ) (u : W1p volume unitIntervalOpens 2)
    (hu : u ∈ polyLeSubmodule k) :
    MemLp (W1p.value u) ∞ (volume.restrict (unitIntervalOpens : Set ℝ)) :=
  polySubmodule_memLp_top u (polyLeSubmodule_le_polySubmodule k hu)

/-- Finite-dimensionality of the degree-`≤ k` polynomial subspace `polyLeSubmodule k`. -/
instance instFiniteDimensionalPolyLeSubmodule (k : ℕ) :
    FiniteDimensional ℝ (polyLeSubmodule k) := by
  classical
  rw [polyLeSubmodule_def, Polynomial.degreeLE_eq_span_X_pow (R := ℝ) (n := k),
    Submodule.map_span]
  exact FiniteDimensional.span_of_finite ℝ ((Finset.finite_toSet _).image _)

end PolySubmodules

/-! ### Polynomial integration and weak PDE identities on `(0, 1)` -/

section PolyIntegralsAndPDE

/-- Set integral over `unitIntervalOpens = (0, 1)` equals the interval integral `∫ x in 0..1`. -/
theorem integral_unitInterval_eq_intervalIntegral (f : ℝ → ℝ) :
    ∫ x in (unitIntervalOpens : Set ℝ), f x ∂volume = ∫ x in (0 : ℝ)..1, f x := by
  rw [unitIntervalOpens_coe, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]

/-- `L²` inner product of polynomial classes on `(0, 1)`. -/
theorem l2Inner_w1pOfPoly (p q : Polynomial ℝ) :
    l2Inner (w1pOfPoly p) (w1pOfPoly q) = ∫ x in (0 : ℝ)..1, (p * q).eval x := by
  rw [l2Inner_def]
  have hae : (fun x ↦ W1p.value (w1pOfPoly p) x * W1p.value (w1pOfPoly q) x) =ᵐ[
      volume.restrict (unitIntervalOpens : Set ℝ)] fun x ↦ (p * q).eval x := by
    filter_upwards [value_w1pOfPoly_ae p, value_w1pOfPoly_ae q] with x hp hq; simp [hp, hq]
  rw [integral_congr_ae hae, integral_unitInterval_eq_intervalIntegral]

/-- `L²` gradient inner product of polynomial classes on `(0, 1)`. -/
theorem l2GradInner_w1pOfPoly (p q : Polynomial ℝ) :
    l2GradInner (w1pOfPoly p) (w1pOfPoly q) =
      ∫ x in (0 : ℝ)..1, (p.derivative * q.derivative).eval x := by
  rw [l2GradInner_def]
  have hae : (fun x ↦ ⟪W1p.gradient (w1pOfPoly p) x, W1p.gradient (w1pOfPoly q) x⟫_ℝ) =ᵐ[
      volume.restrict (unitIntervalOpens : Set ℝ)]
      fun x ↦ (p.derivative * q.derivative).eval x := by
    filter_upwards [gradient_w1pOfPoly_ae p, gradient_w1pOfPoly_ae q] with x hp hq
    simp [hp, hq, mul_comm]
  rw [integral_congr_ae hae, integral_unitInterval_eq_intervalIntegral]

/-- Domain mean of a polynomial class on `(0, 1)`. -/
theorem meanL_w1pOfPoly (p : Polynomial ℝ) :
    meanL (w1pOfPoly p) = ∫ x in (0 : ℝ)..1, p.eval x := by
  rw [meanL_apply, setAverage_eq, smul_eq_mul, unitIntervalOpens_real_vol, inv_one, one_mul,
    integral_congr_ae (value_w1pOfPoly_ae p), integral_unitInterval_eq_intervalIntegral]

/-- Active separation witness for `polyLeSubmodule 1`: `w1pOfPoly (X - C (1 / 2))` belongs to
`polyLeSubmodule 1` and is not a constant Sobolev function. -/
theorem polyLeSubmodule_one_nonconst_witness :
    let φ1 := w1pOfPoly (Polynomial.X - Polynomial.C (1 / 2 : ℝ))
    φ1 ∈ polyLeSubmodule 1 ∧ φ1 ∉ constSubmodule volume unitIntervalOpens 2 := by
  intro φ1
  have hdeg : Polynomial.X - Polynomial.C (1 / 2 : ℝ) ∈ Polynomial.degreeLE ℝ 1 := by
    rw [Polynomial.mem_degreeLE]
    exact (Polynomial.degree_sub_le _ _).trans
      (max_le Polynomial.degree_X_le
        (Polynomial.degree_C_le.trans (WithBot.coe_le_coe.2 (Nat.zero_le 1))))
  refine ⟨w1pOfPoly_mem_polyLeSubmodule hdeg, fun hconst ↦ ?_⟩
  obtain ⟨c, hc⟩ := (mem_constSubmodule_iff φ1).mp hconst
  have hlhs : l2GradInner φ1 φ1 = 0 := by
    rw [← hc, l2GradInner_const_left]
  have hrhs : l2GradInner φ1 φ1 = 1 := by
    change l2GradInner (w1pOfPoly (Polynomial.X - Polynomial.C (1 / 2 : ℝ)))
      (w1pOfPoly (Polynomial.X - Polynomial.C (1 / 2 : ℝ))) = 1
    rw [l2GradInner_w1pOfPoly]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
      sub_zero, mul_one, Polynomial.eval_one, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_one]
  linarith

/-- Additivity of polynomial interval integrals on `[0, 1]`. -/
theorem integral_poly_add (A B : Polynomial ℝ) :
    (∫ x in (0 : ℝ)..1, A.eval x) + (∫ x in (0 : ℝ)..1, B.eval x) =
      ∫ x in (0 : ℝ)..1, (A + B).eval x := by
  simpa only [Polynomial.eval_add] using (intervalIntegral.integral_add
    (A.continuous.intervalIntegrable (μ := volume) 0 1)
    (B.continuous.intervalIntegrable (μ := volume) 0 1)).symm

/-- Subtractivity of polynomial interval integrals on `[0, 1]`. -/
theorem integral_poly_sub (A B : Polynomial ℝ) :
    (∫ x in (0 : ℝ)..1, A.eval x) - (∫ x in (0 : ℝ)..1, B.eval x) =
      ∫ x in (0 : ℝ)..1, (A - B).eval x := by
  simpa only [Polynomial.eval_sub] using (intervalIntegral.integral_sub
    (A.continuous.intervalIntegrable (μ := volume) 0 1)
    (B.continuous.intervalIntegrable (μ := volume) 0 1)).symm

/-- Scalar multiplication of polynomial interval integrals on `[0, 1]`. -/
theorem integral_poly_C_mul (a : ℝ) (A : Polynomial ℝ) :
    a * (∫ x in (0 : ℝ)..1, A.eval x) = ∫ x in (0 : ℝ)..1, (Polynomial.C a * A).eval x := by
  simpa only [Polynomial.eval_mul, Polynomial.eval_C] using
    (intervalIntegral.integral_const_mul a (fun x ↦ A.eval x)).symm

/-- Integration by parts for polynomials on `[0, 1]`. -/
theorem poly_integration_by_parts_general (F q : Polynomial ℝ) :
    ∫ x in (0 : ℝ)..1, (F * q.derivative).eval x =
      (F * q).eval 1 - (F * q).eval 0 -
        ∫ x in (0 : ℝ)..1, (F.derivative * q).eval x := by
  have hint :
      ∫ x in (0 : ℝ)..1, (F.derivative * q + F * q.derivative).eval x =
        (F * q).eval 1 - (F * q).eval 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ (F * q).eval x)
      (fun x _ ↦ by convert (F * q).hasDerivAt x using 1; simp [Polynomial.derivative_mul])
      ((F.derivative * q + F * q.derivative).continuous.intervalIntegrable (μ := volume) 0 1)
  rw [← integral_poly_add] at hint; linarith

/-- Weighted positivity on `(0, 1)`: if `∫_0^1 S(x)^2 x(1-x) dx = 0` for a polynomial `S`, then
`S = 0`. -/
theorem poly_eq_zero_of_integral_mul_X_sub_sq_eq_zero {S : Polynomial ℝ}
    (h : ∫ x in (0 : ℝ)..1, (S * (Polynomial.X * (1 - Polynomial.X) * S)).eval x = 0) :
    S = 0 := by
  let g : ℝ → ℝ := fun x ↦ (S * (Polynomial.X * (1 - Polynomial.X) * S)).eval x
  have hnonneg : ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1), 0 ≤ g x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hg : g x = x * (1 - x) * (S.eval x) ^ 2 := by simp [g]; ring
    rw [hg]; have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2; have hx0 : 0 ≤ x := hx.1.le; positivity
  have hzero_Ioo : g =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self
      ((intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae (by norm_num : (0 : ℝ) ≤ 1)
        hnonneg ((S * (Polynomial.X * (1 - Polynomial.X) * S)).continuous.intervalIntegrable
          (μ := volume) 0 1)).1 h)
  have heq := Measure.eqOn_Ioo_of_ae_eq (μ := volume) hzero_Ioo
    (S * (Polynomial.X * (1 - Polynomial.X) * S)).continuous.continuousOn continuousOn_const
  refine Polynomial.eq_zero_of_infinite_isRoot S ((Set.Ioo_infinite (zero_lt_one)).mono ?_)
  intro x hx
  have hgx_eq : g x = x * (1 - x) * (S.eval x) ^ 2 := by simp [g]; ring
  have hgx' : x * (1 - x) * (S.eval x) ^ 2 = 0 := hgx_eq.symm.trans (heq hx)
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hgx').resolve_left
    (mul_pos hx.1 (sub_pos.mpr hx.2)).ne')

/-- Testing the third discrete equation against `x(1-x) S` forces `pσ = -pφ''` on
`polySubmodule`. -/
theorem poly_eq3_forces_sigma {pσ pφ : Polynomial ℝ}
    (h : ∀ σbar : polySubmodule,
      l2Inner (w1pOfPoly pσ) σbar = l2GradInner (w1pOfPoly pφ) σbar) :
    pσ = -pφ.derivative.derivative := by
  let S3 : Polynomial ℝ := pσ + pφ.derivative.derivative
  let q3 : Polynomial ℝ := Polynomial.X * (1 - Polynomial.X) * S3
  have h3 := h ⟨w1pOfPoly q3, w1pOfPoly_mem_polySubmodule q3⟩
  change l2Inner (w1pOfPoly pσ) (w1pOfPoly q3) =
    l2GradInner (w1pOfPoly pφ) (w1pOfPoly q3) at h3
  rw [l2Inner_w1pOfPoly, l2GradInner_w1pOfPoly, poly_integration_by_parts_general] at h3
  have hb1 : (pφ.derivative * q3).eval 1 = 0 := by simp [q3]
  have hb0 : (pφ.derivative * q3).eval 0 = 0 := by simp [q3]
  rw [hb1, hb0, sub_self, zero_sub] at h3
  have hint3 : ∫ x in (0 : ℝ)..1, (S3 * q3).eval x = 0 := by
    have hsub := sub_eq_zero.mpr h3
    rw [sub_neg_eq_add, integral_poly_add] at hsub
    convert hsub using 2; ext x; simp [S3]; ring
  exact eq_neg_of_add_eq_zero_left (poly_eq_zero_of_integral_mul_X_sub_sq_eq_zero hint3)

/-- Testing the first discrete equation against `x(1-x) S` forces
`pφ - p0 = C(M * dt / 2) * pμ''` on `polySubmodule`. -/
theorem poly_eq1_forces_phi_diff {M dt : ℝ} (hdt : dt ≠ 0) {pφ p0 pμ : Polynomial ℝ}
    (h : ∀ μbar : polySubmodule,
      (1 / dt) * l2Inner (w1pOfPoly pφ - w1pOfPoly p0) μbar +
        M * l2GradInner (halfAvg (w1pOfPoly pμ) 0) μbar = 0) :
    pφ - p0 = Polynomial.C ((M * dt) / 2 : ℝ) * pμ.derivative.derivative := by
  let S1 : Polynomial ℝ := Polynomial.C (1 / dt) * (pφ - p0) -
    Polynomial.C (M / 2 : ℝ) * pμ.derivative.derivative
  let q1 : Polynomial ℝ := Polynomial.X * (1 - Polynomial.X) * S1
  have h1 := h ⟨w1pOfPoly q1, w1pOfPoly_mem_polySubmodule q1⟩
  have hφdiff : w1pOfPoly pφ - w1pOfPoly p0 = w1pOfPoly (pφ - p0) := (w1pOfPoly_sub pφ p0).symm
  have hμHalf : halfAvg (w1pOfPoly pμ) 0 = w1pOfPoly (Polynomial.C (1 / 2 : ℝ) * pμ) := by
    rw [halfAvg_def, add_zero, ← Polynomial.smul_eq_C_mul, w1pOfPoly_smul]
  change (1 / dt) * l2Inner (w1pOfPoly pφ - w1pOfPoly p0) (w1pOfPoly q1) +
    M * l2GradInner (halfAvg (w1pOfPoly pμ) 0) (w1pOfPoly q1) = 0 at h1
  rw [hφdiff, hμHalf, l2Inner_w1pOfPoly, l2GradInner_w1pOfPoly,
    poly_integration_by_parts_general] at h1
  have hb1 : ((Polynomial.C (1 / 2 : ℝ) * pμ).derivative * q1).eval 1 = 0 := by simp [q1]
  have hb0 : ((Polynomial.C (1 / 2 : ℝ) * pμ).derivative * q1).eval 0 = 0 := by simp [q1]
  rw [hb1, hb0, sub_self, zero_sub] at h1
  have hderiv2 : (Polynomial.C (1 / 2 : ℝ) * pμ).derivative.derivative =
      Polynomial.C (1 / 2 : ℝ) * pμ.derivative.derivative := by simp
  rw [hderiv2] at h1
  have hint1 : ∫ x in (0 : ℝ)..1, (S1 * q1).eval x = 0 := by
    have h1' : (1 / dt) * (∫ x in (0 : ℝ)..1, ((pφ - p0) * q1).eval x) +
        (-M) * (∫ x in (0 : ℝ)..1,
          ((Polynomial.C (1 / 2 : ℝ) * pμ.derivative.derivative) * q1).eval x) = 0 := by linarith
    rw [integral_poly_C_mul, integral_poly_C_mul, integral_poly_add] at h1'
    convert h1' using 2; ext x; simp [S1]; ring
  have hscaled := congrArg (Polynomial.C dt * ·)
    (poly_eq_zero_of_integral_mul_X_sub_sq_eq_zero hint1)
  rw [mul_zero, mul_sub, ← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul,
    mul_one_div_cancel hdt, Polynomial.C_1, one_mul, sub_eq_zero] at hscaled
  rw [hscaled, show dt * (M / 2 : ℝ) = (M * dt) / 2 by ring]

/-- Exact interval integral on `[0, 1]` of a degree-`≤ 6` polynomial centered at `x = 1 / 2`. -/
theorem intervalIntegral_poly_sub_half (c6 c5 c4 c3 c2 c1 c0 : ℝ) :
    ∫ x in (0 : ℝ)..1,
      (c6 * (x - 1 / 2) ^ 6 + c5 * (x - 1 / 2) ^ 5 + c4 * (x - 1 / 2) ^ 4 +
        c3 * (x - 1 / 2) ^ 3 + c2 * (x - 1 / 2) ^ 2 + c1 * (x - 1 / 2) + c0) =
      c6 / 448 + c4 / 80 + c2 / 12 + c0 := by
  let F : ℝ → ℝ := fun t ↦
    c6 / 7 * (t - 1 / 2) ^ (6 + 1) + c5 / 6 * (t - 1 / 2) ^ (5 + 1) +
      c4 / 5 * (t - 1 / 2) ^ (4 + 1) + c3 / 4 * (t - 1 / 2) ^ (3 + 1) +
      c2 / 3 * (t - 1 / 2) ^ (2 + 1) + c1 / 2 * (t - 1 / 2) ^ (1 + 1) + c0 * t
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (c6 * (x - 1 / 2) ^ 6 + c5 * (x - 1 / 2) ^ 5 + c4 * (x - 1 / 2) ^ 4 +
        c3 * (x - 1 / 2) ^ 3 + c2 * (x - 1 / 2) ^ 2 + c1 * (x - 1 / 2) + c0) x := by
    intro x _
    have hd (k : ℕ) : HasDerivAt (fun t : ℝ ↦ (t - 1 / 2) ^ (k + 1))
        ((k + 1 : ℝ) * (x - 1 / 2) ^ k) x := by
      simpa using ((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).fun_pow (k + 1)
    have h6 := (hd 6).const_mul (c6 / 7); have h5 := (hd 5).const_mul (c5 / 6)
    have h4 := (hd 4).const_mul (c4 / 5); have h3 := (hd 3).const_mul (c3 / 4)
    have h2 := (hd 2).const_mul (c2 / 3); have h1 := (hd 1).const_mul (c1 / 2)
    have h0 : HasDerivAt (fun t : ℝ ↦ c0 * t) c0 x := by
      simpa using (hasDerivAt_id x).const_mul c0
    exact ((((((h6.fun_add h5).fun_add h4).fun_add h3).fun_add h2).fun_add h1).fun_add
      h0).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  dsimp only [F]; ring

/-- Set integral over `unitIntervalOpens = (0, 1)` of any function equal a.e. to a degree-`≤ 6`
polynomial centered at `x = 1 / 2`. -/
theorem unitInterval_integral_poly6 {g : ℝ → ℝ} (c6 c5 c4 c3 c2 c1 c0 : ℝ)
    (hg : ∀ᵐ x ∂volume.restrict (unitIntervalOpens : Set ℝ),
      g x = c6 * (x - 1 / 2) ^ 6 + c5 * (x - 1 / 2) ^ 5 + c4 * (x - 1 / 2) ^ 4 +
        c3 * (x - 1 / 2) ^ 3 + c2 * (x - 1 / 2) ^ 2 + c1 * (x - 1 / 2) + c0) :
    ∫ x in (unitIntervalOpens : Set ℝ), g x ∂volume = c6 / 448 + c4 / 80 + c2 / 12 + c0 := by
  rw [integral_congr_ae hg, integral_unitInterval_eq_intervalIntegral,
    intervalIntegral_poly_sub_half]

end PolyIntegralsAndPDE

end Papers.arxiv_2503_23516

end
