module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobi David Olabiyi, "Multiplication
   Operator Semigroups on Banach lattice valued continuous function spaces", arXiv:2510.03607,
   https://arxiv.org/abs/2510.03607. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2510_03607.MultiplicationOperators
public import TauCeti.Analysis.Semigroups.Generator.ComplexLinear

import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
import TauCeti.Analysis.Semigroups.UniformlyContinuous
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Multiplication Semigroups on $C_0(\Omega, E)$ and Their Generators

This module formalizes Section 3 (`rem:msg1` and `prop:msg1` (i)–(ii)) of Olabiyi (2025),
*Multiplication Operator Semigroups on Banach lattice valued continuous function spaces*
(`arXiv:2510.03607`):

1. **Operator norms and boundedness of pointwise exponentials**: `norm_multSemigroupOp_eq`,
   `norm_multSemigroupOp_eq_iSup`, and `multOp_pointwiseExp_bounded_iff`.
2. **Decomposition and unbounded scalar generators (`rem:msg1`)**: unique Euclidean-style
   decomposition `t = n * t₀ + r` (`existsUnique_nat_mul_add_mem_Ioc`), semigroup power
   factorization (`multSemigroupOp_eq_pow_comp_of_gt`), and the unbounded scalar family
   `x ↦ q(x) I_E` with bounded real part (`scalarCentreMap`,
   `norm_multSemigroupOp_scalarCentreMap`).
3. **Strong continuity and infinitesimal generator (`prop:msg1` (i))**: `multSemigroup` as a
   canonical `StronglyContinuousSemigroup C₀(Ω, E)` together with its complex-linear API and
   exact generator identification `(multSemigroup φ ht).generator = (multOp φ).restrictScalars ℝ`
   (`multSemigroup_generator_eq`, `multSemigroup_complexGenerator_eq`).
4. **Uniform continuity characterization (`prop:msg1` (ii))**: operator-norm continuity (and
   continuity at `0`) of `(T_φ(t))_{t ≥ 0}` holds if and only if `φ` is uniformly bounded
   (`multSemigroup_continuous_iff`, `multSemigroupOp_continuous_iff`,
   `multSemigroupOp_continuousAt_zero_opNorm_iff`), with explicit exponential representation
   `multSemigroupOp_eq_exp_of_cb` when `φ ∈ C_b(Ω, Z(E)_s)`.

## Main declarations

- `Papers.arxiv_2510_03607.norm_multSemigroupOp_eq`,
  `Papers.arxiv_2510_03607.norm_multSemigroupOp_eq_iSup`,
  `Papers.arxiv_2510_03607.multOp_pointwiseExp_bounded_iff`
- `Papers.arxiv_2510_03607.existsUnique_nat_mul_add_mem_Ioc`,
  `Papers.arxiv_2510_03607.multSemigroupOp_eq_pow_comp_of_gt`,
  `Papers.arxiv_2510_03607.scalarCentreMap`,
  `Papers.arxiv_2510_03607.norm_multSemigroupOp_scalarCentreMap`
- `Papers.arxiv_2510_03607.multSemigroupOp_continuousAt_zero`,
  `Papers.arxiv_2510_03607.multSemigroup`,
  `Papers.arxiv_2510_03607.multSemigroup_isComplexLinear`,
  `Papers.arxiv_2510_03607.multSemigroup_generator_eq`,
  `Papers.arxiv_2510_03607.multSemigroup_complexGenerator_eq`
- `Papers.arxiv_2510_03607.multSemigroup_continuous_iff`,
  `Papers.arxiv_2510_03607.multSemigroupOp_continuous_iff`,
  `Papers.arxiv_2510_03607.multSemigroupOp_continuousAt_zero_opNorm_iff`,
  `Papers.arxiv_2510_03607.pointwiseExp_bdd_of_cb`,
  `Papers.arxiv_2510_03607.multSemigroupOp_eq_exp_of_cb`,
  `Papers.arxiv_2510_03607.multSemigroupOp_continuous_of_cb`

## Source correspondence

- `main.tex`:
  - Section 3 preliminaries (`main.tex:338-344`): `norm_multSemigroupOp_eq`,
    `norm_multSemigroupOp_eq_iSup`, `multOp_pointwiseExp_bounded_iff`.
  - Remark `\ref{rem:msg1}` (`main.tex:346-356`): `existsUnique_nat_mul_add_mem_Ioc`,
    `multSemigroupOp_eq_pow_comp_of_gt`, `scalarCentreMap`, `scalarCentreMap_apply`,
    `norm_scalarCentreMap_apply`, `exp_scalarCentreMap_apply`, `norm_exp_scalarCentreMap_apply`,
    `scalarCentreMap_bdd_exp_of_bddAbove_re`, `scalarCentreMap_unbounded_not_bdd`,
    `norm_multSemigroupOp_scalarCentreMap`.
  - Proposition `\ref{prop:msg1}` (i) (`main.tex:375-404`): `multSemigroupOp_continuousAt_zero`,
    `multSemigroup`, `multSemigroup_apply`, `multSemigroup_realOperator_apply`,
    `multSemigroup_isComplexLinear`, `multSemigroup_complexLinearOperator`,
    `multSemigroup_generator_eq`, `mem_multSemigroup_domain_iff`,
    `mem_multSemigroup_complexDomain_iff`, `multSemigroup_complexGenerator_eq`.
  - Proposition `\ref{prop:msg1}` (ii) (`main.tex:379, 407-423`):
    `multSemigroup_continuous_iff`, `multSemigroupOp_continuous_iff`,
    `multSemigroupOp_continuousAt_zero_opNorm_iff`, `pointwiseExp_bdd_of_cb`,
    `multSemigroupOp_eq_exp_of_cb`, `multSemigroupOp_continuous_of_cb`.

## Formalization Notes

None in Section 3 (`rem:msg1` and `prop:msg1` (i)–(ii)).
-/

public section

noncomputable section

open ComplexBanachLattice Filter Set Topology
open scoped BoundedContinuousFunction NNReal ZeroAtInfty

universe u v

namespace Papers.arxiv_2510_03607

/-! ### Operator Norms and Boundedness of Pointwise Exponentials -/

section NormAndBoundedness

variable {Ω : Type v} {E : Type u} [TopologicalSpace Ω] [LocallyCompactSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]

private lemma multSemigroupOp_eq_multOpCLM (φ : C(Ω, CentreSOT E))
    (ht : ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1,
      BddAbove (Set.range fun x : Ω ↦
        ‖NormedSpace.exp (t₀ • ((φ x).toCentre : E →L[ℂ] E))‖))
    (t : ℝ≥0) :
    multSemigroupOp φ ht t = multOpCLM (pointwiseExpCb φ ht (t : ℝ) t.coe_nonneg) := by
  ext s x
  rw [multSemigroupOp_apply, multOpCLM_apply, pointwiseExpCb_apply]

end NormAndBoundedness

section NormAndBoundednessT2

variable {Ω : Type v} {E : Type u} [TopologicalSpace Ω] [LocallyCompactSpace Ω] [T2Space Ω]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]

/-- The operator norm of `multSemigroupOp φ ht t` equals the norm of `pointwiseExpCb φ ht t` in
`CbCentreSOT Ω E`. -/
theorem norm_multSemigroupOp_eq (φ : C(Ω, CentreSOT E))
    (ht : ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1,
      BddAbove (Set.range fun x : Ω ↦
        ‖NormedSpace.exp (t₀ • ((φ x).toCentre : E →L[ℂ] E))‖))
    (t : ℝ≥0) :
    ‖multSemigroupOp φ ht t‖ = ‖pointwiseExpCb φ ht (t : ℝ) t.coe_nonneg‖ := by
  rw [multSemigroupOp_eq_multOpCLM, norm_multOpCLM_eq]

/-- Supremum operator-norm formula for `multSemigroupOp φ ht t`. -/
theorem norm_multSemigroupOp_eq_iSup (φ : C(Ω, CentreSOT E))
    (ht : ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1,
      BddAbove (Set.range fun x : Ω ↦
        ‖NormedSpace.exp (t₀ • ((φ x).toCentre : E →L[ℂ] E))‖))
    (t : ℝ≥0) :
    ‖multSemigroupOp φ ht t‖ =
      ⨆ x : Ω, ‖NormedSpace.exp ((t : ℝ) • ((φ x).toCentre : E →L[ℂ] E))‖ := by
  rw [multSemigroupOp_eq_multOpCLM, norm_multOpCLM_eq_iSup]
  simp_rw [pointwiseExpCb_apply]

/-- The multiplication operator induced by `pointwiseExp φ t` is bounded on its domain if and only
if `x ↦ ‖exp (t • φ x)‖` is uniformly bounded on `Ω`. -/
theorem multOp_pointwiseExp_bounded_iff (φ : C(Ω, CentreSOT E)) (t : ℝ) :
    (∃ C : ℝ, ∀ s : (multOp (pointwiseExp φ t)).domain,
        ‖multOp (pointwiseExp φ t) s‖ ≤ C * ‖(s : C₀(Ω, E))‖) ↔
      ∃ C : ℝ, ∀ x : Ω, ‖NormedSpace.exp (t • ((φ x).toCentre : E →L[ℂ] E))‖ ≤ C := by
  simpa only [pointwiseExp_apply] using multOp_bounded_iff (pointwiseExp φ t)

end NormAndBoundednessT2

/-! ### Time Decomposition and Unbounded Scalar Generators -/

section TimeDecomposition

/-- Every `t > t₀` with `t₀ > 0` admits a unique decomposition `t = n * t₀ + r` with `n ≥ 1`
and `r ∈ (0, t₀]`. -/
theorem existsUnique_nat_mul_add_mem_Ioc {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t₀ < t) :
    ∃! p : ℕ × ℝ, 1 ≤ p.1 ∧ p.2 ∈ Set.Ioc 0 t₀ ∧ t = (p.1 : ℝ) * t₀ + p.2 := by
  let m : ℕ := Nat.ceil (t / t₀)
  have hm_gt : 1 < m := by
    exact_mod_cast ((one_lt_div ht₀).mpr ht).trans_le (Nat.le_ceil (t / t₀))
  let n : ℕ := m - 1
  let r : ℝ := t - (n : ℝ) * t₀
  have hn_pos : 1 ≤ n := by omega
  have hm_eq : (m : ℝ) = (n : ℝ) + 1 := by
    have hmn : m = n + 1 := by omega
    exact_mod_cast hmn
  have hr_pos : 0 < r := by
    have hdiv_nonneg : 0 ≤ t / t₀ := div_nonneg (ht₀.le.trans ht.le) ht₀.le
    have hceil_lt : (m : ℝ) < t / t₀ + 1 := Nat.ceil_lt_add_one hdiv_nonneg
    have hn_lt : (n : ℝ) < t / t₀ := by linarith
    have hnt_lt : (n : ℝ) * t₀ < t := (lt_div_iff₀ ht₀).mp hn_lt
    dsimp [r]
    linarith
  have hr_le : r ≤ t₀ := by
    have hle_ceil : t / t₀ ≤ (m : ℝ) := Nat.le_ceil (t / t₀)
    have ht_le : t ≤ ((n : ℝ) + 1) * t₀ := (div_le_iff₀ ht₀).mp (hle_ceil.trans_eq hm_eq)
    dsimp [r]
    linarith
  refine ⟨⟨n, r⟩, ⟨hn_pos, ⟨hr_pos, hr_le⟩, by dsimp [r]; ring⟩, ?_⟩
  rintro ⟨n', r'⟩ ⟨_, ⟨hr'_pos, hr'_le⟩, hEq⟩
  have hn_eq : n' = n := by
    rcases lt_trichotomy n' n with hlt | rfl | hlt
    · have hstep : ((n' + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlt
      have h1 : (n' : ℝ) * t₀ + r' ≤ ((n' + 1 : ℕ) : ℝ) * t₀ := by
        push_cast
        linarith
      have h2 : ((n' + 1 : ℕ) : ℝ) * t₀ ≤ (n : ℝ) * t₀ :=
        mul_le_mul_of_nonneg_right hstep ht₀.le
      have h3 : (n : ℝ) * t₀ < (n : ℝ) * t₀ + r := by linarith
      linarith
    · rfl
    · have hstep : ((n + 1 : ℕ) : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hlt
      have h1 : (n : ℝ) * t₀ + r ≤ ((n + 1 : ℕ) : ℝ) * t₀ := by
        push_cast
        linarith
      have h2 : ((n + 1 : ℕ) : ℝ) * t₀ ≤ (n' : ℝ) * t₀ :=
        mul_le_mul_of_nonneg_right hstep ht₀.le
      have h3 : (n' : ℝ) * t₀ < (n' : ℝ) * t₀ + r' := by linarith
      linarith
  subst hn_eq
  exact Prod.ext rfl (by dsimp [r]; linarith)

variable {Ω : Type v} {E : Type u} [TopologicalSpace Ω] [LocallyCompactSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]

private lemma multSemigroupOp_eq_pow_comp_aux (φ : C(Ω, CentreSOT E))
    (ht : ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1,
      BddAbove (Set.range fun x : Ω ↦
        ‖NormedSpace.exp (t₀ • ((φ x).toCentre : E →L[ℂ] E))‖))
    (t₀ r : ℝ≥0) (n : ℕ) :
    multSemigroupOp φ ht ((n : ℝ≥0) * t₀ + r) =
      ((multSemigroupOp φ ht t₀) ^ n).comp (multSemigroupOp φ ht r) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, zero_add, pow_zero,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
  | succ k ih =>
    have hadd : ((k + 1 : ℕ) : ℝ≥0) * t₀ + r = t₀ + ((k : ℝ≥0) * t₀ + r) := by
      push_cast
      ring
    rw [hadd, multSemigroupOp_add, ih, pow_succ', ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_assoc]

/-- Factorization `T_φ(t) = T_φ(t₀)^n ∘ T_φ(r)` along any decomposition `t = n * t₀ + r` for
`t > t₀ > 0` and `r ≥ 0`. -/
theorem multSemigroupOp_eq_pow_comp_of_gt (φ : C(Ω, CentreSOT E))
    (ht : ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1,
      BddAbove (Set.range fun x : Ω ↦
        ‖NormedSpace.exp (t₀ • ((φ x).toCentre : E →L[ℂ] E))‖))
    {t₀ t : ℝ} (ht₀ : 0 < t₀) (hgt : t₀ < t) {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (heq : t = (n : ℝ) * t₀ + r) :
    multSemigroupOp φ ht ⟨t, (ht₀.trans hgt).le⟩ =
      ((multSemigroupOp φ ht ⟨t₀, ht₀.le⟩) ^ n).comp (multSemigroupOp φ ht ⟨r, hr⟩) := by
  let t₀' : ℝ≥0 := ⟨t₀, ht₀.le⟩
  let r' : ℝ≥0 := ⟨r, hr⟩
  have hsub : (⟨t, (ht₀.trans hgt).le⟩ : ℝ≥0) = (n : ℝ≥0) * t₀' + r' := by
    refine NNReal.eq ?_
    push_cast [t₀', r']
    exact heq
  rw [hsub]
  exact multSemigroupOp_eq_pow_comp_aux φ ht t₀' r' n

end TimeDecomposition

section ScalarCentreFamily

variable {Ω : Type v} {E : Type u} [TopologicalSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]

/-- Embed a scalar continuous function `q : C(Ω, ℂ)` as the central family `x ↦ q(x) I_E` in
`C(Ω, CentreSOT E)`. -/
def scalarCentreMap (q : C(Ω, ℂ)) : C(Ω, CentreSOT E) where
  toFun x := algebraMap ℂ (CentreSOT E) (q x)
  continuous_toFun := CentreSOT.continuous_iff.mpr fun z ↦ by
    have heq : (fun x ↦ ((algebraMap ℂ (CentreSOT E) (q x)).toCentre : E →L[ℂ] E) z) =
        fun x ↦ q x • z := by
      ext x
      rw [CentreSOT.toCentre_algebraMap, Centre.coe_algebraMap,
        Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
    rw [heq]
    exact q.continuous.smul continuous_const

/-- Definitional unfolding of `scalarCentreMap`. -/
lemma scalarCentreMap_def (q : C(Ω, ℂ)) :
    (scalarCentreMap (E := E) q : Ω → CentreSOT E) =
      fun x ↦ algebraMap ℂ (CentreSOT E) (q x) :=
  (rfl)

/-- Pointwise operator action of `scalarCentreMap q` on `E`. -/
@[simp]
theorem scalarCentreMap_apply (q : C(Ω, ℂ)) (x : Ω) :
    ((scalarCentreMap (E := E) q x).toCentre : E →L[ℂ] E) =
      q x • ContinuousLinearMap.id ℂ E := by
  change ((algebraMap ℂ (CentreSOT E) (q x)).toCentre : E →L[ℂ] E) = _
  rw [CentreSOT.toCentre_algebraMap, Centre.coe_algebraMap,
    Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def]

/-- Operator norm of `scalarCentreMap q x` when `E` is nontrivial. -/
theorem norm_scalarCentreMap_apply [Nontrivial E] (q : C(Ω, ℂ)) (x : Ω) :
    ‖((scalarCentreMap (E := E) q x).toCentre : E →L[ℂ] E)‖ = ‖q x‖ := by
  rw [scalarCentreMap_apply, norm_smul, ContinuousLinearMap.norm_id, mul_one]

/-- Pointwise exponential of `t • scalarCentreMap q x` as a scalar multiple of the identity. -/
theorem exp_scalarCentreMap_apply (q : C(Ω, ℂ)) (t : ℝ) (x : Ω) :
    NormedSpace.exp (t • ((scalarCentreMap (E := E) q x).toCentre : E →L[ℂ] E)) =
      Complex.exp ((t : ℂ) * q x) • ContinuousLinearMap.id ℂ E := by
  let : CompleteSpace E := ComplexBanachLattice.completeSpace E
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ _
  have harg : t • ((scalarCentreMap (E := E) q x).toCentre : E →L[ℂ] E) =
      algebraMap ℂ (E →L[ℂ] E) ((t : ℂ) * q x) := by
    rw [scalarCentreMap_apply, Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def,
      ← Complex.coe_smul, smul_smul]
  rw [harg, ← NormedSpace.algebraMap_exp_comm (𝔸 := E →L[ℂ] E),
    ← Complex.exp_eq_exp_ℂ, Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def]

/-- Operator norm of `exp (t • scalarCentreMap q x)` when `E` is nontrivial. -/
theorem norm_exp_scalarCentreMap_apply [Nontrivial E] (q : C(Ω, ℂ)) (t : ℝ) (x : Ω) :
    ‖NormedSpace.exp (t • ((scalarCentreMap (E := E) q x).toCentre : E →L[ℂ] E))‖ =
      Real.exp (t * (q x).re) := by
  rw [exp_scalarCentreMap_apply, norm_smul, ContinuousLinearMap.norm_id, mul_one,
    Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- If `Re q` is bounded above on `Ω`, then `x ↦ ‖exp (t₀ • scalarCentreMap q x)‖` is bounded
for `t₀ = 1` (even when `E` is trivial). -/
theorem scalarCentreMap_bdd_exp_of_bddAbove_re (q : C(Ω, ℂ))
    (hre : BddAbove (Set.range fun x : Ω ↦ (q x).re)) :
    ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1,
      BddAbove (Set.range fun x : Ω ↦
        ‖NormedSpace.exp (t₀ • ((scalarCentreMap (E := E) q x).toCentre : E →L[ℂ] E))‖) := by
  refine ⟨1, ⟨zero_lt_one, le_rfl⟩, ?_⟩
  rcases subsingleton_or_nontrivial E with hsub | hnontriv
  · refine ⟨0, ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp only
    have h0 : NormedSpace.exp ((1 : ℝ) • ((scalarCentreMap (E := E) q x).toCentre : E →L[ℂ] E)) =
        0 := Subsingleton.elim _ _
    rw [h0, norm_zero]
  · obtain ⟨C, hC⟩ := hre
    refine ⟨Real.exp C, ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp only
    rw [norm_exp_scalarCentreMap_apply, one_mul]
    exact Real.exp_le_exp.mpr (hC (Set.mem_range_self x))

/-- Unboundedness of `q : C(Ω, ℂ)` implies unboundedness of `scalarCentreMap q` in operator
norm when `E` is nontrivial. -/
theorem scalarCentreMap_unbounded_not_bdd [Nontrivial E] (q : C(Ω, ℂ))
    (hq : ¬ BddAbove (Set.range fun x : Ω ↦ ‖q x‖)) :
    ¬ BddAbove (Set.range fun x : Ω ↦
      ‖((scalarCentreMap (E := E) q x).toCentre : E →L[ℂ] E)‖) := by
  simpa only [norm_scalarCentreMap_apply] using hq

/-- Exact operator norm formula `‖T_{q I_E}(t)‖ = exp (t * sup_{x ∈ Ω} Re q(x))` for every
`t ≥ 0` when `Ω` is nonempty, `E` is nontrivial, and `Re q` is bounded above. -/
theorem norm_multSemigroupOp_scalarCentreMap [LocallyCompactSpace Ω] [T2Space Ω]
    [Nonempty Ω] [Nontrivial E] (q : C(Ω, ℂ))
    (hre : BddAbove (Set.range fun x : Ω ↦ (q x).re))
    (ht : ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1,
      BddAbove (Set.range fun x : Ω ↦
        ‖NormedSpace.exp (t₀ • ((scalarCentreMap (E := E) q x).toCentre : E →L[ℂ] E))‖))
    (t : ℝ≥0) :
    ‖multSemigroupOp (scalarCentreMap (E := E) q) ht t‖ =
      Real.exp ((t : ℝ) * ⨆ x : Ω, (q x).re) := by
  rw [norm_multSemigroupOp_eq_iSup]
  simp_rw [norm_exp_scalarCentreMap_apply]
  refine le_antisymm ?_ ?_
  · exact ciSup_le fun x ↦ Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (le_ciSup hre x) t.coe_nonneg)
  · rcases eq_or_lt_of_le t.coe_nonneg with ht0 | htpos
    · have h0 : (t : ℝ) = 0 := ht0.symm
      simp [h0]
    · set S : ℝ := ⨆ x : Ω, Real.exp ((t : ℝ) * (q x).re)
      have hS_bdd : BddAbove (Set.range fun x : Ω ↦ Real.exp ((t : ℝ) * (q x).re)) := by
        obtain ⟨M, hM⟩ := hre
        refine ⟨Real.exp ((t : ℝ) * M), ?_⟩
        rintro _ ⟨x, rfl⟩
        exact Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (hM (Set.mem_range_self x)) t.coe_nonneg)
      have hS_pos : 0 < S := by
        obtain ⟨x₀⟩ := ‹Nonempty Ω›
        exact lt_of_lt_of_le (Real.exp_pos _) (le_ciSup hS_bdd x₀)
      have hlog : ∀ x : Ω, (q x).re ≤ Real.log S / (t : ℝ) := fun x ↦ by
        refine (le_div_iff₀' htpos).mpr ?_
        rw [← Real.exp_le_exp, Real.exp_log hS_pos]
        exact le_ciSup hS_bdd x
      have hsup_le : (⨆ x : Ω, (q x).re) ≤ Real.log S / (t : ℝ) := ciSup_le hlog
      have hmul_le : (t : ℝ) * (⨆ x : Ω, (q x).re) ≤ Real.log S :=
        (le_div_iff₀' htpos).mp hsup_le
      simpa only [Real.exp_log hS_pos] using Real.exp_le_exp.mpr hmul_le

end ScalarCentreFamily

/-! ### Strong Continuity and Generator Identification (`prop:msg1` (i)) -/

section ExponentialHelpers

private lemma restrictScalars_exp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (A : X →L[ℂ] X) :
    (NormedSpace.exp A).restrictScalars ℝ = NormedSpace.exp (A.restrictScalars ℝ) := by
  let +nondep : NormedAlgebra ℚ (X →L[ℂ] X) := NormedAlgebra.restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (X →L[ℝ] X) := NormedAlgebra.restrictScalars ℚ ℝ _
  let f : (X →L[ℂ] X) →+* (X →L[ℝ] X) :=
    { toFun := ContinuousLinearMap.restrictScalars ℝ
      map_one' := rfl
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl }
  have hf : Continuous f :=
    (ContinuousLinearMap.restrictScalarsIsometry ℂ X X ℝ ℝ).continuous
  exact NormedSpace.map_exp f hf A

private lemma norm_exp_smul_sub_apply_le {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ComplexBanachLattice E] (A : E →L[ℂ] E) {C t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hA : ‖A‖ ≤ C) (z : E) :
    ‖NormedSpace.exp (t • A) z - z‖ ≤ t * Real.exp C * C * ‖z‖ := by
  let : CompleteSpace E := ComplexBanachLattice.completeSpace E
  let B : E →L[ℝ] E := A.restrictScalars ℝ
  have hB : ‖B‖ ≤ C := by simpa only [B, ContinuousLinearMap.norm_restrictScalars] using hA
  have hC0 : 0 ≤ C := (norm_nonneg B).trans hB
  have hid : NormedSpace.exp (t • A) z - z =
      ∫ u in (0 : ℝ)..t, NormedSpace.exp (u • B) (B z) := by
    have h1 : NormedSpace.exp (t • A) z = NormedSpace.exp (t • B) z := by
      have hr := restrictScalars_exp (t • A)
      rw [ContinuousLinearMap.restrictScalars_smul] at hr
      exact DFunLike.congr_fun hr z
    rw [h1, ContinuousLinearMap.exp_smul_apply_sub_eq_intervalIntegral]
  rw [hid]
  have hbound : ∀ u ∈ Set.uIoc (0 : ℝ) t,
      ‖NormedSpace.exp (u • B) (B z)‖ ≤ Real.exp C * C * ‖z‖ := fun u hu ↦ by
    rw [Set.uIoc_of_le ht0] at hu
    have hu0 : 0 ≤ u := hu.1.le
    have hu1 : u ≤ 1 := hu.2.trans ht1
    have hexp : ‖NormedSpace.exp (u • B)‖ ≤ Real.exp C := by
      refine (TauCeti.norm_exp_smul_le ContinuousLinearMap.norm_id_le B u).trans ?_
      rw [Real.exp_le_exp, Real.norm_of_nonneg hu0]
      calc ‖B‖ * u ≤ C * 1 := mul_le_mul hB hu1 hu0 hC0
        _ = C := mul_one C
    calc ‖NormedSpace.exp (u • B) (B z)‖
        ≤ ‖NormedSpace.exp (u • B)‖ * ‖B z‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ Real.exp C * (C * ‖z‖) := mul_le_mul hexp
          ((B.le_opNorm z).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg z)))
          (norm_nonneg _) (Real.exp_pos C).le
      _ = Real.exp C * C * ‖z‖ := by ring
  calc ‖∫ u in (0 : ℝ)..t, NormedSpace.exp (u • B) (B z)‖
      ≤ (Real.exp C * C * ‖z‖) * |t - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = t * Real.exp C * C * ‖z‖ := by
        rw [sub_zero, abs_of_nonneg ht0]
        ring

end ExponentialHelpers

section StrongContinuityAndBundling

variable {Ω : Type v} {E : Type u} [TopologicalSpace Ω] [LocallyCompactSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]

/-- Strong continuity at `0` of `(T_φ(t))_{t ≥ 0}` on `C₀(Ω, E)`. -/
theorem multSemigroupOp_continuousAt_zero (φ : C(Ω, CentreSOT E))
    (ht : ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1,
      BddAbove (Set.range fun x : Ω ↦
        ‖NormedSpace.exp (t₀ • ((φ x).toCentre : E →L[ℂ] E))‖))
    (s : C₀(Ω, E)) :
    ContinuousAt (fun t : ℝ≥0 ↦ multSemigroupOp φ ht t s) 0 := by
  have ht' := ht
  rcases ht' with ⟨t₀, ⟨ht₀_pos, _⟩, M₀, hM₀⟩
  let B : ℝ := (max 1 M₀) ^ (1 / t₀) + 1
  have hB_ge : 2 ≤ B := by
    have hrpow : 1 ≤ (max 1 M₀) ^ (1 / t₀) :=
      Real.one_le_rpow (le_max_left 1 M₀) (by positivity)
    dsimp [B]
    linarith
  have hB_pos : 0 < B := by linarith
  have hsub_le_B : ∀ (t : ℝ≥0), (t : ℝ) ≤ 1 → ∀ x : Ω,
      ‖NormedSpace.exp ((t : ℝ) • ((φ x).toCentre : E →L[ℂ] E)) - 1‖ ≤ B := by
    intro t ht1 x
    have hexp : ‖NormedSpace.exp ((t : ℝ) • ((φ x).toCentre : E →L[ℂ] E))‖ ≤
        (max 1 M₀) ^ (1 / t₀) := by
      refine (norm_exp_smul_le_max_one_rpow (φ x).toCentre ht₀_pos t.coe_nonneg
        (hM₀ (Set.mem_range_self x))).trans ?_
      exact Real.rpow_le_rpow_of_exponent_le (le_max_left 1 M₀)
        (div_le_div_of_nonneg_right ht1 ht₀_pos.le)
    have h1 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := by
      rw [ContinuousLinearMap.one_def]
      exact ContinuousLinearMap.norm_id_le
    exact (norm_sub_le _ _).trans (add_le_add hexp h1)
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨K, hK_comp, hK_out⟩ := mem_cocompact.mp
    ((zero_at_infty s) (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / (2 * B))))
  have hs_out : ∀ x ∉ K, ‖s x‖ < ε / (2 * B) := fun x hx ↦ by
    simpa only [mem_preimage, Metric.mem_ball, dist_zero_right] using hK_out hx
  obtain ⟨C, hC0, hC⟩ := CentreSOT.exists_norm_le_on_of_isCompact φ.continuous hK_comp
  let D : ℝ := Real.exp C * C * (‖s‖ + 1) + 1
  have hD_pos : 0 < D := by
    dsimp [D]
    positivity
  let δ : ℝ := min 1 (ε / (2 * D))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  refine ⟨δ, hδ_pos, fun {t} htδ ↦ ?_⟩
  have ht_lt : (t : ℝ) < δ := by
    simpa only [NNReal.dist_eq, NNReal.coe_zero, sub_zero,
      abs_of_nonneg t.coe_nonneg] using htδ
  have ht1 : (t : ℝ) ≤ 1 := (ht_lt.trans_le (min_le_left _ _)).le
  have htD : (t : ℝ) < ε / (2 * D) := ht_lt.trans_le (min_le_right _ _)
  have hnorm_half : ‖multSemigroupOp φ ht t s - s‖ ≤ ε / 2 := by
    refine (ZeroAtInftyContinuousMap.norm_le (half_pos hε).le).mpr fun x ↦ ?_
    rw [_root_.sub_apply, multSemigroupOp_apply]
    by_cases hx : x ∈ K
    · have h1 := norm_exp_smul_sub_apply_le ((φ x).toCentre : E →L[ℂ] E)
        t.coe_nonneg ht1 (hC x hx) (s x)
      have h2 : (t : ℝ) * Real.exp C * C * ‖s x‖ ≤ (t : ℝ) * D := by
        have hcoef : 0 ≤ (t : ℝ) * Real.exp C * C := by positivity
        calc (t : ℝ) * Real.exp C * C * ‖s x‖
            ≤ (t : ℝ) * Real.exp C * C * (‖s‖ + 1) := by
              gcongr
              exact (ZeroAtInftyContinuousMap.norm_coe_le_norm s x).trans (by linarith)
          _ ≤ (t : ℝ) * D := by
              dsimp [D]
              nlinarith [t.coe_nonneg]
      calc ‖NormedSpace.exp ((t : ℝ) • ((φ x).toCentre : E →L[ℂ] E)) (s x) - s x‖
          ≤ (t : ℝ) * Real.exp C * C * ‖s x‖ := h1
        _ ≤ (t : ℝ) * D := h2
        _ ≤ (ε / (2 * D)) * D := mul_le_mul_of_nonneg_right htD.le hD_pos.le
        _ = ε / 2 := by field_simp [hD_pos.ne']
    · have hdiff : NormedSpace.exp ((t : ℝ) • ((φ x).toCentre : E →L[ℂ] E)) (s x) - s x =
          (NormedSpace.exp ((t : ℝ) • ((φ x).toCentre : E →L[ℂ] E)) - 1) (s x) := by
        simp only [_root_.sub_apply, ContinuousLinearMap.one_def,
          ContinuousLinearMap.id_apply]
      rw [hdiff]
      calc ‖(NormedSpace.exp ((t : ℝ) • ((φ x).toCentre : E →L[ℂ] E)) - 1) (s x)‖
          ≤ ‖NormedSpace.exp ((t : ℝ) • ((φ x).toCentre : E →L[ℂ] E)) - 1‖ * ‖s x‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ B * (ε / (2 * B)) := mul_le_mul (hsub_le_B t ht1 x) (hs_out x hx).le
            (norm_nonneg _) hB_pos.le
        _ = ε / 2 := by field_simp [hB_pos.ne']
  rw [dist_eq_norm, multSemigroupOp_zero, ContinuousLinearMap.id_apply]
  exact hnorm_half.trans_lt (half_lt_self hε)

/-- The strongly continuous multiplication semigroup `(T_φ(t))_{t ≥ 0}` on `C₀(Ω, E)` bundled as a
`TauCeti.Semigroups.StronglyContinuousSemigroup C₀(Ω, E)`. -/
def multSemigroup (φ : C(Ω, CentreSOT E))
    (ht : ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1,
      BddAbove (Set.range fun x : Ω ↦
        ‖NormedSpace.exp (t₀ • ((φ x).toCentre : E →L[ℂ] E))‖)) :
    TauCeti.Semigroups.StronglyContinuousSemigroup C₀(Ω, E) where
  toFun t := (multSemigroupOp φ ht t).restrictScalars ℝ
  map_zero' := by
    ext1 s
    simp [multSemigroupOp_zero]
  map_add' s t := by
    ext1 f
    simp [multSemigroupOp_add]
  continuousAt_zero' s := multSemigroupOp_continuousAt_zero φ ht s

/-- Evaluation of `multSemigroup φ ht` at time `t` and function `s` equals
`multSemigroupOp φ ht t s`. -/
@[simp]
theorem multSemigroup_apply (φ : C(Ω, CentreSOT E))
    (ht : ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1,
      BddAbove (Set.range fun x : Ω ↦
        ‖NormedSpace.exp (t₀ • ((φ x).toCentre : E →L[ℂ] E))‖))
    (t : ℝ≥0) (s : C₀(Ω, E)) :
    multSemigroup φ ht t s = multSemigroupOp φ ht t s :=
  (rfl)

/-- Operator equality identifying `multSemigroup φ ht t` with the real scalar restriction of
`multSemigroupOp φ ht t`. -/
theorem multSemigroup_coe_eq (φ : C(Ω, CentreSOT E))
    (ht : ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1,
      BddAbove (Set.range fun x : Ω ↦
        ‖NormedSpace.exp (t₀ • ((φ x).toCentre : E →L[ℂ] E))‖))
    (t : ℝ≥0) :
    multSemigroup φ ht t = (multSemigroupOp φ ht t).restrictScalars ℝ := by
  ext1 s
  exact multSemigroup_apply φ ht t s

/-- Real-time evaluation of `multSemigroup φ ht` at `t ≥ 0`. -/
theorem multSemigroup_realOperator_apply (φ : C(Ω, CentreSOT E))
    (ht : ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1,
      BddAbove (Set.range fun x : Ω ↦
        ‖NormedSpace.exp (t₀ • ((φ x).toCentre : E →L[ℂ] E))‖))
    {t : ℝ} (ht_nonneg : 0 ≤ t) (s : C₀(Ω, E)) :
    (multSemigroup φ ht).realOperator t s = multSemigroupOp φ ht ⟨t, ht_nonneg⟩ s := by
  rw [(multSemigroup φ ht).realOperator_def, multSemigroup_apply]
  congr 2
  exact NNReal.eq (Real.coe_toNNReal t ht_nonneg)

/-- Every operator in `multSemigroup φ ht` is complex-linear on `C₀(Ω, E)`. -/
theorem multSemigroup_isComplexLinear (φ : C(Ω, CentreSOT E))
    (ht : ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1,
      BddAbove (Set.range fun x : Ω ↦
        ‖NormedSpace.exp (t₀ • ((φ x).toCentre : E →L[ℂ] E))‖)) :
    (multSemigroup φ ht).IsComplexLinear := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.isComplexLinear_iff]
  intro t z s
  exact (multSemigroupOp φ ht t).map_smul z s

/-- The bundled complex-linear operator of `multSemigroup φ ht` at time `t` coincides with
`multSemigroupOp φ ht t`. -/
@[simp]
theorem multSemigroup_complexLinearOperator (φ : C(Ω, CentreSOT E))
    (ht : ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1,
      BddAbove (Set.range fun x : Ω ↦
        ‖NormedSpace.exp (t₀ • ((φ x).toCentre : E →L[ℂ] E))‖))
    (t : ℝ≥0) :
    (multSemigroup φ ht).complexLinearOperator (multSemigroup_isComplexLinear φ ht) t =
      multSemigroupOp φ ht t := by
  ext1 s
  exact TauCeti.Semigroups.StronglyContinuousSemigroup.complexLinearOperator_apply
    (multSemigroup φ ht) (multSemigroup_isComplexLinear φ ht) t s

end StrongContinuityAndBundling

section GeneratorAndBoundedGenerators

attribute [local instance 90] ComplexBanachLattice.completeSpace

variable {Ω : Type v} {E : Type u} [TopologicalSpace Ω] [LocallyCompactSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]

/-- The real infinitesimal generator of `multSemigroup φ ht` equals the real scalar restriction
of the multiplication operator `multOp φ`. -/
theorem multSemigroup_generator_eq (φ : C(Ω, CentreSOT E))
    (ht : ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1,
      BddAbove (Set.range fun x : Ω ↦
        ‖NormedSpace.exp (t₀ • ((φ x).toCentre : E →L[ℂ] E))‖)) :
    (multSemigroup φ ht).generator = (multOp φ).restrictScalars ℝ := by
  have hle : (multOp φ).restrictScalars ℝ ≤ (multSemigroup φ ht).generator := by
    refine (multSemigroup φ ht).le_generator_of_forall_tendsto fun s ↦ ?_
    let g : C₀(Ω, E) := (multOp φ).restrictScalars ℝ s
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp
      (multSemigroupOp_continuousAt_zero φ ht g) (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun {t} ht_mem ht_dist ↦ ?_⟩
    have ht_pos : 0 < t := ht_mem
    have ht_lt : t < δ := by
      simpa only [Real.dist_eq, sub_zero, abs_of_pos ht_pos] using ht_dist
    have hnorm_le :
        ‖(1 / t) • ((multSemigroup φ ht).realOperator t (s : C₀(Ω, E)) - (s : C₀(Ω, E))) - g‖ ≤
          ε / 2 := by
      refine (ZeroAtInftyContinuousMap.norm_le (half_pos hε).le).mpr fun x ↦ ?_
      let B : E →L[ℝ] E := ((φ x).toCentre : E →L[ℂ] E).restrictScalars ℝ
      have hgx : B ((s : C₀(Ω, E)) x) = g x := by
        change ((φ x).toCentre : E →L[ℂ] E) ((s : C₀(Ω, E)) x) =
          ((multOp φ).restrictScalars ℝ s) x
        rw [LinearPMap.restrictScalars_apply, multOp_apply]
      have hint_real : ∀ u : ℝ, 0 ≤ u →
          NormedSpace.exp (u • B) (g x) = (multSemigroup φ ht).realOperator u g x := by
        intro u hu0
        have hu_coe : (u.toNNReal : ℝ) = u := Real.coe_toNNReal u hu0
        have hr := restrictScalars_exp (u • ((φ x).toCentre : E →L[ℂ] E))
        rw [ContinuousLinearMap.restrictScalars_smul] at hr
        have h1 : NormedSpace.exp (u • B) (g x) =
            NormedSpace.exp (u • ((φ x).toCentre : E →L[ℂ] E)) (g x) :=
          (DFunLike.congr_fun hr (g x)).symm
        rw [h1, (multSemigroup φ ht).realOperator_def, multSemigroup_apply,
          multSemigroupOp_apply, hu_coe]
      have hdiff_eq :
          ((multSemigroup φ ht).realOperator t (s : C₀(Ω, E)) - (s : C₀(Ω, E))) x - t • g x =
            ∫ u in (0 : ℝ)..t, ((multSemigroup φ ht).realOperator u g x - g x) := by
        have ht_coe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht_pos.le
        have hr := restrictScalars_exp (t • ((φ x).toCentre : E →L[ℂ] E))
        rw [ContinuousLinearMap.restrictScalars_smul] at hr
        have hT : (multSemigroup φ ht).realOperator t (s : C₀(Ω, E)) x =
            NormedSpace.exp (t • B) ((s : C₀(Ω, E)) x) := by
          rw [(multSemigroup φ ht).realOperator_def, multSemigroup_apply, multSemigroupOp_apply,
            ht_coe]
          exact DFunLike.congr_fun hr ((s : C₀(Ω, E)) x)
        have hcont_eval : Continuous fun u : ℝ ↦ (multSemigroup φ ht).realOperator u g x := by
          simpa only [Function.comp_def, ZeroAtInftyContinuousMap.evalCLM_apply] using
            ((ZeroAtInftyContinuousMap.evalCLM ℝ x).continuous).comp
              ((multSemigroup φ ht).continuous_realOperator_apply g)
        have hint1 : IntervalIntegrable (fun u : ℝ ↦ (multSemigroup φ ht).realOperator u g x)
            MeasureTheory.volume 0 t :=
          hcont_eval.intervalIntegrable 0 t
        have hint2 : IntervalIntegrable (fun _ : ℝ ↦ g x) MeasureTheory.volume 0 t :=
          continuous_const.intervalIntegrable 0 t
        have hcongr : ∫ u in (0 : ℝ)..t, NormedSpace.exp (u • B) (B ((s : C₀(Ω, E)) x)) =
            ∫ u in (0 : ℝ)..t, (multSemigroup φ ht).realOperator u g x := by
          refine intervalIntegral.integral_congr fun u hu ↦ ?_
          rw [Set.uIcc_of_le ht_pos.le] at hu
          rw [hgx]
          exact hint_real u hu.1
        change (multSemigroup φ ht).realOperator t (s : C₀(Ω, E)) x - (s : C₀(Ω, E)) x -
          t • g x = _
        rw [hT, ContinuousLinearMap.exp_smul_apply_sub_eq_intervalIntegral, hcongr]
        have hconst : t • g x = ∫ _ in (0 : ℝ)..t, g x := by
          rw [intervalIntegral.integral_const, sub_zero]
        rw [hconst, ← intervalIntegral.integral_sub hint1 hint2]
      have hbound : ∀ u ∈ Set.uIoc (0 : ℝ) t,
          ‖(multSemigroup φ ht).realOperator u g x - g x‖ ≤ ε / 2 := fun u hu ↦ by
        rw [Set.uIoc_of_le ht_pos.le] at hu
        have hu_dist : dist u.toNNReal 0 < δ := by
          simpa only [NNReal.dist_eq, NNReal.coe_zero, sub_zero, Real.coe_toNNReal u hu.1.le,
            abs_of_pos hu.1] using hu.2.trans_lt ht_lt
        have hgu : ‖(multSemigroup φ ht).realOperator u g - g‖ ≤ ε / 2 := by
          have hc := hcont hu_dist
          rw [dist_eq_norm, multSemigroupOp_zero, ContinuousLinearMap.id_apply] at hc
          rw [(multSemigroup φ ht).realOperator_def, multSemigroup_apply]
          exact hc.le
        exact (ZeroAtInftyContinuousMap.norm_coe_le_norm _ x).trans hgu
      have h_int_le :
          ‖((multSemigroup φ ht).realOperator t (s : C₀(Ω, E)) - (s : C₀(Ω, E))) x - t • g x‖ ≤
            (ε / 2) * t := by
        rw [hdiff_eq]
        calc ‖∫ u in (0 : ℝ)..t, ((multSemigroup φ ht).realOperator u g x - g x)‖
            ≤ (ε / 2) * |t - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
          _ = (ε / 2) * t := by rw [sub_zero, abs_of_pos ht_pos]
      have hscaled :
          ((1 / t) • ((multSemigroup φ ht).realOperator t (s : C₀(Ω, E)) - (s : C₀(Ω, E))) - g)
              x =
            (1 / t) • (((multSemigroup φ ht).realOperator t (s : C₀(Ω, E)) -
              (s : C₀(Ω, E))) x - t • g x) := by
        simp only [_root_.sub_apply, _root_.smul_apply, smul_sub, smul_smul,
          one_div_mul_cancel ht_pos.ne', one_smul]
      rw [hscaled, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr ht_pos)]
      calc (1 / t) * ‖((multSemigroup φ ht).realOperator t (s : C₀(Ω, E)) -
            (s : C₀(Ω, E))) x - t • g x‖
          ≤ (1 / t) * ((ε / 2) * t) :=
            mul_le_mul_of_nonneg_left h_int_le (one_div_nonneg.mpr ht_pos.le)
        _ = ε / 2 := by field_simp [ht_pos.ne']
    rw [dist_eq_norm]
    exact hnorm_le.trans_lt (half_lt_self hε)
  have hpt_gen : ∀ (s : C₀(Ω, E)) (hs : s ∈ (multSemigroup φ ht).generator.domain) (x : Ω),
      ((φ x).toCentre : E →L[ℂ] E) (s x) = (multSemigroup φ ht).generator ⟨s, hs⟩ x := by
    intro s hs x
    have hs_dom : s ∈ (multSemigroup φ ht).domain := by
      rwa [← (multSemigroup φ ht).generator_domain]
    let y : C₀(Ω, E) := (multSemigroup φ ht).generator ⟨s, hs⟩
    have hy : Tendsto (fun t ↦ (1 / t) • ((multSemigroup φ ht).realOperator t s - s))
        (𝓝[>] 0) (𝓝 y) := by
      simpa only [y] using (multSemigroup φ ht).generator_tendsto ⟨s, hs_dom⟩
    let B : E →L[ℝ] E := ((φ x).toCentre : E →L[ℂ] E).restrictScalars ℝ
    have h1 : Tendsto (fun t ↦ (1 / t) • ((multSemigroup φ ht).realOperator t s x - s x))
        (𝓝[>] 0) (𝓝 (y x)) := by
      simpa only [Function.comp_def, ZeroAtInftyContinuousMap.evalCLM_apply,
        ContinuousLinearMap.map_smul, ContinuousLinearMap.map_sub] using
        ((ZeroAtInftyContinuousMap.evalCLM ℝ x).continuous.tendsto y).comp hy
    have h2 : Tendsto (fun t ↦ (1 / t) •
        ((TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded B).realOperator t (s x) -
          s x))
        (𝓝[>] 0) (𝓝 (B (s x))) := by
      have hsx_dom : s x ∈ (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded B).domain :=
        TauCeti.Semigroups.StronglyContinuousSemigroup.mem_ofBounded_domain B (s x)
      have hgen :=
        (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded B).generator_tendsto
          ⟨s x, hsx_dom⟩
      have hgen_val :
          (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded B).generator
            ⟨s x, (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded B).generator_domain ▸
              hsx_dom⟩ = B (s x) := by
        have hdom_gen :
            s x ∈
              (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded B).generator.domain :=
          (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded B).generator_domain ▸ hsx_dom
        have hdom_top : s x ∈ ((B : E →ₗ[ℝ] E).toPMap ⊤).domain := Submodule.mem_top
        have hc :=
          (LinearPMap.ext_iff.mp
            (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_generator B)).2
            (hf := hdom_gen) (hg := hdom_top)
        have hval : ((B : E →ₗ[ℝ] E).toPMap ⊤) ⟨s x, hdom_top⟩ = B (s x) := by
          change ((B : E →ₗ[ℝ] E).toPMap ⊤) (⟨s x, Submodule.mem_top⟩ : ↥(⊤ : Submodule ℝ E)) =
            B (s x)
          rw [LinearMap.toPMap_apply, ContinuousLinearMap.coe_coe]
        exact hc.trans hval
      simpa only [hgen_val] using hgen
    have heq : (fun t ↦ (1 / t) • ((multSemigroup φ ht).realOperator t s x - s x)) =ᶠ[𝓝[>] 0]
        fun t ↦ (1 / t) •
          ((TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded B).realOperator t (s x) -
            s x) := by
      filter_upwards [self_mem_nhdsWithin] with t ht_mem
      have ht_pos : 0 < t := ht_mem
      have ht_coe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht_pos.le
      have hr := restrictScalars_exp (t • ((φ x).toCentre : E →L[ℂ] E))
      rw [ContinuousLinearMap.restrictScalars_smul] at hr
      have hT : (multSemigroup φ ht).realOperator t s x = NormedSpace.exp (t • B) (s x) := by
        rw [(multSemigroup φ ht).realOperator_def, multSemigroup_apply, multSemigroupOp_apply,
          ht_coe]
        exact DFunLike.congr_fun hr (s x)
      rw [hT, TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_realOperator_apply_of_nonneg
        B ht_pos.le (s x)]
    exact (tendsto_nhds_unique (h1.congr' heq) h2).symm
  have hdom_rev : ∀ s : C₀(Ω, E), s ∈ (multSemigroup φ ht).generator.domain →
      s ∈ ((multOp φ).restrictScalars ℝ).domain := by
    intro s hs
    rw [LinearPMap.mem_restrictScalars_domain ℝ, multOp_domain, mem_multOpDomain_iff]
    simpa only [hpt_gen s hs] using zero_at_infty ((multSemigroup φ ht).generator ⟨s, hs⟩)
  refine LinearPMap.ext ?_ ?_
  · exact le_antisymm hdom_rev hle.1
  · intro s hs₁ hs₂
    ext x
    rw [LinearPMap.restrictScalars_apply, multOp_apply]
    exact (hpt_gen s hs₁ x).symm

/-- Membership in the generator domain of `multSemigroup φ ht` coincides with membership in
`(multOp φ).domain`. -/
theorem mem_multSemigroup_domain_iff (φ : C(Ω, CentreSOT E))
    (ht : ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1,
      BddAbove (Set.range fun x : Ω ↦
        ‖NormedSpace.exp (t₀ • ((φ x).toCentre : E →L[ℂ] E))‖))
    (s : C₀(Ω, E)) :
    s ∈ (multSemigroup φ ht).domain ↔ s ∈ (multOp φ).domain :=
  (multSemigroup φ ht).mem_domain_iff_of_generator_eq_restrictScalars
    (multSemigroup_generator_eq φ ht)

/-- Membership in the complex generator domain of `multSemigroup φ ht` coincides with membership
in `(multOp φ).domain`. -/
theorem mem_multSemigroup_complexDomain_iff (φ : C(Ω, CentreSOT E))
    (ht : ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1,
      BddAbove (Set.range fun x : Ω ↦
        ‖NormedSpace.exp (t₀ • ((φ x).toCentre : E →L[ℂ] E))‖))
    (s : C₀(Ω, E)) :
    s ∈ (multSemigroup φ ht).complexDomain (multSemigroup_isComplexLinear φ ht) ↔
      s ∈ (multOp φ).domain := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.mem_complexDomain_iff,
    mem_multSemigroup_domain_iff]

/-- The complex infinitesimal generator of `multSemigroup φ ht` equals `multOp φ`. -/
theorem multSemigroup_complexGenerator_eq (φ : C(Ω, CentreSOT E))
    (ht : ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1,
      BddAbove (Set.range fun x : Ω ↦
        ‖NormedSpace.exp (t₀ • ((φ x).toCentre : E →L[ℂ] E))‖)) :
    (multSemigroup φ ht).complexGenerator (multSemigroup_isComplexLinear φ ht) = multOp φ :=
  (multSemigroup φ ht).complexGenerator_eq_of_generator_eq_restrictScalars
    (multSemigroup_isComplexLinear φ ht) (multSemigroup_generator_eq φ ht)

end GeneratorAndBoundedGenerators

section CbExponential

attribute [local instance 90] ComplexBanachLattice.completeSpace

variable {Ω : Type v} {E : Type u} [TopologicalSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]

/-- Every bounded SOT-continuous central function `ψ : CbCentreSOT Ω E` satisfies the exponential
boundedness hypothesis at `t₀ = 1`. -/
theorem pointwiseExp_bdd_of_cb (ψ : CbCentreSOT Ω E) :
    ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1,
      BddAbove (Set.range fun x : Ω ↦
        ‖NormedSpace.exp (t₀ • ((ψ.toContinuousMap x).toCentre : E →L[ℂ] E))‖) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ _
  obtain ⟨C, _, hC⟩ := ψ.bounded
  refine ⟨1, ⟨zero_lt_one, le_rfl⟩, Real.exp C, ?_⟩
  rintro _ ⟨x, rfl⟩
  dsimp only
  rw [one_smul]
  refine (TauCeti.norm_exp_le_exp_norm ContinuousLinearMap.norm_id_le _).trans ?_
  rw [Real.exp_le_exp, CbCentreSOT.coe_toContinuousMap]
  exact hC x

variable [LocallyCompactSpace Ω]

/-- When `ψ : CbCentreSOT Ω E` is bounded, `multSemigroupOp ψ.toContinuousMap ht t` equals the
operator exponential `exp ((t : ℝ) • multOpCLM ψ)` for every `t ≥ 0`. -/
theorem multSemigroupOp_eq_exp_of_cb (ψ : CbCentreSOT Ω E)
    (ht : ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1,
      BddAbove (Set.range fun x : Ω ↦
        ‖NormedSpace.exp (t₀ • ((ψ.toContinuousMap x).toCentre : E →L[ℂ] E))‖))
    (t : ℝ≥0) :
    multSemigroupOp ψ.toContinuousMap ht t = NormedSpace.exp ((t : ℝ) • multOpCLM ψ) := by
  let A : C₀(Ω, E) →L[ℝ] C₀(Ω, E) := (multOpCLM ψ).restrictScalars ℝ
  have hgen : (multSemigroup ψ.toContinuousMap ht).generator =
      (A : C₀(Ω, E) →ₗ[ℝ] C₀(Ω, E)).toPMap ⊤ := by
    rw [multSemigroup_generator_eq, ← multOpCLM_eq_toPMap ψ]
    refine LinearPMap.ext ?_ ?_
    · simp
    · intro s _ _
      rw [LinearPMap.restrictScalars_apply]
      change ((multOpCLM ψ : C₀(Ω, E) →ₗ[ℂ] C₀(Ω, E)).toPMap ⊤)
          (⟨s, Submodule.mem_top⟩ : ↥(⊤ : Submodule ℂ C₀(Ω, E))) =
        ((A : C₀(Ω, E) →ₗ[ℝ] C₀(Ω, E)).toPMap ⊤)
          (⟨s, Submodule.mem_top⟩ : ↥(⊤ : Submodule ℝ C₀(Ω, E)))
      rw [LinearMap.toPMap_apply, LinearMap.toPMap_apply, ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.coe_coe]
      simp only [A, ContinuousLinearMap.coe_restrictScalars']
  have hsemi :=
    (multSemigroup ψ.toContinuousMap ht).eq_ofBounded_of_generator_eq A hgen
  have hreal_eq : (multSemigroupOp ψ.toContinuousMap ht t).restrictScalars ℝ =
      (NormedSpace.exp ((t : ℝ) • multOpCLM ψ)).restrictScalars ℝ := by
    have ht_eq := DFunLike.congr_fun hsemi t
    rw [multSemigroup_coe_eq,
      TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_apply A t] at ht_eq
    have hexp := restrictScalars_exp ((t : ℝ) • multOpCLM ψ)
    rw [ContinuousLinearMap.restrictScalars_smul] at hexp
    exact ht_eq.trans hexp.symm
  ext1 s
  exact DFunLike.congr_fun hreal_eq s

/-- The multiplication semigroup induced by `ψ : CbCentreSOT Ω E` is operator-norm continuous. -/
theorem multSemigroupOp_continuous_of_cb (ψ : CbCentreSOT Ω E) :
    Continuous fun t : ℝ≥0 ↦ multSemigroupOp ψ.toContinuousMap (pointwiseExp_bdd_of_cb ψ) t := by
  simp_rw [multSemigroupOp_eq_exp_of_cb]
  have hcont : Continuous fun t : ℝ≥0 ↦
      NormedSpace.exp (((t : ℝ) : ℂ) • multOpCLM ψ) :=
    (differentiable_exp_smul_const ℂ (multOpCLM ψ)).continuous.comp
      (Complex.continuous_ofReal.comp NNReal.continuous_coe)
  simpa only [Complex.coe_smul] using hcont

end CbExponential

/-! ### Uniform Continuity Characterization (`prop:msg1` (ii)) -/

section UniformContinuity

attribute [local instance 90] ComplexBanachLattice.completeSpace

variable {Ω : Type v} {E : Type u} [TopologicalSpace Ω] [LocallyCompactSpace Ω] [T2Space Ω]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]

/-- The multiplication semigroup `multSemigroup φ ht` is operator-norm continuous on `ℝ≥0` if and
only if `φ` is uniformly operator-norm bounded on `Ω`. -/
theorem multSemigroup_continuous_iff (φ : C(Ω, CentreSOT E))
    (ht : ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1,
      BddAbove (Set.range fun x : Ω ↦
        ‖NormedSpace.exp (t₀ • ((φ x).toCentre : E →L[ℂ] E))‖)) :
    Continuous (fun t : ℝ≥0 ↦ multSemigroup φ ht t) ↔
      ∃ C : ℝ, ∀ x : Ω, ‖((φ x).toCentre : E →L[ℂ] E)‖ ≤ C := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.continuous_iff_domain_eq_top]
  have hdom : (multSemigroup φ ht).domain = ⊤ ↔ (multOp φ).domain = ⊤ := by
    simp only [Submodule.eq_top_iff', mem_multSemigroup_domain_iff]
  rw [hdom, multOp_domain_eq_top_iff]

/-- The multiplication semigroup `(T_φ(t))_{t ≥ 0}` is operator-norm continuous as `ℂ`-linear
operators on `C₀(Ω, E)` if and only if `φ` is uniformly bounded on `Ω`. -/
theorem multSemigroupOp_continuous_iff (φ : C(Ω, CentreSOT E))
    (ht : ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1,
      BddAbove (Set.range fun x : Ω ↦
        ‖NormedSpace.exp (t₀ • ((φ x).toCentre : E →L[ℂ] E))‖)) :
    Continuous (fun t : ℝ≥0 ↦ multSemigroupOp φ ht t) ↔
      ∃ C : ℝ, ∀ x : Ω, ‖((φ x).toCentre : E →L[ℂ] E)‖ ≤ C := by
  let f := ContinuousLinearMap.restrictScalarsIsometry ℂ C₀(Ω, E) C₀(Ω, E) ℝ ℝ
  have hcomp : f ∘ (fun t : ℝ≥0 ↦ multSemigroupOp φ ht t) = fun t : ℝ≥0 ↦ multSemigroup φ ht t := by
    ext1 t
    exact (multSemigroup_coe_eq φ ht t).symm
  rw [f.isometry.isUniformInducing.isInducing.continuous_iff, hcomp]
  exact multSemigroup_continuous_iff φ ht

/-- Operator-norm continuity of `multSemigroupOp φ ht` at `t = 0` is equivalent to uniform
operator-norm boundedness of `φ` on `Ω`. -/
theorem multSemigroupOp_continuousAt_zero_opNorm_iff (φ : C(Ω, CentreSOT E))
    (ht : ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1,
      BddAbove (Set.range fun x : Ω ↦
        ‖NormedSpace.exp (t₀ • ((φ x).toCentre : E →L[ℂ] E))‖)) :
    ContinuousAt (fun t : ℝ≥0 ↦ multSemigroupOp φ ht t) 0 ↔
      ∃ C : ℝ, ∀ x : Ω, ‖((φ x).toCentre : E →L[ℂ] E)‖ ≤ C := by
  let f := ContinuousLinearMap.restrictScalarsIsometry ℂ C₀(Ω, E) C₀(Ω, E) ℝ ℝ
  have hcomp : f ∘ (fun t : ℝ≥0 ↦ multSemigroupOp φ ht t) = fun t : ℝ≥0 ↦ multSemigroup φ ht t := by
    ext1 t
    exact (multSemigroup_coe_eq φ ht t).symm
  rw [f.isometry.isUniformInducing.isInducing.continuousAt_iff, hcomp,
    TauCeti.Semigroups.StronglyContinuousSemigroup.continuousAt_zero_iff_domain_eq_top]
  have hdom : (multSemigroup φ ht).domain = ⊤ ↔ (multOp φ).domain = ⊤ := by
    simp only [Submodule.eq_top_iff', mem_multSemigroup_domain_iff]
  rw [hdom, multOp_domain_eq_top_iff]

end UniformContinuity

end Papers.arxiv_2510_03607
