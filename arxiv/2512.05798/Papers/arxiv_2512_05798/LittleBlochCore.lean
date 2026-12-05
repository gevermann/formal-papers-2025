module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanha Behera, Junming Liu, P. Muthukumar,
   "Multiplicative operators on analytic function spaces", arXiv:2512.05798 (v1),
   https://arxiv.org/abs/2512.05798v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05798.BlochSpaceCore

import Mathlib.Analysis.Complex.TaylorSeries

/-!
# The Little Bloch Space $\mathcal{B}_0$, Polynomial Density, and Madigan–Matheson

Develops the little Bloch Banach space `LittleBlochSpace` ($\mathcal{B}_0$) on the open unit disc
`Metric.ball (0 : ℂ) 1`, polynomial density via radial dilations and Taylor partial sums, bounded
polynomial multipliers, and the Madigan–Matheson composition-operator criterion in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2512_05798.SatisfiesLittleBloch`,
  `Papers.arxiv_2512_05798.littleBlochSubmodule`,
  `Papers.arxiv_2512_05798.isClosed_littleBlochSubmodule`,
  `Papers.arxiv_2512_05798.LittleBlochSpace`,
  `Papers.arxiv_2512_05798.littleBlochSubmodule_eq_topologicalClosure_polynomials`,
  `Papers.arxiv_2512_05798.dense_range_ofPolynomial_littleBloch`,
  `Papers.arxiv_2512_05798.topologicalClosure_span_monomial_littleBloch`,
  `Papers.arxiv_2512_05798.littleBlochPolyMulCLM`,
  `Papers.arxiv_2512_05798.satisfiesLittleBloch_iff_forall_diskBlochCompOp`,
  `Papers.arxiv_2512_05798.littleBlochCompOp`.

## Source correspondence

* `Multiplicative_operators_5-12-2025.tex`:
  Section 4 little Bloch results (lines 514–565) and Section 6 remark (line 801).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_05798

open Complex Filter Metric Set Topology
open scoped ComplexConjugate Real

/-! ### The Little Bloch Space $\mathcal{B}_0$ -/

/-- Vanishing boundary Bloch condition: `f : ℂ → ℂ` satisfies `SatisfiesLittleBloch f` if
`(1 - ‖z‖ ^ 2) * ‖deriv f z‖ → 0` as `‖z‖ → 1⁻` inside `Metric.ball (0 : ℂ) 1`. -/
def SatisfiesLittleBloch (f : ℂ → ℂ) : Prop :=
  ∀ ε > 0, ∃ r < (1 : ℝ), ∀ z ∈ ball (0 : ℂ) 1, r ≤ ‖z‖ →
    (1 - ‖z‖ ^ 2) * ‖deriv f z‖ < ε

/-- Definitional unfolding of `SatisfiesLittleBloch`. -/
lemma satisfiesLittleBloch_def (f : ℂ → ℂ) :
    SatisfiesLittleBloch f ↔ ∀ ε > 0, ∃ r < (1 : ℝ), ∀ z ∈ ball (0 : ℂ) 1, r ≤ ‖z‖ →
      (1 - ‖z‖ ^ 2) * ‖deriv f z‖ < ε := Iff.rfl

/-- Simp unfolding of `SatisfiesLittleBloch`. -/
@[simp, grind =] lemma satisfiesLittleBloch_iff {f : ℂ → ℂ} :
    SatisfiesLittleBloch f ↔ ∀ ε > 0, ∃ r < (1 : ℝ), ∀ z ∈ ball (0 : ℂ) 1, r ≤ ‖z‖ →
      (1 - ‖z‖ ^ 2) * ‖deriv f z‖ < ε := Iff.rfl

/-- Filter-limit characterization of `SatisfiesLittleBloch` along `‖z‖ → 1⁻`. -/
theorem satisfiesLittleBloch_iff_tendsto {f : ℂ → ℂ} :
    SatisfiesLittleBloch f ↔
      Tendsto (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) * ‖deriv f z‖)
        (Filter.comap norm (nhdsWithin 1 (Iio 1))) (𝓝 0) := by
  constructor
  · intro hf
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨r, hr1, hr⟩ := hf ε hε
    rw [Filter.eventually_iff_exists_mem]
    refine ⟨norm ⁻¹' Ioo r 1, Filter.mem_comap.mpr ⟨Ioo r 1, Ioo_mem_nhdsLT hr1, Subset.rfl⟩,
      fun z hz ↦ ?_⟩
    have hzb : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz.2
    have hnn : 0 ≤ (1 - ‖z‖ ^ 2) * ‖deriv f z‖ :=
      mul_nonneg (one_sub_sq_pos_of_mem hzb).le (norm_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact hr z hzb hz.1.le
  · intro ht ε hε
    have hev := (Metric.tendsto_nhds.mp ht) ε hε
    rw [Filter.eventually_comap] at hev
    obtain ⟨t, ht_mem, hsub⟩ := hev.exists_mem
    obtain ⟨l, hl1, hlt⟩ := (nhdsLT_basis 1).mem_iff.mp ht_mem
    refine ⟨(l + 1) / 2, by linarith, fun z hz hrz ↦ ?_⟩
    have hz_mem : ‖z‖ ∈ t := hlt ⟨by linarith, mem_ball_zero_iff.mp hz⟩
    have hdist := hsub ‖z‖ hz_mem z rfl
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans_lt hdist

/-- Congruence of `SatisfiesLittleBloch` under agreement on `Metric.ball (0 : ℂ) 1`. -/
lemma SatisfiesLittleBloch.congr {f g : ℂ → ℂ} (hf : SatisfiesLittleBloch f)
    (heq : EqOn f g (ball (0 : ℂ) 1)) : SatisfiesLittleBloch g := fun ε hε ↦ by
  obtain ⟨r, hr1, hr⟩ := hf ε hε
  refine ⟨r, hr1, fun z hz hrz ↦ ?_⟩
  rw [Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, fun _ hw ↦ (heq hw).symm⟩)]
  exact hr z hz hrz

/-- Every holomorphic function on `Metric.ball (0 : ℂ) 1` satisfying `SatisfiesLittleBloch`
automatically satisfies `Complex.SatisfiesBlochBound`. -/
lemma SatisfiesLittleBloch.satisfiesBlochBound {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hf : SatisfiesLittleBloch f) :
    SatisfiesBlochBound f := by
  obtain ⟨r₀, hr₀1, hr₀⟩ := hf 1 one_pos
  let R : ℝ := max r₀ 0
  have hR0 : 0 ≤ R := le_max_right _ _
  have hR1 : R < 1 := max_lt hr₀1 one_pos
  have hcont : ContinuousOn (fun z ↦ ‖deriv f z‖) (closedBall (0 : ℂ) R) :=
    ((hf_diff.analyticOnNhd isOpen_ball).deriv.continuousOn.mono
      (closedBall_subset_ball hR1)).norm
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).bddAbove_image hcont
  refine ⟨max (max M 0) 1, fun z hz ↦ ?_⟩
  by_cases hzr : ‖z‖ ≤ R
  · have h1 : ‖deriv f z‖ ≤ max M 0 :=
      (hM ⟨z, mem_closedBall_zero_iff.mpr hzr, rfl⟩).trans (le_max_left M 0)
    have h2 : (1 - ‖z‖ ^ 2) * ‖deriv f z‖ ≤ max M 0 := by
      nlinarith [one_sub_sq_pos_of_mem hz, sq_nonneg ‖z‖, norm_nonneg (deriv f z)]
    exact h2.trans (le_max_left _ _)
  · have hr_le : r₀ ≤ ‖z‖ := (le_max_left r₀ 0).trans (not_le.mp hzr).le
    exact (hr₀ z hz hr_le).le.trans (le_max_right _ _)

/-- The little Bloch subspace `{f : Complex.DiskBlochSpace | SatisfiesLittleBloch f}` as a
`ℂ`-submodule of `Complex.DiskBlochSpace`. -/
noncomputable def littleBlochSubmodule : Submodule ℂ DiskBlochSpace where
  carrier := {f : DiskBlochSpace | SatisfiesLittleBloch f}
  zero_mem' := fun ε hε ↦ ⟨0, one_pos, fun z _ _ ↦ by
    change (1 - ‖z‖ ^ 2) * ‖deriv (fun _ : ℂ ↦ (0 : ℂ)) z‖ < ε; simpa using hε⟩
  add_mem' {f g} hf hg := fun ε hε ↦ by
    obtain ⟨r₁, hr₁1, hr₁⟩ := hf (ε / 2) (half_pos hε)
    obtain ⟨r₂, hr₂1, hr₂⟩ := hg (ε / 2) (half_pos hε)
    refine ⟨max r₁ r₂, max_lt hr₁1 hr₂1, fun z hz hrz ↦ ?_⟩
    have hdf := f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
    have hdg := g.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
    change (1 - ‖z‖ ^ 2) * ‖deriv (fun w ↦ f w + g w) z‖ < ε
    rw [deriv_fun_add hdf hdg]
    have htri := norm_add_le (deriv f z) (deriv g z)
    nlinarith [one_sub_sq_pos_of_mem hz, hr₁ z hz ((le_max_left _ _).trans hrz),
      hr₂ z hz ((le_max_right _ _).trans hrz)]
  smul_mem' c {f} hf := fun ε hε ↦ by
    by_cases hc : c = 0
    · refine ⟨0, one_pos, fun z _ _ ↦ ?_⟩
      subst hc; change (1 - ‖z‖ ^ 2) * ‖deriv (fun w ↦ (0 : ℂ) * f w) z‖ < ε; simpa using hε
    · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      obtain ⟨r, hr1, hr⟩ := hf (ε / ‖c‖) (div_pos hε hcpos)
      refine ⟨r, hr1, fun z hz hrz ↦ ?_⟩
      have hdf := f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
      change (1 - ‖z‖ ^ 2) * ‖deriv (fun w ↦ c * f w) z‖ < ε
      rw [deriv_const_mul c hdf, norm_mul,
        show (1 - ‖z‖ ^ 2) * (‖c‖ * ‖deriv f z‖) = ‖c‖ * ((1 - ‖z‖ ^ 2) * ‖deriv f z‖) by ring]
      exact (mul_lt_mul_of_pos_left (hr z hz hrz) hcpos).trans_eq (mul_div_cancel₀ ε hcpos.ne')

/-- Membership characterization for `littleBlochSubmodule`. -/
@[simp, grind =] lemma mem_littleBlochSubmodule_iff {f : DiskBlochSpace} :
    f ∈ littleBlochSubmodule ↔ SatisfiesLittleBloch f := Iff.rfl

/-- `littleBlochSubmodule` is a closed subspace of `Complex.DiskBlochSpace`. -/
theorem isClosed_littleBlochSubmodule :
    IsClosed (littleBlochSubmodule : Set DiskBlochSpace) := by
  rw [← closure_subset_iff_isClosed]
  intro f hf ε hε
  obtain ⟨g, hg_mem, hfg⟩ := Metric.mem_closure_iff.mp hf (ε / 2) (half_pos hε)
  obtain ⟨r, hr1, hr⟩ := hg_mem (ε / 2) (half_pos hε)
  refine ⟨r, hr1, fun z hz hrz ↦ ?_⟩
  have hdf := f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
  have hdg := g.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
  have hdiff : (1 - ‖z‖ ^ 2) * ‖deriv f z - deriv g z‖ < ε / 2 := by
    have hbd := (f - g).one_sub_sq_mul_norm_deriv_le hz
    rw [show ⇑(f - g) = fun w ↦ f w - g w from rfl, deriv_fun_sub hdf hdg] at hbd
    exact hbd.trans_lt (by simpa [dist_eq_norm] using hfg)
  have htri : ‖deriv f z‖ ≤ ‖deriv f z - deriv g z‖ + ‖deriv g z‖ := by
    simpa using norm_add_le (deriv f z - deriv g z) (deriv g z)
  nlinarith [one_sub_sq_pos_of_mem hz, hr z hz hrz]

/-- The little Bloch Banach space $\mathcal{B}_0(\mathbb{D})$ of holomorphic functions on
`Metric.ball (0 : ℂ) 1` in `Complex.DiskBlochSpace` satisfying `SatisfiesLittleBloch`. -/
structure LittleBlochSpace where
  /-- Underlying function in `Complex.DiskBlochSpace`. -/
  toBloch : DiskBlochSpace
  /-- Proof that `toBloch` satisfies the vanishing boundary Bloch condition. -/
  satisfiesLittleBloch' : SatisfiesLittleBloch toBloch

namespace LittleBlochSpace

/-- Function-like coercion evaluating `f : LittleBlochSpace` on `ℂ`. -/
instance instFunLike : FunLike LittleBlochSpace ℂ ℂ where
  coe f := f.toBloch
  coe_injective f g h := by
    cases f; cases g; congr; exact DFunLike.coe_injective h

/-- Coercion compatibility between `LittleBlochSpace` and `Complex.DiskBlochSpace`. -/
@[simp, grind =] lemma coe_toBloch (f : LittleBlochSpace) :
    (f.toBloch : ℂ → ℂ) = (f : ℂ → ℂ) := rfl

/-- Pointwise extensionality on `ℂ` for `LittleBlochSpace`. -/
@[ext] theorem ext {f g : LittleBlochSpace} (h : ∀ z : ℂ, f z = g z) : f = g :=
  DFunLike.ext f g h

/-- Extensionality via `toBloch` equality. -/
theorem ext_toBloch {f g : LittleBlochSpace} (h : f.toBloch = g.toBloch) : f = g :=
  ext fun z ↦ DFunLike.congr_fun h z

/-- Extensionality on `Metric.ball (0 : ℂ) 1` for `LittleBlochSpace`. -/
theorem ext_on_ball {f g : LittleBlochSpace} (h : ∀ z ∈ ball (0 : ℂ) 1, f z = g z) : f = g :=
  ext_toBloch (DiskBlochSpace.ext_on_ball h)

/-- Normalization of `f : LittleBlochSpace` to `0` outside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =] lemma apply_eq_zero_of_notMem (f : LittleBlochSpace) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) : f z = 0 :=
  f.toBloch.apply_eq_zero_of_notMem hz

/-- Holomorphicity of `f : LittleBlochSpace` on `Metric.ball (0 : ℂ) 1`. -/
lemma differentiableOn (f : LittleBlochSpace) : DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
  f.toBloch.differentiableOn

/-- Analyticity of `f : LittleBlochSpace` on `Metric.ball (0 : ℂ) 1`. -/
lemma analyticOnNhd (f : LittleBlochSpace) : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1) :=
  f.toBloch.analyticOnNhd

/-- Every `f : LittleBlochSpace` satisfies `SatisfiesLittleBloch`. -/
lemma satisfiesLittleBloch (f : LittleBlochSpace) : SatisfiesLittleBloch f :=
  f.satisfiesLittleBloch'

/-- Membership of `f.toBloch` in `littleBlochSubmodule`. -/
lemma toBloch_mem_submodule (f : LittleBlochSpace) : f.toBloch ∈ littleBlochSubmodule :=
  f.satisfiesLittleBloch'

/-- Construct an element of `LittleBlochSpace` from a holomorphic function on
`Metric.ball (0 : ℂ) 1` satisfying `SatisfiesLittleBloch`. -/
noncomputable def mkOfDifferentiableOn (g : ℂ → ℂ)
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_little : SatisfiesLittleBloch g) : LittleBlochSpace where
  toBloch := DiskBlochSpace.mkOfDifferentiableOn g hg_diff
    (hg_little.satisfiesBlochBound hg_diff)
  satisfiesLittleBloch' := hg_little.congr fun _ hz ↦
    (DiskBlochSpace.mkOfDifferentiableOn_of_mem _ _ _ hz).symm

/-- Definitional unfolding of `LittleBlochSpace.mkOfDifferentiableOn`. -/
lemma mkOfDifferentiableOn_def (g : ℂ → ℂ)
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_little : SatisfiesLittleBloch g) :
    (mkOfDifferentiableOn g hg_diff hg_little).toBloch =
      DiskBlochSpace.mkOfDifferentiableOn g hg_diff
        (hg_little.satisfiesBlochBound hg_diff) := rfl

/-- Pointwise evaluation of `LittleBlochSpace.mkOfDifferentiableOn` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =] lemma mkOfDifferentiableOn_of_mem (g : ℂ → ℂ)
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_little : SatisfiesLittleBloch g) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    mkOfDifferentiableOn g hg_diff hg_little z = g z := by
  change DiskBlochSpace.mkOfDifferentiableOn g hg_diff
    (hg_little.satisfiesBlochBound hg_diff) z = g z
  exact DiskBlochSpace.mkOfDifferentiableOn_of_mem _ _ _ hz

/-- Zero element of `LittleBlochSpace`. -/
noncomputable instance instZero : Zero LittleBlochSpace where
  zero := ⟨0, littleBlochSubmodule.zero_mem⟩

/-- Addition on `LittleBlochSpace`. -/
noncomputable instance instAdd : Add LittleBlochSpace where
  add f g := ⟨f.toBloch + g.toBloch, littleBlochSubmodule.add_mem f.2 g.2⟩

/-- Negation on `LittleBlochSpace`. -/
noncomputable instance instNeg : Neg LittleBlochSpace where
  neg f := ⟨-f.toBloch, littleBlochSubmodule.neg_mem f.2⟩

/-- Subtraction on `LittleBlochSpace`. -/
noncomputable instance instSub : Sub LittleBlochSpace where
  sub f g := ⟨f.toBloch - g.toBloch, littleBlochSubmodule.sub_mem f.2 g.2⟩

/-- Complex scalar multiplication on `LittleBlochSpace`. -/
noncomputable instance instSMulComplex : SMul ℂ LittleBlochSpace where
  smul c f := ⟨c • f.toBloch, littleBlochSubmodule.smul_mem c f.2⟩

/-- Real scalar multiplication on `LittleBlochSpace`. -/
noncomputable instance instSMulReal : SMul ℝ LittleBlochSpace where
  smul r f := (r : ℂ) • f

@[simp, grind =] lemma toBloch_zero : (0 : LittleBlochSpace).toBloch = 0 := rfl
@[simp, grind =] lemma toBloch_add (f g : LittleBlochSpace) :
    (f + g).toBloch = f.toBloch + g.toBloch := rfl
@[simp, grind =] lemma toBloch_neg (f : LittleBlochSpace) : (-f).toBloch = -f.toBloch := rfl
@[simp, grind =] lemma toBloch_sub (f g : LittleBlochSpace) :
    (f - g).toBloch = f.toBloch - g.toBloch := rfl
@[simp, grind =] lemma toBloch_smul (c : ℂ) (f : LittleBlochSpace) :
    (c • f).toBloch = c • f.toBloch := rfl
@[simp, grind =] lemma toBloch_real_smul (r : ℝ) (f : LittleBlochSpace) :
    (r • f).toBloch = (r : ℂ) • f.toBloch := rfl
@[simp, grind =] lemma zero_apply (z : ℂ) : (0 : LittleBlochSpace) z = 0 := rfl
@[simp, grind =] lemma add_apply (f g : LittleBlochSpace) (z : ℂ) : (f + g) z = f z + g z := rfl
@[simp, grind =] lemma neg_apply (f : LittleBlochSpace) (z : ℂ) : (-f) z = -f z := rfl
@[simp, grind =] lemma sub_apply (f g : LittleBlochSpace) (z : ℂ) : (f - g) z = f z - g z := rfl
@[simp, grind =] lemma smul_apply (c : ℂ) (f : LittleBlochSpace) (z : ℂ) : (c • f) z = c * f z :=
  rfl

/-- Additive commutative group structure on `LittleBlochSpace`. -/
noncomputable instance instAddCommGroup : AddCommGroup LittleBlochSpace where
  add_assoc _ _ _ := ext_toBloch (add_assoc _ _ _)
  zero_add _ := ext_toBloch (zero_add _)
  add_zero _ := ext_toBloch (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := ext_toBloch (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext_toBloch (sub_eq_add_neg _ _)
  add_comm _ _ := ext_toBloch (add_comm _ _)

/-- Normed additive commutative group structure on `LittleBlochSpace` induced isometrically by
`Complex.DiskBlochSpace`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup LittleBlochSpace where
  toAddCommGroup := instAddCommGroup
  norm f := ‖f.toBloch‖
  dist f g := dist f.toBloch g.toBloch
  dist_self f := dist_self f.toBloch
  dist_comm f g := dist_comm f.toBloch g.toBloch
  dist_triangle f g h := dist_triangle f.toBloch g.toBloch h.toBloch
  eq_of_dist_eq_zero h := ext_toBloch (eq_of_dist_eq_zero h)
  dist_eq f g := by
    change dist f.toBloch g.toBloch = ‖-f.toBloch + g.toBloch‖
    rw [dist_comm, dist_eq_norm, sub_eq_neg_add, add_comm]

/-- Norm compatibility `‖f.toBloch‖ = ‖f‖` on `LittleBlochSpace`. -/
@[simp, grind =] lemma norm_toBloch (f : LittleBlochSpace) : ‖f.toBloch‖ = ‖f‖ := rfl

/-- Definitional norm formula on `LittleBlochSpace`. -/
lemma norm_def (f : LittleBlochSpace) : ‖f‖ = ‖f 0‖ + f.toBloch.seminorm := rfl

/-- Complex normed vector space structure on `LittleBlochSpace`. -/
noncomputable instance instNormedSpaceComplex : NormedSpace ℂ LittleBlochSpace where
  one_smul _ := ext_toBloch (one_smul _ _)
  mul_smul _ _ _ := ext_toBloch (mul_smul _ _ _)
  smul_zero _ := ext_toBloch (smul_zero _)
  smul_add _ _ _ := ext_toBloch (smul_add _ _ _)
  add_smul _ _ _ := ext_toBloch (add_smul _ _ _)
  zero_smul _ := ext_toBloch (zero_smul ℂ _)
  norm_smul_le c f := norm_smul_le c f.toBloch

/-- Real normed vector space structure on `LittleBlochSpace`. -/
noncomputable instance instNormedSpaceReal : NormedSpace ℝ LittleBlochSpace where
  one_smul _ := ext_toBloch (by simp)
  mul_smul r s f := ext_toBloch (by simp [mul_smul])
  smul_zero r := ext_toBloch (by simp)
  smul_add r f g := ext_toBloch (by simp [smul_add])
  add_smul r s f := ext_toBloch (by simp [add_smul])
  zero_smul f := ext_toBloch (by simp)
  norm_smul_le r f := by
    change ‖(r : ℂ) • f.toBloch‖ ≤ ‖r‖ * ‖f.toBloch‖
    simpa [Complex.norm_real] using norm_smul_le (r : ℂ) f.toBloch

/-- Scalar tower compatibility on `LittleBlochSpace`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ LittleBlochSpace where
  smul_assoc r c f := ext_toBloch (by
    change ((r : ℂ) * c) • f.toBloch = (r : ℂ) • (c • f.toBloch)
    rw [mul_smul])

/-- Isometric `ℂ`-linear equivalence between `LittleBlochSpace` and `littleBlochSubmodule`. -/
noncomputable def equivSubmodule : LittleBlochSpace ≃ₗᵢ[ℂ] littleBlochSubmodule where
  toFun f := ⟨f.toBloch, f.satisfiesLittleBloch'⟩
  invFun g := ⟨g.1, g.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- Isometric linear embedding of `LittleBlochSpace` into `Complex.DiskBlochSpace`. -/
noncomputable def toBlochLI : LittleBlochSpace →ₗᵢ[ℂ] DiskBlochSpace where
  toFun := toBloch
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- Continuous linear isometric inclusion `LittleBlochSpace →L[ℂ] Complex.DiskBlochSpace`. -/
noncomputable def toBlochCLM : LittleBlochSpace →L[ℂ] DiskBlochSpace :=
  toBlochLI.toContinuousLinearMap

@[simp, grind =] lemma toBlochCLM_apply (f : LittleBlochSpace) : toBlochCLM f = f.toBloch := rfl

/-- Completeness of `LittleBlochSpace` (closed subspace of the Banach space `DiskBlochSpace`). -/
instance instCompleteSpace : CompleteSpace LittleBlochSpace := by
  have hclosed : IsClosed (littleBlochSubmodule : Set DiskBlochSpace) :=
    isClosed_littleBlochSubmodule
  have : CompleteSpace littleBlochSubmodule := hclosed.completeSpace_coe
  exact (completeSpace_iff_isComplete_range
    equivSubmodule.isometry.isUniformEmbedding.isUniformInducing).mpr
    (by rw [equivSubmodule.surjective.range_eq]; exact isComplete_univ)

lemma satisfiesLittleBloch_eval_poly (P : Polynomial ℂ) :
    SatisfiesLittleBloch (ofPolynomialBloch P) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).bddAbove_image
    P.derivative.continuous.norm.continuousOn
  intro ε hε
  let K : ℝ := max M 0 + 1
  have hK : 0 < K := by dsimp [K]; positivity
  let δ : ℝ := min (1 / 2) (ε / (2 * K))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  refine ⟨1 - δ, by linarith, fun z hz hrz ↦ ?_⟩
  rw [deriv_ofPolynomialBloch_of_mem P hz]
  have hbd : ‖P.derivative.eval z‖ < K := by
    have := (hM ⟨z, ball_subset_closedBall hz, rfl⟩).trans (le_max_left M 0)
    dsimp [K]; linarith
  have h1mr : 1 - ‖z‖ ^ 2 ≤ 2 * δ := by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have : 1 - ‖z‖ ≤ δ := by linarith
    nlinarith [norm_nonneg z]
  have h2δ_pos : 0 < 2 * δ := by positivity
  calc (1 - ‖z‖ ^ 2) * ‖P.derivative.eval z‖
      ≤ (2 * δ) * ‖P.derivative.eval z‖ := mul_le_mul_of_nonneg_right h1mr (norm_nonneg _)
    _ < (2 * δ) * K := mul_lt_mul_of_pos_left hbd h2δ_pos
    _ ≤ (2 * (ε / (2 * K))) * K :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
          hK.le
    _ = ε := by field_simp [hK.ne']

/-- Canonical embedding of complex polynomials into `LittleBlochSpace`. -/
noncomputable def ofPolynomial (P : Polynomial ℂ) : LittleBlochSpace :=
  ⟨ofPolynomialBloch P, satisfiesLittleBloch_eval_poly P⟩

/-- Definitional unfolding of `LittleBlochSpace.ofPolynomial`. -/
lemma ofPolynomial_def (P : Polynomial ℂ) :
    (ofPolynomial P).toBloch = ofPolynomialBloch P := rfl

@[simp, grind =] lemma toBloch_ofPolynomial (P : Polynomial ℂ) :
    (ofPolynomial P).toBloch = ofPolynomialBloch P := rfl

/-- Pointwise evaluation of `LittleBlochSpace.ofPolynomial` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =] lemma ofPolynomial_apply_of_mem (P : Polynomial ℂ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : ofPolynomial P z = P.eval z :=
  ofPolynomialBloch_apply_of_mem P hz

/-- `ℂ`-linear embedding of `Polynomial ℂ` into `LittleBlochSpace`. -/
noncomputable def ofPolynomialLM : Polynomial ℂ →ₗ[ℂ] LittleBlochSpace where
  toFun := ofPolynomial
  map_add' P Q := ext_toBloch (ofPolynomialBlochLM.map_add P Q)
  map_smul' c P := ext_toBloch (ofPolynomialBlochLM.map_smul c P)

@[simp, grind =] lemma ofPolynomialLM_apply (P : Polynomial ℂ) :
    ofPolynomialLM P = ofPolynomial P := rfl

/-- The monomial $z \mapsto z^n$ in `LittleBlochSpace`. -/
noncomputable def monomial (n : ℕ) : LittleBlochSpace :=
  ofPolynomial (Polynomial.X ^ n)

/-- Identification `(monomial n).toBloch = Complex.DiskBlochSpace.monomial n`. -/
@[simp, grind =] lemma toBloch_monomial (n : ℕ) :
    (monomial n).toBloch = DiskBlochSpace.monomial n :=
  DiskBlochSpace.ext_on_ball fun z hz ↦ by simp [monomial, hz]

/-- Pointwise evaluation of `LittleBlochSpace.monomial` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =] lemma monomial_apply_of_mem (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    monomial n z = z ^ n := by simp [monomial, hz]

/-- Norm bound `‖LittleBlochSpace.monomial n‖ ≤ 1` for all `n : ℕ`. -/
theorem norm_monomial_le_one (n : ℕ) : ‖monomial n‖ ≤ 1 := by
  rw [← norm_toBloch, toBloch_monomial]; exact norm_monomial_bloch_le_one n

/-- Monomial expansion of `LittleBlochSpace.ofPolynomial P`. -/
lemma ofPolynomial_eq_sum_monomial (P : Polynomial ℂ) :
    ofPolynomial P = ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k • monomial k := by
  refine ext_toBloch ?_
  have hsum : ∀ s : Finset ℕ,
      (∑ k ∈ s, P.coeff k • monomial k).toBloch =
        ∑ k ∈ s, P.coeff k • DiskBlochSpace.monomial k := fun s ↦ by
    have hm := map_sum toBlochCLM.toLinearMap (fun k ↦ P.coeff k • monomial k) s
    simpa only [ContinuousLinearMap.coe_coe, toBlochCLM_apply, map_smul, toBloch_monomial]
      using hm
  rw [toBloch_ofPolynomial, hsum, ofPolynomialBloch_eq_sum_monomial]

/-- Nontriviality of `LittleBlochSpace`. -/
instance instNontrivial : Nontrivial LittleBlochSpace where
  exists_pair_ne := ⟨monomial 0, 0, fun h ↦ by
    have h0 := DFunLike.congr_fun h 0
    simp [monomial_apply_of_mem 0 (mem_ball_self one_pos)] at h0⟩

/-- Continuous point evaluation functional $f \mapsto f(z)$ on `LittleBlochSpace`. -/
noncomputable def evalCLM {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : LittleBlochSpace →L[ℂ] ℂ :=
  (DiskBlochSpace.evalCLM hz).comp toBlochCLM

/-- Definitional unfolding of `LittleBlochSpace.evalCLM`. -/
lemma evalCLM_def {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (f : LittleBlochSpace) :
    evalCLM hz f = f z := rfl

@[simp, grind =] lemma evalCLM_apply {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (f : LittleBlochSpace) :
    evalCLM hz f = f z := rfl

/-- Continuous derivative evaluation functional $f \mapsto f'(z)$ on `LittleBlochSpace`. -/
noncomputable def derivEvalCLM {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : LittleBlochSpace →L[ℂ] ℂ :=
  (DiskBlochSpace.derivEvalCLM hz).comp toBlochCLM

@[simp, grind =] lemma derivEvalCLM_apply {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (f : LittleBlochSpace) : derivEvalCLM hz f = deriv f z := rfl

/-- Continuous `n`-th Taylor coefficient functional $f \mapsto f^{(n)}(0) / n!$ on
`LittleBlochSpace`. -/
noncomputable def taylorCoeffCLM (n : ℕ) : LittleBlochSpace →L[ℂ] ℂ :=
  (DiskBlochSpace.taylorCoeffCLM n).comp toBlochCLM

@[simp, grind =] lemma taylorCoeffCLM_apply (n : ℕ) (f : LittleBlochSpace) :
    taylorCoeffCLM n f = (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 := rfl

end LittleBlochSpace

/-! ### Polynomial density, polynomial multipliers, and Madigan–Matheson on $\mathcal{B}_0$ -/

private lemma radDil_mapsTo {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    MapsTo (fun z : ℂ ↦ (s : ℂ) * z) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hs0]
  exact (mul_le_of_le_one_right hs0 (mem_ball_zero_iff.mp hz).le).trans_lt hs1

private noncomputable def blochRadDil {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (f : DiskBlochSpace) : DiskBlochSpace :=
  diskBlochCompOp ((differentiable_id.const_mul (s : ℂ)).differentiableOn)
    (radDil_mapsTo hs0 hs1) f

private lemma blochRadDil_apply_of_mem {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (f : DiskBlochSpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    blochRadDil hs0 hs1 f z = f ((s : ℂ) * z) :=
  diskBlochCompOp_apply_of_mem _ _ f hz

private lemma exists_radDil_approx_of_littleBloch {f : DiskBlochSpace}
    (hf : f ∈ littleBlochSubmodule) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1), ‖blochRadDil hs0.le hs1 f - f‖ < ε := by
  obtain ⟨r₀, hr₀1, hr₀⟩ := hf (ε / 4) (by positivity)
  let r : ℝ := max r₀ (1 / 4)
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hr1 : r < 1 := max_lt hr₀1 (by norm_num)
  let R : ℝ := Real.sqrt r
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hr_pos
  have hR1 : R < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt hr_pos.le hr1
  have hr_le_R : r ≤ R := by
    have : R ≤ 1 := hR1.le
    have h2 := mul_le_mul_of_nonneg_left this hR_pos.le
    rwa [Real.mul_self_sqrt hr_pos.le, mul_one] at h2
  have hdf_cont : ContinuousOn (deriv f) (closedBall (0 : ℂ) R) :=
    (f.analyticOnNhd.deriv.continuousOn).mono (closedBall_subset_ball hR1)
  have hdf_uc : UniformContinuousOn (deriv f) (closedBall (0 : ℂ) R) :=
    (isCompact_closedBall (0 : ℂ) R).uniformContinuousOn_of_continuous hdf_cont
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp hdf_uc (ε / 4) (by positivity)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).bddAbove_image hdf_cont.norm
  let K : ℝ := max M 0 + 1
  have hK : 0 < K := by dsimp [K]; positivity
  let s : ℝ := max R (max (1 - δ / 2) (1 - ε / (8 * K)))
  have hs0 : 0 < s := hR_pos.trans_le (le_max_left _ _)
  have hs1 : s < 1 := max_lt hR1 (max_lt (by linarith) (by
    have hdiv : 0 < ε / (8 * K) := div_pos hε (by positivity)
    linarith))
  refine ⟨s, hs0, hs1, ?_⟩
  have hzero : (blochRadDil hs0.le hs1 f - f) 0 = 0 := by
    rw [DiskBlochSpace.sub_apply, blochRadDil_apply_of_mem hs0.le hs1 f (mem_ball_self one_pos),
      mul_zero, sub_self]
  have hle : ‖blochRadDil hs0.le hs1 f - f‖ ≤ ε / 2 := by
    rw [DiskBlochSpace.norm_le_iff, hzero, norm_zero, sub_zero]
    intro z hz
    have maps_sz : (s : ℂ) * z ∈ ball (0 : ℂ) 1 := radDil_mapsTo hs0.le hs1 hz
    have hderiv_sub : deriv (blochRadDil hs0.le hs1 f - f) z =
        (s : ℂ) * deriv f ((s : ℂ) * z) - deriv f z := by
      have heq : EqOn (blochRadDil hs0.le hs1 f - f) (fun w ↦ f ((s : ℂ) * w) - f w)
          (ball (0 : ℂ) 1) := fun w hw ↦ by
        rw [DiskBlochSpace.sub_apply, blochRadDil_apply_of_mem hs0.le hs1 f hw]
      rw [Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, heq⟩)]
      have hlin : HasDerivAt (fun w : ℂ ↦ (s : ℂ) * w) (s : ℂ) z := by
        simpa using (hasDerivAt_id z).const_mul (s : ℂ)
      have hd1 : HasDerivAt (fun w : ℂ ↦ f ((s : ℂ) * w)) (deriv f ((s : ℂ) * z) * (s : ℂ)) z :=
        (f.differentiableOn.differentiableAt
          (isOpen_ball.mem_nhds maps_sz)).hasDerivAt.comp z hlin
      have hd2 := (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
      have hsub := hd1.sub hd2
      convert hsub.deriv using 1; ring
    rw [hderiv_sub]
    by_cases hzR : ‖z‖ ≤ R
    · have hz_cb : z ∈ closedBall (0 : ℂ) R := mem_closedBall_zero_iff.mpr hzR
      have hsz_cb : (s : ℂ) * z ∈ closedBall (0 : ℂ) R := by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg hs0.le]
        exact mul_le_of_le_one_left (norm_nonneg z) hs1.le |>.trans hzR
      have hdist_sz : dist ((s : ℂ) * z) z < δ := by
        rw [dist_eq_norm, show (s : ℂ) * z - z = ((s - 1 : ℝ) : ℂ) * z by push_cast; ring,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
        have h1ms : 1 - s ≤ δ / 2 := by
          have : 1 - δ / 2 ≤ s := (le_max_left _ _).trans (le_max_right _ _)
          linarith
        nlinarith [mem_ball_zero_iff.mp hz]
      have hdiff1 : ‖deriv f ((s : ℂ) * z) - deriv f z‖ < ε / 4 :=
        by simpa [dist_eq_norm] using huc ((s : ℂ) * z) hsz_cb z hz_cb hdist_sz
      have hbdM : ‖deriv f ((s : ℂ) * z)‖ ≤ K := by
        have := (hM ⟨(s : ℂ) * z, hsz_cb, rfl⟩).trans (le_max_left M 0)
        dsimp [K]; linarith
      have h1ms_K : (1 - s) * K ≤ ε / 8 := by
        have : 1 - ε / (8 * K) ≤ s := (le_max_right _ _).trans (le_max_right _ _)
        have hle : 1 - s ≤ ε / (8 * K) := by linarith
        exact (mul_le_mul_of_nonneg_right hle hK.le).trans_eq (by field_simp [hK.ne'])
      have htri : ‖(s : ℂ) * deriv f ((s : ℂ) * z) - deriv f z‖ ≤
          (1 - s) * ‖deriv f ((s : ℂ) * z)‖ + ‖deriv f ((s : ℂ) * z) - deriv f z‖ := by
        have hsplit : (s : ℂ) * deriv f ((s : ℂ) * z) - deriv f z =
            ((s - 1 : ℝ) : ℂ) * deriv f ((s : ℂ) * z) +
              (deriv f ((s : ℂ) * z) - deriv f z) := by push_cast; ring
        rw [hsplit]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
        linarith
      have htot : ‖(s : ℂ) * deriv f ((s : ℂ) * z) - deriv f z‖ ≤ ε / 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hbdM (show 0 ≤ 1 - s by linarith)]
      nlinarith [one_sub_sq_pos_of_mem hz, sq_nonneg ‖z‖,
        norm_nonneg ((s : ℂ) * deriv f ((s : ℂ) * z) - deriv f z)]
    · have hz_gt : R < ‖z‖ := not_le.mp hzR
      have hsR : R ≤ s := le_max_left _ _
      have hsz_ge : r₀ ≤ ‖(s : ℂ) * z‖ := by
        rw [norm_mul, Complex.norm_of_nonneg hs0.le]
        have hprod : R * R ≤ s * ‖z‖ := mul_le_mul hsR hz_gt.le hR_pos.le hs0.le
        rw [Real.mul_self_sqrt hr_pos.le] at hprod
        exact (le_max_left r₀ _).trans hprod
      have hz_ge : r₀ ≤ ‖z‖ := (le_max_left r₀ _).trans (hr_le_R.trans hz_gt.le)
      have hb1 := hr₀ ((s : ℂ) * z) maps_sz hsz_ge
      have hb2 := hr₀ z hz hz_ge
      have hw_le : (1 - ‖z‖ ^ 2) * ‖(s : ℂ) * deriv f ((s : ℂ) * z)‖ ≤
          (1 - ‖(s : ℂ) * z‖ ^ 2) * ‖deriv f ((s : ℂ) * z)‖ := by
        rw [norm_mul, Complex.norm_of_nonneg hs0.le]
        have hs1_le : s ≤ 1 := hs1.le
        have h1 : 1 - ‖z‖ ^ 2 ≤ 1 - ‖(s : ℂ) * z‖ ^ 2 := by
          rw [norm_mul, Complex.norm_of_nonneg hs0.le, mul_pow]
          have : s ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg ‖z‖]
        have h2 : (1 - ‖z‖ ^ 2) * (s * ‖deriv f ((s : ℂ) * z)‖) ≤
            (1 - ‖z‖ ^ 2) * ‖deriv f ((s : ℂ) * z)‖ :=
          mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hs1_le)
            (one_sub_sq_pos_of_mem hz).le
        exact h2.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
      have htri := norm_sub_le ((s : ℂ) * deriv f ((s : ℂ) * z)) (deriv f z)
      nlinarith [one_sub_sq_pos_of_mem hz]
  exact hle.trans_lt (half_lt_self hε)

private lemma exists_poly_approx_of_radDil (f : DiskBlochSpace) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Polynomial ℂ, ‖blochRadDil hs0.le hs1 f - ofPolynomialBloch P‖ < ε := by
  let R : ℝ := (1 + s) / 2
  have hsR : s < R := by dsimp [R]; linarith
  have hR0 : 0 < R := hs0.trans hsR
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hR_mem : (R : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hR0.le]; exact hR1
  have hdf_diff : DifferentiableOn ℂ (deriv f) (ball (0 : ℂ) 1) :=
    f.analyticOnNhd.deriv.differentiableOn
  have hsum_R : Summable (fun k : ℕ ↦
      (k.factorial : ℂ)⁻¹ * iteratedDeriv k (deriv f) 0 * (R : ℂ) ^ k) :=
    ((Complex.hasSum_taylorSeries_on_ball hdf_diff hR_mem).congr_fun fun k ↦ by
      simp only [sub_zero, smul_eq_mul]; ring).summable
  obtain ⟨M, hM⟩ := hsum_R.norm.tendsto_atTop_zero.bddAbove_range
  let C : ℝ := max M 0 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  let q : ℝ := s / R
  have hq0 : 0 ≤ q := div_nonneg hs0.le hR0.le
  have hq1 : q < 1 := (div_lt_one hR0).mpr hsR
  have hq_tend : Tendsto (fun N : ℕ ↦ C * (q ^ N / (1 - q))) atTop (𝓝 0) := by
    simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).div_const (1 - q)).const_mul C)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hq_tend) ε hε
  let P : Polynomial ℂ :=
    ∑ j ∈ Finset.range (N + 1),
      Polynomial.C (DiskBlochSpace.taylorCoeffCLM j f * (s : ℂ) ^ j) * Polynomial.X ^ j
  refine ⟨P, ?_⟩
  have hzero : (blochRadDil hs0.le hs1 f - ofPolynomialBloch P) 0 = 0 := by
    rw [DiskBlochSpace.sub_apply, blochRadDil_apply_of_mem hs0.le hs1 f (mem_ball_self one_pos),
      ofPolynomialBloch_apply_of_mem _ (mem_ball_self one_pos), mul_zero]
    rw [← Polynomial.coe_evalRingHom, map_sum, Finset.sum_range_succ']
    simp [DiskBlochSpace.taylorCoeffCLM_zero]
  have hcoeff_eq : ∀ k : ℕ,
      (k.factorial : ℂ)⁻¹ * iteratedDeriv k (deriv f) 0 =
        (k + 1 : ℂ) * DiskBlochSpace.taylorCoeffCLM (k + 1) f := fun k ↦ by
    rw [DiskBlochSpace.taylorCoeffCLM_apply, ← iteratedDeriv_succ', Nat.factorial_succ]
    push_cast
    have hk1 : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hkf : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    field_simp [hk1, hkf]
  have hterm_bd : ∀ k : ℕ, ‖(k + 1 : ℂ) * DiskBlochSpace.taylorCoeffCLM (k + 1) f‖ * s ^ (k + 1) ≤
      C * q ^ k := fun k ↦ by
    have hkM : ‖(k.factorial : ℂ)⁻¹ * iteratedDeriv k (deriv f) 0 * (R : ℂ) ^ k‖ ≤ C := by
      have := (hM ⟨k, rfl⟩).trans (le_max_left M 0)
      dsimp [C]; linarith
    rw [hcoeff_eq k, norm_mul, norm_pow, Complex.norm_of_nonneg hR0.le] at hkM
    have hs_le : s ≤ 1 := hs1.le
    have hsq : s ^ (k + 1) = s * R ^ k * q ^ k := by
      have hRq : R * q = s := mul_div_cancel₀ s hR0.ne'
      rw [pow_succ', mul_assoc, ← mul_pow, hRq]
    rw [hsq]
    nlinarith [mul_le_mul hs_le hkM (by positivity) zero_le_one, pow_nonneg hq0 k]
  have hnorm_le : ‖blochRadDil hs0.le hs1 f - ofPolynomialBloch P‖ ≤ C * (q ^ N / (1 - q)) := by
    rw [DiskBlochSpace.norm_le_iff, hzero, norm_zero, sub_zero]
    intro z hz
    have hsz_mem : (s : ℂ) * z ∈ ball (0 : ℂ) 1 := radDil_mapsTo hs0.le hs1 hz
    have hderiv_rad : deriv (blochRadDil hs0.le hs1 f) z = (s : ℂ) * deriv f ((s : ℂ) * z) := by
      have heq : EqOn (blochRadDil hs0.le hs1 f) (fun w ↦ f ((s : ℂ) * w)) (ball (0 : ℂ) 1) :=
        fun w hw ↦ blochRadDil_apply_of_mem hs0.le hs1 f hw
      rw [Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, heq⟩)]
      have hlin : HasDerivAt (fun w : ℂ ↦ (s : ℂ) * w) (s : ℂ) z := by
        simpa using (hasDerivAt_id z).const_mul (s : ℂ)
      have hd : HasDerivAt (fun w : ℂ ↦ f ((s : ℂ) * w)) (deriv f ((s : ℂ) * z) * (s : ℂ)) z :=
        (f.differentiableOn.differentiableAt
          (isOpen_ball.mem_nhds hsz_mem)).hasDerivAt.comp z hlin
      simpa [mul_comm] using hd.deriv
    have hderiv_P : P.derivative.eval z =
        ∑ k ∈ Finset.range N,
          (k + 1 : ℂ) * DiskBlochSpace.taylorCoeffCLM (k + 1) f * (s : ℂ) ^ (k + 1) * z ^ k := by
      dsimp [P]
      rw [map_sum, ← Polynomial.coe_evalRingHom, map_sum, Finset.sum_range_succ']
      simp only [pow_zero, mul_one, Polynomial.derivative_C, map_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.coe_evalRingHom, Polynomial.derivative_C_mul_X_pow]
      simp only [Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Nat.add_sub_cancel]
      push_cast; ring
    have hhasSum : HasSum (fun k : ℕ ↦
        (k + 1 : ℂ) * DiskBlochSpace.taylorCoeffCLM (k + 1) f * (s : ℂ) ^ (k + 1) * z ^ k)
        ((s : ℂ) * deriv f ((s : ℂ) * z)) := by
      have hs1' := (Complex.hasSum_taylorSeries_on_ball hdf_diff hsz_mem).mul_left (s : ℂ)
      refine hs1'.congr_fun fun k ↦ ?_
      simp only [sub_zero, smul_eq_mul]
      have hck := hcoeff_eq k
      rw [← hck, mul_pow, pow_succ]; ring
    have htail := (hasSum_nat_add_iff' N).mpr hhasSum
    have hdiff_eq : deriv (blochRadDil hs0.le hs1 f - ofPolynomialBloch P) z =
        ∑' m : ℕ, (N + m + 1 : ℂ) * DiskBlochSpace.taylorCoeffCLM (N + m + 1) f *
          (s : ℂ) ^ (N + m + 1) * z ^ (N + m) := by
      have hd1 := (blochRadDil hs0.le hs1 f).differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds hz)
      have hd2 := (ofPolynomialBloch P).differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
      rw [show ⇑(blochRadDil hs0.le hs1 f - ofPolynomialBloch P) =
          fun w ↦ blochRadDil hs0.le hs1 f w - ofPolynomialBloch P w from rfl,
        deriv_fun_sub hd1 hd2, hderiv_rad, deriv_ofPolynomialBloch_of_mem P hz, hderiv_P]
      have htail' : HasSum (fun m : ℕ ↦
          (N + m + 1 : ℂ) * DiskBlochSpace.taylorCoeffCLM (N + m + 1) f *
            (s : ℂ) ^ (N + m + 1) * z ^ (N + m))
          ((s : ℂ) * deriv f ((s : ℂ) * z) -
            ∑ k ∈ Finset.range N,
              (k + 1 : ℂ) * DiskBlochSpace.taylorCoeffCLM (k + 1) f * (s : ℂ) ^ (k + 1) * z ^ k) :=
        htail.congr_fun fun m ↦ by
          rw [Nat.add_comm m N]
          simp [Nat.cast_add, add_assoc]
      exact htail'.tsum_eq.symm
    have hsumm_geom : HasSum (fun m : ℕ ↦ C * q ^ N * q ^ m) (C * (q ^ N / (1 - q))) := by
      have h := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (C * q ^ N)
      convert h using 1
      ring
    have hterm_m : ∀ m : ℕ, ‖(N + m + 1 : ℂ) * DiskBlochSpace.taylorCoeffCLM (N + m + 1) f *
        (s : ℂ) ^ (N + m + 1) * z ^ (N + m)‖ ≤ C * q ^ N * q ^ m := fun m ↦ by
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg hs0.le, norm_pow]
      have hz_pow : ‖z‖ ^ (N + m) ≤ 1 := pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le
      have hbd := hterm_bd (N + m)
      have hbd' : ‖(N + m + 1 : ℂ) * DiskBlochSpace.taylorCoeffCLM (N + m + 1) f‖ *
          s ^ (N + m + 1) ≤ C * q ^ N * q ^ m := by
        rw [show C * q ^ N * q ^ m = C * q ^ (N + m) by rw [pow_add, mul_assoc],
          show ‖(N + m + 1 : ℂ) * DiskBlochSpace.taylorCoeffCLM (N + m + 1) f‖ *
              s ^ (N + m + 1) =
            ‖((N + m : ℕ) + 1 : ℂ) * DiskBlochSpace.taylorCoeffCLM ((N + m) + 1) f‖ *
              s ^ ((N + m) + 1) by simp only [Nat.cast_add, add_assoc]]
        exact hbd
      calc ‖(N + m + 1 : ℂ) * DiskBlochSpace.taylorCoeffCLM (N + m + 1) f‖ *
            s ^ (N + m + 1) * ‖z‖ ^ (N + m)
          ≤ (C * q ^ N * q ^ m) * 1 :=
            mul_le_mul hbd' hz_pow (pow_nonneg (norm_nonneg z) _) (by positivity)
        _ = C * q ^ N * q ^ m := mul_one _
    have hsumm_norm : Summable (fun m : ℕ ↦ ‖(N + m + 1 : ℂ) *
        DiskBlochSpace.taylorCoeffCLM (N + m + 1) f *
          (s : ℂ) ^ (N + m + 1) * z ^ (N + m)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_m hsumm_geom.summable
    have htsum_le : ‖deriv (blochRadDil hs0.le hs1 f - ofPolynomialBloch P) z‖ ≤
        C * (q ^ N / (1 - q)) := by
      rw [hdiff_eq]
      exact (norm_tsum_le_tsum_norm hsumm_norm).trans
        ((hsumm_norm.tsum_le_tsum hterm_m hsumm_geom.summable).trans_eq hsumm_geom.tsum_eq)
    nlinarith [one_sub_sq_pos_of_mem hz, sq_nonneg ‖z‖,
      norm_nonneg (deriv (blochRadDil hs0.le hs1 f - ofPolynomialBloch P) z)]
  have hN_lt : C * (q ^ N / (1 - q)) < ε := by
    have := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    exact this
  exact hnorm_le.trans_lt hN_lt

/-- The little Bloch subspace `littleBlochSubmodule` is equal to the norm closure of complex
polynomials inside `Complex.DiskBlochSpace`. -/
theorem littleBlochSubmodule_eq_topologicalClosure_polynomials :
    littleBlochSubmodule = (LinearMap.range ofPolynomialBlochLM).topologicalClosure := by
  refine le_antisymm ?_
    ((LinearMap.range ofPolynomialBlochLM).topologicalClosure_minimal
      (by rintro _ ⟨P, rfl⟩; exact (LittleBlochSpace.ofPolynomial P).satisfiesLittleBloch)
      isClosed_littleBlochSubmodule)
  intro f hf
  change f ∈ ((LinearMap.range ofPolynomialBlochLM).topologicalClosure : Set DiskBlochSpace)
  rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨s, hs0, hs1, hs_approx⟩ := exists_radDil_approx_of_littleBloch hf (half_pos hε)
  obtain ⟨P, hP_approx⟩ := exists_poly_approx_of_radDil f hs0 hs1 (half_pos hε)
  refine ⟨ofPolynomialBloch P, ⟨P, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  calc ‖f - ofPolynomialBloch P‖
      ≤ ‖f - blochRadDil hs0.le hs1 f‖ + ‖blochRadDil hs0.le hs1 f - ofPolynomialBloch P‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖blochRadDil hs0.le hs1 f - f‖ + ‖blochRadDil hs0.le hs1 f - ofPolynomialBloch P‖ := by
        rw [norm_sub_rev]
    _ < ε / 2 + ε / 2 := add_lt_add hs_approx hP_approx
    _ = ε := add_halves ε

/-- Complex polynomials have dense range in `LittleBlochSpace`. -/
theorem dense_range_ofPolynomial_littleBloch :
    DenseRange LittleBlochSpace.ofPolynomial := by
  intro f
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hf : f.toBloch ∈ (LinearMap.range ofPolynomialBlochLM).topologicalClosure := by
    rw [← littleBlochSubmodule_eq_topologicalClosure_polynomials]
    exact f.satisfiesLittleBloch
  change f.toBloch ∈ ((LinearMap.range ofPolynomialBlochLM).topologicalClosure : Set DiskBlochSpace)
    at hf
  rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hf
  obtain ⟨_, ⟨P, rfl⟩, hP⟩ := hf ε hε
  exact ⟨LittleBlochSpace.ofPolynomial P, ⟨P, rfl⟩, by
    change dist f.toBloch (ofPolynomialBloch P) < ε; exact hP⟩

/-- The linear span of the monomials `LittleBlochSpace.monomial n` (`n : ℕ`) is dense in
`LittleBlochSpace`. -/
theorem topologicalClosure_span_monomial_littleBloch :
    (Submodule.span ℂ (Set.range LittleBlochSpace.monomial)).topologicalClosure = ⊤ := by
  rw [eq_top_iff]
  intro f _
  have hf : f ∈ (LinearMap.range LittleBlochSpace.ofPolynomialLM).topologicalClosure := by
    change f ∈ ((LinearMap.range LittleBlochSpace.ofPolynomialLM).topologicalClosure :
      Set LittleBlochSpace)
    rw [Submodule.topologicalClosure_coe]
    exact dense_range_ofPolynomial_littleBloch f
  refine Submodule.topologicalClosure_mono ?_ hf
  rintro _ ⟨P, rfl⟩
  rw [LittleBlochSpace.ofPolynomialLM_apply, LittleBlochSpace.ofPolynomial_eq_sum_monomial]
  exact Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- Every polynomial induces a bounded linear multiplication operator on `LittleBlochSpace`. -/
noncomputable def littleBlochPolyMulCLM (P : Polynomial ℂ) :
    LittleBlochSpace →L[ℂ] LittleBlochSpace :=
  have hmem : ∀ f : LittleBlochSpace, SatisfiesLittleBloch (blochPolyMulCLM P f.toBloch) := by
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) 1).bddAbove_image
      P.continuous.norm.continuousOn
    obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : ℂ) 1).bddAbove_image
      P.derivative.continuous.norm.continuousOn
    let K₀ : ℝ := max M₀ 0 + 1
    let K₁ : ℝ := max M₁ 0 + 1
    have hK₀ : 0 < K₀ := by dsimp [K₀]; positivity
    have hK₁ : 0 < K₁ := by dsimp [K₁]; positivity
    intro f ε hε
    obtain ⟨r₁, hr₁1, hr₁⟩ := tendsto_one_sub_sq_mul_norm_bloch f.toBloch
      (ε / (2 * K₁)) (div_pos hε (by positivity))
    obtain ⟨r₂, hr₂1, hr₂⟩ := f.satisfiesLittleBloch
      (ε / (2 * K₀)) (div_pos hε (by positivity))
    refine ⟨max r₁ r₂, max_lt hr₁1 hr₂1, fun z hz hrz ↦ ?_⟩
    have heq : EqOn (blochPolyMulCLM P f.toBloch) (fun w ↦ P.eval w * f w) (ball (0 : ℂ) 1) :=
      fun w hw ↦ blochPolyMulCLM_apply_of_mem P f.toBloch hw
    rw [Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, heq⟩)]
    have hmuld : deriv (fun w ↦ P.eval w * f w) z =
        P.derivative.eval z * f z + P.eval z * deriv f z :=
      ((P.hasDerivAt z).mul (f.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds hz)).hasDerivAt).deriv
    rw [hmuld]
    have hb0 : ‖P.eval z‖ ≤ K₀ := by
      have := (hM₀ ⟨z, ball_subset_closedBall hz, rfl⟩).trans (le_max_left M₀ 0)
      dsimp [K₀]; linarith
    have hb1 : ‖P.derivative.eval z‖ ≤ K₁ := by
      have := (hM₁ ⟨z, ball_subset_closedBall hz, rfl⟩).trans (le_max_left M₁ 0)
      dsimp [K₁]; linarith
    have htri : ‖P.derivative.eval z * f z + P.eval z * deriv f z‖ ≤
        ‖P.derivative.eval z‖ * ‖f z‖ + ‖P.eval z‖ * ‖deriv f z‖ := by
      simpa [norm_mul] using norm_add_le (P.derivative.eval z * f z) (P.eval z * deriv f z)
    have h1ms := (one_sub_sq_pos_of_mem hz).le
    have ht1 : K₁ * ((1 - ‖z‖ ^ 2) * ‖f.toBloch z‖) < ε / 2 :=
      (mul_lt_mul_of_pos_left (hr₁ z hz ((le_max_left _ _).trans hrz)) hK₁).trans_eq
        (by field_simp [hK₁.ne'])
    have ht2 : K₀ * ((1 - ‖z‖ ^ 2) * ‖deriv f.toBloch z‖) < ε / 2 :=
      (mul_lt_mul_of_pos_left (hr₂ z hz ((le_max_right _ _).trans hrz)) hK₀).trans_eq
        (by field_simp [hK₀.ne'])
    calc (1 - ‖z‖ ^ 2) * ‖P.derivative.eval z * f.toBloch z + P.eval z * deriv f.toBloch z‖
        ≤ (1 - ‖z‖ ^ 2) *
            (‖P.derivative.eval z‖ * ‖f.toBloch z‖ + ‖P.eval z‖ * ‖deriv f.toBloch z‖) :=
          mul_le_mul_of_nonneg_left htri h1ms
      _ = ‖P.derivative.eval z‖ * ((1 - ‖z‖ ^ 2) * ‖f.toBloch z‖) +
            ‖P.eval z‖ * ((1 - ‖z‖ ^ 2) * ‖deriv f.toBloch z‖) := by ring
      _ ≤ K₁ * ((1 - ‖z‖ ^ 2) * ‖f.toBloch z‖) +
            K₀ * ((1 - ‖z‖ ^ 2) * ‖deriv f.toBloch z‖) :=
          add_le_add
            (mul_le_mul_of_nonneg_right hb1 (mul_nonneg h1ms (norm_nonneg _)))
            (mul_le_mul_of_nonneg_right hb0 (mul_nonneg h1ms (norm_nonneg _)))
      _ < ε / 2 + ε / 2 := add_lt_add ht1 ht2
      _ = ε := add_halves ε
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨blochPolyMulCLM P f.toBloch, hmem f⟩
      map_add' := fun f g ↦ LittleBlochSpace.ext_toBloch (map_add (blochPolyMulCLM P) _ _)
      map_smul' := fun c f ↦ LittleBlochSpace.ext_toBloch (map_smul (blochPolyMulCLM P) _ _) }
    ‖blochPolyMulCLM P‖ fun f ↦ (blochPolyMulCLM P).le_opNorm f.toBloch

/-- Pointwise evaluation of `littleBlochPolyMulCLM P f` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =] lemma littleBlochPolyMulCLM_apply_of_mem (P : Polynomial ℂ)
    (f : LittleBlochSpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    littleBlochPolyMulCLM P f z = P.eval z * f z := by
  change blochPolyMulCLM P f.toBloch z = P.eval z * f z
  exact blochPolyMulCLM_apply_of_mem P f.toBloch hz

/-- Every complex polynomial multiplies `LittleBlochSpace` into itself. -/
theorem exists_littleBloch_eq_eval_poly_mul (P : Polynomial ℂ) (f : LittleBlochSpace) :
    ∃ g : LittleBlochSpace, ∀ z ∈ ball (0 : ℂ) 1, g z = P.eval z * f z :=
  ⟨littleBlochPolyMulCLM P f, fun _ hz ↦ littleBlochPolyMulCLM_apply_of_mem P f hz⟩

/-- Madigan–Matheson criterion: for a holomorphic self-map $\varphi$ of `Metric.ball (0 : ℂ) 1`,
`SatisfiesLittleBloch φ` holds if and only if $C_\varphi$ maps `LittleBlochSpace` into
`LittleBlochSpace`. -/
theorem satisfiesLittleBloch_iff_forall_diskBlochCompOp {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    SatisfiesLittleBloch φ ↔
      ∀ f : LittleBlochSpace, SatisfiesLittleBloch (diskBlochCompOp hφ hmaps f.toBloch) := by
  constructor
  · intro hφ_little f ε hε
    obtain ⟨r₁, hr₁1, hr₁⟩ := f.satisfiesLittleBloch ε hε
    let R : ℝ := max r₁ (1 / 2)
    have hR0 : 0 < 1 - R ^ 2 := by
      have : R < 1 := max_lt hr₁1 (by norm_num)
      have : 0 ≤ R := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (le_max_right _ _)
      nlinarith
    let M : ℝ := ‖f‖ / (1 - R ^ 2) + 1
    have hM : 0 < M := by dsimp [M]; positivity
    obtain ⟨r₂, hr₂1, hr₂⟩ := hφ_little (ε / M) (div_pos hε hM)
    refine ⟨r₂, hr₂1, fun z hz hrz ↦ ?_⟩
    have heq : EqOn (diskBlochCompOp hφ hmaps f.toBloch) (fun w ↦ f.toBloch (φ w))
        (ball (0 : ℂ) 1) := fun w hw ↦ diskBlochCompOp_apply_of_mem hφ hmaps f.toBloch hw
    rw [Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, heq⟩)]
    by_cases hφR : R ≤ ‖φ z‖
    · exact (comp_weight_le_seminorm hφ hmaps f.toBloch hz).trans_lt
        (hr₁ (φ z) (hmaps hz) ((le_max_left _ _).trans hφR))
    · have hφ_lt : ‖φ z‖ < R := not_le.mp hφR
      have hdf_bd : ‖deriv f.toBloch (φ z)‖ ≤ M := by
        have h1 : (1 - ‖φ z‖ ^ 2) * ‖deriv f.toBloch (φ z)‖ ≤ ‖f.toBloch‖ :=
          f.toBloch.one_sub_sq_mul_norm_deriv_le (hmaps hz)
        have h2 : 1 - R ^ 2 ≤ 1 - ‖φ z‖ ^ 2 := by nlinarith [norm_nonneg (φ z)]
        have h3 : ‖deriv f.toBloch (φ z)‖ ≤ ‖f‖ / (1 - R ^ 2) := by
          rw [le_div_iff₀' hR0]
          exact (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans h1
        dsimp [M]; exact h3.trans (by linarith)
      have hdφ := hφ.differentiableAt (isOpen_ball.mem_nhds hz)
      have hdf := f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (hmaps hz))
      rw [show deriv (fun w ↦ f.toBloch (φ w)) z = deriv f.toBloch (φ z) * deriv φ z from
        (hdf.hasDerivAt.comp z hdφ.hasDerivAt).deriv, norm_mul,
        show (1 - ‖z‖ ^ 2) * (‖deriv f.toBloch (φ z)‖ * ‖deriv φ z‖) =
          ((1 - ‖z‖ ^ 2) * ‖deriv φ z‖) * ‖deriv f.toBloch (φ z)‖ by ring]
      calc ((1 - ‖z‖ ^ 2) * ‖deriv φ z‖) * ‖deriv f.toBloch (φ z)‖
          ≤ ((1 - ‖z‖ ^ 2) * ‖deriv φ z‖) * M :=
            mul_le_mul_of_nonneg_left hdf_bd
              (mul_nonneg (one_sub_sq_pos_of_mem hz).le (norm_nonneg _))
        _ < (ε / M) * M := mul_lt_mul_of_pos_right (hr₂ z hz hrz) hM
        _ = ε := div_mul_cancel₀ ε hM.ne'
  · intro hall
    refine (hall (LittleBlochSpace.monomial 1)).congr fun z hz ↦ ?_
    rw [diskBlochCompOp_apply_of_mem hφ hmaps _ hz, LittleBlochSpace.toBloch_monomial,
      DiskBlochSpace.monomial_apply_of_mem 1 (hmaps hz), pow_one]

/-- Bounded composition operator $C_\varphi : \mathcal{B}_0 \to \mathcal{B}_0$ induced by a
self-map `φ : LittleBlochSpace` of `Metric.ball (0 : ℂ) 1`. -/
noncomputable def littleBlochCompOp (φ : LittleBlochSpace)
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    LittleBlochSpace →L[ℂ] LittleBlochSpace :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨diskBlochCompOp φ.differentiableOn hmaps f.toBloch,
        (satisfiesLittleBloch_iff_forall_diskBlochCompOp φ.differentiableOn hmaps).mp
          φ.satisfiesLittleBloch f⟩
      map_add' := fun f g ↦ LittleBlochSpace.ext_toBloch
        (map_add (diskBlochCompOp φ.differentiableOn hmaps) f.toBloch g.toBloch)
      map_smul' := fun c f ↦ LittleBlochSpace.ext_toBloch
        (map_smul (diskBlochCompOp φ.differentiableOn hmaps) c f.toBloch) }
    ‖diskBlochCompOp φ.differentiableOn hmaps‖
    fun f ↦ (diskBlochCompOp φ.differentiableOn hmaps).le_opNorm f.toBloch

/-- Compatibility of `littleBlochCompOp` with `diskBlochCompOp`. -/
@[simp, grind =] lemma toBloch_littleBlochCompOp (φ : LittleBlochSpace)
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (f : LittleBlochSpace) :
    (littleBlochCompOp φ hmaps f).toBloch =
      diskBlochCompOp φ.differentiableOn hmaps f.toBloch := rfl

/-- Pointwise evaluation of `littleBlochCompOp φ hmaps f` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =] lemma littleBlochCompOp_apply_of_mem (φ : LittleBlochSpace)
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (f : LittleBlochSpace)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    littleBlochCompOp φ hmaps f z = f (φ z) := by
  change (littleBlochCompOp φ hmaps f).toBloch z = f (φ z)
  rw [toBloch_littleBlochCompOp, diskBlochCompOp_apply_of_mem _ _ _ hz]; rfl

end Papers.arxiv_2512_05798
