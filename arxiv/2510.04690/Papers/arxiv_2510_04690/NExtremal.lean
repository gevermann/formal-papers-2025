module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Berg, Ryszard Szwarc,
   "Indeterminate Jacobi operators II", arXiv:2510.04690, https://arxiv.org/abs/2510.04690v2, DOI:
   https://doi.org/10.1007/s43036-026-00537-2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04690.Indeterminacy
public import TauCeti.Analysis.Analytic.IsolatedZeros

import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Complex.RealDeriv

/-!
# N-Extremal Measure Supports, Interlacing, and Determinacy of Point Deletions

This module formalizes Proposition `thm:supportNext` (i)–(iii) from Section 2 of
`arXiv:2510.04690` (`besz10.tex:305-312`):

1. Characteristic entire functions `extCharFn` ($B(z) + t D(z)$ for `t = some r`, $D(z)$ for
   `t = none`), discreteness and countability of real zero sets of nontrivial entire functions.
2. Exact support characterization `support_nExtremalMeasure_eq_zeroSet` and point masses
   `nExtremalMeasure_singleton` ($\mu_t(\{u\}) = \|\mathfrak{p}_u\|^{-2}$).
3. Proposition `thm:supportNext` (i)–(iii): discrete countably infinite real supports, pure-point
   Dirac representation, pairwise disjointness and strict interlacing via Rolle's theorem, unique
   parametrization `paramAt`, and determinacy of the point-deleted measure
   $\mu_t - \mu_t(\{x_0\})\delta_{x_0}$.

## Main declarations

* `Papers.arxiv_2510_04690.extCharFn`,
  `Papers.arxiv_2510_04690.support_nExtremalMeasure_eq_zeroSet`,
  `Papers.arxiv_2510_04690.nExtremalMeasure_singleton`.
* `Papers.arxiv_2510_04690.discreteTopology_support_nExtremalMeasure`,
  `Papers.arxiv_2510_04690.disjoint_support_nExtremalMeasure`,
  `Papers.arxiv_2510_04690.interlacing_support_nExtremalMeasure`,
  `Papers.arxiv_2510_04690.paramAt`,
  `Papers.arxiv_2510_04690.nExtremalMeasure_restrict_compl_determinate`:
  Proposition `thm:supportNext` (i)–(iii).

## Source correspondence

Corresponds to `besz10.tex` (`arXiv:2510.04690`):
* Section 2 (`besz10.tex:305-312`): Proposition `thm:supportNext` (i)–(iii).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_04690

open MeasureTheory Polynomial JacobiOperator Filter
open scoped ENNReal InnerProductSpace LinearPMap Topology

local notation "ℓ²" => lp (fun _ : ℕ ↦ ℂ) 2

/-! ### Characteristic Functions and Real Zero Sets of Entire Functions -/

/-- Characteristic entire function whose zero set is the spectrum/support of `T_t` / `μ_t`:
`B(z) + r * D(z)` for `t = some r`, and `D(z)` for `t = none` ($\infty$). -/
def extCharFn (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (t : Option ℝ) (z : ℂ) : ℂ :=
  match t with
  | some r => nevB1 a b ha hind z + (r : ℂ) * nevD1 a b ha hind z
  | none => nevD1 a b ha hind z

@[simp]
lemma extCharFn_some (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (r : ℝ) (z : ℂ) :
    extCharFn a b ha hind (some r) z = nevB1 a b ha hind z + (r : ℂ) * nevD1 a b ha hind z := by
  rfl

@[simp]
lemma extCharFn_none (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (z : ℂ) :
    extCharFn a b ha hind none z = nevD1 a b ha hind z := by
  rfl

lemma extCharFn_real_im (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (t : Option ℝ) (x : ℝ) : (extCharFn a b ha hind t (x : ℂ)).im = 0 := by
  cases t with
  | none => exact nevD1_real_im a b ha hind x
  | some r =>
    simp only [extCharFn_some, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, nevB1_real_im, nevD1_real_im, mul_zero, zero_mul, add_zero]

theorem differentiable_extCharFn (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (t : Option ℝ) : Differentiable ℂ (extCharFn a b ha hind t) := by
  cases t with
  | none => exact differentiable_nevD1 a b ha hind
  | some r =>
    exact (differentiable_nevB1 a b ha hind).add
      ((differentiable_nevD1 a b ha hind).const_mul (r : ℂ))

theorem analyticOnNhd_extCharFn (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (t : Option ℝ) : AnalyticOnNhd ℂ (extCharFn a b ha hind t) Set.univ :=
  Complex.analyticOnNhd_univ_iff_differentiable.mpr (differentiable_extCharFn a b ha hind t)

theorem extCharFn_ne_zero_of_im_ne_zero (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (t : Option ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    extCharFn a b ha hind t z ≠ 0 := by
  cases t with
  | none => exact nevD1_ne_zero_of_im_ne_zero a b ha hind hz
  | some r => exact nevB1_add_mul_nevD1_ne_zero_of_im_ne_zero a b ha hind r hz

theorem extCharFn_eq_zero_im_eq_zero {a b : ℕ → ℝ} {ha : ∀ n, 0 < a n}
    {hind : IsIndeterminate a b} {t : Option ℝ} {z : ℂ}
    (hz : extCharFn a b ha hind t z = 0) : z.im = 0 := by
  by_contra him
  exact extCharFn_ne_zero_of_im_ne_zero a b ha hind t him hz

lemma real_zeroSet_inter_closedBall_finite {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g Set.univ)
    {w : ℂ} (hw : g w ≠ 0) (R : ℝ) :
    ({x : ℝ | g (x : ℂ) = 0} ∩ Metric.closedBall (0 : ℝ) R).Finite := by
  have hK : {z ∈ Metric.closedBall (0 : ℂ) R | g z = 0}.Finite :=
    hg.finite_setOf_mem_and_eq_zero_of_isCompact isPreconnected_univ (Set.mem_univ w) hw
      (isCompact_closedBall (0 : ℂ) R) (Set.subset_univ _)
  refine Set.Finite.of_finite_image (f := Complex.ofReal) (hK.subset ?_)
    Complex.ofReal_injective.injOn
  rintro _ ⟨x, ⟨hx_eq, hx_ball⟩, rfl⟩
  refine ⟨?_, hx_eq⟩
  simpa only [Metric.mem_closedBall, dist_zero_right, Complex.norm_real] using hx_ball

lemma countable_realZeroSet_of_analyticOnNhd {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g Set.univ)
    {w : ℂ} (hw : g w ≠ 0) : {x : ℝ | g (x : ℂ) = 0}.Countable := by
  have hcov : {x : ℝ | g (x : ℂ) = 0} ⊆
      ⋃ n : ℕ, {x : ℝ | g (x : ℂ) = 0} ∩ Metric.closedBall (0 : ℝ) n := fun x hx ↦ by
    refine Set.mem_iUnion.mpr ⟨Nat.ceil |x|, hx, ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact Nat.le_ceil |x|
  refine (Set.countable_iUnion fun n : ℕ ↦ ?_).mono hcov
  exact (real_zeroSet_inter_closedBall_finite hg hw n).countable

lemma discreteTopology_realZeroSet_of_analyticOnNhd {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g Set.univ) {w : ℂ} (hw : g w ≠ 0) :
    DiscreteTopology {x : ℝ | g (x : ℂ) = 0} := by
  refine discreteTopology_iff_isOpen_singleton.mpr ?_
  rintro ⟨x₀, hx₀⟩
  let F : Set ℝ :=
    ({x : ℝ | g (x : ℂ) = 0} ∩ Metric.closedBall (0 : ℝ) (|x₀| + 1)) \ {x₀}
  have hF_fin : F.Finite :=
    (real_zeroSet_inter_closedBall_finite hg hw (|x₀| + 1)).subset Set.sdiff_subset
  let U : Set ℝ := Metric.ball x₀ 1 \ F
  have hU_open : IsOpen U := Metric.isOpen_ball.sdiff hF_fin.isClosed
  have hpre : (Subtype.val ⁻¹' U : Set {x : ℝ | g (x : ℂ) = 0}) = {⟨x₀, hx₀⟩} := by
    ext ⟨x, hx⟩
    simp only [Set.mem_preimage, Set.mem_sdiff, Metric.mem_ball, Set.mem_singleton_iff,
      Subtype.mk.injEq, U, F]
    constructor
    · rintro ⟨hx_ball, hnxF⟩
      by_contra hne
      apply hnxF
      refine ⟨⟨hx, ?_⟩, hne⟩
      simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      rw [Real.dist_eq] at hx_ball
      have htri : |x| ≤ |x - x₀| + |x₀| := by
        calc |x| = |(x - x₀) + x₀| := by ring_nf
          _ ≤ |x - x₀| + |x₀| := abs_add_le _ _
      linarith
    · rintro rfl
      exact ⟨by simp, fun h ↦ h.2 rfl⟩
  rw [← hpre]
  exact hU_open.preimage continuous_subtype_val

lemma isClosed_realZeroSet_of_analyticOnNhd {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g Set.univ) :
    IsClosed {x : ℝ | g (x : ℂ) = 0} :=
  isClosed_singleton.preimage
    ((continuousOn_univ.mp hg.continuousOn).comp Complex.continuous_ofReal)

/-! ### Support and Point Masses of $\mu_t$ -/

private lemma vecP_mem_saExt_domain_iff (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (t : Option ℝ) (z : ℂ) :
    vecP a b ha hind z ∈ (saExt a b ha hind t).domain ↔ extCharFn a b ha hind t z = 0 := by
  rw [saExt_domain, mem_extDomain_iff_sympForm_extSeed a b ha hind t
    (vecP_mem_adjoint_domain ha hind z), sympForm_extSeed_vecP_eq]
  cases t with
  | none => rw [extCharFn_none, neg_eq_zero]
  | some r => rw [extCharFn_some, neg_eq_zero]

private lemma range_eigenvalues_eq_realZeroSet (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (t : Option ℝ) {κ : Type} (e : HilbertBasis κ ℂ ℓ²)
    {lam : κ → ℝ}
    (he : ∀ k : κ, ∃ hk : e k ∈ (saExt a b ha hind t).domain,
      saExt a b ha hind t ⟨e k, hk⟩ = (lam k : ℂ) • e k)
    (hvec : ∀ k : κ, e k = (e k 0) • vecP a b ha hind (lam k : ℂ) ∧ e k 0 ≠ 0) :
    Set.range lam = {x : ℝ | extCharFn a b ha hind t (x : ℂ) = 0} := by
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨hk, _⟩ := he k
    have hpk : vecP a b ha hind (lam k : ℂ) = (e k 0)⁻¹ • e k := by
      have h := congrArg (fun v : ℓ² ↦ (e k 0)⁻¹ • v) (hvec k).1
      simpa only [smul_smul, inv_mul_cancel₀ (hvec k).2, one_smul] using h.symm
    have hp_dom : vecP a b ha hind (lam k : ℂ) ∈ (saExt a b ha hind t).domain := by
      rw [hpk]
      exact (saExt a b ha hind t).domain.smul_mem _ hk
    exact (vecP_mem_saExt_domain_iff a b ha hind t (lam k : ℂ)).mp hp_dom
  · intro hx
    by_contra hx_not
    have hp_dom : vecP a b ha hind (x : ℂ) ∈ (saExt a b ha hind t).domain :=
      (vecP_mem_saExt_domain_iff a b ha hind t (x : ℂ)).mpr hx
    have hp_act : saExt a b ha hind t ⟨vecP a b ha hind (x : ℂ), hp_dom⟩ =
        (x : ℂ) • vecP a b ha hind (x : ℂ) := by
      rw [saExt_apply a b ha hind t _ (vecP_mem_adjoint_domain ha hind (x : ℂ))]
      exact adjoint_jacobiClosure_vecP ha hind (x : ℂ)
    have horth : ∀ k : κ, ⟪e k, vecP a b ha hind (x : ℂ)⟫_ℂ = 0 := fun k ↦ by
      obtain ⟨hk, hek⟩ := he k
      have hfa := isFormalAdjoint_saExt a b ha hind t ⟨e k, hk⟩ ⟨vecP a b ha hind (x : ℂ), hp_dom⟩
      rw [hek, hp_act, inner_smul_left, inner_smul_right] at hfa
      dsimp only at hfa
      rw [Complex.conj_ofReal] at hfa
      have hne : (lam k : ℂ) - (x : ℂ) ≠ 0 :=
        sub_ne_zero.mpr (by exact_mod_cast fun h ↦ hx_not ⟨k, h⟩)
      have hmul : ((lam k : ℂ) - (x : ℂ)) * ⟪e k, vecP a b ha hind (x : ℂ)⟫_ℂ = 0 := by
        linear_combination hfa
      exact (mul_eq_zero.mp hmul).resolve_left hne
    have hrepr : e.repr (vecP a b ha hind (x : ℂ)) = 0 := by
      ext k
      rw [e.repr_apply_apply, horth k]
      rfl
    have hp0 : vecP a b ha hind (x : ℂ) = 0 := e.repr.injective (hrepr.trans (map_zero _).symm)
    exact vecP_ne_zero a b ha hind (x : ℂ) hp0

/-- Exact support characterization for `nExtremalMeasure` (`besz10.tex:307`):
$\mathrm{supp}(\mu_t) = \{x \in \mathbb{R} \mid \Phi_t(x) = 0\}$. -/
theorem support_nExtremalMeasure_eq_zeroSet (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (t : Option ℝ) :
    (nExtremalMeasure a b ha hind t).support =
      {x : ℝ | extCharFn a b ha hind t (x : ℂ) = 0} := by
  obtain ⟨κ, _, e, lam, _, he, hspec⟩ := exists_eigenbasis_saExt a b ha hind t
  have hμ_eq := nExtremalMeasure_eq_measure_sum_of_eigenbasis ha hind t e he
    (fun k ↦ (hspec k).2.2)
  have hrange := range_eigenvalues_eq_realZeroSet a b ha hind t e he
    (fun k ↦ ⟨(hspec k).1, (hspec k).2.1⟩)
  have hclosed : IsClosed {x : ℝ | extCharFn a b ha hind t (x : ℂ) = 0} :=
    isClosed_realZeroSet_of_analyticOnNhd (analyticOnNhd_extCharFn a b ha hind t)
  rw [← hrange]
  ext x
  constructor
  · intro hx
    by_contra hnx
    rw [← hrange] at hclosed
    have hU : (Set.range lam)ᶜ ∈ 𝓝 x := hclosed.isOpen_compl.mem_nhds hnx
    have hpos := (Measure.mem_support_iff_forall x).mp hx _ hU
    rw [hμ_eq, Measure.sum_apply _ hclosed.isOpen_compl.measurableSet] at hpos
    have hzero : (∑' k : κ, (ENNReal.ofReal (‖vecP a b ha hind (lam k : ℂ)‖ ^ 2)⁻¹ •
          Measure.dirac (lam k)) (Set.range lam)ᶜ) = 0 := by
      have hterm : ∀ k : κ, (ENNReal.ofReal (‖vecP a b ha hind (lam k : ℂ)‖ ^ 2)⁻¹ •
            Measure.dirac (lam k)) (Set.range lam)ᶜ = 0 := fun k ↦ by
        rw [smul_apply, smul_eq_mul, Measure.dirac_apply,
          Set.indicator_of_notMem (by simp : lam k ∉ (Set.range lam)ᶜ), mul_zero]
      simp_rw [hterm, tsum_zero]
    rw [hzero] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨k, rfl⟩
    rw [Measure.mem_support_iff_forall]
    intro U hU
    have hpos_w : (0 : ℝ≥0∞) < ENNReal.ofReal (‖vecP a b ha hind (lam k : ℂ)‖ ^ 2)⁻¹ :=
      ENNReal.ofReal_pos.mpr
        (inv_pos.mpr (pow_pos (norm_pos_iff.mpr (vecP_ne_zero a b ha hind _)) 2))
    have hle : ENNReal.ofReal (‖vecP a b ha hind (lam k : ℂ)‖ ^ 2)⁻¹ ≤
        nExtremalMeasure a b ha hind t U := by
      rw [hμ_eq]
      have hk := Measure.le_sum (fun j : κ ↦
        ENNReal.ofReal (‖vecP a b ha hind (lam j : ℂ)‖ ^ 2)⁻¹ • Measure.dirac (lam j)) k U
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (mem_of_mem_nhds hU),
        mul_one] at hk
      exact hk
    exact hpos_w.trans_le hle

/-- Exact point mass of `nExtremalMeasure`: $\mu_t(\{u\}) = \|\mathfrak{p}_u\|^{-2}$ for every
$u \in \mathrm{supp}(\mu_t)$ (`besz10.tex:453`). -/
theorem nExtremalMeasure_singleton (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (t : Option ℝ) {u : ℝ}
    (hu : u ∈ (nExtremalMeasure a b ha hind t).support) :
    nExtremalMeasure a b ha hind t {u} =
      ENNReal.ofReal ((‖vecP a b ha hind (u : ℂ)‖ ^ 2)⁻¹) := by
  obtain ⟨κ, _, e, lam, hinj, he, hspec⟩ := exists_eigenbasis_saExt a b ha hind t
  have hμ_eq := nExtremalMeasure_eq_measure_sum_of_eigenbasis ha hind t e he
    (fun k ↦ (hspec k).2.2)
  have hrange := range_eigenvalues_eq_realZeroSet a b ha hind t e he
    (fun k ↦ ⟨(hspec k).1, (hspec k).2.1⟩)
  rw [support_nExtremalMeasure_eq_zeroSet, ← hrange] at hu
  obtain ⟨k, rfl⟩ := hu
  rw [hμ_eq, Measure.sum_apply _ (MeasurableSet.singleton _), tsum_eq_single k]
  · simp
  · intro j hj
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply,
      Set.indicator_of_notMem (by simpa [Set.mem_singleton_iff] using hinj.ne hj), mul_zero]

lemma nExtremalMeasure_real_singleton (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (t : Option ℝ) {u : ℝ}
    (hu : u ∈ (nExtremalMeasure a b ha hind t).support) :
    (nExtremalMeasure a b ha hind t).real {u} = (‖vecP a b ha hind (u : ℂ)‖ ^ 2)⁻¹ := by
  rw [Measure.real_def, nExtremalMeasure_singleton a b ha hind t hu,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg _))]

/-! ### Proposition `thm:supportNext` (`besz10.tex:305-312`) -/

/-- **Proposition `thm:supportNext` (i)** (`besz10.tex:307`): $\mathrm{supp}(\mu_t)$ is a discrete
subset of $\mathbb{R}$. -/
theorem discreteTopology_support_nExtremalMeasure (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (t : Option ℝ) :
    DiscreteTopology (nExtremalMeasure a b ha hind t).support := by
  rw [support_nExtremalMeasure_eq_zeroSet]
  exact discreteTopology_realZeroSet_of_analyticOnNhd (analyticOnNhd_extCharFn a b ha hind t)
    (extCharFn_ne_zero_of_im_ne_zero a b ha hind t (by simp : Complex.I.im ≠ 0))

/-- **Proposition `thm:supportNext` (i)** (`besz10.tex:307`): $\mathrm{supp}(\mu_t)$ is
countable. -/
theorem countable_support_nExtremalMeasure (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (t : Option ℝ) :
    (nExtremalMeasure a b ha hind t).support.Countable := by
  rw [support_nExtremalMeasure_eq_zeroSet]
  exact countable_realZeroSet_of_analyticOnNhd (analyticOnNhd_extCharFn a b ha hind t)
    (extCharFn_ne_zero_of_im_ne_zero a b ha hind t (by simp : Complex.I.im ≠ 0))

/-- **Proposition `thm:supportNext` (i)** (`besz10.tex:307`): $\mathrm{supp}(\mu_t)$ is infinite. -/
theorem infinite_support_nExtremalMeasure (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (t : Option ℝ) :
    (nExtremalMeasure a b ha hind t).support.Infinite :=
  infinite_support_of_mem_momentSet ha (nExtremalMeasure_mem_momentSet a b ha hind t)

/-- **Proposition `thm:supportNext` (i), pure-point representation**: $\mu_t$ is the discrete
measure $\sum_{x \in \mathrm{supp}(\mu_t)} \|\mathfrak{p}_x\|^{-2} \delta_x$. -/
theorem nExtremalMeasure_eq_measure_sum_support (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (t : Option ℝ) :
    nExtremalMeasure a b ha hind t = Measure.sum fun x : (nExtremalMeasure a b ha hind t).support ↦
      ENNReal.ofReal ((‖vecP a b ha hind (x : ℂ)‖ ^ 2)⁻¹) • Measure.dirac (x : ℝ) := by
  classical
  have _ := isProbabilityMeasure_nExtremalMeasure a b ha hind t
  have hcnt := countable_support_nExtremalMeasure a b ha hind t
  have _ : Countable (nExtremalMeasure a b ha hind t).support := hcnt.to_subtype
  ext s hs
  rw [Measure.sum_apply _ hs]
  have hcompl : (nExtremalMeasure a b ha hind t) (s \ (nExtremalMeasure a b ha hind t).support) =
      0 :=
    measure_mono_null (fun _ h ↦ h.2) Measure.measure_compl_support
  have hs_split : (nExtremalMeasure a b ha hind t) s =
      (nExtremalMeasure a b ha hind t) (s ∩ (nExtremalMeasure a b ha hind t).support) := by
    have hdisj : Disjoint (s ∩ (nExtremalMeasure a b ha hind t).support)
        (s \ (nExtremalMeasure a b ha hind t).support) := disjoint_sdiff_self_right.mono_left
      Set.inter_subset_right
    have hunion : s =
        (s ∩ (nExtremalMeasure a b ha hind t).support) ∪
          (s \ (nExtremalMeasure a b ha hind t).support) :=
      (Set.inter_union_sdiff s _).symm
    conv_lhs => rw [hunion]
    rw [measure_union hdisj (hs.diff Measure.isClosed_support.measurableSet), hcompl, add_zero]
  have hbi : s ∩ (nExtremalMeasure a b ha hind t).support =
      ⋃ x ∈ (nExtremalMeasure a b ha hind t).support, if (x : ℝ) ∈ s then ({x} : Set ℝ) else ∅ := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hys, hysupp⟩
      refine ⟨y, hysupp, ?_⟩
      simp only [hys, ↓reduceIte, Set.mem_singleton_iff]
    · rintro ⟨x, hxsupp, hx⟩
      split_ifs at hx with hxs
      · subst hx; exact ⟨hxs, hxsupp⟩
      · exact False.elim hx
  rw [hs_split, hbi, measure_biUnion hcnt]
  · refine tsum_congr fun x ↦ ?_
    rw [smul_apply, smul_eq_mul]
    split_ifs with hxs
    · rw [Measure.dirac_apply_of_mem hxs, mul_one,
        nExtremalMeasure_singleton a b ha hind t x.2]
    · rw [Measure.dirac_apply, Set.indicator_of_notMem hxs, mul_zero, measure_empty]
  · intro x _ y _ hxy
    dsimp only [Function.onFun]
    split_ifs <;> simp [hxy]
  · intro x _; split_ifs <;> simp

/-- **Proposition `thm:supportNext` (ii), disjointness** (`besz10.tex:308`): distinct N-extremal
measures $\mu_{t_1}, \mu_{t_2}$ have disjoint supports. -/
theorem disjoint_support_nExtremalMeasure {a b : ℕ → ℝ} {ha : ∀ n, 0 < a n}
    {hind : IsIndeterminate a b} {t₁ t₂ : Option ℝ} (hne : t₁ ≠ t₂) :
    Disjoint (nExtremalMeasure a b ha hind t₁).support
      (nExtremalMeasure a b ha hind t₂).support := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [support_nExtremalMeasure_eq_zeroSet] at hx₁ hx₂
  dsimp only [Set.mem_ofPred_eq] at hx₁ hx₂
  have hBD : nevB1 a b ha hind (x : ℂ) = 0 ∧ nevD1 a b ha hind (x : ℂ) = 0 := by
    cases t₁ with
    | none =>
      rw [extCharFn_none] at hx₁
      cases t₂ with
      | none => exact absurd rfl hne
      | some r₂ =>
        rw [extCharFn_some, hx₁, mul_zero, add_zero] at hx₂
        exact ⟨hx₂, hx₁⟩
    | some r₁ =>
      cases t₂ with
      | none =>
        rw [extCharFn_none] at hx₂
        rw [extCharFn_some, hx₂, mul_zero, add_zero] at hx₁
        exact ⟨hx₁, hx₂⟩
      | some r₂ =>
        rw [extCharFn_some] at hx₁ hx₂
        have hr_ne : (r₁ : ℂ) - (r₂ : ℂ) ≠ 0 :=
          sub_ne_zero.mpr (by exact_mod_cast fun h ↦ hne (congrArg some h))
        have hmul : ((r₁ : ℂ) - (r₂ : ℂ)) * nevD1 a b ha hind (x : ℂ) = 0 := by
          linear_combination hx₁ - hx₂
        have hD := (mul_eq_zero.mp hmul).resolve_left hr_ne
        rw [hD, mul_zero, add_zero] at hx₁
        exact ⟨hx₁, hD⟩
  have hdet := nevA1_mul_nevD1_sub_nevB1_mul_nevC1 a b ha hind (x : ℂ)
  rw [hBD.1, hBD.2, mul_zero, zero_mul, sub_zero] at hdet
  exact zero_ne_one hdet

private lemma extCharFn_wronskian_real {a b : ℕ → ℝ} {ha : ∀ n, 0 < a n}
    {hind : IsIndeterminate a b} {t₁ t₂ : Option ℝ} (hne : t₁ ≠ t₂) (x : ℝ) :
    ∃ c : ℝ, c ≠ 0 ∧
      deriv (extCharFn a b ha hind t₁) (x : ℂ) * extCharFn a b ha hind t₂ (x : ℂ) -
        extCharFn a b ha hind t₁ (x : ℂ) * deriv (extCharFn a b ha hind t₂) (x : ℂ) =
        ((c * ‖vecP a b ha hind (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  have hB_diff := differentiable_nevB1 a b ha hind (x : ℂ)
  have hD_diff := differentiable_nevD1 a b ha hind (x : ℂ)
  have hwr := deriv_nevB1_mul_nevD1_sub a b ha hind x
  have hc_sum : ∀ r : ℝ, HasDerivAt (extCharFn a b ha hind (some r))
      (deriv (nevB1 a b ha hind) (x : ℂ) + (r : ℂ) * deriv (nevD1 a b ha hind) (x : ℂ)) (x : ℂ) :=
    fun r ↦ hB_diff.hasDerivAt.add (hD_diff.hasDerivAt.const_mul (r : ℂ))
  cases t₁ with
  | none =>
    cases t₂ with
    | none => exact absurd rfl hne
    | some r₂ =>
      refine ⟨-1, by norm_num, ?_⟩
      have hd₁ : deriv (extCharFn a b ha hind none) (x : ℂ) = deriv (nevD1 a b ha hind) (x : ℂ) :=
        rfl
      have hd₂ : deriv (extCharFn a b ha hind (some r₂)) (x : ℂ) =
          deriv (nevB1 a b ha hind) (x : ℂ) + (r₂ : ℂ) * deriv (nevD1 a b ha hind) (x : ℂ) :=
        (hc_sum r₂).deriv
      rw [hd₁, hd₂, extCharFn_none, extCharFn_some]
      push_cast
      linear_combination -hwr
  | some r₁ =>
    cases t₂ with
    | none =>
      refine ⟨1, one_ne_zero, ?_⟩
      have hd₁ : deriv (extCharFn a b ha hind (some r₁)) (x : ℂ) =
          deriv (nevB1 a b ha hind) (x : ℂ) + (r₁ : ℂ) * deriv (nevD1 a b ha hind) (x : ℂ) :=
        (hc_sum r₁).deriv
      have hd₂ : deriv (extCharFn a b ha hind none) (x : ℂ) = deriv (nevD1 a b ha hind) (x : ℂ) :=
        rfl
      rw [hd₁, hd₂, extCharFn_some, extCharFn_none]
      push_cast
      linear_combination hwr
    | some r₂ =>
      have hr : r₂ - r₁ ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ hne (congrArg some h.symm)
      refine ⟨r₂ - r₁, hr, ?_⟩
      have hd₁ : deriv (extCharFn a b ha hind (some r₁)) (x : ℂ) =
          deriv (nevB1 a b ha hind) (x : ℂ) + (r₁ : ℂ) * deriv (nevD1 a b ha hind) (x : ℂ) :=
        (hc_sum r₁).deriv
      have hd₂ : deriv (extCharFn a b ha hind (some r₂)) (x : ℂ) =
          deriv (nevB1 a b ha hind) (x : ℂ) + (r₂ : ℂ) * deriv (nevD1 a b ha hind) (x : ℂ) :=
        (hc_sum r₂).deriv
      rw [hd₁, hd₂, extCharFn_some, extCharFn_some]
      push_cast
      calc (deriv (nevB1 a b ha hind) (x : ℂ) + (r₁ : ℂ) * deriv (nevD1 a b ha hind) (x : ℂ)) *
              (nevB1 a b ha hind (x : ℂ) + (r₂ : ℂ) * nevD1 a b ha hind (x : ℂ)) -
            (nevB1 a b ha hind (x : ℂ) + (r₁ : ℂ) * nevD1 a b ha hind (x : ℂ)) *
              (deriv (nevB1 a b ha hind) (x : ℂ) + (r₂ : ℂ) * deriv (nevD1 a b ha hind) (x : ℂ))
          = ((r₂ : ℂ) - (r₁ : ℂ)) * (deriv (nevB1 a b ha hind) (x : ℂ) * nevD1 a b ha hind (x : ℂ) -
              deriv (nevD1 a b ha hind) (x : ℂ) * nevB1 a b ha hind (x : ℂ)) := by ring
        _ = ((r₂ : ℂ) - (r₁ : ℂ)) * (‖vecP a b ha hind (x : ℂ)‖ : ℂ) ^ 2 := by
            rw [hwr]

/-- **Proposition `thm:supportNext` (ii), strict interlacing** (`besz10.tex:308`): between any
two points of $\mathrm{supp}(\mu_{t_1})$ lies a point of $\mathrm{supp}(\mu_{t_2})$ ($t_1 \ne t_2$).
-/
theorem interlacing_support_nExtremalMeasure {a b : ℕ → ℝ} {ha : ∀ n, 0 < a n}
    {hind : IsIndeterminate a b} {t₁ t₂ : Option ℝ} (hne : t₁ ≠ t₂) {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ (nExtremalMeasure a b ha hind t₁).support)
    (hu₂ : u₂ ∈ (nExtremalMeasure a b ha hind t₁).support) (hlt : u₁ < u₂) :
    ∃ v ∈ (nExtremalMeasure a b ha hind t₂).support, u₁ < v ∧ v < u₂ := by
  by_contra hno
  push Not at hno
  have hdisj := disjoint_support_nExtremalMeasure (ha := ha) (hind := hind) hne
  have hne_Icc : ∀ x ∈ Set.Icc u₁ u₂, extCharFn a b ha hind t₂ (x : ℂ) ≠ 0 := by
    intro x hx h0
    have hxs : x ∈ (nExtremalMeasure a b ha hind t₂).support := by
      rw [support_nExtremalMeasure_eq_zeroSet]; exact h0
    rcases eq_or_lt_of_le hx.1 with rfl | h1
    · exact (Set.disjoint_left.mp hdisj) hu₁ hxs
    · rcases eq_or_lt_of_le hx.2 with rfl | h2
      · exact (Set.disjoint_left.mp hdisj) hu₂ hxs
      · exact (hno x hxs h1).not_gt h2
  let f : ℝ → ℝ := fun x ↦ (extCharFn a b ha hind t₁ (x : ℂ) / extCharFn a b ha hind t₂ (x : ℂ)).re
  have hf_cont : ContinuousOn f (Set.Icc u₁ u₂) := by
    refine Complex.continuous_re.continuousOn.comp ?_ (Set.mapsTo_univ _ _)
    refine ContinuousOn.div
      ((differentiable_extCharFn a b ha hind t₁).continuous.comp
        Complex.continuous_ofReal).continuousOn
      ((differentiable_extCharFn a b ha hind t₂).continuous.comp
        Complex.continuous_ofReal).continuousOn
      hne_Icc
  have hfa : f u₁ = 0 := by
    rw [support_nExtremalMeasure_eq_zeroSet] at hu₁
    dsimp only [Set.mem_ofPred_eq] at hu₁
    simp [f, hu₁]
  have hfb : f u₂ = 0 := by
    rw [support_nExtremalMeasure_eq_zeroSet] at hu₂
    dsimp only [Set.mem_ofPred_eq] at hu₂
    simp [f, hu₂]
  have hf_deriv : ∀ x ∈ Set.Ioo u₁ u₂, HasDerivAt f
      (((deriv (extCharFn a b ha hind t₁) (x : ℂ) * extCharFn a b ha hind t₂ (x : ℂ) -
          extCharFn a b ha hind t₁ (x : ℂ) * deriv (extCharFn a b ha hind t₂) (x : ℂ)) /
        (extCharFn a b ha hind t₂ (x : ℂ)) ^ 2).re) x := fun x hx ↦ by
    have h1 := (differentiable_extCharFn a b ha hind t₁ (x : ℂ)).hasDerivAt
    have h2 := (differentiable_extCharFn a b ha hind t₂ (x : ℂ)).hasDerivAt
    have hdiv := (h1.div h2 (hne_Icc x (Set.Ioo_subset_Icc_self hx))).comp_ofReal
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hdiv
  obtain ⟨w, hw, hdw⟩ := exists_hasDerivAt_eq_zero hlt hf_cont (hfa.trans hfb.symm) hf_deriv
  obtain ⟨c, hc0, hwr⟩ := extCharFn_wronskian_real hne w
  have him : (extCharFn a b ha hind t₂ (w : ℂ)).im = 0 := extCharFn_real_im a b ha hind t₂ w
  have hden_real : (extCharFn a b ha hind t₂ (w : ℂ)) ^ 2 =
      (((extCharFn a b ha hind t₂ (w : ℂ)).re ^ 2 : ℝ) : ℂ) := by
    have hre : extCharFn a b ha hind t₂ (w : ℂ) = ((extCharFn a b ha hind t₂ (w : ℂ)).re : ℂ) :=
      Complex.ext rfl him
    conv_lhs => rw [hre, ← Complex.ofReal_pow]
  rw [hwr, hden_real, ← Complex.ofReal_div, Complex.ofReal_re] at hdw
  have hden0 : (extCharFn a b ha hind t₂ (w : ℂ)).re ≠ 0 := by
    intro h0
    apply hne_Icc w (Set.Ioo_subset_Icc_self hw)
    exact Complex.ext h0 him
  have hnum0 : c * ‖vecP a b ha hind (w : ℂ)‖ ^ 2 = 0 :=
    (div_eq_zero_iff.mp hdw).resolve_right (pow_ne_zero 2 hden0)
  have hnorm0 : ‖vecP a b ha hind (w : ℂ)‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (by linarith [one_le_norm_vecP a b ha hind (w : ℂ)])
  exact (mul_ne_zero hc0 hnorm0) hnum0

/-- Unique parameter `t : Option ℝ` such that $x_0 \in \mathrm{supp}(\mu_t)$ (`besz10.tex:308-309`):
`none` ($\infty$) if $D(x_0) = 0$, else `some (-B(x_0) / D(x_0))`. -/
def paramAt (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (x₀ : ℝ) :
    Option ℝ :=
  if nevD1 a b ha hind (x₀ : ℂ) = 0 then none
  else some (-((nevB1 a b ha hind (x₀ : ℂ) / nevD1 a b ha hind (x₀ : ℂ)).re))

theorem paramAt_of_nevD1_eq_zero {a b : ℕ → ℝ} {ha : ∀ n, 0 < a n} {hind : IsIndeterminate a b}
    {x₀ : ℝ} (hD : nevD1 a b ha hind (x₀ : ℂ) = 0) :
    paramAt a b ha hind x₀ = none := by
  simp [paramAt, hD]

theorem paramAt_of_nevD1_ne_zero {a b : ℕ → ℝ} {ha : ∀ n, 0 < a n} {hind : IsIndeterminate a b}
    {x₀ : ℝ} (hD : nevD1 a b ha hind (x₀ : ℂ) ≠ 0) :
    paramAt a b ha hind x₀ =
      some (-((nevB1 a b ha hind (x₀ : ℂ) / nevD1 a b ha hind (x₀ : ℂ)).re)) := by
  simp [paramAt, hD]

/-- **Proposition `thm:supportNext` (ii), membership and uniqueness** (`besz10.tex:308-309`):
$x_0 \in \mathrm{supp}(\mu_t) \iff t = \mathrm{paramAt}(x_0)$. -/
theorem mem_support_nExtremalMeasure_iff_eq_paramAt (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (t : Option ℝ) (x₀ : ℝ) :
    x₀ ∈ (nExtremalMeasure a b ha hind t).support ↔ t = paramAt a b ha hind x₀ := by
  have hmem_p : x₀ ∈ (nExtremalMeasure a b ha hind (paramAt a b ha hind x₀)).support := by
    rw [support_nExtremalMeasure_eq_zeroSet]
    by_cases hD : nevD1 a b ha hind (x₀ : ℂ) = 0
    · simp [paramAt, hD]
    · rw [paramAt_of_nevD1_ne_zero hD, Set.mem_ofPred_eq, extCharFn_some]
      have hB_im : (nevB1 a b ha hind (x₀ : ℂ)).im = 0 := nevB1_real_im a b ha hind x₀
      have hD_im : (nevD1 a b ha hind (x₀ : ℂ)).im = 0 := nevD1_real_im a b ha hind x₀
      have hdiv_im : (nevB1 a b ha hind (x₀ : ℂ) / nevD1 a b ha hind (x₀ : ℂ)).im = 0 := by
        rw [div_eq_mul_inv, Complex.mul_im, Complex.inv_im, Complex.inv_re, hB_im, hD_im]
        ring
      have hreal : ((-((nevB1 a b ha hind (x₀ : ℂ) / nevD1 a b ha hind (x₀ : ℂ)).re) : ℝ) : ℂ) =
          -(nevB1 a b ha hind (x₀ : ℂ) / nevD1 a b ha hind (x₀ : ℂ)) := by
        rw [Complex.ofReal_neg]
        exact congrArg Neg.neg (Complex.ext rfl hdiv_im.symm)
      rw [hreal, neg_mul, div_mul_cancel₀ _ hD, add_neg_cancel]
  constructor
  · intro ht
    by_contra hne
    exact (Set.disjoint_left.mp (disjoint_support_nExtremalMeasure (ha := ha) (hind := hind) hne))
      ht hmem_p
  · rintro rfl
    exact hmem_p

theorem existsUnique_support_nExtremalMeasure (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (x₀ : ℝ) :
    ∃! t : Option ℝ, x₀ ∈ (nExtremalMeasure a b ha hind t).support :=
  ⟨paramAt a b ha hind x₀,
    (mem_support_nExtremalMeasure_iff_eq_paramAt a b ha hind _ x₀).mpr rfl,
    fun t ht ↦ (mem_support_nExtremalMeasure_iff_eq_paramAt a b ha hind t x₀).mp ht⟩

/-- Zero set of $x \mapsto F_{\mathfrak{p}_y}(x)$ on $\mathbb{R}$ for $y \in \mathrm{supp}(\mu_t)$:
equals $\mathrm{supp}(\mu_t) \setminus \{y\}$. -/
theorem entireF_vecP_eq_zero_iff (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (t : Option ℝ) {y : ℝ}
    (hy : y ∈ (nExtremalMeasure a b ha hind t).support) (x : ℝ) :
    entireF a b ha hind (vecP a b ha hind (y : ℂ)) (x : ℂ) = 0 ↔
      x ∈ (nExtremalMeasure a b ha hind t).support ∧ x ≠ y := by
  rw [support_nExtremalMeasure_eq_zeroSet] at hy ⊢
  dsimp only [Set.mem_ofPred_eq] at hy ⊢
  by_cases hxy : x = y
  · subst hxy
    have hnorm : entireF a b ha hind (vecP a b ha hind (x : ℂ)) (x : ℂ) =
        ((‖vecP a b ha hind (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
      rw [entireF_def, conjVec_vecP, Complex.star_def, Complex.conj_ofReal,
        inner_self_eq_norm_sq_to_K]
      simp
    have hne : ((‖vecP a b ha hind (x : ℂ)‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr
        (pow_ne_zero 2 (by linarith [one_le_norm_vecP a b ha hind (x : ℂ)]))
    rw [hnorm]
    exact ⟨fun h ↦ absurd h hne, fun ⟨_, hc⟩ ↦ absurd rfl hc⟩
  · have hsub : (x : ℂ) - (y : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hxy)
    have hF : ((x : ℂ) - (y : ℂ)) * entireF a b ha hind (vecP a b ha hind (y : ℂ)) (x : ℂ) =
        nevD a b ha hind (x : ℂ) (y : ℂ) := by
      rw [nevD_eq_tsum, entireF_eq_tsum]
      congr 1
      exact tsum_congr fun k ↦ by simp [mul_comm]
    rw [nevD_eq_nevB1_mul_nevD1_sub] at hF
    cases t with
    | none =>
      rw [extCharFn_none] at hy ⊢
      have hB : nevB1 a b ha hind (y : ℂ) ≠ 0 := by
        intro h0
        have hdet := nevA1_mul_nevD1_sub_nevB1_mul_nevC1 a b ha hind (y : ℂ)
        rw [hy, h0, mul_zero, zero_mul, sub_zero] at hdet
        exact zero_ne_one hdet
      rw [hy, mul_zero, zero_sub] at hF
      constructor
      · intro hF0
        rw [hF0, mul_zero] at hF
        have hD0 : nevD1 a b ha hind (x : ℂ) = 0 :=
          (mul_eq_zero.mp ((neg_eq_zero.mp hF.symm))).resolve_right hB
        exact ⟨hD0, hxy⟩
      · rintro ⟨hD0, _⟩
        rw [hD0, zero_mul, neg_zero] at hF
        exact (mul_eq_zero.mp hF).resolve_left hsub
    | some r =>
      rw [extCharFn_some] at hy ⊢
      have hD : nevD1 a b ha hind (y : ℂ) ≠ 0 := by
        intro h0
        rw [h0, mul_zero, add_zero] at hy
        have hdet := nevA1_mul_nevD1_sub_nevB1_mul_nevC1 a b ha hind (y : ℂ)
        rw [h0, hy, mul_zero, zero_mul, sub_zero] at hdet
        exact zero_ne_one hdet
      have hBy : nevB1 a b ha hind (y : ℂ) = -(r : ℂ) * nevD1 a b ha hind (y : ℂ) := by
        linear_combination hy
      have hfac : nevB1 a b ha hind (x : ℂ) * nevD1 a b ha hind (y : ℂ) -
          nevD1 a b ha hind (x : ℂ) * nevB1 a b ha hind (y : ℂ) =
          (nevB1 a b ha hind (x : ℂ) + (r : ℂ) * nevD1 a b ha hind (x : ℂ)) *
            nevD1 a b ha hind (y : ℂ) := by
        rw [hBy]; ring
      rw [hfac] at hF
      constructor
      · intro hF0
        rw [hF0, mul_zero] at hF
        exact ⟨(mul_eq_zero.mp hF.symm).resolve_right hD, hxy⟩
      · rintro ⟨hx0, _⟩
        rw [hx0, zero_mul] at hF
        exact (mul_eq_zero.mp hF).resolve_left hsub

lemma nExtremalMeasure_eq_restrict_compl_add_dirac (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (t : Option ℝ) (x₀ : ℝ) :
    nExtremalMeasure a b ha hind t =
      (nExtremalMeasure a b ha hind t).restrict {x₀}ᶜ +
        (nExtremalMeasure a b ha hind t) {x₀} • Measure.dirac x₀ := by
  have h1 := (Measure.restrict_add_restrict_compl (μ := nExtremalMeasure a b ha hind t)
    (MeasurableSet.singleton x₀)).symm
  rw [Measure.restrict_singleton] at h1
  rwa [add_comm] at h1

/-- **Proposition `thm:supportNext` (iii)** (`besz10.tex:310`): for $x_0 \in \mathrm{supp}(\mu_t)$,
the point-deleted measure $\mu_t - \mu_t(\{x_0\}) \delta_{x_0}$ (formalized as
$\mu_t|_{\{x_0\}^c}$) is determinate: every finite Borel measure $\sigma$ with all moments finite
and equal to those of $\mu_t|_{\{x_0\}^c}$ equals $\mu_t|_{\{x_0\}^c}$. -/
theorem nExtremalMeasure_restrict_compl_determinate (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (t : Option ℝ) {x₀ : ℝ}
    (hx₀ : x₀ ∈ (nExtremalMeasure a b ha hind t).support) {σ : Measure ℝ}
    (hfin : IsFiniteMeasure σ) (hint : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) σ)
    (hmom : ∀ k : ℕ, ∫ x : ℝ, x ^ k ∂σ =
      ∫ x : ℝ, x ^ k ∂((nExtremalMeasure a b ha hind t).restrict {x₀}ᶜ)) :
    σ = (nExtremalMeasure a b ha hind t).restrict {x₀}ᶜ := by
  let μ := nExtremalMeasure a b ha hind t
  let ν : Measure ℝ := μ.restrict {x₀}ᶜ
  let δm : Measure ℝ := μ {x₀} • Measure.dirac x₀
  have hμ_mem : μ ∈ momentSet a b := nExtremalMeasure_mem_momentSet a b ha hind t
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_nExtremalMeasure a b ha hind t
  have hμ_split : μ = ν + δm := nExtremalMeasure_eq_restrict_compl_add_dirac a b ha hind t x₀
  have hδ_fin : IsFiniteMeasure δm := ⟨by
    simp only [δm, smul_apply, smul_eq_mul, Measure.dirac_apply,
      Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, mul_one]
    exact measure_lt_top μ {x₀}⟩
  have hν_fin : IsFiniteMeasure ν := inferInstance
  let σ' : Measure ℝ := σ + δm
  have hσ'_mem : σ' ∈ momentSet a b := by
    rw [mem_momentSet_iff]
    refine ⟨inferInstance, fun k ↦ ?_⟩
    have hpow_μ := (mem_momentSet_iff.mp hμ_mem).integrable_pow k
    rw [hμ_split] at hpow_μ
    have hpow_ν : Integrable (fun x : ℝ ↦ x ^ k) ν := (integrable_add_measure.mp hpow_μ).1
    have hpow_δ : Integrable (fun x : ℝ ↦ x ^ k) δm := (integrable_add_measure.mp hpow_μ).2
    refine ⟨(hint k).add_measure hpow_δ, ?_⟩
    rw [integral_add_measure (hint k) hpow_δ, hmom k, ← integral_add_measure hpow_ν hpow_δ,
      ← hμ_split, (mem_momentSet_iff.mp hμ_mem).integral_pow_eq k]
  let c₀ : ℓ² := vecP a b ha hind (x₀ : ℂ)
  have hc₀_int : Integrable (fun x : ℝ ↦ ‖entireF a b ha hind c₀ (x : ℂ)‖ ^ 2) σ' :=
    (memLp_two_iff_integrable_sq_norm
      ((memLp_entireF_of_mem_momentSet ha hind hσ'_mem c₀).aestronglyMeasurable)).mp
      (memLp_entireF_of_mem_momentSet ha hind hσ'_mem c₀)
  have hc₀_σ : Integrable (fun x : ℝ ↦ ‖entireF a b ha hind c₀ (x : ℂ)‖ ^ 2) σ :=
    (integrable_add_measure.mp hc₀_int).1
  have hc₀_δ : Integrable (fun x : ℝ ↦ ‖entireF a b ha hind c₀ (x : ℂ)‖ ^ 2) δm :=
    (integrable_add_measure.mp hc₀_int).2
  have hpars₀ := integral_norm_sq_entireF_eq_norm_sq ha hind hσ'_mem c₀
  rw [integral_add_measure hc₀_σ hc₀_δ] at hpars₀
  have hδ_val : ∫ x : ℝ, ‖entireF a b ha hind c₀ (x : ℂ)‖ ^ 2 ∂δm = ‖c₀‖ ^ 2 := by
    dsimp only [δm]
    rw [integral_smul_measure, integral_dirac _ x₀]
    have hreal : (μ {x₀}).toReal = (‖c₀‖ ^ 2)⁻¹ := by
      simpa only [Measure.real_def] using nExtremalMeasure_real_singleton a b ha hind t hx₀
    have hFc₀ : entireF a b ha hind c₀ (x₀ : ℂ) = ((‖c₀‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [c₀]
      rw [entireF_def, conjVec_vecP, Complex.star_def, Complex.conj_ofReal,
        inner_self_eq_norm_sq_to_K]
      simp
    rw [hreal, hFc₀, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), smul_eq_mul]
    have hnorm0 : ‖c₀‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (by linarith [one_le_norm_vecP a b ha hind (x₀ : ℂ)])
    field_simp [hnorm0]
  have hσ_int0 : ∫ x : ℝ, ‖entireF a b ha hind c₀ (x : ℂ)‖ ^ 2 ∂σ = 0 := by linarith
  have hσ_ae0 : ∀ᵐ x : ℝ ∂σ, ‖entireF a b ha hind c₀ (x : ℂ)‖ ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ : ℝ ↦ sq_nonneg _) hc₀_σ).mp hσ_int0
  let S : Set ℝ := μ.support \ {x₀}
  have hS_cnt : S.Countable :=
    (countable_support_nExtremalMeasure a b ha hind t).mono Set.sdiff_subset
  have hS_closed_supp : MeasurableSet μ.support := Measure.isClosed_support.measurableSet
  have hS_meas : MeasurableSet S := hS_closed_supp.diff (MeasurableSet.singleton x₀)
  have hσ_compl0 : σ Sᶜ = 0 := by
    have hae : ∀ᵐ x ∂σ, x ∈ S := hσ_ae0.mono fun x hx ↦ by
      have hFx : entireF a b ha hind c₀ (x : ℂ) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
      exact (entireF_vecP_eq_zero_iff a b ha hind t hx₀ x).mp hFx
    exact ae_iff.mp hae
  have hν_compl0 : ν Sᶜ = 0 := by
    have hsub : Sᶜ = (μ.support)ᶜ ∪ {x₀} := by
      ext x; simp only [S, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_union,
        Set.mem_singleton_iff]; tauto
    rw [hsub]
    refine measure_union_null ?_ ?_
    · rw [Measure.restrict_apply Measure.isClosed_support.isOpen_compl.measurableSet]
      exact measure_mono_null Set.inter_subset_left Measure.measure_compl_support
    · rw [Measure.restrict_apply (MeasurableSet.singleton x₀)]
      simp
  have hσ'_compl_supp : σ' (μ.support)ᶜ = 0 := by
    have hsub : (μ.support)ᶜ ⊆ Sᶜ := Set.compl_subset_compl.mpr Set.sdiff_subset
    rw [add_apply, measure_mono_null hsub hσ_compl0, zero_add, smul_apply, smul_eq_mul,
      Measure.dirac_apply, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx₀), mul_zero]
  have hsing_eq : ∀ y ∈ S, σ {y} = ν {y} := fun y hy ↦ by
    have hy_supp : y ∈ μ.support := hy.1
    have hy_ne : y ≠ x₀ := hy.2
    let cy : ℓ² := vecP a b ha hind (y : ℂ)
    have hpars_y := integral_norm_sq_entireF_eq_norm_sq ha hind hσ'_mem cy
    have hind_y : (fun x : ℝ ↦ ‖entireF a b ha hind cy (x : ℂ)‖ ^ 2) =ᵐ[σ']
        Set.indicator {y} (fun _ ↦ ‖cy‖ ^ 4) := by
      have hae_supp : ∀ᵐ x ∂σ', x ∈ μ.support := ae_iff.mpr hσ'_compl_supp
      filter_upwards [hae_supp] with x hx_supp
      by_cases hxy : x = y
      · subst hxy
        have hF : entireF a b ha hind cy (x : ℂ) = ((‖cy‖ ^ 2 : ℝ) : ℂ) := by
          dsimp only [cy]
          rw [entireF_def, conjVec_vecP, Complex.star_def, Complex.conj_ofReal,
            inner_self_eq_norm_sq_to_K]
          simp
        simp only [Set.mem_singleton_iff, Set.indicator_of_mem, hF, Complex.norm_real,
          Real.norm_of_nonneg (sq_nonneg _)]
        ring
      · have hF : entireF a b ha hind cy (x : ℂ) = 0 :=
          (entireF_vecP_eq_zero_iff a b ha hind t hy_supp x).mpr ⟨hx_supp, hxy⟩
        simp [hxy, hF]
    rw [integral_congr_ae hind_y, integral_indicator_const _ (MeasurableSet.singleton y),
      smul_eq_mul] at hpars_y
    have hnorm2 : ‖cy‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (by linarith [one_le_norm_vecP a b ha hind (y : ℂ)])
    have hσ'_real : σ'.real {y} = (‖cy‖ ^ 2)⁻¹ := by
      have hmul : σ'.real {y} * ‖cy‖ ^ 4 = (‖cy‖ ^ 2)⁻¹ * ‖cy‖ ^ 4 := by
        calc σ'.real {y} * ‖cy‖ ^ 4 = ‖cy‖ ^ 2 := hpars_y
          _ = (‖cy‖ ^ 2)⁻¹ * ‖cy‖ ^ 4 := by field_simp [hnorm2]
      exact mul_right_cancel₀ (pow_ne_zero 4 (by linarith [one_le_norm_vecP a b ha hind (y : ℂ)]))
        hmul
    have hσ'_sing : σ' {y} = μ {y} := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top σ' {y}), ← Measure.real_def, hσ'_real,
        nExtremalMeasure_singleton a b ha hind t hy_supp]
    have hδy : δm {y} = 0 := by
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply,
        Set.indicator_of_notMem (by simp [hy_ne.symm] : x₀ ∉ ({y} : Set ℝ)), mul_zero]
    have hνy : ν {y} = μ {y} := by
      rw [Measure.restrict_apply (MeasurableSet.singleton y),
        Set.singleton_inter_of_mem (by simp [hy_ne])]
    have hσ'_add : σ' {y} = σ {y} + δm {y} := add_apply σ δm {y}
    rw [hνy, ← hσ'_sing, hσ'_add, hδy, add_zero]
  ext s hs
  have split_S : ∀ m : Measure ℝ, m Sᶜ = 0 →
      m s = ∑' y : (s ∩ S : Set ℝ), m {(y : ℝ)} := fun m hm0 ↦ by
    have hs_eq : m s = m (s ∩ S) := by
      have hunion : s = (s ∩ S) ∪ (s \ S) := (Set.inter_union_sdiff s S).symm
      have hdisj : Disjoint (s ∩ S) (s \ S) := disjoint_sdiff_self_right.mono_left
        Set.inter_subset_right
      conv_lhs => rw [hunion]
      rw [measure_union hdisj (hs.diff hS_meas),
        measure_mono_null (Set.sdiff_subset_compl (s := s) (t := S)) hm0, add_zero]
    have hbi : s ∩ S = ⋃ y ∈ s ∩ S, ({y} : Set ℝ) := by ext z; simp
    rw [hs_eq]
    conv_lhs => rw [hbi]
    exact measure_biUnion (hS_cnt.mono Set.inter_subset_right)
      (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun _ _ ↦ MeasurableSet.singleton _)
  rw [split_S σ hσ_compl0, split_S ν hν_compl0]
  exact tsum_congr fun y ↦ hsing_eq y.1 y.2.2

end Papers.arxiv_2510_04690

end
