module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Simonov, "Smoothness of solutions to
   the initial-boundary value problem for the telegraph equation on the half-line with a locally
   summable potential", arXiv:2503.09397, https://arxiv.org/abs/2503.09397. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.Deficiency
public import PaperLib.Analysis.UnboundedOperator.Friedrichs
public import Papers.arxiv_2503_09397.SchrodingerOperator

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Povzner–Wienholtz Theorem, Friedrichs Extension, Defect Indices, and Vishik Decomposition

Spectral and boundary-value theory of a positive-definite minimal matrix Schrödinger operator $L_0$
on $(0,\infty)$ with locally summable Hermitian potential $q$:

* Wienholtz cutoff identity (`wienholtz_identity`) and Povzner–Wienholtz kernel dimension
  $\dim_{\mathbb{C}} \mathcal{K} = n$ (`finrank_kerLMax`, `kerLMaxEquiv`).
* Minimal domain $\mathrm{Dom}\,L_0 = \{u \in \mathrm{Dom}\,L_{\max} \mid u(0) = u'(0) = 0\}$
  (`domain_L0Op_eq`), full Green's identity (`green_identity_LMaxOp`), and self-adjointness of
  $L_{\mathrm{Dir}}$ (`LDirichlet_isSelfAdjoint`).
* IMS localization + KLMN Sobolev bound yielding $L = L_{\mathrm{Dir}}$
  (`LFriedrichs_eq_LDirichlet`, `domain_LFriedrichs_eq`).
* Defect indices $n_\pm(L_0) = n$ (`finrank_deficiencyPlus_L0Op`, `finrank_deficiencyMinus_L0Op`,
  `deficiencyIndexPlus_L0Op`, `deficiencyIndexMinus_L0Op`).
* Bounded inverse $L^{-1}$ (`friedrichsInv`), Vishik decompositions (`existsUnique_vishik_decomp`),
  and bijectivity of $g \mapsto (L^{-1}g)'(0)$ on $\mathcal{K}$ (`kerLMaxDerivInvEquiv`).

## Source correspondence

* `main.tex` (`arXiv:2503.09397`): Section 2.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2503_09397

open Filter MeasureTheory Set intervalIntegral
open scoped InnerProductSpace Interval LinearPMap Topology

variable {n : ℕ} {q : ℝ → Mat n}

/-! ### 1. Smooth Cutoff Helpers and Wienholtz Localization Identity -/

private lemma deriv_eq_zero_of_const_side {f : ℝ → ℝ} {a c s : ℝ} (hs : s ≠ 0)
    (hfc : Continuous (deriv f)) (hconst : ∀ x, 0 < s * (x - a) → f x = c) : deriv f a = 0 := by
  have hlim : Tendsto (fun k : ℕ ↦ a + s * (1 / ((k : ℝ) + 1))) atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul s)
  have hopen : IsOpen {x : ℝ | 0 < s * (x - a)} :=
    isOpen_lt continuous_const (continuous_const.mul (continuous_id.sub continuous_const))
  have hval : (fun k : ℕ ↦ deriv f (a + s * (1 / ((k : ℝ) + 1)))) = fun _ ↦ 0 := funext fun k ↦
    ((hasDerivAt_const _ c).congr_of_eventuallyEq (by
      filter_upwards [hopen.mem_nhds (show 0 < s * (a + s * (1 / ((k : ℝ) + 1)) - a) by
        rw [add_sub_cancel_left, ← mul_assoc]; exact mul_pos (mul_self_pos.mpr hs)
          (by positivity))] with x hx; exact hconst x hx)).deriv
  have h1 := hfc.continuousAt.tendsto.comp hlim; rw [Function.comp_def, hval] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

private lemma deriv_smoothTransition_eq_zero {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) :
    deriv Real.smoothTransition t = 0 := by
  have hc := (Real.smoothTransition.contDiff (n := 2)).continuous_deriv (by norm_num)
  rcases le_or_gt t 0 with h0 | h0
  · exact deriv_eq_zero_of_const_side (s := -1) (by norm_num) hc fun s _ ↦
      Real.smoothTransition.zero_of_nonpos (by linarith)
  · exact deriv_eq_zero_of_const_side (s := 1) one_ne_zero hc fun s _ ↦
      Real.smoothTransition.one_of_one_le (by linarith [not_lt.mp fun h ↦ ht ⟨h0, h⟩])

private lemma deriv_smoothTransition_div_eq_zero {r x : ℝ} (hr : 0 < r)
    (hx : x ∉ Ioo r (2 * r)) : deriv Real.smoothTransition ((x - r) / r) = 0 :=
  deriv_smoothTransition_eq_zero fun h ↦
    hx ⟨by linarith [(div_pos_iff_of_pos_right hr).mp h.1], by linarith [(div_lt_one hr).mp h.2]⟩

private lemma exists_bound_deriv_smoothTransition :
    ∃ B ≥ (0 : ℝ), ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ B := by
  have hc := (Real.smoothTransition.contDiff (n := 2)).continuous_deriv (by norm_num)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.continuousOn (s := Icc 0 1))
  refine ⟨max M 0, le_max_right _ _, fun t ↦ ?_⟩
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · exact (hM t (Ioo_subset_Icc_self ht)).trans (le_max_left _ _)
  · rw [deriv_smoothTransition_eq_zero ht, abs_zero]; exact le_max_right _ _

private def cutoffBump (a b x : ℝ) : ℝ :=
  Real.smoothTransition ((x - a) / a) * (1 - Real.smoothTransition ((x - b) / b))

private lemma contDiff_cutoffBump (a b : ℝ) : ContDiff ℝ 2 (cutoffBump a b) :=
  ((Real.smoothTransition.contDiff (n := 2)).comp ((contDiff_id.sub contDiff_const).div_const
    a)).mul (contDiff_const.sub ((Real.smoothTransition.contDiff (n := 2)).comp
    ((contDiff_id.sub contDiff_const).div_const b)))

private lemma cutoffBump_bounds (a b x : ℝ) : 0 ≤ cutoffBump a b x ∧ cutoffBump a b x ≤ 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr (Real.smoothTransition.le_one _)),
   (mul_le_of_le_one_left (sub_nonneg.mpr (Real.smoothTransition.le_one _))
     (Real.smoothTransition.le_one _)).trans (sub_le_self 1 (Real.smoothTransition.nonneg _))⟩

private lemma cutoffBump_eq_zero {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x ∉ Ioo a (2 * b)) : cutoffBump a b x = 0 := by
  dsimp only [cutoffBump]; rcases le_or_gt x a with h1 | h1
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le),
      zero_mul]
  · rw [Real.smoothTransition.one_of_one_le (x := (x - b) / b)
      (by rw [one_le_div hb]; linarith [not_lt.mp fun h ↦ hx ⟨h1, h⟩]), sub_self, mul_zero]

private lemma cutoffBump_eq_one {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x ∈ Icc (2 * a) b) : cutoffBump a b x = 1 := by
  dsimp only [cutoffBump]
  rw [Real.smoothTransition.one_of_one_le (by rw [one_le_div ha]; linarith [hx.1]),
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2])
      hb.le), sub_zero, mul_one]

private lemma hasDerivAt_smoothTransition_div (a x : ℝ) :
    HasDerivAt (fun t ↦ Real.smoothTransition ((t - a) / a))
      (a⁻¹ * deriv Real.smoothTransition ((x - a) / a)) x :=
  ((((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt).comp x
    (((hasDerivAt_id x).sub_const a).div_const a)).congr_deriv
    (by dsimp; rw [one_div, mul_comm])

private lemma deriv_cutoffBump (a b x : ℝ) : deriv (cutoffBump a b) x =
    (a⁻¹ * deriv Real.smoothTransition ((x - a) / a)) * (1 - Real.smoothTransition ((x - b) / b)) -
    Real.smoothTransition ((x - a) / a) * (b⁻¹ * deriv Real.smoothTransition ((x - b) / b)) := by
  have h := ((hasDerivAt_smoothTransition_div a x).mul
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_smoothTransition_div b x))).deriv
  change deriv (cutoffBump a b) x = _ at h; rw [h]; dsimp only [Pi.sub_apply]; ring

private lemma integrable_Ioi_of_continuousOn_supp {f : ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hcont : ContinuousOn f (Icc a b)) (hvan : ∀ x > 0, x ∉ Ioo a b → f x = 0) :
    Integrable f (volume.restrict (Ioi (0 : ℝ))) := by
  have hsub : Ioo a b ⊆ Ioi (0 : ℝ) := fun _ hx ↦ ha.trans hx.1
  refine ((integrable_indicator_iff measurableSet_Ioo).2 (by
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.2 hsub]
    exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  by_cases hmem : x ∈ Ioo a b
  exacts [indicator_of_mem hmem f, by rw [indicator_of_notMem hmem, hvan x hx hmem] ]

private lemma hasDerivAt_norm_sq_vec {y : ℝ → Vec n} {v : Vec n} {x : ℝ} (hy : HasDerivAt y v x) :
    HasDerivAt (fun t ↦ ‖y t‖ ^ 2) (2 * (⟪y x, v⟫_ℂ).re) x := by
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hy.inner ℂ hy)
  rw [show Complex.reCLM (⟪y x, v⟫_ℂ + ⟪v, y x⟫_ℂ) = 2 * (⟪y x, v⟫_ℂ).re by
    change (⟪y x, v⟫_ℂ + ⟪v, y x⟫_ℂ).re = _
    rw [Complex.add_re, ← inner_conj_symm (y x) v, Complex.conj_re]; ring] at h2
  exact h2.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
    simpa [RCLike.re_to_complex] using (inner_self_eq_norm_sq (𝕜 := ℂ) (y t)).symm)

private lemma intervalIntegral_eq_setIntegral_Ioi {f : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hvan : ∀ x, x ∉ Ioo a b → f x = 0) : ∫ x in a..b, f x = ∫ x in Ioi (0 : ℝ), f x := by
  have hsub : Ioo a b ⊆ Ioi (0 : ℝ) := fun _ hx ↦ ha.trans hx.1
  rw [intervalIntegral.integral_of_le hab, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← Set.inter_eq_right.2 hsub, ← setIntegral_indicator measurableSet_Ioo]
  refine setIntegral_congr_ae measurableSet_Ioi (Eventually.of_forall fun x _ ↦ ?_)
  by_cases hx : x ∈ Ioo a b
  exacts [indicator_of_mem hx f, by rw [indicator_of_notMem hx, hvan x hx] ]

private lemma eqOn_zero_of_intervalIntegral_norm_sq_eq_zero {f : ℝ → Vec n} {a b : ℝ}
    (hab : a < b) (hcont : ContinuousOn f (Icc a b))
    (hint : ∫ x in a..b, ‖f x‖ ^ 2 = 0) : ∀ x ∈ Icc a b, f x = 0 := fun x hx ↦ by
  have h0 : ∫ t in Icc a b, ‖f t‖ ^ 2 = 0 := by
    rw [← setIntegral_congr_set Ioo_ae_eq_Icc, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hab.le]; exact hint
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (Measure.eqOn_Icc_of_ae_eq (μ := volume) hab.ne
    ((integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hcont.norm.pow 2).integrableOn_Icc).mp h0) (hcont.norm.pow 2) continuousOn_const hx))

private lemma memLp_Ioo_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ENNReal}
    {ψ : ℝ → ℝ} {f : ℝ → E} {a b : ℝ} (hψ : ContinuousOn ψ (Icc a b))
    (hf : MemLp f p (volume.restrict (Ioo a b))) :
    MemLp (fun x ↦ ψ x • f x) p (volume.restrict (Ioo a b)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ
  refine (hf.norm.const_mul (max M 0)).mono' ((hψ.mono Ioo_subset_Icc_self).aestronglyMeasurable
    measurableSet_Ioo |>.smul hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact (norm_smul (ψ x) (f x)).le.trans (mul_le_mul_of_nonneg_right
    ((hM x (Ioo_subset_Icc_self hx)).trans (le_max_left _ _)) (norm_nonneg _))

private lemma integrable_re_inner_maxRep (hq : IsLocallySummablePotential q)
    (u : (LMaxOp hq).domain) :
    Integrable (fun x ↦ (⟪maxRep u x, (LMaxOp hq u : ℝ → Vec n) x⟫_ℂ).re)
      (volume.restrict (Ioi (0 : ℝ))) :=
  (Complex.reCLM.integrable_comp (L2.integrable_inner (𝕜 := ℂ) (u : HalfLineL2 n)
    (LMaxOp hq u))).congr (by filter_upwards [ae_eq_maxRep u] with x hx; rw [← hx]; rfl)

/-- **Wienholtz cutoff localization identity.** Multiplying any `u ∈ (LMaxOp hq).domain` by a
real-valued $C^2$ cutoff `φ` with compact support in `(a, b) ⊂ (0, ∞)` yields an element
`v ∈ (LMinOp hq).domain` representing `φ • u` whose quadratic form satisfies the Wienholtz
identity. -/
theorem wienholtz_identity (hq : IsLocallySummablePotential q)
    (u : (LMaxOp hq).domain) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hsupp : ∀ x, x ∉ Ioo a b → φ x = 0) :
    ∃ v : (LMinOp hq).domain,
      (∀ x ≥ 0, maxRep ⟨(v : HalfLineL2 n), (LMinOp_le_LMaxOp hq).1 v.2⟩ x =
        φ x • maxRep u x) ∧
      (⟪(v : HalfLineL2 n), LMinOp hq v⟫_ℂ).re =
        (∫ x in Ioi (0 : ℝ), (φ x) ^ 2 * (⟪maxRep u x, (LMaxOp hq u : ℝ → Vec n) x⟫_ℂ).re) +
        ∫ x in Ioi (0 : ℝ), (deriv φ x) ^ 2 * ‖maxRep u x‖ ^ 2 := by
  have hφ_diff := hφ.differentiable (by norm_num); have hφ_cont := hφ_diff.continuous
  have hφ'_cd : ContDiff ℝ 1 (deriv φ) := ((contDiff_succ_iff_deriv (n := 1)).mp hφ).2.2
  have hφ'_diff := hφ'_cd.differentiable (by norm_num); have hφ'_cont := hφ'_diff.continuous
  have hφ''_cont : Continuous (deriv (deriv φ)) := hφ'_cd.continuous_deriv le_rfl
  have hφa : φ a = 0 := hsupp a (by simp); have hφb : φ b = 0 := hsupp b (by simp)
  have hφ'_van : ∀ x, x ∉ Ioo a b → deriv φ x = 0 := fun x hnot ↦ by
    rcases le_or_gt x a with hxa | hxa
    · exact deriv_eq_zero_of_const_side (s := -1) (by norm_num) hφ'_cont fun s hs ↦
        hsupp s fun h ↦ not_lt.mpr (by linarith) h.1
    · exact deriv_eq_zero_of_const_side (s := 1) one_ne_zero hφ'_cont fun s hs ↦
        hsupp s fun h ↦ not_lt.mpr (by linarith [not_lt.mp fun h' ↦ hnot ⟨hxa, h'⟩]) h.2
  have hφ'a := hφ'_van a (by simp); have hφ'b := hφ'_van b (by simp)
  let y := maxRep u; let y' := maxRepDeriv u; let g : ℝ → Vec n := (LMaxOp hq u : ℝ → Vec n)
  let φ' := deriv φ; let φ'' := deriv φ'
  let z : ℝ → Vec n := fun x ↦ φ x • y x; let z' : ℝ → Vec n := fun x ↦ φ x • y' x + φ' x • y x
  let fz : ℝ → Vec n := fun x ↦ φ x • g x - (2 * φ' x) • y' x - φ'' x • y x
  have hy_sol : IsCarathODESolOn q g a b y y' :=
    (isCarathODESolHalfLine_maxRep u b (ha.le.trans hab.le)).mono hq le_rfl
      (integrableOn_Icc_of_halfLineL2 (LMaxOp hq u) le_rfl) ha.le hab.le le_rfl
  have hcz : ContinuousOn z (Icc a b) := hφ_cont.continuousOn.smul hy_sol.2.1
  have hcz' : ContinuousOn z' (Icc a b) :=
    (hφ_cont.continuousOn.smul hy_sol.2.2.1).add (hφ'_cont.continuousOn.smul hy_sol.2.1)
  have hg_int : IntegrableOn g (Icc a b) volume := integrableOn_Icc_of_halfLineL2 _ ha.le
  have hfz_sol : IsCarathODESolOn q fz a b z z' := by
    refine ⟨hab.le, hcz, hcz', fun x hx ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        hx.1 (hcz.mono (Icc_subset_Icc_right hx.2))
        (fun t ht ↦ (hφ_diff t).hasDerivAt.smul (hy_sol.hasDerivAt_y ⟨ht.1, ht.2.trans_le hx.2⟩))
        ((hcz'.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)).symm,
      fun x hx ↦ ?_⟩
    have h1_int : IntervalIntegrable (fun t ↦ φ' t • y' t + φ'' t • y t) volume a x :=
      ((hφ'_cont.continuousOn.smul (hy_sol.2.2.1.mono (Icc_subset_Icc_right hx.2))).add
        (hφ''_cont.continuousOn.smul (hy_sol.2.1.mono
          (Icc_subset_Icc_right hx.2)))).intervalIntegrable_of_Icc hx.1
    have h1_ftc := (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
      (hφ'_cont.continuousOn.smul (hy_sol.2.1.mono (Icc_subset_Icc_right hx.2)))
      (fun t ht ↦ (hφ'_diff t).hasDerivAt.smul (hy_sol.hasDerivAt_y ⟨ht.1, ht.2.trans_le hx.2⟩))
      h1_int).symm
    change φ' x • y x - φ' a • y a = ∫ s in a..x, φ' s • y' s + φ'' s • y s at h1_ftc
    have hy'_ac : AbsolutelyContinuousOnInterval y' a x :=
      (((LipschitzWith.const (y' a)).lipschitzOnWith.absolutelyContinuousOnInterval).add
        ((((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).2
          ((integrableOn_qCLM_maxRep u ha.le hab.le).sub hg_int)).mono_set
          (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc.mpr (Or.inl hx))))
          |>.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)).congr fun t ht ↦ by
        rw [uIcc_of_le hx.1] at ht
        exact (eq_add_of_sub_eq' (hy_sol.2.2.2.2 t ⟨ht.1, ht.2.trans hx.2⟩)).symm
    have hprod_ac : AbsolutelyContinuousOnInterval (fun s ↦ φ s • y' s) a x :=
      (((hφ.of_le (by norm_num)).contDiffOn.absolutelyContinuousOnInterval).prodMk hy'_ac)
        |>.comp_of_contDiffAt (φ := fun p : ℝ × Vec n ↦ p.1 • p.2)
          fun _ _ ↦ (contDiff_fst.smul contDiff_snd).contDiffAt
    have hder_prod : ∀ᵐ s, s ∈ uIoc a x →
        HasDerivAt (fun t ↦ φ t • y' t) (φ s • (qCLM q s (y s) - g s) + φ' s • y' s) s := by
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1
          (hy_sol.ae_hasDerivAt_y' hq ha.le (hg_int.mono_set Ioo_subset_Icc_self)),
        (by simp [ae_iff, measure_singleton] : ∀ᵐ s : ℝ, s ≠ x)] with s hs hnex hmem
      rw [uIoc_of_le hx.1] at hmem
      exact (hφ_diff s).hasDerivAt.smul (hs ⟨hmem.1, (lt_of_le_of_ne hmem.2 hnex).trans_le hx.2⟩)
    rw [show z' x - z' a = (φ x • y' x - φ a • y' a) + (φ' x • y x - φ' a • y a) by
        simp only [z']; abel, (hprod_ac.integral_eq_sub_of_ae_hasDerivAt hder_prod).symm,
      h1_ftc, ← intervalIntegral.integral_add
        (hprod_ac.intervalIntegrable_of_ae_hasDerivAt hder_prod) h1_int]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [z, fz]; rw [(qCLM q s).map_smul_of_tower (φ s) (y s), smul_sub, two_mul, add_smul]
    abel
  have hsub : Ioo a b ⊆ Ioi (0 : ℝ) := fun _ hx ↦ ha.trans hx.1
  have hfz_lp : MemLp fz 2 (volume.restrict (Ioo a b)) := by
    have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
    have h2_cont : ContinuousOn (fun x ↦ (2 * φ' x) • y' x + φ'' x • y x) (Icc a b) :=
      ((continuousOn_const.mul hφ'_cont.continuousOn).smul hy_sol.2.2.1).add
        (hφ''_cont.continuousOn.smul hy_sol.2.1)
    obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn h2_cont
    rw [show fz = fun x ↦ φ x • g x - ((2 * φ' x) • y' x + φ'' x • y x) from
      funext fun x ↦ by simp only [fz]; abel]
    exact (memLp_Ioo_smul (hφ_cont.continuousOn (s := Icc a b))
      ((Lp.memLp (LMaxOp hq u)).mono_measure (Measure.restrict_mono hsub le_rfl))).sub
      (MemLp.of_bound ((h2_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
        M2 (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
               exact hM2 x (Ioo_subset_Icc_self hx)))
  obtain ⟨vMax, hv_rep, _, hv_L⟩ := exists_maxDomain_of_compact_sol hq ha.le hab hfz_lp hfz_sol
    (fun _ ↦ ⟨by simp [z, hφa], by simp [z', φ', hφa, hφ'a]⟩)
    (by simp [z, hφb]) (by simp [z', φ', hφb, hφ'b])
  have hv_rep' : ∀ x ≥ 0, maxRep vMax x = φ x • y x := fun x hx ↦ by
    rw [hv_rep x hx]; split_ifs with hIcc
    exacts [rfl, by rw [hsupp x fun h ↦ hIcc (Ioo_subset_Icc_self h), zero_smul] ]
  let v : (LMinOp hq).domain := ⟨(vMax : HalfLineL2 n), LMinOp_domain hq ▸
    ⟨vMax.2, a, b, ha, hab, fun x hx hnot ↦ by rw [hv_rep' x hx, hsupp x hnot, zero_smul]⟩⟩
  refine ⟨v, hv_rep', ?_⟩
  have hv_ae_z : ((vMax : HalfLineL2 n) : ℝ → Vec n) =ᵐ[volume.restrict (Ioi (0 : ℝ))] z := by
    filter_upwards [ae_eq_maxRep vMax, ae_restrict_mem measurableSet_Ioi] with x hx hp
    rw [hx, hv_rep' x hp.le]
  have hinner : (⟪(v : HalfLineL2 n), LMinOp hq v⟫_ℂ).re =
      Complex.reCLM (∫ x in a..b, ⟪z x, fz x⟫_ℂ) := by
    congr 1; rw [LMinOp_apply hq v, inner_halfLineL2_eq_intervalIntegral
      (g := (Ioo a b).indicator fz) ha.le hab.le hv_ae_z hv_L
      (Eventually.of_forall fun x hx ↦ Or.inr (indicator_of_notMem hx fz))]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      by_cases hx : x ∈ Ioo a b <;> simp [z, hx, hsupp]
  have hInt_fz : IntervalIntegrable (fun x ↦ ⟪z x, fz x⟫_ℂ) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 (((L2.integrable_inner (𝕜 := ℂ)
      (vMax : HalfLineL2 n) (LMaxOp hq vMax)).mono_measure (Measure.restrict_mono hsub
      le_rfl)).congr (by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hv_ae_z,
          ae_restrict_of_ae_restrict_of_subset hsub hv_L, ae_restrict_mem measurableSet_Ioo]
          with x h1 h2 hx; rw [h1, h2, indicator_of_mem hx]))
  let F' : ℝ → ℝ := fun x ↦
    (φ' x * φ' x + φ x * φ'' x) * ‖y x‖ ^ 2 + φ x * φ' x * (2 * (⟪y x, y' x⟫_ℂ).re)
  have hF'_cont : ContinuousOn F' (Icc a b) := (((hφ'_cont.continuousOn.mul
    hφ'_cont.continuousOn).add (hφ_cont.continuousOn.mul hφ''_cont.continuousOn)).mul
    (hy_sol.2.1.norm.pow 2)).add ((hφ_cont.continuousOn.mul hφ'_cont.continuousOn).mul
    (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
      (hy_sol.2.1.inner hy_sol.2.2.1))))
  have hF_int : ∫ x in a..b, F' x = 0 := by
    simpa [hφa, hφb] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
      ((hφ_cont.continuousOn.mul hφ'_cont.continuousOn).mul (hy_sol.2.1.norm.pow 2))
      (fun t ht ↦ ((hφ_diff t).hasDerivAt.mul (hφ'_diff t).hasDerivAt).mul
        (hasDerivAt_norm_sq_vec (hy_sol.hasDerivAt_y ht)))
      (hF'_cont.intervalIntegrable_of_Icc hab.le)
  have hInt_term1 : IntervalIntegrable (fun x ↦ (φ x) ^ 2 * (⟪y x, g x⟫_ℂ).re) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 (memLp_one_iff_integrable.mp
      (memLp_Ioo_smul ((hφ_cont.continuousOn (s := Icc a b)).pow 2) (memLp_one_iff_integrable.mpr
        ((integrable_re_inner_maxRep hq u).mono_measure (Measure.restrict_mono hsub le_rfl)))))
  have hInt_term2 : IntervalIntegrable (fun x ↦ (φ' x) ^ 2 * ‖y x‖ ^ 2) volume a b :=
    ((hφ'_cont.continuousOn.pow 2).mul (hy_sol.2.1.norm.pow 2)).intervalIntegrable_of_Icc hab.le
  have hpt : ∀ x, Complex.reCLM ⟪z x, fz x⟫_ℂ =
      ((φ x) ^ 2 * (⟪y x, g x⟫_ℂ).re + (φ' x) ^ 2 * ‖y x‖ ^ 2) - F' x := fun x ↦ by
    have hnorm : (⟪y x, y x⟫_ℂ).re = ‖y x‖ ^ 2 := by
      simpa only [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (y x)
    simp only [Complex.reCLM_apply, z, fz, F', ← Complex.coe_smul, inner_sub_right,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hnorm]; ring
  rw [hinner, ← Complex.reCLM.intervalIntegral_comp_comm hInt_fz,
    intervalIntegral.integral_congr (fun x _ ↦ hpt x), intervalIntegral.integral_sub
      (hInt_term1.add hInt_term2) (hF'_cont.intervalIntegrable_of_Icc hab.le), hF_int, sub_zero,
    intervalIntegral.integral_add hInt_term1 hInt_term2,
    intervalIntegral_eq_setIntegral_Ioi ha hab.le (fun x hx ↦ by simp [hsupp x hx]),
    intervalIntegral_eq_setIntegral_Ioi ha hab.le (fun x hx ↦ by simp [φ', hφ'_van x hx])]

/-! ### 2. Povzner–Wienholtz Kernel Bound -/

private lemma norm_maxRep_le_mul_of_evalZero_eq_zero {hq : IsLocallySummablePotential q}
    (u : (LMaxOp hq).domain) (h0 : evalZero hq u = 0) :
    ∃ M ≥ 0, ∀ x ∈ Icc (0 : ℝ) 1, ‖maxRep u x‖ ≤ M * x := by
  obtain ⟨M₀, hM₀⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (maxRepDeriv_continuousOn u zero_le_one)
  refine ⟨max M₀ 0, le_max_right _ _, fun x hx ↦ ?_⟩
  have hftc := (isCarathODESolHalfLine_maxRep u 1 zero_le_one).2.2.2.1 x hx
  rw [show maxRep u 0 = 0 from h0, sub_zero] at hftc
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := max M₀ 0) (a := (0 : ℝ))
    (b := x) (f := maxRepDeriv u) fun t ht ↦ by
      rw [uIoc_of_le hx.1] at ht; exact (hM₀ t ⟨ht.1.le, ht.2.trans hx.2⟩).trans (le_max_left _ _)
  rw [sub_zero, abs_of_nonneg hx.1] at hle; exact hftc ▸ hle

/-- **Povzner–Wienholtz uniqueness step.** If $L_0$ is positive definite, then any solution
$u \in \ker L_{\max}$ satisfying $u(0) = 0$ vanishes identically. -/
theorem eq_zero_of_mem_kerLMax_of_evalZero_eq_zero (hq : IsLocallySummablePotential q)
    (hpos : IsPositiveDefiniteL0 hq) (u : (LMaxOp hq).domain)
    (hker : LMaxOp hq u = 0) (h0 : evalZero hq u = 0) : u = 0 := by
  obtain ⟨c, hc_pos, hc_lb⟩ := (isPositiveDefiniteL0_iff_LMinOp hq).mp hpos
  obtain ⟨M, hM0, hM⟩ := norm_maxRep_le_mul_of_evalZero_eq_zero u h0
  obtain ⟨B, hB0, hB⟩ := exists_bound_deriv_smoothTransition
  have ⟨hint_u, hnorm_u⟩ := halfLineL2_norm_sq_eq_integral u
  have hint_zero : ∀ a b : ℝ, 0 < a → a < b → ∫ x in a..b, ‖maxRep u x‖ ^ 2 = 0 := by
    intro a b ha hab; set I : ℝ := ∫ x in a..b, ‖maxRep u x‖ ^ 2
    by_contra hIne; have hI_pos : 0 < I := lt_of_le_of_ne
      (intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _) (Ne.symm hIne)
    set K : ℝ := 4 * B ^ 2 * M ^ 2
    set ε : ℝ := min (min (a / 4) (1 / 4)) (c * I / (4 * (K + 1)))
    have hε_pos : 0 < ε := lt_min (lt_min (by linarith) (by norm_num))
      (div_pos (mul_pos hc_pos hI_pos) (by positivity))
    have h2ε_a : 2 * ε < a := by
      have h : ε ≤ a / 4 := (min_le_left _ _).trans (min_le_left _ _); linarith
    have h2ε_1 : 2 * ε < 1 := by
      have h : ε ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _); linarith
    have hε_est : K * ε ≤ c * I / 4 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans (by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
        nlinarith [mul_pos hc_pos hI_pos])
    set R : ℝ := max (max (b + 1) 2)
      (Real.sqrt (4 * (B ^ 2 + 1) * (‖(u : HalfLineL2 n)‖ ^ 2 + 1) / (c * I)))
    have hb_R : b < R := lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans (le_max_left _ _))
    have hR_pos : 0 < R := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans (le_max_left _ _))
    have hR_est : (B ^ 2 / R ^ 2) * ‖(u : HalfLineL2 n)‖ ^ 2 ≤ c * I / 4 := by
      have hsq : 4 * (B ^ 2 + 1) * (‖(u : HalfLineL2 n)‖ ^ 2 + 1) / (c * I) ≤ R ^ 2 := by
        simpa [Real.sq_sqrt (by positivity : 0 ≤
          4 * (B ^ 2 + 1) * (‖(u : HalfLineL2 n)‖ ^ 2 + 1) / (c * I))] using
          (sq_le_sq₀ (Real.sqrt_nonneg _) hR_pos.le).mpr (le_max_right _ _)
      rw [div_le_iff₀ (mul_pos hc_pos hI_pos)] at hsq
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (pow_pos hR_pos 2) (by norm_num : (0 : ℝ) < 4)]
      nlinarith
    obtain ⟨v, hv_rep, hv_id⟩ := wienholtz_identity hq u (contDiff_cutoffBump ε R) hε_pos
      (by linarith) (fun x hx ↦ cutoffBump_eq_zero hε_pos hR_pos hx)
    have h0' : (LMaxOp hq u : ℝ → Vec n) =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 :=
      hker ▸ Lp.coeFn_zero (Vec n) 2 (volume.restrict (Ioi (0 : ℝ)))
    rw [MeasureTheory.integral_congr_ae (g := fun _ ↦ (0 : ℝ)) (by
      filter_upwards [h0'] with x hx; simp [hx]), MeasureTheory.integral_zero, zero_add] at hv_id
    have hlb := hc_lb v; rw [RCLike.re_to_complex, hv_id] at hlb
    have hI_le_v : I ≤ ‖(v : HalfLineL2 n)‖ ^ 2 := by
      refine le_trans (le_of_eq (intervalIntegral.integral_congr fun x hx ↦ ?_))
        (intervalIntegral_norm_sq_le_halfLineL2 ⟨_, (LMinOp_le_LMaxOp hq).1 v.2⟩ ha.le hab.le)
      rw [uIcc_of_le hab.le] at hx; rw [hv_rep x (ha.le.trans hx.1),
        cutoffBump_eq_one hε_pos hR_pos ⟨by linarith [hx.1], by linarith [hx.2]⟩, one_smul]
    have hbd_st : ∀ r x, 0 < r → |r⁻¹ * deriv Real.smoothTransition ((x - r) / r)| ≤ B / r :=
      fun r x hr ↦ by rw [abs_mul, abs_inv, abs_of_pos hr, div_eq_inv_mul B r]
                      exact mul_le_mul_of_nonneg_left (hB _) (inv_nonneg.mpr hr.le)
    have hdom : ∀ x ∈ Ioi (0 : ℝ), (deriv (cutoffBump ε R) x) ^ 2 * ‖maxRep u x‖ ^ 2 ≤
        (Ioo ε (2 * ε)).indicator (fun _ ↦ K) x + (B ^ 2 / R ^ 2) * ‖maxRep u x‖ ^ 2 := by
      intro x _; rw [deriv_cutoffBump ε R x]
      by_cases hL : x ∈ Ioo ε (2 * ε)
      · have hR0 :=
          deriv_smoothTransition_div_eq_zero hR_pos (x := x) fun h ↦ by linarith [h.1, hL.2]
        have h21 : 1 - Real.smoothTransition ((x - R) / R) = 1 := by
          rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
            (by linarith [hL.2]) hR_pos.le), sub_zero]
        rw [hR0, mul_zero, mul_zero, sub_zero, h21, mul_one, indicator_of_mem hL]
        have hd : (ε⁻¹ * deriv Real.smoothTransition ((x - ε) / ε)) ^ 2 ≤ (B / ε) ^ 2 := by
          rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hbd_st ε x hε_pos)
        have hy : ‖maxRep u x‖ ^ 2 ≤ (2 * M * ε) ^ 2 := (sq_le_sq₀ (norm_nonneg _)
          (by positivity)).mpr (by
          have := hM x ⟨hε_pos.le.trans hL.1.le, hL.2.le.trans h2ε_1.le⟩; nlinarith [hL.2])
        have hprod := mul_le_mul hd hy (sq_nonneg _) (by positivity)
        rw [show (B / ε) ^ 2 * (2 * M * ε) ^ 2 = K by
          simp only [K]; field_simp [hε_pos.ne']; ring] at hprod
        linarith [show 0 ≤ (B ^ 2 / R ^ 2) * ‖maxRep u x‖ ^ 2 by positivity]
      · rw [deriv_smoothTransition_div_eq_zero hε_pos hL, mul_zero, zero_mul, zero_sub, neg_sq,
          indicator_of_notMem hL, zero_add]
        refine mul_le_mul_of_nonneg_right (by
          rw [← sq_abs, ← div_pow]; refine (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr ?_
          rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
          exact (mul_le_mul (Real.smoothTransition.le_one _) (hbd_st R x hR_pos) (by positivity)
            zero_le_one).trans (one_mul _).le) (sq_nonneg _)
    have hint_lhs : Integrable (fun x ↦ (deriv (cutoffBump ε R) x) ^ 2 * ‖maxRep u x‖ ^ 2)
        (volume.restrict (Ioi (0 : ℝ))) := integrable_Ioi_of_continuousOn_supp (a := ε) (b := 2 * R)
      hε_pos ((((contDiff_cutoffBump ε R).continuous_deriv (by norm_num)).continuousOn.pow 2).mul
        (((maxRep_continuousOn u (by linarith : (0 : ℝ) ≤ 2 * R)).mono
          (Icc_subset_Icc_left hε_pos.le)).norm.pow 2)) fun x _ hnot ↦ by
        rw [deriv_cutoffBump ε R x, deriv_smoothTransition_div_eq_zero hε_pos
          (fun h ↦ hnot ⟨h.1, by linarith [h.2]⟩), deriv_smoothTransition_div_eq_zero hR_pos
          (fun h ↦ hnot ⟨by linarith [h.1], h.2⟩)]; simp
    have hsub : Ioo ε (2 * ε) ⊆ Ioi (0 : ℝ) := fun _ hx ↦ hε_pos.trans hx.1
    have hint_ind : Integrable ((Ioo ε (2 * ε)).indicator (fun _ ↦ K))
        (volume.restrict (Ioi (0 : ℝ))) := by
      rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.2 hsub]
      exact integrableOn_const (by simp)
    have hupper := integral_mono_ae hint_lhs (hint_ind.add (hint_u.const_mul _))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; exact hdom x hx)
    dsimp only [Pi.add_apply] at hupper
    rw [integral_add hint_ind (hint_u.const_mul _), MeasureTheory.integral_const_mul, ← hnorm_u,
      setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.2 hsub, setIntegral_const,
      smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)] at hupper
    have hcI := mul_le_mul_of_nonneg_left hI_le_v hc_pos.le; linarith [mul_pos hc_pos hI_pos]
  have hzero_pos : ∀ x > 0, maxRep u x = 0 := fun x hx ↦
    eqOn_zero_of_intervalIntegral_norm_sq_eq_zero (by linarith) ((maxRep_continuousOn u
      (by linarith)).mono (Icc_subset_Icc_left (by linarith)))
      (hint_zero (x / 2) (x + 1) (by linarith) (by linarith)) x ⟨by linarith, by linarith⟩
  exact Subtype.ext <| Lp.ext <| (ae_eq_maxRep u).trans ((by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; exact hzero_pos x hx :
      maxRep u =ᵐ[volume.restrict (Ioi (0 : ℝ))] (0 : ℝ → Vec n)).trans
    (Lp.coeFn_zero (Vec n) 2 (volume.restrict (Ioi (0 : ℝ)))).symm)

theorem evalZeroKer_injective (hq : IsLocallySummablePotential q) (hpos : IsPositiveDefiniteL0 hq) :
    Function.Injective (evalZeroKer hq) := fun u₁ u₂ hEq ↦ by
  have h0 := eq_zero_of_mem_kerLMax_of_evalZero_eq_zero hq hpos ⟨_, (u₁ - u₂).2.1⟩ (u₁ - u₂).2.2
    (by rw [← evalZeroKer_apply, map_sub, hEq, sub_self])
  exact sub_eq_zero.mp (Subtype.ext (congrArg (fun x : (LMaxOp hq).domain ↦ (x : HalfLineL2 n)) h0))

theorem finiteDimensional_kerLMax (hq : IsLocallySummablePotential q)
    (hpos : IsPositiveDefiniteL0 hq) : FiniteDimensional ℂ (kerLMax hq) :=
  FiniteDimensional.of_injective (evalZeroKer hq) (evalZeroKer_injective hq hpos)

theorem finrank_kerLMax_le (hq : IsLocallySummablePotential q) (hpos : IsPositiveDefiniteL0 hq) :
    Module.finrank ℂ (kerLMax hq) ≤ n := by
  have := finiteDimensional_kerLMax hq hpos; simpa [finrank_euclideanSpace_fin] using
    LinearMap.finrank_le_finrank_of_injective (evalZeroKer_injective hq hpos)

/-! ### 3. Friedrichs Extension, Bounded Inverse, and Algebraic Vishik Decompositions -/

/-- The Friedrichs self-adjoint extension $L$ of a positive-definite minimal Schrödinger operator
$L_0$. -/
def LFriedrichs (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) : HalfLineL2 n →ₗ.[ℂ] HalfLineL2 n :=
  LinearPMap.friedrichsExtension (L0Op hq) (L0Op_isFormalAdjoint hq hherm)
    (Classical.choose_spec hpos).2

theorem L0Op_le_LFriedrichs (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) : L0Op hq ≤ LFriedrichs hq hherm hpos :=
  LinearPMap.le_friedrichsExtension (L0Op hq) (dense_domain_L0Op hq hherm)
    (L0Op_isFormalAdjoint hq hherm) (Classical.choose_spec hpos).2

theorem LFriedrichs_le_LMaxOp (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) : LFriedrichs hq hherm hpos ≤ LMaxOp hq := by
  rw [← L0Op_adjoint_eq_LMaxOp hq hherm]
  exact LinearPMap.friedrichsExtension_le_adjoint (L0Op hq)
    (L0Op_isFormalAdjoint hq hherm) (Classical.choose_spec hpos).2

theorem LFriedrichs_isSelfAdjoint (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) :
    IsSelfAdjoint (LFriedrichs hq hherm hpos) :=
  LinearPMap.isSelfAdjoint_friedrichsExtension (L0Op hq) (dense_domain_L0Op hq hherm)
    (L0Op_isFormalAdjoint hq hherm) (Classical.choose_spec hpos).2

theorem LFriedrichs_isClosed (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) : (LFriedrichs hq hherm hpos).IsClosed := by
  have hSA := LFriedrichs_isSelfAdjoint hq hherm hpos
  exact (LinearPMap.isSelfAdjoint_def.mp hSA) ▸ LinearPMap.adjoint_isClosed hSA.dense_domain

theorem LFriedrichs_hasLowerBound_pos (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) :
    0 < Classical.choose hpos ∧
      (LFriedrichs hq hherm hpos).HasLowerBound (Classical.choose hpos) :=
  ⟨(Classical.choose_spec hpos).1, LinearPMap.hasLowerBound_friedrichsExtension (L0Op hq)
    (dense_domain_L0Op hq hherm) (L0Op_isFormalAdjoint hq hherm) (Classical.choose_spec hpos).2⟩

theorem LFriedrichs_bijective (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) : Function.Bijective (LFriedrichs hq hherm hpos).toFun := by
  obtain ⟨hc_pos, hc_lb⟩ := LFriedrichs_hasLowerBound_pos hq hherm hpos
  have hSA := LFriedrichs_isSelfAdjoint hq hherm hpos
  have hinj : Function.Injective (LFriedrichs hq hherm hpos).toFun := fun x y hxy ↦ by
    have hnorm := hc_lb.norm_le_inv_sub_mul_norm_sub_smul hc_pos (x - y)
    have h0 : LFriedrichs hq hherm hpos (x - y) = 0 :=
      (LinearPMap.map_sub _ x y).trans (sub_eq_zero.mpr hxy)
    simp only [sub_zero, h0, map_zero, zero_smul, norm_zero, mul_zero] at hnorm
    exact sub_eq_zero.mp (Subtype.ext (norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _))))
  have hdense : DenseRange (fun x : (LFriedrichs hq hherm hpos).domain ↦
      LFriedrichs hq hherm hpos x - ((0 : ℝ) : ℂ) • (x : HalfLineL2 n)) := by
    refine (LinearPMap.denseRange_sub_smul_iff_forall_adjoint_apply_eq_smul
      hSA.dense_domain (0 : ℝ)).mpr fun y hy ↦ ?_
    have hAdj := LinearPMap.isSelfAdjoint_def.mp hSA
    have h0 : (LFriedrichs hq hherm hpos).toFun ⟨_, (le_of_eq hAdj).1 y.2⟩ = 0 := by
      change LFriedrichs hq hherm hpos _ = 0
      rw [← (le_of_eq hAdj).2 (x := y) (y := ⟨_, (le_of_eq hAdj).1 y.2⟩) rfl, hy]; simp
    exact congrArg Subtype.val (hinj (h0.trans (LinearPMap.map_zero _).symm))
  exact ⟨hinj, fun z ↦ by
    obtain ⟨x, hx⟩ := hc_lb.surjective_sub_smul_of_denseRange
      (LFriedrichs_isClosed hq hherm hpos) hc_pos hdense z
    exact ⟨x, by simpa using hx⟩⟩

/-- The bounded inverse $L^{-1} : \mathcal{H} \to \mathcal{H}$ of the positive-definite Friedrichs
extension $L$. -/
def friedrichsInv (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) : HalfLineL2 n →L[ℂ] HalfLineL2 n :=
  let e := LinearEquiv.ofBijective _ (LFriedrichs_bijective hq hherm hpos)
  LinearMap.mkContinuous ((LFriedrichs hq hherm hpos).domain.subtype.comp e.symm.toLinearMap)
    (Classical.choose hpos)⁻¹ fun g ↦ by
      have ⟨hc_pos, hc_lb⟩ := LFriedrichs_hasLowerBound_pos hq hherm hpos
      have happ : LFriedrichs hq hherm hpos (e.symm g) = g := e.apply_symm_apply g
      simpa [happ] using hc_lb.norm_le_inv_sub_mul_norm_sub_smul hc_pos (e.symm g)

theorem friedrichsInv_mem_domain (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) (g : HalfLineL2 n) :
    friedrichsInv hq hherm hpos g ∈ (LFriedrichs hq hherm hpos).domain :=
  ((LinearEquiv.ofBijective _ (LFriedrichs_bijective hq hherm hpos)).symm g).2

theorem LFriedrichs_friedrichsInv (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) (g : HalfLineL2 n) :
    LFriedrichs hq hherm hpos ⟨_, friedrichsInv_mem_domain hq hherm hpos g⟩ = g :=
  (LinearEquiv.ofBijective _ (LFriedrichs_bijective hq hherm hpos)).apply_symm_apply g

theorem friedrichsInv_LFriedrichs (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    (x : (LFriedrichs hq hherm hpos).domain) :
    friedrichsInv hq hherm hpos (LFriedrichs hq hherm hpos x) = (x : HalfLineL2 n) :=
  congrArg Subtype.val
    ((LinearEquiv.ofBijective _ (LFriedrichs_bijective hq hherm hpos)).symm_apply_apply x)

theorem friedrichsInv_injective (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) : Function.Injective (friedrichsInv hq hherm hpos) :=
  fun g₁ g₂ hEq ↦ by
    rw [← LFriedrichs_friedrichsInv hq hherm hpos g₁, ← LFriedrichs_friedrichsInv hq hherm hpos g₂]
    exact congrArg (LFriedrichs hq hherm hpos) (Subtype.ext hEq)

theorem friedrichsInv_isSelfAdjoint (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) :
    IsSelfAdjoint (friedrichsInv hq hherm hpos) := by
  rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint]
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  have hsym := (LFriedrichs_isSelfAdjoint hq hherm hpos).isFormalAdjoint
    ⟨_, friedrichsInv_mem_domain hq hherm hpos y⟩ ⟨_, friedrichsInv_mem_domain hq hherm hpos x⟩
  rw [LFriedrichs_friedrichsInv, LFriedrichs_friedrichsInv] at hsym; exact hsym.symm

theorem range_L0Op_orthogonal_eq_kerLMax (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) : (LinearMap.range (L0Op hq).toFun)ᗮ = kerLMax hq := by
  ext y; rw [Submodule.mem_orthogonal', mem_kerLMax_iff]
  have heq := L0Op_adjoint_eq_LMaxOp hq hherm; constructor
  · intro horth
    obtain ⟨hy, hTy⟩ := (LinearPMap.forall_inner_sub_smul_eq_zero_iff
      (dense_domain_L0Op hq hherm) (0 : ℝ) y).mp fun x ↦ by simpa using horth _ ⟨x, rfl⟩
    refine ⟨(le_of_eq heq).1 hy, ?_⟩
    rw [← (le_of_eq heq).2 (x := ⟨y, hy⟩) (y := ⟨y, (le_of_eq heq).1 hy⟩) rfl, hTy]; simp
  · rintro ⟨hy, hLy⟩ z ⟨x, rfl⟩
    have hy' : y ∈ (L0Op hq)†.domain := (le_of_eq heq.symm).1 hy
    simpa using (LinearPMap.forall_inner_sub_smul_eq_zero_iff (dense_domain_L0Op hq hherm)
      (0 : ℝ) y).mpr ⟨hy', by rw [(le_of_eq heq).2 (x := ⟨y, hy'⟩) (y := ⟨y, hy⟩) rfl, hLy]; simp⟩ x

theorem isClosed_range_L0Op (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) :
    IsClosed (LinearMap.range (L0Op hq).toFun : Set (HalfLineL2 n)) := by
  obtain ⟨c, hc_pos, hc_lb⟩ := hpos
  have hcl := hc_lb.isClosed_range_sub_smul (L0Op_isClosed hq hherm) hc_pos
  rwa [show (LinearMap.range (L0Op hq).toFun : Set (HalfLineL2 n)) = Set.range
    (fun x : (L0Op hq).domain ↦ L0Op hq x - ((0 : ℝ) : ℂ) • (x : HalfLineL2 n)) by
      ext z; simp [LinearMap.mem_range] ]

/-- **First Vishik decomposition (submodule form)**:
$\mathrm{Dom}\,L_{\max} = \mathrm{Dom}\,L \dot{+} \mathcal{K}$. -/
theorem LMaxOp_domain_eq_sup_LFriedrichs_kerLMax (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) :
    (LMaxOp hq).domain = (LFriedrichs hq hherm hpos).domain ⊔ kerLMax hq := by
  refine le_antisymm (fun u hu ↦ ?_)
    (sup_le (LFriedrichs_le_LMaxOp hq hherm hpos).1 (kerLMax_le_LMaxOp_domain hq))
  let v := friedrichsInv hq hherm hpos (LMaxOp hq ⟨u, hu⟩)
  have hv_F := friedrichsInv_mem_domain hq hherm hpos (LMaxOp hq ⟨u, hu⟩)
  have hv_max : v ∈ (LMaxOp hq).domain := (LFriedrichs_le_LMaxOp hq hherm hpos).1 hv_F
  rw [← add_sub_cancel v u]; refine Submodule.add_mem_sup hv_F ⟨(LMaxOp hq).domain.sub_mem hu
    hv_max, ?_⟩
  have hvL : LMaxOp hq ⟨v, hv_max⟩ = LMaxOp hq ⟨u, hu⟩ := by
    rw [← (LFriedrichs_le_LMaxOp hq hherm hpos).2 (x := ⟨v, hv_F⟩) (y := ⟨v, hv_max⟩) rfl,
      LFriedrichs_friedrichsInv]
  change LMaxOp hq (⟨u, hu⟩ - ⟨v, hv_max⟩) = 0; rw [LinearPMap.map_sub, hvL, sub_self]

theorem disjoint_LFriedrichs_domain_kerLMax (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) :
    Disjoint (LFriedrichs hq hherm hpos).domain (kerLMax hq) := by
  rw [Submodule.disjoint_def]; rintro w hwF ⟨hwM, hLw⟩
  have hLF : (LFriedrichs hq hherm hpos).toFun ⟨w, hwF⟩ = 0 := by
    change LFriedrichs hq hherm hpos ⟨w, hwF⟩ = 0
    rw [(LFriedrichs_le_LMaxOp hq hherm hpos).2 (x := ⟨w, hwF⟩) (y := ⟨w, hwM⟩) rfl, hLw]
  exact congrArg Subtype.val
    ((LFriedrichs_bijective hq hherm hpos).1 (hLF.trans (LinearPMap.map_zero _).symm))

/-- **Second Vishik decomposition (submodule form)**:
$\mathrm{Dom}\,L = \mathrm{Dom}\,L_0 \dot{+} L^{-1}\mathcal{K}$. -/
theorem LFriedrichs_domain_eq_sup_L0Op_friedrichsInv_kerLMax (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) :
    (LFriedrichs hq hherm hpos).domain =
      (L0Op hq).domain ⊔ (kerLMax hq).map (friedrichsInv hq hherm hpos).toLinearMap := by
  refine le_antisymm (fun v hv ↦ ?_) (sup_le (L0Op_le_LFriedrichs hq hherm hpos).1
    (by rintro _ ⟨k, _, rfl⟩; exact friedrichsInv_mem_domain hq hherm hpos k))
  set R : Submodule ℂ (HalfLineL2 n) := LinearMap.range (L0Op hq).toFun
  let _ : CompleteSpace R := (isClosed_range_L0Op hq hherm hpos).completeSpace_coe
  let _ : R.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace R
  let w := LFriedrichs hq hherm hpos ⟨v, hv⟩; let p := R.starProjection w
  have hq_mem : w - p ∈ kerLMax hq := by
    rw [← range_L0Op_orthogonal_eq_kerLMax hq hherm]; exact R.sub_starProjection_mem_orthogonal w
  obtain ⟨u₀, hu₀⟩ := LinearMap.mem_range.mp (R.starProjection_apply_mem w)
  have hu₀_F := (L0Op_le_LFriedrichs hq hherm hpos).1 u₀.2
  have hinv_F := friedrichsInv_mem_domain hq hherm hpos (w - p)
  have hEq_F : (LFriedrichs hq hherm hpos).toFun ⟨v, hv⟩ = (LFriedrichs hq hherm hpos).toFun
      (⟨(u₀ : HalfLineL2 n), hu₀_F⟩ + ⟨friedrichsInv hq hherm hpos (w - p), hinv_F⟩) := by
    change w = LFriedrichs hq hherm hpos (⟨_, hu₀_F⟩ + ⟨_, hinv_F⟩)
    rw [LinearPMap.map_add, LFriedrichs_friedrichsInv,
      ← (L0Op_le_LFriedrichs hq hherm hpos).2 (x := u₀) (y := ⟨_, hu₀_F⟩) rfl]
    change w = (L0Op hq).toFun u₀ + (w - p); rw [hu₀, add_sub_cancel]
  rw [show v = (u₀ : HalfLineL2 n) + friedrichsInv hq hherm hpos (w - p) from
    congrArg Subtype.val ((LFriedrichs_bijective hq hherm hpos).1 hEq_F)]
  exact Submodule.add_mem_sup u₀.2 (Submodule.mem_map_of_mem hq_mem)

theorem disjoint_L0Op_domain_friedrichsInv_kerLMax (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) :
    Disjoint (L0Op hq).domain ((kerLMax hq).map (friedrichsInv hq hherm hpos).toLinearMap) := by
  rw [Submodule.disjoint_def]; rintro w hw0 ⟨k, _, rfl⟩
  have hk_R : k ∈ LinearMap.range (L0Op hq).toFun := LinearMap.mem_range.mpr ⟨⟨_, hw0⟩, by
    change L0Op hq ⟨_, hw0⟩ = k
    rw [(L0Op_le_LFriedrichs hq hherm hpos).2 (x := ⟨_, hw0⟩)
      (y := ⟨_, friedrichsInv_mem_domain hq hherm hpos k⟩) rfl, LFriedrichs_friedrichsInv]⟩
  have hk_orth : k ∈ (LinearMap.range (L0Op hq).toFun)ᗮ :=
    (range_L0Op_orthogonal_eq_kerLMax hq hherm).symm ▸ ‹k ∈ kerLMax hq›
  rw [inner_self_eq_zero.mp ((Submodule.mem_orthogonal' _ k).mp hk_orth k hk_R), map_zero]

/-- **Full Vishik decomposition (submodule form)**:
$\mathrm{Dom}\,L_{\max} = \mathrm{Dom}\,L_0 \dot{+} L^{-1}\mathcal{K} \dot{+} \mathcal{K}$. -/
theorem LMaxOp_domain_eq_vishik_sup (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) :
    (LMaxOp hq).domain = (L0Op hq).domain ⊔
      (kerLMax hq).map (friedrichsInv hq hherm hpos).toLinearMap ⊔ kerLMax hq := by
  rw [LMaxOp_domain_eq_sup_LFriedrichs_kerLMax hq hherm hpos,
    LFriedrichs_domain_eq_sup_L0Op_friedrichsInv_kerLMax hq hherm hpos]

private lemma existsUnique_add_of_sup_disjoint {E : Type*} [AddCommGroup E] [Module ℂ E]
    {S T : Submodule ℂ E} (hD : Disjoint S T) {u : E} (hu : u ∈ S ⊔ T) :
    ∃! p : S × T, u = (p.1 : E) + (p.2 : E) := by
  obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp hu
  refine ⟨⟨⟨s, hs⟩, ⟨t, ht⟩⟩, rfl, fun ⟨s', t'⟩ heq ↦ ?_⟩
  have hsub : (s' : E) - s = t - (t' : E) := sub_eq_sub_iff_add_eq_add.mpr (by
    rw [← add_comm s t, heq])
  have hs_eq : (s' : E) = s := sub_eq_zero.mp (Submodule.disjoint_def.mp hD _
    (S.sub_mem s'.2 hs) (hsub ▸ T.sub_mem ht t'.2))
  rw [hs_eq, sub_self] at hsub
  exact Prod.ext (Subtype.ext hs_eq) (Subtype.ext (sub_eq_zero.mp hsub.symm).symm)

theorem existsUnique_vishik_decomp_friedrichs (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) (u : (LMaxOp hq).domain) :
    ∃! p : (LFriedrichs hq hherm hpos).domain × kerLMax hq,
      (u : HalfLineL2 n) = (p.1 : HalfLineL2 n) + (p.2 : HalfLineL2 n) :=
  existsUnique_add_of_sup_disjoint (disjoint_LFriedrichs_domain_kerLMax hq hherm hpos)
    (LMaxOp_domain_eq_sup_LFriedrichs_kerLMax hq hherm hpos ▸ u.2)

/-- **Unique Vishik decomposition**: every $u \in \mathrm{Dom}\,L_{\max}$ decomposes uniquely as
$u = u_0 + L^{-1} g + h$ with $u_0 \in \mathrm{Dom}\,L_0$ and $g, h \in \mathcal{K}$. -/
theorem existsUnique_vishik_decomp (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) (u : (LMaxOp hq).domain) :
    ∃! p : (L0Op hq).domain × kerLMax hq × kerLMax hq, (u : HalfLineL2 n) = (p.1 : HalfLineL2 n) +
      friedrichsInv hq hherm hpos (p.2.1 : HalfLineL2 n) + (p.2.2 : HalfLineL2 n) := by
  obtain ⟨⟨v, h⟩, hvh, huniqF⟩ := existsUnique_vishik_decomp_friedrichs hq hherm hpos u
  obtain ⟨⟨u₀, w⟩, hu₀w, huniqL⟩ := existsUnique_add_of_sup_disjoint
    (disjoint_L0Op_domain_friedrichsInv_kerLMax hq hherm hpos)
    ((LFriedrichs_domain_eq_sup_L0Op_friedrichsInv_kerLMax hq hherm hpos).le v.2)
  obtain ⟨g, hg, hgw⟩ := w.2
  refine ⟨⟨u₀, ⟨g, hg⟩, h⟩, (by dsimp only; rw [hvh, hu₀w, ← hgw]; rfl), fun ⟨u₀', g', h'⟩ heq ↦ ?_⟩
  have hpair := huniqF ⟨⟨_, (LFriedrichs hq hherm hpos).domain.add_mem
    ((L0Op_le_LFriedrichs hq hherm hpos).1 u₀'.2) (friedrichsInv_mem_domain hq hherm hpos _)⟩,
    h'⟩ heq
  have hpair2 := huniqL ⟨u₀', ⟨_, Submodule.mem_map_of_mem g'.2⟩⟩ (congrArg
    (fun p ↦ (p.1 : HalfLineL2 n)) hpair).symm
  exact Prod.ext (Prod.ext_iff.mp hpair2).1 (Prod.ext (Subtype.ext (friedrichsInv_injective
    hq hherm hpos ((congrArg (fun p ↦ (p.2 : HalfLineL2 n)) hpair2).trans hgw.symm)))
    (Prod.ext_iff.mp hpair).2)

private lemma vishik_decomp_eq_maxDomain (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) (u : (LMaxOp hq).domain)
    (u₀ : (L0Op hq).domain) (g h : kerLMax hq) (heq : (u : HalfLineL2 n) = (u₀ : HalfLineL2 n) +
      friedrichsInv hq hherm hpos (g : HalfLineL2 n) + (h : HalfLineL2 n)) :
    u = (⟨(u₀ : HalfLineL2 n), (L0Op_le_LMaxOp hq hherm).1 u₀.2⟩ : (LMaxOp hq).domain) +
      ⟨friedrichsInv hq hherm hpos (g : HalfLineL2 n), (LFriedrichs_le_LMaxOp hq hherm hpos).1
        (friedrichsInv_mem_domain hq hherm hpos _)⟩ + ⟨(h : HalfLineL2 n), h.2.1⟩ :=
  Subtype.ext heq

theorem LMaxOp_apply_of_vishik_decomp (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) (u : (LMaxOp hq).domain)
    (u₀ : (L0Op hq).domain) (g h : kerLMax hq) (heq : (u : HalfLineL2 n) = (u₀ : HalfLineL2 n) +
      friedrichsInv hq hherm hpos (g : HalfLineL2 n) + (h : HalfLineL2 n)) :
    LMaxOp hq u = L0Op hq u₀ + (g : HalfLineL2 n) := by
  rw [vishik_decomp_eq_maxDomain hq hherm hpos u u₀ g h heq, LinearPMap.map_add, LinearPMap.map_add]
  have hF := friedrichsInv_mem_domain hq hherm hpos (g : HalfLineL2 n)
  rw [((L0Op_le_LMaxOp hq hherm).2 (x := u₀) rfl).symm, ← (LFriedrichs_le_LMaxOp hq hherm hpos).2
    (x := ⟨_, hF⟩) (y := ⟨_, (LFriedrichs_le_LMaxOp hq hherm hpos).1 hF⟩) rfl,
    LFriedrichs_friedrichsInv, h.2.2, add_zero]

/-! ### 4. Kernel Dimension, Minimal Domain, Green's Identity, and $L_{\mathrm{Dir}}$ -/

private def domL0InMax (hq : IsLocallySummablePotential q) : Submodule ℂ (LMaxOp hq).domain :=
  (L0Op hq).domain.comap (LMaxOp hq).domain.subtype

private def quotEquivL0 (hq : IsLocallySummablePotential q)
    {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (f : A × B →ₗ[ℂ] (LMaxOp hq).domain)
    (huniq : ∀ u : (LMaxOp hq).domain, ∃! p : (L0Op hq).domain × A × B,
      (u : HalfLineL2 n) = (p.1 : HalfLineL2 n) + ((f p.2 : (LMaxOp hq).domain) : HalfLineL2 n)) :
    (A × B) ≃ₗ[ℂ] ((LMaxOp hq).domain ⧸ domL0InMax hq) :=
  LinearEquiv.ofBijective ((domL0InMax hq).mkQ.comp f) ⟨fun x₁ x₂ hEq ↦ by
      have hm : (f (x₁ - x₂) : HalfLineL2 n) ∈ (L0Op hq).domain :=
        (Submodule.Quotient.mk_eq_zero (domL0InMax hq)).mp
          (show ((domL0InMax hq).mkQ.comp f) (x₁ - x₂) = 0 by rw [map_sub, hEq, sub_self])
      obtain ⟨_, _, hu⟩ := huniq (f (x₁ - x₂))
      exact sub_eq_zero.mp (congrArg Prod.snd ((hu ⟨0, x₁ - x₂⟩ (by simp)).trans (hu ⟨⟨_, hm⟩,
        0, 0⟩ (by simp [show ((0 : A), (0 : B)) = 0 from rfl])).symm)),
    fun qx ↦ by
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective (domL0InMax hq) qx
      obtain ⟨⟨s, ab⟩, heq, _⟩ := huniq u; refine ⟨ab, ?_⟩
      change Submodule.Quotient.mk (f ab) = Submodule.Quotient.mk u; rw [Submodule.Quotient.eq]
      change ((f ab : (LMaxOp hq).domain) : HalfLineL2 n) - (u : HalfLineL2 n) ∈ (L0Op hq).domain
      rw [show ((f ab : (LMaxOp hq).domain) : HalfLineL2 n) - (u : HalfLineL2 n) =
        -(s : HalfLineL2 n) by rw [heq]; abel]; exact (L0Op hq).domain.neg_mem s.2⟩

private def vishikQuotEquiv (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) :
    (kerLMax hq × kerLMax hq) ≃ₗ[ℂ] ((LMaxOp hq).domain ⧸ domL0InMax hq) :=
  let f : (kerLMax hq × kerLMax hq) →ₗ[ℂ] (LMaxOp hq).domain :=
    { toFun := fun p ↦ ⟨friedrichsInv hq hherm hpos (p.1 : HalfLineL2 n) + (p.2 : HalfLineL2 n),
        (LMaxOp hq).domain.add_mem ((LFriedrichs_le_LMaxOp hq hherm hpos).1
          (friedrichsInv_mem_domain hq hherm hpos _)) p.2.2.1⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [map_add]; abel)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [map_smul, smul_add]) }
  quotEquivL0 hq f fun u ↦ (existsUnique_congr fun _ ↦ by rw [add_assoc]; rfl).mp
    (existsUnique_vishik_decomp hq hherm hpos u)

private def boundaryQuotMap (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q) :
    ((LMaxOp hq).domain ⧸ domL0InMax hq) →ₗ[ℂ] Vec n × Vec n :=
  Submodule.liftQ (domL0InMax hq) (evalBoundary hq) fun u hu ↦ by
    rw [LinearMap.mem_ker, evalBoundary_apply]
    exact Prod.ext (evalZero_eq_zero_of_mem_L0Op hq hherm ⟨_, hu⟩)
      (evalDerivZero_eq_zero_of_mem_L0Op hq hherm ⟨_, hu⟩)

private lemma boundaryQuotMap_surjective (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) : Function.Surjective (boundaryQuotMap hq hherm) := fun y ↦ by
  obtain ⟨u, hu⟩ := evalBoundary_surjective hq hherm y; exact ⟨Submodule.Quotient.mk u, hu⟩

/-- **Exact kernel dimension**: $\dim_{\mathbb{C}} \mathcal{K} = n$. -/
theorem finrank_kerLMax (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) : Module.finrank ℂ (kerLMax hq) = n := by
  have := finiteDimensional_kerLMax hq hpos; let e := vishikQuotEquiv hq hherm hpos
  have := e.finiteDimensional
  have hQ_dim : Module.finrank ℂ ((LMaxOp hq).domain ⧸ domL0InMax hq) =
      2 * Module.finrank ℂ (kerLMax hq) := by rw [← e.finrank_eq, Module.finrank_prod]; omega
  have h1 := LinearMap.finrank_le_finrank_of_surjective (boundaryQuotMap_surjective hq hherm)
  rw [Module.finrank_prod, finrank_euclideanSpace_fin] at h1
  have := finrank_kerLMax_le hq hpos; omega

/-- Linear isomorphism $\mathcal{K} \simeq_{\mathbb{C}} \mathbb{C}^n$ given by evaluation at $0$. -/
def kerLMaxEquiv (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) : kerLMax hq ≃ₗ[ℂ] Vec n :=
  let _ := finiteDimensional_kerLMax hq hpos
  LinearEquiv.ofBijective (evalZeroKer hq) ⟨evalZeroKer_injective hq hpos,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [finrank_kerLMax hq hherm hpos, finrank_euclideanSpace_fin])).mp
      (evalZeroKer_injective hq hpos)⟩

@[simp]
theorem kerLMaxEquiv_apply (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) (u : kerLMax hq) :
    kerLMaxEquiv hq hherm hpos u = evalZero hq ⟨(u : HalfLineL2 n), u.2.1⟩ := rfl

/-- **Exact characterization of $\mathrm{Dom}\,L_0$**:
$\mathrm{Dom}\,L_0 = \{u \in \mathrm{Dom}\,L_{\max} \mid u(0) = 0 \wedge u'(0) = 0\}$. -/
theorem domain_L0Op_eq (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) : (L0Op hq).domain = {u : HalfLineL2 n |
      ∃ hu : u ∈ (LMaxOp hq).domain, evalZero hq ⟨u, hu⟩ = 0 ∧ evalDerivZero hq ⟨u, hu⟩ = 0} := by
  have := finiteDimensional_kerLMax hq hpos; let e := vishikQuotEquiv hq hherm hpos
  have := e.finiteDimensional
  have hQ_dim : Module.finrank ℂ ((LMaxOp hq).domain ⧸ domL0InMax hq) =
      Module.finrank ℂ (Vec n × Vec n) := by rw [← e.finrank_eq, Module.finrank_prod,
    Module.finrank_prod, finrank_kerLMax hq hherm hpos, finrank_euclideanSpace_fin]
  have hBQ_inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hQ_dim).mpr
    (boundaryQuotMap_surjective hq hherm)
  ext u; constructor
  · exact fun hu ↦ ⟨(L0Op_le_LMaxOp hq hherm).1 hu, evalZero_eq_zero_of_mem_L0Op hq hherm ⟨u, hu⟩,
      evalDerivZero_eq_zero_of_mem_L0Op hq hherm ⟨u, hu⟩⟩
  · rintro ⟨hu, h0, h1⟩; exact (Submodule.Quotient.mk_eq_zero (domL0InMax hq)).mp (hBQ_inj (by
      change evalBoundary hq ⟨u, hu⟩ = boundaryQuotMap hq hherm 0
      rw [map_zero]; exact Prod.ext h0 h1))

/-- **Full Green's (Lagrange) identity** on all of `(LMaxOp hq).domain` when $L_0$ is positive
definite. -/
theorem green_identity_LMaxOp (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) (u v : (LMaxOp hq).domain) :
    ⟪(u : HalfLineL2 n), LMaxOp hq v⟫_ℂ - ⟪LMaxOp hq u, (v : HalfLineL2 n)⟫_ℂ =
      ⟪evalZero hq u, evalDerivZero hq v⟫_ℂ - ⟪evalDerivZero hq u, evalZero hq v⟫_ℂ := by
  obtain ⟨vc, hvc0, hvc1, hvcsupp⟩ :=
    exists_compact_maxDomain_with_boundary hq hherm (evalZero hq v) (evalDerivZero hq v)
  have hv0_mem : ((v - vc : (LMaxOp hq).domain) : HalfLineL2 n) ∈ (L0Op hq).domain := by
    change _ ∈ ((L0Op hq).domain : Set (HalfLineL2 n)); rw [domain_L0Op_eq hq hherm hpos]
    exact ⟨(v - vc).2, by change evalZero hq (v - vc) = 0; rw [map_sub, hvc0, sub_self],
      by change evalDerivZero hq (v - vc) = 0; rw [map_sub, hvc1, sub_self]⟩
  have heq := L0Op_adjoint_eq_LMaxOp hq hherm
  let u' : (L0Op hq)†.domain := ⟨(u : HalfLineL2 n), (le_of_eq heq.symm).1 u.2⟩
  have hL0 : ⟪(u : HalfLineL2 n), LMaxOp hq (v - vc)⟫_ℂ =
      ⟪LMaxOp hq u, ((v - vc : (LMaxOp hq).domain) : HalfLineL2 n)⟫_ℂ := by
    rw [← (L0Op_le_LMaxOp hq hherm).2 (x := ⟨_, hv0_mem⟩) (y := v - vc) rfl,
      ← (le_of_eq heq).2 (x := u') (y := u) rfl]
    exact (LinearPMap.adjoint_isFormalAdjoint (dense_domain_L0Op hq hherm) u' ⟨_, hv0_mem⟩).symm
  have hLc := lagrange_identity_compact_right hq hherm u vc zero_lt_one hvcsupp
  rw [hvc0, hvc1] at hLc
  rw [LinearPMap.map_sub, Submodule.coe_sub, inner_sub_right, inner_sub_right] at hL0
  linear_combination hL0 + hLc

theorem LDirichlet_isFormalAdjoint (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) :
    (LDirichlet hq).IsFormalAdjoint (LDirichlet hq) := fun u v ↦ by
  have hu : (u : HalfLineL2 n) ∈ dirichletDomain hq := LDirichlet_domain hq ▸ u.2
  have hv : (v : HalfLineL2 n) ∈ dirichletDomain hq := LDirichlet_domain hq ▸ v.2
  have hG := green_identity_LMaxOp hq hherm hpos ⟨_, hu.1⟩ ⟨_, hv.1⟩
  rw [hu.2, hv.2, inner_zero_left, inner_zero_right, sub_self, ← (LDirichlet_le_LMaxOp hq).2
    (x := u) (y := ⟨_, hu.1⟩) rfl, ← (LDirichlet_le_LMaxOp hq).2 (x := v) (y := ⟨_, hv.1⟩) rfl]
    at hG
  exact (sub_eq_zero.mp hG).symm

/-- The Dirichlet realization $L_{\mathrm{Dir}}$ is self-adjoint whenever $L_0$ is positive
definite. -/
theorem LDirichlet_isSelfAdjoint (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) :
    IsSelfAdjoint (LDirichlet hq) := by
  have hd := (dense_domain_L0Op hq hherm).mono (L0Op_le_LDirichlet hq hherm).1
  have hle := (LDirichlet_isFormalAdjoint hq hherm hpos).le_adjoint hd
  have hleMax : (LDirichlet hq)† ≤ LMaxOp hq := L0Op_adjoint_eq_LMaxOp hq hherm ▸
    LinearPMap.adjoint_antitone (dense_domain_L0Op hq hherm) (L0Op_le_LDirichlet hq hherm)
  rw [LinearPMap.isSelfAdjoint_def]
  refine (LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 fun u hu ↦ ?_)).symm
  rw [LDirichlet_domain hq]; have huM : u ∈ (LMaxOp hq).domain := hleMax.1 hu
  obtain ⟨v, hv0, hv1, hvsupp⟩ :=
    exists_compact_maxDomain_with_boundary hq hherm 0 (evalZero hq ⟨u, huM⟩)
  have hvD : (v : HalfLineL2 n) ∈ (LDirichlet hq).domain := (LDirichlet_domain hq).symm ▸ ⟨v.2, hv0⟩
  have hL := lagrange_identity_compact_right hq hherm ⟨u, huM⟩ v zero_lt_one hvsupp
  have hadj := LinearPMap.adjoint_isFormalAdjoint hd ⟨u, hu⟩ ⟨_, hvD⟩
  rw [hleMax.2 (x := ⟨u, hu⟩) (y := ⟨u, huM⟩) rfl,
    (LDirichlet_le_LMaxOp hq).2 (x := ⟨_, hvD⟩) (y := v) rfl] at hadj
  rw [← hadj, sub_self, hv0, hv1, inner_zero_right, sub_zero] at hL
  exact ⟨huM, inner_self_eq_zero.mp hL.symm⟩

/-! ### 5. IMS Localization, KLMN Sobolev Estimate, and $L = L_{\mathrm{Dir}}$ -/

private def imsAngle (x : ℝ) : ℝ := (Real.pi / 2) * Real.smoothTransition (2 * x - 1)
private def imsChi1 (x : ℝ) : ℝ := Real.cos (imsAngle x)
private def imsChi2 (x : ℝ) : ℝ := Real.sin (imsAngle x)

private lemma contDiff_imsAngle : ContDiff ℝ 2 imsAngle :=
  contDiff_const.mul ((Real.smoothTransition.contDiff (n := 2)).comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))

private lemma contDiff_imsChi1 : ContDiff ℝ 2 imsChi1 := Real.contDiff_cos.comp contDiff_imsAngle
private lemma contDiff_imsChi2 : ContDiff ℝ 2 imsChi2 := Real.contDiff_sin.comp contDiff_imsAngle

private lemma exists_ims_deriv_bound :
    ∃ K ≥ (0 : ℝ), ∀ x : ℝ, (deriv imsChi1 x) ^ 2 + (deriv imsChi2 x) ^ 2 ≤ K := by
  obtain ⟨B, _, hB⟩ := exists_bound_deriv_smoothTransition
  refine ⟨(Real.pi * B) ^ 2, by positivity, fun x ↦ ?_⟩
  have hd_st : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (2 * x - 1))
      (2 * x - 1) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have hd_lin : HasDerivAt (fun t : ℝ ↦ 2 * t - 1) 2 x := by
    simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).sub_const 1
  have hd_ang : HasDerivAt imsAngle (Real.pi * deriv Real.smoothTransition (2 * x - 1)) x :=
    ((hd_st.comp x hd_lin).const_mul (Real.pi / 2)).congr_deriv (by ring)
  have hc1 := ((Real.hasDerivAt_cos (imsAngle x)).comp x hd_ang).deriv
  have hc2 := ((Real.hasDerivAt_sin (imsAngle x)).comp x hd_ang).deriv
  change deriv imsChi1 x = _ at hc1; change deriv imsChi2 x = _ at hc2
  rw [hc1, hc2, show (-Real.sin (imsAngle x) * (Real.pi * deriv Real.smoothTransition (2 * x - 1)))
      ^ 2 + (Real.cos (imsAngle x) * (Real.pi * deriv Real.smoothTransition (2 * x - 1))) ^ 2 =
      (Real.pi * deriv Real.smoothTransition (2 * x - 1)) ^ 2 by
    nlinarith [Real.sin_sq_add_cos_sq (imsAngle x)], ← sq_abs, abs_mul, abs_of_pos Real.pi_pos]
  exact (sq_le_sq₀ (by positivity) (by positivity)).mpr
    (mul_le_mul_of_nonneg_left (hB _) Real.pi_pos.le)

private lemma ims_localization_LMinOp (hq : IsLocallySummablePotential q)
    (hpos : IsPositiveDefiniteL0 hq) :
    ∃ K ≥ (0 : ℝ), ∀ v : (LMinOp hq).domain, ∃ w : (LMinOp hq).domain,
      (∀ x ≥ 0, maxRep ⟨(w : HalfLineL2 n), (LMinOp_le_LMaxOp hq).1 w.2⟩ x =
        imsChi1 x • maxRep ⟨(v : HalfLineL2 n), (LMinOp_le_LMaxOp hq).1 v.2⟩ x) ∧
      (⟪(w : HalfLineL2 n), LMinOp hq w⟫_ℂ).re ≤
        (⟪(v : HalfLineL2 n), LMinOp hq v⟫_ℂ).re + K * ‖(v : HalfLineL2 n)‖ ^ 2 := by
  obtain ⟨c, hc_pos, hc_lb⟩ := (isPositiveDefiniteL0_iff_LMinOp hq).mp hpos
  obtain ⟨K, hK0, hK⟩ := exists_ims_deriv_bound; refine ⟨K, hK0, fun v ↦ ?_⟩
  obtain ⟨hv_dom, a₀, b₀, ha₀, hab₀, hvan⟩ : (v : HalfLineL2 n) ∈ minDomain hq :=
    LMinOp_domain hq ▸ v.2
  let vM : (LMaxOp hq).domain := ⟨(v : HalfLineL2 n), hv_dom⟩
  let η : ℝ → ℝ := cutoffBump (a₀ / 2) b₀; have hη_cd := contDiff_cutoffBump (a₀ / 2) b₀
  have hη_one : ∀ x ∈ Icc a₀ b₀, η x = 1 := fun x hx ↦
    cutoffBump_eq_one (by linarith) (ha₀.trans hab₀) ⟨by linarith [hx.1], hx.2⟩
  have hη_supp : ∀ x, x ∉ Ioo (a₀ / 2) (2 * b₀) → η x = 0 := fun x hx ↦
    cutoffBump_eq_zero (by linarith) (ha₀.trans hab₀) hx
  let φ₁ : ℝ → ℝ := η * imsChi1; let φ₂ : ℝ → ℝ := η * imsChi2
  obtain ⟨w₁, hw₁_rep, hw₁_id⟩ := wienholtz_identity hq vM (φ := φ₁) (a := a₀ / 2) (b := 2 * b₀)
    (hη_cd.mul contDiff_imsChi1) (half_pos ha₀) (by linarith)
    (fun x hx ↦ by change η x * imsChi1 x = 0; rw [hη_supp x hx, zero_mul])
  obtain ⟨w₂, _, hw₂_id⟩ := wienholtz_identity hq vM (φ := φ₂) (a := a₀ / 2) (b := 2 * b₀)
    (hη_cd.mul contDiff_imsChi2) (half_pos ha₀) (by linarith)
    (fun x hx ↦ by change η x * imsChi2 x = 0; rw [hη_supp x hx, zero_mul])
  refine ⟨w₁, fun x hx ↦ ?_, ?_⟩
  · rw [hw₁_rep x hx]; by_cases hmem : x ∈ Ioo a₀ b₀
    · change (η x * imsChi1 x) • _ = _; rw [hη_one x (Ioo_subset_Icc_self hmem), one_mul]
    · rw [hvan x hx hmem, smul_zero, smul_zero]
  · have hw₂_nn : 0 ≤ (⟪(w₂ : HalfLineL2 n), LMinOp hq w₂⟫_ℂ).re :=
      le_trans (mul_nonneg hc_pos.le (sq_nonneg _)) (hc_lb w₂)
    have hη_d0 : ∀ x ∈ Ioo a₀ b₀, deriv η x = 0 := fun x hx ↦
      ((hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with s hs
        exact hη_one s (Ioo_subset_Icc_self hs))).deriv
    have hsum_t1 :
        (∫ x in Ioi (0 : ℝ), (φ₁ x) ^ 2 * (⟪maxRep vM x, (LMaxOp hq vM : ℝ → Vec n) x⟫_ℂ).re) +
        (∫ x in Ioi (0 : ℝ), (φ₂ x) ^ 2 * (⟪maxRep vM x, (LMaxOp hq vM : ℝ → Vec n) x⟫_ℂ).re) =
        (⟪(v : HalfLineL2 n), LMinOp hq v⟫_ℂ).re := by
      have hint_base := integrable_re_inner_maxRep hq vM
      have hmk : ∀ ψ : ℝ → ℝ, Continuous ψ → (∀ x, |ψ x| ≤ 1) → Integrable (fun x ↦
          (η x * ψ x) ^ 2 * (⟪maxRep vM x, (LMaxOp hq vM : ℝ → Vec n) x⟫_ℂ).re)
          (volume.restrict (Ioi (0 : ℝ))) := fun ψ hψ hbd ↦
        hint_base.norm.mono' (((hη_cd.continuous.mul hψ).pow 2).aestronglyMeasurable.mul
            hint_base.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
          have hb := cutoffBump_bounds (a₀ / 2) b₀ x
          have hp : |η x * ψ x| ≤ 1 := (abs_mul _ _).trans_le ((mul_le_of_le_one_left
            (abs_nonneg _) ((abs_of_nonneg hb.1).trans_le hb.2)).trans (hbd x))
          rw [norm_mul, Real.norm_eq_abs, abs_pow]
          exact (mul_le_mul_of_nonneg_right (by nlinarith [hp, abs_nonneg (η x * ψ x)])
            (norm_nonneg _)).trans (one_mul _).le)
      dsimp only [φ₁, φ₂, Pi.mul_apply]
      rw [← integral_add (hmk imsChi1 contDiff_imsChi1.continuous fun x ↦ Real.abs_cos_le_one _)
          (hmk imsChi2 contDiff_imsChi2.continuous fun x ↦ Real.abs_sin_le_one _),
        LMinOp_apply hq v, L2.inner_def]
      refine (MeasureTheory.integral_congr_ae ?_).trans (Complex.reCLM.integral_comp_comm
        (L2.integrable_inner (𝕜 := ℂ) (vM : HalfLineL2 n) (LMaxOp hq vM)))
      filter_upwards [ae_eq_maxRep vM, ae_restrict_mem measurableSet_Ioi] with x hrep hx
      change _ = (⟪((vM : HalfLineL2 n) : ℝ → Vec n) x, _⟫_ℂ).re; rw [hrep]
      by_cases hmem : x ∈ Ioo a₀ b₀
      · simp only [hη_one x (Ioo_subset_Icc_self hmem), one_mul, imsChi1, imsChi2]
        linear_combination (⟪maxRep vM x, (LMaxOp hq vM : ℝ → Vec n) x⟫_ℂ).re *
          Real.cos_sq_add_sin_sq (imsAngle x)
      · rw [hvan x hx.le hmem]; simp
    have hsum_t2 : (∫ x in Ioi (0 : ℝ), (deriv φ₁ x) ^ 2 * ‖maxRep vM x‖ ^ 2) +
        (∫ x in Ioi (0 : ℝ), (deriv φ₂ x) ^ 2 * ‖maxRep vM x‖ ^ 2) ≤
        K * ‖(v : HalfLineL2 n)‖ ^ 2 := by
      have ⟨hint_v, hnorm_v⟩ := halfLineL2_norm_sq_eq_integral vM
      have hmk_int : ∀ f : ℝ → ℝ, Continuous f → Integrable (fun x ↦
          (f x) ^ 2 * ‖maxRep vM x‖ ^ 2) (volume.restrict (Ioi (0 : ℝ))) := fun f hf ↦
        integrable_Ioi_of_continuousOn_supp ha₀ ((hf.continuousOn.pow 2).mul
          (((maxRep_continuousOn vM (ha₀.le.trans hab₀.le)).mono
            (Icc_subset_Icc_left ha₀.le)).norm.pow 2)) fun x hx hmem ↦ by
          rw [hvan x hx.le hmem, norm_zero, zero_pow two_ne_zero, mul_zero]
      have hi1 := hmk_int (deriv φ₁) ((hη_cd.mul contDiff_imsChi1).continuous_deriv (by norm_num))
      have hi2 := hmk_int (deriv φ₂) ((hη_cd.mul contDiff_imsChi2).continuous_deriv (by norm_num))
      have hd : ∀ ψ : ℝ → ℝ, Differentiable ℝ ψ → ∀ x ∈ Ioo a₀ b₀,
          deriv (η * ψ) x = deriv ψ x := fun ψ hψ x hx ↦ by
        have hm := ((hη_cd.differentiable (by norm_num) x).hasDerivAt.mul (hψ x).hasDerivAt).deriv
        change deriv (η * ψ) x = deriv η x * ψ x + η x * deriv ψ x at hm
        rw [hm, hη_one x (Ioo_subset_Icc_self hx), hη_d0 x hx, zero_mul, one_mul, zero_add]
      rw [← integral_add hi1 hi2, hnorm_v, ← MeasureTheory.integral_const_mul]
      refine integral_mono_ae (hi1.add hi2) (hint_v.const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      by_cases hmem : x ∈ Ioo a₀ b₀
      · rw [hd imsChi1 (contDiff_imsChi1.differentiable (by norm_num)) x hmem,
          hd imsChi2 (contDiff_imsChi2.differentiable (by norm_num)) x hmem, ← add_mul]
        exact mul_le_mul_of_nonneg_right (hK x) (sq_nonneg _)
      · rw [hvan x hx.le hmem]; simp
    linarith [hw₁_id, hw₂_id, hsum_t1, hsum_t2, hw₂_nn]

private lemma sobolev_bound_LMinOp (hq : IsLocallySummablePotential q)
    (hpos : IsPositiveDefiniteL0 hq) :
    ∃ C ≥ 0, ∀ (v : (LMinOp hq).domain), ∀ x ∈ Icc (0 : ℝ) (1 / 2),
      ‖maxRep ⟨(v : HalfLineL2 n), (LMinOp_le_LMaxOp hq).1 v.2⟩ x‖ ^ 2 ≤
        (⟪(v : HalfLineL2 n), LMinOp hq v⟫_ℂ).re + C * ‖(v : HalfLineL2 n)‖ ^ 2 := by
  obtain ⟨c, hc_pos, hc_lb⟩ := (isPositiveDefiniteL0_iff_LMinOp hq).mp hpos
  obtain ⟨K, hK0, hIMS⟩ := ims_localization_LMinOp hq hpos
  let Q : ℝ := ∫ t in (0 : ℝ)..1, ‖qCLM q t‖
  have hQ_nn : 0 ≤ Q := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _
  refine ⟨K + 4 * (Q + 1), by positivity, fun v x hx ↦ ?_⟩
  obtain ⟨w, hw_rep, hw_ims⟩ := hIMS v
  let wM : (LMaxOp hq).domain := ⟨(w : HalfLineL2 n), (LMinOp_le_LMaxOp hq).1 w.2⟩
  let vM : (LMaxOp hq).domain := ⟨(v : HalfLineL2 n), (LMinOp_le_LMaxOp hq).1 v.2⟩
  have hw0 : maxRep wM 0 = 0 := by
    obtain ⟨_, a₀, _, ha₀, _, hvan⟩ : (v : HalfLineL2 n) ∈ minDomain hq := LMinOp_domain hq ▸ v.2
    rw [hw_rep 0 le_rfl, hvan 0 le_rfl (fun h ↦ ha₀.not_ge h.1.le), smul_zero]
  have hw_ge1 : ∀ t ≥ 1, maxRep wM t = 0 := fun t ht ↦ by
    rw [hw_rep t (zero_le_one.trans ht), show imsChi1 t = 0 by simp [imsChi1, imsAngle,
      Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * t - 1)], zero_smul]
  have hsol1 := isCarathODESolHalfLine_maxRep wM 1 zero_le_one
  have hqw_int := integrableOn_qCLM_maxRep wM le_rfl zero_le_one
  have henergy := energy_identity_Icc_re hq le_rfl ⟨zero_le_one, hsol1.2.1, hsol1.2.2.1,
    (hqw_int.sub (integrableOn_Icc_of_halfLineL2 (LMaxOp hq wM) le_rfl)).mono_set
      Ioo_subset_Icc_self, hsol1.2.2.2.1, hsol1.2.2.2.2⟩ hw0 (hw_ge1 1 le_rfl)
  rw [show (∫ t in (0 : ℝ)..1, ⟪maxRep wM t, -((fun s ↦ qCLM q s (maxRep wM s)) -
      (LMaxOp hq wM : ℝ → Vec n)) t + qCLM q t (maxRep wM t)⟫_ℂ).re =
      (⟪(w : HalfLineL2 n), LMinOp hq w⟫_ℂ).re by
    rw [intervalIntegral.integral_congr (g := fun t ↦ ⟪maxRep wM t, (LMaxOp hq wM : ℝ → Vec n) t⟫_ℂ)
        (fun t _ ↦ by dsimp; congr 1; abel), LMinOp_apply hq w,
      inner_halfLineL2_eq_intervalIntegral (v := LMaxOp hq wM) (g := (LMaxOp hq wM : ℝ → Vec n))
        le_rfl zero_le_one (ae_eq_maxRep wM) EventuallyEq.rfl (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht hnot
          exact Or.inl (hw_ge1 t (by by_contra hlt; exact hnot ⟨ht, lt_of_not_ge hlt⟩)))] ]
    at henergy
  obtain ⟨x₀, hx₀, hx₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hsol1.2.1.norm
  set S : ℝ := ‖maxRep wM x₀‖
  have hInt_d : IntervalIntegrable (fun t ↦ ‖maxRepDeriv wM t‖ ^ 2) volume 0 1 :=
    (hsol1.2.2.1.norm.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hInt_q : IntervalIntegrable (fun t ↦ (⟪maxRep wM t, qCLM q t (maxRep wM t)⟫_ℂ).re)
      volume 0 1 := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2
    (Complex.reCLM.integrable_comp ((hqw_int.norm.const_mul S).mono'
      (continuous_inner.comp_aestronglyMeasurable
        ((hsol1.2.1.aestronglyMeasurable measurableSet_Icc).prodMk hqw_int.aestronglyMeasurable))
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          exact (norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hx₀_max ht) (norm_nonneg _)))))
  have hq_lower : -(Q * S ^ 2) ≤ ∫ t in (0 : ℝ)..1,
      (⟪maxRep wM t, qCLM q t (maxRep wM t)⟫_ℂ).re := by
    have hInt_qn : IntervalIntegrable (fun t ↦ ‖qCLM q t‖ * S ^ 2) volume 0 1 :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2
        (hq.integrableOn_Icc le_rfl zero_le_one).norm).mul_const (S ^ 2)
    simpa [intervalIntegral.integral_neg, intervalIntegral.integral_mul_const, Q] using
      intervalIntegral.integral_mono_on zero_le_one hInt_qn.neg hInt_q fun t ht ↦ by
        refine (abs_le.mp ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_))).1
        exact (mul_le_mul (hx₀_max ht) ((ContinuousLinearMap.le_opNorm (qCLM q t) _).trans
          (mul_le_mul_of_nonneg_left (hx₀_max ht) (norm_nonneg _)))
          (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)
  rw [intervalIntegral.integral_add hInt_d hInt_q] at henergy
  have hdir_bound : ∫ t in (0 : ℝ)..1, ‖maxRepDeriv wM t‖ ^ 2 ≤
      (⟪(w : HalfLineL2 n), LMinOp hq w⟫_ℂ).re + Q * S ^ 2 := by linarith
  let δ : ℝ := (2 * (Q + 1))⁻¹; have hδ_pos : 0 < δ := inv_pos.mpr (by linarith)
  have hInt_w : IntervalIntegrable (fun t ↦ ‖maxRep wM t‖ ^ 2) volume 0 1 :=
    (hsol1.2.1.norm.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hInt_sum := (hInt_d.const_mul δ).add (hInt_w.const_mul δ⁻¹)
  have hS_amgm : S ^ 2 ≤ δ * (∫ t in (0 : ℝ)..1, ‖maxRepDeriv wM t‖ ^ 2) +
      δ⁻¹ * (∫ t in (0 : ℝ)..1, ‖maxRep wM t‖ ^ 2) := by
    have hInt_re : IntervalIntegrable (fun t ↦ 2 * (⟪maxRep wM t, maxRepDeriv wM t⟫_ℂ).re)
        volume 0 x₀ := (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
      ((hsol1.2.1.mono (Icc_subset_Icc_right hx₀.2)).inner
        (hsol1.2.2.1.mono (Icc_subset_Icc_right hx₀.2))))).intervalIntegrable_of_Icc hx₀.1
    have hS_ftc : S ^ 2 = ∫ t in (0 : ℝ)..x₀, 2 * (⟪maxRep wM t, maxRepDeriv wM t⟫_ℂ).re := by
      simpa [S, hw0] using (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx₀.1
        ((hsol1.2.1.mono (Icc_subset_Icc_right hx₀.2)).norm.pow 2)
        (fun t ht ↦ hasDerivAt_norm_sq_vec (hsol1.hasDerivAt_y ⟨ht.1, ht.2.trans_le hx₀.2⟩))
        hInt_re).symm
    have h1 := intervalIntegral.integral_mono_on hx₀.1 hInt_re
      (hInt_sum.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc.mpr (Or.inl hx₀)))) fun t _ ↦ by
        have hcs :=
          (Complex.re_le_norm _).trans (norm_inner_le_norm (maxRep wM t) (maxRepDeriv wM t))
        have hsq : 0 ≤ δ⁻¹ * (δ * ‖maxRepDeriv wM t‖ - ‖maxRep wM t‖) ^ 2 := by positivity
        have hexp : δ⁻¹ * (δ * ‖maxRepDeriv wM t‖ - ‖maxRep wM t‖) ^ 2 = δ * ‖maxRepDeriv wM t‖
            ^ 2 + δ⁻¹ * ‖maxRep wM t‖ ^ 2 - 2 * (‖maxRep wM t‖ * ‖maxRepDeriv wM t‖) := by
          field_simp [hδ_pos.ne']; ring
        linarith
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hInt_sum.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc.mpr (Or.inl hx₀))))
      (hInt_sum.mono_set (uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl hx₀)) right_mem_uIcc))
    have htail : 0 ≤ ∫ t in x₀..1, (δ * ‖maxRepDeriv wM t‖ ^ 2 + δ⁻¹ * ‖maxRep wM t‖ ^ 2) :=
      intervalIntegral.integral_nonneg hx₀.2 fun _ _ ↦ by positivity
    rw [hS_ftc, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hInt_d.const_mul δ) (hInt_w.const_mul δ⁻¹)]; linarith
  have hw_L2 : ∫ t in (0 : ℝ)..1, ‖maxRep wM t‖ ^ 2 ≤ ‖(v : HalfLineL2 n)‖ ^ 2 :=
    (intervalIntegral.integral_mono_on zero_le_one hInt_w
      ((maxRep_continuousOn vM zero_le_one).norm.pow 2 |>.intervalIntegrable_of_Icc zero_le_one)
      fun t ht ↦ by
        rw [hw_rep t ht.1, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        exact mul_le_of_le_one_left (sq_nonneg _) (by
          change (Real.cos (imsAngle t)) ^ 2 ≤ 1; nlinarith [Real.sin_sq_add_cos_sq (imsAngle t)]))
      |>.trans (intervalIntegral_norm_sq_le_halfLineL2 vM le_rfl zero_le_one)
  have hδQ : δ * Q ≤ 1 / 2 := by
    rw [inv_mul_eq_div, div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]; linarith
  have h2δ : 2 * δ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith
  have hw_nn : 0 ≤ (⟪(w : HalfLineL2 n), LMinOp hq w⟫_ℂ).re :=
    le_trans (mul_nonneg hc_pos.le (sq_nonneg _)) (hc_lb w)
  have hS_final : S ^ 2 ≤ (⟪(w : HalfLineL2 n), LMinOp hq w⟫_ℂ).re +
      4 * (Q + 1) * ‖(v : HalfLineL2 n)‖ ^ 2 := by
    have hstep1 := hS_amgm.trans (add_le_add (mul_le_mul_of_nonneg_left hdir_bound hδ_pos.le)
      (mul_le_mul_of_nonneg_left hw_L2 (inv_nonneg.mpr hδ_pos.le)))
    have hstep2 : S ^ 2 ≤ 2 * δ * (⟪(w : HalfLineL2 n), LMinOp hq w⟫_ℂ).re +
        2 * δ⁻¹ * ‖(v : HalfLineL2 n)‖ ^ 2 := by nlinarith [sq_nonneg S]
    rw [show 2 * δ⁻¹ = 4 * (Q + 1) by dsimp [δ]; rw [inv_inv]; ring] at hstep2
    nlinarith [hw_nn, h2δ]
  have hx_le_S : ‖maxRep vM x‖ ^ 2 ≤ S ^ 2 := by
    have hchi : imsChi1 x = 1 := by simp [imsChi1, imsAngle,
      Real.smoothTransition.zero_of_nonpos (by linarith [hx.2] : 2 * x - 1 ≤ 0)]
    rw [show maxRep vM x = maxRep wM x by rw [hw_rep x hx.1, hchi, one_smul] ]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (hx₀_max ⟨hx.1, hx.2.trans (by norm_num)⟩)
  linarith [hx_le_S, hS_final, hw_ims]

private lemma tendsto_maxRep_of_sq_tendsto {hq : IsLocallySummablePotential q}
    (w : ℕ → (LMaxOp hq).domain) (y : (LMaxOp hq).domain)
    (hL2 : Tendsto (fun k ↦ (w k : HalfLineL2 n)) atTop (𝓝 (y : HalfLineL2 n)))
    {g : ℕ × ℕ → ℝ} (hg : Tendsto g (atTop ×ˢ atTop) (𝓝 0))
    (hbound : ∀ k m, ∀ t ∈ Icc (0 : ℝ) (1 / 2), ‖maxRep (w k) t - maxRep (w m) t‖ ^ 2 ≤ g (k, m)) :
    ∀ x ∈ Icc (0 : ℝ) (1 / 2), Tendsto (fun k ↦ maxRep (w k) x) atTop (𝓝 (maxRep y x)) := by
  have hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ m ≥ N, ∀ x ∈ Icc (0 : ℝ) (1 / 2),
      ‖maxRep (w k) x - maxRep (w m) x‖ < ε := fun ε hε ↦ by
    obtain ⟨s₁, hs₁, s₂, hs₂, hsub⟩ := Filter.mem_prod_iff.mp (hg (Iio_mem_nhds (sq_pos_of_pos hε)))
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hs₁; obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hs₂
    refine ⟨max N₁ N₂, fun k hk m hm t ht ↦ ?_⟩
    have hsq := (hbound k m t ht).trans_lt
      (hsub ⟨hN₁ k (le_of_max_le_left hk), hN₂ m (le_of_max_le_right hm)⟩)
    nlinarith [norm_nonneg (maxRep (w k) t - maxRep (w m) t)]
  have hpt : ∀ x ∈ Icc (0 : ℝ) (1 / 2),
      ∃ fx : Vec n, Tendsto (fun k ↦ maxRep (w k) x) atTop (𝓝 fx) := fun x hx ↦
    cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hcauchy ε hε
      exact ⟨N, fun k hk m hm ↦ by simpa [dist_eq_norm] using hN k hk m hm x hx⟩)
  let f : ℝ → Vec n := fun x ↦
    if hx : x ∈ Icc (0 : ℝ) (1 / 2) then Classical.choose (hpt x hx) else 0
  have hf_lim : ∀ x ∈ Icc (0 : ℝ) (1 / 2), Tendsto (fun k ↦ maxRep (w k) x) atTop (𝓝 (f x)) :=
    fun x hx ↦ by simp only [f, hx, ↓reduceDIte]; exact Classical.choose_spec (hpt x hx)
  have hf_unif : TendstoUniformlyOn (fun k x ↦ maxRep (w k) x) f atTop (Icc (0 : ℝ) (1 / 2)) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε; obtain ⟨N, hN⟩ := hcauchy (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop N] with k hk x hx; rw [dist_comm, dist_eq_norm]
    exact (le_of_tendsto ((tendsto_const_nhds.sub (hf_lim x hx)).norm) (by
      filter_upwards [eventually_ge_atTop N] with m hm; exact (hN k hk m hm x hx).le)).trans_lt
      (half_lt_self hε)
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) (1 / 2)) := hf_unif.continuousOn
    (Frequently.of_forall fun k ↦ maxRep_continuousOn (w k) (b := 1 / 2) (by norm_num))
  have hint_zero : ∫ x in (0 : ℝ)..(1 / 2), ‖f x - maxRep y x‖ ^ 2 = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
      (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
    rw [zero_add]; set ε : ℝ := Real.sqrt (δ / 3)
    have hε_pos : 0 < ε := Real.sqrt_pos.mpr (by positivity)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hf_unif) ε hε_pos)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hL2) ε hε_pos; let k := max N₁ N₂
    have hI_diff : ∫ x in (0 : ℝ)..(1 / 2), ‖maxRep (w k) x - maxRep y x‖ ^ 2 ≤ ε ^ 2 := by
      rw [intervalIntegral.integral_congr (g := fun x ↦ ‖maxRep (w k - y) x‖ ^ 2) fun x hx ↦ by
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx; dsimp; rw [maxRep_sub (w k) y hx.1] ]
      exact (intervalIntegral_norm_sq_le_halfLineL2 (w k - y) le_rfl (by norm_num)).trans
        ((sq_le_sq₀ (norm_nonneg _) hε_pos.le).mpr
          (by simpa [dist_eq_norm] using (hN₂ k (le_max_right _ _)).le))
    have hIntA : IntervalIntegrable (fun x ↦ ‖f x - maxRep (w k) x‖ ^ 2) volume 0 (1 / 2) :=
      ((hf_cont.sub (maxRep_continuousOn (w k) (by norm_num))).norm.pow
        2).intervalIntegrable_of_Icc (by norm_num)
    have hIntB : IntervalIntegrable (fun x ↦ ‖maxRep (w k) x - maxRep y x‖ ^ 2) volume 0 (1 / 2) :=
      (((maxRep_continuousOn (w k) (by norm_num)).sub (maxRep_continuousOn y
        (by norm_num))).norm.pow 2).intervalIntegrable_of_Icc (by norm_num)
    have hI_f : ∫ x in (0 : ℝ)..(1 / 2), ‖f x - maxRep (w k) x‖ ^ 2 ≤ (1 / 2) * ε ^ 2 :=
      (intervalIntegral.integral_mono_on (by norm_num) hIntA intervalIntegrable_const fun x hx ↦
        (sq_le_sq₀ (norm_nonneg _) hε_pos.le).mpr (by simpa [dist_eq_norm] using
          (hN₁ k (le_max_left _ _) x hx).le)).trans (by simp)
    have htri : ∫ x in (0 : ℝ)..(1 / 2), ‖f x - maxRep y x‖ ^ 2 ≤
        2 * (∫ x in (0 : ℝ)..(1 / 2), ‖f x - maxRep (w k) x‖ ^ 2) +
        2 * (∫ x in (0 : ℝ)..(1 / 2), ‖maxRep (w k) x - maxRep y x‖ ^ 2) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hIntA.const_mul 2) (hIntB.const_mul 2)]
      refine intervalIntegral.integral_mono_on (by norm_num) (((hf_cont.sub
        (maxRep_continuousOn y (by norm_num))).norm.pow 2).intervalIntegrable_of_Icc (by norm_num))
        ((hIntA.const_mul 2).add (hIntB.const_mul 2)) fun x _ ↦ ?_
      have hle := norm_add_le (f x - maxRep (w k) x) (maxRep (w k) x - maxRep y x)
      rw [sub_add_sub_cancel] at hle; nlinarith [sq_nonneg
        (‖f x - maxRep (w k) x‖ - ‖maxRep (w k) x - maxRep y x‖), norm_nonneg (f x - maxRep y x)]
    linarith [Real.sq_sqrt (by positivity : 0 ≤ δ / 3)]
  have hf_eq := eqOn_zero_of_intervalIntegral_norm_sq_eq_zero (by norm_num)
    (hf_cont.sub (maxRep_continuousOn y (by norm_num))) hint_zero
  exact fun x hx ↦ (sub_eq_zero.mp (hf_eq x hx)) ▸ hf_lim x hx

private lemma tendsto_pair_sub_zero {E : Type*} [NormedAddCommGroup E] {f : ℕ → E} {y : E}
    (hf : Tendsto f atTop (𝓝 y)) :
    Tendsto (fun p : ℕ × ℕ ↦ f p.1 - f p.2) (atTop ×ˢ atTop) (𝓝 0) :=
  sub_self y ▸ (hf.comp tendsto_fst).sub (hf.comp tendsto_snd)

private lemma sobolev_bound_L0Op (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) :
    ∃ C ≥ 0, ∀ (u : (L0Op hq).domain), ∀ x ∈ Icc (0 : ℝ) (1 / 2),
      ‖maxRep ⟨(u : HalfLineL2 n), (L0Op_le_LMaxOp hq hherm).1 u.2⟩ x‖ ^ 2 ≤
        (⟪(u : HalfLineL2 n), L0Op hq u⟫_ℂ).re + C * ‖(u : HalfLineL2 n)‖ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := sobolev_bound_LMinOp hq hpos; refine ⟨C, hC0, fun u x hx ↦ ?_⟩
  have hmem_cl : ((u : HalfLineL2 n), L0Op hq u) ∈
      _root_.closure ((LMinOp hq).graph : Set (HalfLineL2 n × HalfLineL2 n)) := by
    have hm : ((u : HalfLineL2 n), L0Op hq u) ∈ ((LMinOp hq).closure.graph : Set _) :=
      (L0Op hq).mem_graph u
    rwa [← (LMinOp_isClosable hq hherm).graph_closure_eq_closure_graph,
      Submodule.topologicalClosure_coe] at hm
  obtain ⟨p, hp_mem, hp_lim⟩ := mem_closure_iff_seq_limit.mp hmem_cl
  choose v hv1 hv2 using fun k ↦ (LMinOp hq).mem_graph_iff.mp (hp_mem k)
  have hv_lim : Tendsto (fun k ↦ (v k : HalfLineL2 n)) atTop (𝓝 (u : HalfLineL2 n)) :=
    (continuous_fst.continuousAt.tendsto.comp hp_lim).congr fun k ↦ (hv1 k).symm
  have hLv_lim : Tendsto (fun k ↦ LMinOp hq (v k)) atTop (𝓝 (L0Op hq u)) :=
    (continuous_snd.continuousAt.tendsto.comp hp_lim).congr fun k ↦ (hv2 k).symm
  have hdiff_lim : Tendsto (fun q : ℕ × ℕ ↦ (⟪(v q.1 : HalfLineL2 n) - (v q.2 : HalfLineL2 n),
      LMinOp hq (v q.1) - LMinOp hq (v q.2)⟫_ℂ).re +
      C * ‖(v q.1 : HalfLineL2 n) - (v q.2 : HalfLineL2 n)‖ ^ 2) (atTop ×ˢ atTop) (𝓝 0) := by
    have h1 := tendsto_pair_sub_zero hv_lim; have h2 := tendsto_pair_sub_zero hLv_lim
    simpa using (Complex.continuous_re.continuousAt.tendsto.comp (h1.inner h2)).add
      ((h1.norm.pow 2).const_mul C)
  let w : ℕ → (LMaxOp hq).domain := fun k ↦ ⟨(v k : HalfLineL2 n), (LMinOp_le_LMaxOp hq).1 (v k).2⟩
  exact le_of_tendsto_of_tendsto ((tendsto_maxRep_of_sq_tendsto w
      ⟨_, (L0Op_le_LMaxOp hq hherm).1 u.2⟩ hv_lim hdiff_lim (fun k m t ht ↦ by
        rw [← maxRep_sub (w k) (w m) ht.1]
        exact (hC (v k - v m) t ht).trans_eq (by rw [Submodule.coe_sub, LinearPMap.map_sub]))
      x hx).norm.pow 2) ((Complex.continuous_re.continuousAt.tendsto.comp
    (hv_lim.inner hLv_lim)).add ((hv_lim.norm.pow 2).const_mul C))
    (Eventually.of_forall fun k ↦ hC (v k) x hx)

/-- **Friedrichs extension equals the Dirichlet realization** (for any lower bound `γ` of $L_0$,
under positive-definiteness of $L_0$). -/
theorem friedrichsExtension_L0Op_eq_LDirichlet (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) {γ : ℝ}
    (hbound : (L0Op hq).HasLowerBound γ) :
    LinearPMap.friedrichsExtension (L0Op hq) (L0Op_isFormalAdjoint hq hherm) hbound =
      LDirichlet hq := by
  have hSA_F := LinearPMap.isSelfAdjoint_friedrichsExtension
    (L0Op hq) (dense_domain_L0Op hq hherm) (L0Op_isFormalAdjoint hq hherm) hbound
  have hTF_le_Max : LinearPMap.friedrichsExtension (L0Op hq) (L0Op_isFormalAdjoint hq hherm)
      hbound ≤ LMaxOp hq := L0Op_adjoint_eq_LMaxOp hq hherm ▸
    LinearPMap.friedrichsExtension_le_adjoint (L0Op hq) (L0Op_isFormalAdjoint hq hherm) hbound
  obtain ⟨C, _, hC⟩ := sobolev_bound_L0Op hq hherm hpos
  refine hSA_F.eq_of_le (LDirichlet_isSelfAdjoint hq hherm hpos) ⟨fun y hy ↦ ?_, fun x z hxz ↦ ?_⟩
  · rw [LDirichlet_domain hq]; have hyM : y ∈ (LMaxOp hq).domain := hTF_le_Max.1 hy
    obtain ⟨u, hu_L2, _, hu_energy⟩ := LinearPMap.exists_seq_tendsto_energy_friedrichsExtension
      (L0Op hq) (dense_domain_L0Op hq hherm) (L0Op_isFormalAdjoint hq hherm) hbound ⟨y, hy⟩
    have hdiff_H : Tendsto (fun p : ℕ × ℕ ↦
        ‖((u p.1 - u p.2 : (L0Op hq).domain) : HalfLineL2 n)‖ ^ 2) (atTop ×ˢ atTop) (𝓝 0) := by
      simpa using (tendsto_pair_sub_zero hu_L2).norm.pow 2
    have hcomb : Tendsto (fun p : ℕ × ℕ ↦ (⟪((u p.1 - u p.2 : (L0Op hq).domain) : HalfLineL2 n),
        L0Op hq (u p.1 - u p.2)⟫_ℂ).re +
        C * ‖((u p.1 - u p.2 : (L0Op hq).domain) : HalfLineL2 n)‖ ^ 2) (atTop ×ˢ atTop) (𝓝 0) := by
      have hsum := hu_energy.add (hdiff_H.const_mul (C - (1 - γ))); rw [mul_zero, add_zero] at hsum
      exact hsum.congr fun p ↦ by simp only [RCLike.re_to_complex]; ring
    let w : ℕ → (LMaxOp hq).domain := fun k ↦ ⟨_, (L0Op_le_LMaxOp hq hherm).1 (u k).2⟩
    have h0_lim := tendsto_maxRep_of_sq_tendsto w ⟨y, hyM⟩ hu_L2 hcomb
      (fun k m t ht ↦ by rw [← maxRep_sub (w k) (w m) ht.1]; exact hC (u k - u m) t ht)
      0 ⟨le_rfl, by norm_num⟩
    rw [show (fun k ↦ maxRep (w k) 0) = fun _ ↦ (0 : Vec n) from
      funext fun k ↦ evalZero_eq_zero_of_mem_L0Op hq hherm (u k)] at h0_lim
    exact ⟨hyM, tendsto_nhds_unique h0_lim tendsto_const_nhds⟩
  · rw [(LDirichlet_le_LMaxOp hq).2 (x := z)
      (y := ⟨_, (LDirichlet_le_LMaxOp hq).1 z.2⟩) rfl]; exact hTF_le_Max.2 hxz

/-- The Friedrichs extension `LFriedrichs` equals `LDirichlet`. -/
theorem LFriedrichs_eq_LDirichlet (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) :
    LFriedrichs hq hherm hpos = LDirichlet hq :=
  friedrichsExtension_L0Op_eq_LDirichlet hq hherm hpos (Classical.choose_spec hpos).2

/-- **Exact characterization of the Friedrichs domain**:
$\mathrm{Dom}\,L = \{y \in \mathrm{Dom}\,L_{\max} \mid y(0) = 0\}$. -/
theorem domain_LFriedrichs_eq (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) : (LFriedrichs hq hherm hpos).domain =
      {u : HalfLineL2 n | ∃ hu : u ∈ (LMaxOp hq).domain, evalZero hq ⟨u, hu⟩ = 0} := by
  rw [LFriedrichs_eq_LDirichlet hq hherm hpos, LDirichlet_domain hq]; rfl

/-! ### 6. Exact Defect Indices $n_\pm(L_0) = n$ and Boundary-Triple Invertibility -/

private def evalZeroDeficiency (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (z : ℂ) : (L0Op hq).deficiencySubspace z →ₗ[ℂ] Vec n :=
  have hm : ∀ u : (L0Op hq).deficiencySubspace z, (u : HalfLineL2 n) ∈ (LMaxOp hq).domain :=
    fun u ↦ (le_of_eq (L0Op_adjoint_eq_LMaxOp hq hherm)).1
      ((L0Op hq).deficiencySubspace_le_adjoint_domain z u.2)
  { toFun := fun u ↦ evalZero hq ⟨(u : HalfLineL2 n), hm u⟩
    map_add' := fun u v ↦ maxRep_add ⟨u.1, hm u⟩ ⟨v.1, hm v⟩ le_rfl
    map_smul' := fun c u ↦ by simpa using maxRep_smul c ⟨u.1, hm u⟩ le_rfl }

private lemma evalZeroDeficiency_injective (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) {z : ℂ} (hz : z.im ≠ 0) :
    Function.Injective (evalZeroDeficiency hq hherm z) := fun u₁ u₂ hEq ↦ by
  let w : HalfLineL2 n := ((u₁ - u₂ : (L0Op hq).deficiencySubspace z) : HalfLineL2 n)
  obtain ⟨hw_adj, hw_eig⟩ := ((L0Op hq).mem_deficiencySubspace_iff z w).mp (u₁ - u₂).2
  have heq := L0Op_adjoint_eq_LMaxOp hq hherm
  have hw_D : w ∈ (LDirichlet hq).domain := LDirichlet_domain hq ▸ ⟨(le_of_eq heq).1 hw_adj,
    show evalZeroDeficiency hq hherm z (u₁ - u₂) = 0 by rw [map_sub, hEq, sub_self]⟩
  have hLw : LDirichlet hq ⟨w, hw_D⟩ = z • w := by
    rw [(LDirichlet_le_LMaxOp hq).2 (x := ⟨w, hw_D⟩) (y := ⟨w, (le_of_eq heq).1 hw_adj⟩) rfl,
      ← (le_of_eq heq).2 (x := ⟨w, hw_adj⟩) (y := ⟨w, (le_of_eq heq).1 hw_adj⟩) rfl, hw_eig]
  exact sub_eq_zero.mp
    (Subtype.ext ((LDirichlet_isFormalAdjoint hq hherm hpos).eq_zero_of_apply_eq_smul hz hLw))

theorem finiteDimensional_deficiencyPlus_L0Op (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) :
    FiniteDimensional ℂ (L0Op hq).deficiencyPlus :=
  FiniteDimensional.of_injective _ (evalZeroDeficiency_injective hq hherm hpos (by simp))

theorem finiteDimensional_deficiencyMinus_L0Op (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) :
    FiniteDimensional ℂ (L0Op hq).deficiencyMinus :=
  FiniteDimensional.of_injective _ (evalZeroDeficiency_injective hq hherm hpos (by simp))

private def vonNeumannQuotEquiv (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) : ((L0Op hq).deficiencyPlus ×
      (L0Op hq).deficiencyMinus) ≃ₗ[ℂ] ((LMaxOp hq).domain ⧸ domL0InMax hq) :=
  let heq := L0Op_adjoint_eq_LMaxOp hq hherm
  let f : ((L0Op hq).deficiencyPlus × (L0Op hq).deficiencyMinus) →ₗ[ℂ] (LMaxOp hq).domain :=
    { toFun := fun p ↦ ⟨(p.1 : HalfLineL2 n) + (p.2 : HalfLineL2 n), (LMaxOp hq).domain.add_mem
        ((le_of_eq heq).1 ((L0Op hq).deficiencyPlus_le_adjoint_domain p.1.2))
        ((le_of_eq heq).1 ((L0Op hq).deficiencyMinus_le_adjoint_domain p.2.2))⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp; abel)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [smul_add]) }
  quotEquivL0 hq f fun u ↦ (existsUnique_congr fun _ ↦ by rw [add_assoc]; rfl).mp
    (LinearPMap.existsUnique_decomp_adjoint_domain (dense_domain_L0Op hq hherm)
      (L0Op_isFormalAdjoint hq hherm) (L0Op_isClosed hq hherm) ⟨_, (le_of_eq heq.symm).1 u.2⟩)

private lemma finrank_deficiency_sum (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) : Module.finrank ℂ
      (L0Op hq).deficiencyPlus + Module.finrank ℂ (L0Op hq).deficiencyMinus = 2 * n := by
  have := finiteDimensional_deficiencyPlus_L0Op hq hherm hpos
  have := finiteDimensional_deficiencyMinus_L0Op hq hherm hpos; have := finiteDimensional_kerLMax
    hq hpos
  have h1 := (vonNeumannQuotEquiv hq hherm).finrank_eq
  have h2 := (vishikQuotEquiv hq hherm hpos).finrank_eq
  rw [Module.finrank_prod] at h1 h2; rw [finrank_kerLMax hq hherm hpos] at h2; omega

private lemma finrank_deficiencySubspace_le (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) {z : ℂ} (hz : z.im ≠ 0) :
    Module.finrank ℂ ((L0Op hq).deficiencySubspace z) ≤ n := by
  have := FiniteDimensional.of_injective _ (evalZeroDeficiency_injective hq hherm hpos hz)
  exact (LinearMap.finrank_le_finrank_of_injective
    (evalZeroDeficiency_injective hq hherm hpos hz)).trans_eq finrank_euclideanSpace_fin

/-- **Exact positive defect index**: $\dim_{\mathbb{C}} \mathcal{N}_+(L_0) = n$. -/
theorem finrank_deficiencyPlus_L0Op (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) :
    Module.finrank ℂ (L0Op hq).deficiencyPlus = n := by
  have hp_le : Module.finrank ℂ (L0Op hq).deficiencyPlus ≤ n :=
    (LinearEquiv.ofEq _ _ (LinearPMap.deficiencyPlus_def (L0Op hq))).finrank_eq ▸
      finrank_deficiencySubspace_le hq hherm hpos (by simp : Complex.I.im ≠ 0)
  have hm_le : Module.finrank ℂ (L0Op hq).deficiencyMinus ≤ n :=
    (LinearEquiv.ofEq _ _ (LinearPMap.deficiencyMinus_def (L0Op hq))).finrank_eq ▸
      finrank_deficiencySubspace_le hq hherm hpos (by simp : (-Complex.I).im ≠ 0)
  have := finrank_deficiency_sum hq hherm hpos; omega

/-- **Exact negative defect index**: $\dim_{\mathbb{C}} \mathcal{N}_-(L_0) = n$. -/
theorem finrank_deficiencyMinus_L0Op (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) :
    Module.finrank ℂ (L0Op hq).deficiencyMinus = n := by
  have := finrank_deficiencyPlus_L0Op hq hherm hpos
  have := finrank_deficiency_sum hq hherm hpos; omega

/-- **Cardinal positive defect index**: $n_+(L_0) = n$. -/
theorem deficiencyIndexPlus_L0Op (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) :
    (L0Op hq).deficiencyIndexPlus = n := by
  have := finiteDimensional_deficiencyPlus_L0Op hq hherm hpos
  rw [LinearPMap.deficiencyIndexPlus_def, ← Module.finrank_eq_rank,
    finrank_deficiencyPlus_L0Op hq hherm hpos]

/-- **Cardinal negative defect index**: $n_-(L_0) = n$. -/
theorem deficiencyIndexMinus_L0Op (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) :
    (L0Op hq).deficiencyIndexMinus = n := by
  have := finiteDimensional_deficiencyMinus_L0Op hq hherm hpos
  rw [LinearPMap.deficiencyIndexMinus_def, ← Module.finrank_eq_rank,
    finrank_deficiencyMinus_L0Op hq hherm hpos]

/-- Boundary values of a Vishik decomposition $u = u_0 + L^{-1} g + h$: $u(0) = h(0)$. -/
theorem evalZero_of_vishik_decomp (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) (u : (LMaxOp hq).domain)
    (u₀ : (L0Op hq).domain) (g h : kerLMax hq) (heq : (u : HalfLineL2 n) = (u₀ : HalfLineL2 n) +
      friedrichsInv hq hherm hpos (g : HalfLineL2 n) + (h : HalfLineL2 n)) :
    evalZero hq u = evalZero hq ⟨(h : HalfLineL2 n), h.2.1⟩ := by
  rw [vishik_decomp_eq_maxDomain hq hherm hpos u u₀ g h heq, map_add, map_add,
    evalZero_eq_zero_of_mem_L0Op hq hherm u₀]
  have hb : friedrichsInv hq hherm hpos (g : HalfLineL2 n) ∈ dirichletDomain hq :=
    LDirichlet_domain hq ▸ LFriedrichs_eq_LDirichlet hq hherm hpos ▸
      friedrichsInv_mem_domain hq hherm hpos _
  rw [hb.2, zero_add, zero_add]

/-- Boundary derivative of a Vishik decomposition $u = u_0 + L^{-1} g + h$:
$u'(0) = (L^{-1} g)'(0) + h'(0)$. -/
theorem evalDerivZero_of_vishik_decomp (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) (u : (LMaxOp hq).domain)
    (u₀ : (L0Op hq).domain) (g h : kerLMax hq) (heq : (u : HalfLineL2 n) = (u₀ : HalfLineL2 n) +
      friedrichsInv hq hherm hpos (g : HalfLineL2 n) + (h : HalfLineL2 n)) :
    evalDerivZero hq u = evalDerivZero hq ⟨friedrichsInv hq hherm hpos (g : HalfLineL2 n),
      (LFriedrichs_le_LMaxOp hq hherm hpos).1 (friedrichsInv_mem_domain hq hherm hpos _)⟩ +
      evalDerivZero hq ⟨(h : HalfLineL2 n), h.2.1⟩ := by
  rw [vishik_decomp_eq_maxDomain hq hherm hpos u u₀ g h heq, map_add, map_add,
    evalDerivZero_eq_zero_of_mem_L0Op hq hherm u₀, zero_add]

/-- The linear isomorphism $g \mapsto (L^{-1} g)'(0)$ from $\mathcal{K}$ onto $\mathbb{C}^n$
(corresponding to invertibility of $K_1'(0)$ in Section 2 of the paper). -/
def kerLMaxDerivInvEquiv (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) : kerLMax hq ≃ₗ[ℂ] Vec n :=
  let _ := finiteDimensional_kerLMax hq hpos
  let f : kerLMax hq →ₗ[ℂ] Vec n :=
    { toFun := fun g ↦ evalDerivZero hq ⟨friedrichsInv hq hherm hpos (g : HalfLineL2 n),
        (LFriedrichs_le_LMaxOp hq hherm hpos).1 (friedrichsInv_mem_domain hq hherm hpos _)⟩
      map_add' := fun _ _ ↦ by rw [← (evalDerivZero hq).map_add ⟨_, _⟩ ⟨_, _⟩]
                               exact congrArg (evalDerivZero hq) (Subtype.ext (by simp))
      map_smul' := fun c _ ↦ by dsimp only [RingHom.id_apply]
                                rw [← (evalDerivZero hq).map_smul c ⟨_, _⟩]
                                exact congrArg (evalDerivZero hq) (Subtype.ext (by simp)) }
  have hinj : Function.Injective f := fun g₁ g₂ hEq ↦ by
    have h0 : f (g₁ - g₂) = 0 := by rw [map_sub, hEq, sub_self]
    let w := friedrichsInv hq hherm hpos ((g₁ - g₂ : kerLMax hq) : HalfLineL2 n)
    have hw_F := friedrichsInv_mem_domain hq hherm hpos ((g₁ - g₂ : kerLMax hq) : HalfLineL2 n)
    have hw_D : w ∈ dirichletDomain hq :=
      LDirichlet_domain hq ▸ LFriedrichs_eq_LDirichlet hq hherm hpos ▸ hw_F
    have hw_L0 : w ∈ (L0Op hq).domain := by
      change w ∈ ((L0Op hq).domain : Set (HalfLineL2 n)); rw [domain_L0Op_eq hq hherm hpos]
      exact ⟨(LFriedrichs_le_LMaxOp hq hherm hpos).1 hw_F, hw_D.2, h0⟩
    have hw_zero := Submodule.disjoint_def.mp
      (disjoint_L0Op_domain_friedrichsInv_kerLMax hq hherm hpos) w hw_L0
      (Submodule.mem_map_of_mem (g₁ - g₂).2)
    exact sub_eq_zero.mp (Subtype.ext
      (friedrichsInv_injective hq hherm hpos (hw_zero.trans (map_zero _).symm)))
  LinearEquiv.ofBijective f ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_kerLMax hq hherm hpos, finrank_euclideanSpace_fin])).mp hinj⟩

@[simp]
theorem kerLMaxDerivInvEquiv_apply (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) (g : kerLMax hq) :
    kerLMaxDerivInvEquiv hq hherm hpos g =
      evalDerivZero hq ⟨friedrichsInv hq hherm hpos (g : HalfLineL2 n),
        (LFriedrichs_le_LMaxOp hq hherm hpos).1 (friedrichsInv_mem_domain hq hherm hpos _)⟩ := rfl

end Papers.arxiv_2503_09397
