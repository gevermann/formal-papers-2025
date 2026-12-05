module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Huber, Rolf Clackdoyle, Laurent
   Desbat, "Determination of Range Conditions for General Projection Pair Operators",
   arXiv:2510.07480 (v1), https://arxiv.org/abs/2510.07480, DOI:
   https://doi.org/10.1088/1361-6420/ae4c03. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07480.IntersectionDiffeomorph
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Sign

/-!
# Projection Kernel Characterization, Truncated Nonexistence, and Dense $L^2$ Range

Characterization of locally integrable projection kernels for curve-independent projection pair
operators $\mathcal{P} = (\mathfrak{p}_1, \mathfrak{p}_2)$ on open bounded connected planar domains
$\Omega \subset \mathbb{R}^2$, formalized under standard Lean axioms inside
`namespace Papers.arxiv_2510_07480`:
1. **Kernel condition and scalar uniqueness (`\label{thm_kernel_condition}`)**: `spatialKernelRatio`
   and `rayPairKernelRatio`, equivalence of spatial and ray-pair kernel equations, characterization
   of `IsProjKernelPair`, constant common strict sign, and uniqueness up to nonzero real scalars.
2. **Truncated projections (`\label{cor_truncated_no_kernels}`)**: smooth bump lower bounds forcing
   local integrability of zero-extended truncated kernels, and nonexistence of nontrivial truncated
   kernels when $\mathrm{vol}(R_1 \setminus R_1') \ne 0$.
3. **Dense $L^2$ range (`\label{thm_dense_range_general}`)**: metric characterization and dense
   range of `P.toLp2` in `ProjPairLp2 P` when no projection kernel pair exists.
4. **Inconceivable-data exclusion (`\label{example_surjectivity}`)**: range exclusion and uniform
   positive $L^2$ distance for one-sided nonnegative nonzero data when projection kernels exist.
-/

public section

namespace Papers.arxiv_2510_07480

open MeasureTheory TopologicalSpace Set Filter
open scoped Topology ContDiff Distributions ENNReal NNReal InnerProductSpace

/-! ### 1. Main Kernel Condition, Common Sign, and Scalar Uniqueness -/

namespace ProjPairOperator
section KernelCondition
variable {Ω : Opens (EuclideanSpace ℝ (Fin 2))}

/-- Spatial kernel ratio
$(\widetilde{w}_1(x)\,|\det(d\gamma_1^{-1}/dx)(x)|) /
(\widetilde{w}_2(x)\,|\det(d\gamma_2^{-1}/dx)(x)|)$
governing zero-order projection kernel pairs on $\Omega$. -/
noncomputable def spatialKernelRatio (P : ProjPairOperator Ω)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (P.first.spatialWeight x * |planarInvJacDet P.first.curve.symm x|) /
    (P.second.spatialWeight x * |planarInvJacDet P.second.curve.symm x|)
lemma spatialKernelRatio_def (P : ProjPairOperator Ω) :
    P.spatialKernelRatio = fun x ↦
      (P.first.spatialWeight x * |planarInvJacDet P.first.curve.symm x|) /
        (P.second.spatialWeight x * |planarInvJacDet P.second.curve.symm x|) := by
  unfold spatialKernelRatio; rfl
@[simp, grind =] theorem spatialKernelRatio_apply (P : ProjPairOperator Ω)
    (x : EuclideanSpace ℝ (Fin 2)) :
    P.spatialKernelRatio x =
      (P.first.spatialWeight x * |planarInvJacDet P.first.curve.symm x|) /
        (P.second.spatialWeight x * |planarInvJacDet P.second.curve.symm x|) := by
  rw [spatialKernelRatio_def]
/-- `P.spatialKernelRatio x` is strictly positive at every $x \in \Omega$. -/
theorem spatialKernelRatio_pos (P : ProjPairOperator Ω) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) : 0 < P.spatialKernelRatio x := by
  rw [spatialKernelRatio_apply]
  exact div_pos (mul_pos (P.first.spatialWeight_pos hx) (P.first.abs_planarInvJacDet_pos hx))
    (mul_pos (P.second.spatialWeight_pos hx) (P.second.abs_planarInvJacDet_pos hx))
/-- `P.spatialKernelRatio x` is nonzero at every $x \in \Omega$. -/
theorem spatialKernelRatio_ne_zero (P : ProjPairOperator Ω) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) : P.spatialKernelRatio x ≠ 0 :=
  (P.spatialKernelRatio_pos hx).ne'
/-- Ray-pair kernel ratio $q \mapsto \mathrm{spatialKernelRatio}(X(q))$ pulled back along the
intersection map $X$ on $\Upsilon = \mathrm{rayPairDomain}$. -/
noncomputable def rayPairKernelRatio (P : ProjPairOperator Ω) [IsCurveIndependent P]
    (q : ℝ × ℝ) : ℝ := P.spatialKernelRatio (P.intersectionMap q)
lemma rayPairKernelRatio_def (P : ProjPairOperator Ω) [IsCurveIndependent P] :
    P.rayPairKernelRatio = fun q ↦ P.spatialKernelRatio (P.intersectionMap q) := by
  unfold rayPairKernelRatio; rfl
@[simp, grind =] theorem rayPairKernelRatio_apply (P : ProjPairOperator Ω) [IsCurveIndependent P]
    (q : ℝ × ℝ) : P.rayPairKernelRatio q = P.spatialKernelRatio (P.intersectionMap q) := by
  rw [rayPairKernelRatio_def]
/-- `P.rayPairKernelRatio q` is strictly positive at every $q \in \Upsilon$. -/
theorem rayPairKernelRatio_pos (P : ProjPairOperator Ω) [IsCurveIndependent P] {q : ℝ × ℝ}
    (hq : q ∈ P.rayPairDomain) : 0 < P.rayPairKernelRatio q := by
  rw [rayPairKernelRatio_apply]
  exact P.spatialKernelRatio_pos (P.intersectionMap_mem_domain hq)
/-- `P.rayPairKernelRatio q` is nonzero at every $q \in \Upsilon$. -/
theorem rayPairKernelRatio_ne_zero (P : ProjPairOperator Ω) [IsCurveIndependent P] {q : ℝ × ℝ}
    (hq : q ∈ P.rayPairDomain) : P.rayPairKernelRatio q ≠ 0 :=
  (P.rayPairKernelRatio_pos hq).ne'
/-- Equivalence of the spatial kernel condition on $\Omega$ and the ray-pair kernel condition on
$\Upsilon = \mathrm{rayPairDomain}$ under `IsCurveIndependent P`. -/
theorem ae_spatialKernelRatio_eq_iff_rayPairKernelRatio_eq (P : ProjPairOperator Ω)
    [IsCurveIndependent P] (V₁ V₂ : ℝ → ℝ) :
    (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      P.spatialKernelRatio x = V₂ (P.second.rayInv x) / V₁ (P.first.rayInv x)) ↔
    (∀ᵐ q ∂volume.restrict P.rayPairDomain,
      P.rayPairKernelRatio q = V₂ q.2 / V₁ q.1) := by
  rw [P.ae_domain_iff_rayPairDomain]; refine eventually_congr ?_
  filter_upwards [ae_restrict_mem P.isOpen_rayPairDomain.measurableSet] with q hq
  rw [P.rayPairKernelRatio_apply, P.first_rayInv_intersectionMap hq,
    P.second_rayInv_intersectionMap hq]

private lemma real_sign_mul_pos {a p : ℝ} (hp : 0 < p) : Real.sign (a * p) = Real.sign a := by
  obtain hn | rfl | ha := lt_trichotomy a 0
  · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos hn hp), Real.sign_of_neg hn]
  · rw [zero_mul, Real.sign_zero]
  · rw [Real.sign_of_pos (mul_pos ha hp), Real.sign_of_pos ha]
private lemma ae_restrict_neBot_of_isOpen {U : Set ℝ} (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    (ae (volume.restrict U)).NeBot := by
  rw [ae_neBot]; intro h0
  have hpos : 0 < volume U := hU_open.measure_pos volume hU_ne
  rw [← Measure.restrict_apply_univ, h0] at hpos; simp at hpos
private lemma ae_pullback_of_ae_rayDomain (S : SingleProjectionOperator Ω) {p : ℝ → Prop}
    (hp : ∀ᵐ r ∂volume.restrict S.rayDomain, p r) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))), p (S.rayInv x) := by
  classical
  let g : ℝ → ℝ := fun r ↦ if p r then 0 else 1
  have hg : g =ᵐ[volume.restrict S.rayDomain] 0 := by
    filter_upwards [hp] with r hr using ite_eq_left_iff.mpr fun h ↦ absurd hr h
  filter_upwards [S.pullback_ae_eq_zero_of_ae_eq_zero hg] with x hx
  by_contra hnp
  have hx0 : (if p (S.rayInv x) then (0 : ℝ) else 1) = 0 := hx
  rw [S.rayInv_apply] at hnp; simp [hnp] at hx0
private lemma integrable_testFunction_mul_of_locallyIntegrableOn
    {W : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hW : LocallyIntegrableOn W (Ω : Set (EuclideanSpace ℝ (Fin 2))) volume)
    (f : 𝓓(Ω, ℝ)) : Integrable (fun x ↦ f x * W x) volume := by
  have hWK := hW.integrableOn_compact_subset f.tsupport_subset f.hasCompactSupport
  let fb : BoundedContinuousFunction (EuclideanSpace ℝ (Fin 2)) ℝ := f
  have hf_top : MemLp (fun x ↦ f x) ⊤ (volume.restrict (tsupport f)) :=
    memLp_top_of_bound f.continuous.aestronglyMeasurable ‖fb‖
      (ae_of_all _ fun x ↦ fb.norm_coe_le_norm x)
  exact (integrableOn_iff_integrable_of_support_subset
    ((Function.support_mul_subset_left (fun x ↦ f x) W).trans (subset_tsupport f))).mp
    (hWK.smul_of_top_right hf_top)
private lemma ae_pullback_mul_eq_of_forall_integral_eval_eq (P : ProjPairOperator Ω)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : LocallyIntegrableOn V₁ P.first.rayDomain volume)
    (hV₂ : LocallyIntegrableOn V₂ P.second.rayDomain volume)
    (heq : ∀ f : 𝓓(Ω, ℝ),
      ∫ r₁ in P.first.rayDomain, P.first.eval f r₁ * V₁ r₁ =
        ∫ r₂ in P.second.rayDomain, P.second.eval f r₂ * V₂ r₂) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      V₁ (P.first.rayInv x) *
          (P.first.spatialWeight x * |planarInvJacDet P.first.curve.symm x|) =
        V₂ (P.second.rayInv x) *
          (P.second.spatialWeight x * |planarInvJacDet P.second.curve.symm x|) := by
  let W₁ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ V₁ (P.first.rayInv x) * P.first.spatialWeight x *
      |planarInvJacDet P.first.curve.symm x|
  let W₂ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ V₂ (P.second.rayInv x) * P.second.spatialWeight x *
      |planarInvJacDet P.second.curve.symm x|
  have hloc₁ := P.first.locallyIntegrableOn_pullback hV₁
  have hloc₂ := P.second.locallyIntegrableOn_pullback hV₂
  have hzero : ∀ᵐ x ∂volume, x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) → (W₁ - W₂) x = 0 := by
    refine Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hloc₁.sub hloc₂)
      fun g hg_diff hg_supp hg_sub ↦ ?_
    let f : 𝓓(Ω, ℝ) := ⟨g, hg_diff, hg_supp, hg_sub⟩
    have hi₁ := integrable_testFunction_mul_of_locallyIntegrableOn hloc₁ f
    have hi₂ := integrable_testFunction_mul_of_locallyIntegrableOn hloc₂ f
    have hsub : (fun x ↦ g x • (W₁ - W₂) x) = fun x ↦ f x * W₁ x - f x * W₂ x := by
      ext x; change f x * (W₁ x - W₂ x) = f x * W₁ x - f x * W₂ x; ring
    have hset₁ : ∫ x, f x * W₁ x = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), f x * W₁ x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have hfx : f x = 0 := f.zero_on_compl hx; rw [hfx, zero_mul]).symm
    have hset₂ : ∫ x, f x * W₂ x = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), f x * W₂ x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have hfx : f x = 0 := f.zero_on_compl hx; rw [hfx, zero_mul]).symm
    rw [hsub, integral_sub hi₁ hi₂, hset₁, hset₂, ← P.first.integral_eval_mul_eq hV₁ f,
      ← P.second.integral_eval_mul_eq hV₂ f, heq f, sub_self]
  rw [ae_restrict_iff' Ω.isOpen.measurableSet]
  filter_upwards [hzero] with x hx hxΩ
  have hsub := sub_eq_zero.mp (hx hxΩ); dsimp only [W₁, W₂] at hsub; linarith

/-- Under `IsCurveIndependent P`, any projection kernel pair $(V_1, V_2)$ has constant common strict
sign almost everywhere: either both $V_1 > 0$ a.e. on $R_1$ and $V_2 > 0$ a.e. on $R_2$, or both
$V_1 < 0$ a.e. on $R_1$ and $V_2 < 0$ a.e. on $R_2$. -/
theorem IsProjKernelPair.ae_pos_or_ae_neg {P : ProjPairOperator Ω} [IsCurveIndependent P]
    {V₁ V₂ : ℝ → ℝ} (h : P.IsProjKernelPair V₁ V₂) :
    ((∀ᵐ r₁ ∂volume.restrict P.first.rayDomain, 0 < V₁ r₁) ∧
      (∀ᵐ r₂ ∂volume.restrict P.second.rayDomain, 0 < V₂ r₂)) ∨
    ((∀ᵐ r₁ ∂volume.restrict P.first.rayDomain, V₁ r₁ < 0) ∧
      (∀ᵐ r₂ ∂volume.restrict P.second.rayDomain, V₂ r₂ < 0)) := by
  have hmul := ae_pullback_mul_eq_of_forall_integral_eval_eq P h.locallyIntegrableOn_first
    h.locallyIntegrableOn_second h.integral_eval_eq
  have hsign_eq :
      (fun x ↦ Real.sign (V₁ (P.first.rayInv x)))
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
        (fun x ↦ Real.sign (V₂ (P.second.rayInv x))) := by
    filter_upwards [hmul, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
    have hp₁ := mul_pos (P.first.spatialWeight_pos hxΩ) (P.first.abs_planarInvJacDet_pos hxΩ)
    have hp₂ := mul_pos (P.second.spatialWeight_pos hxΩ) (P.second.abs_planarInvJacDet_pos hxΩ)
    rw [← real_sign_mul_pos hp₁, hx, real_sign_mul_pos hp₂]
  have hs₁ := (TauCeti.measurable_real_sign.comp_aemeasurable
    h.locallyIntegrableOn_first.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hs₂ := (TauCeti.measurable_real_sign.comp_aemeasurable
    h.locallyIntegrableOn_second.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  obtain ⟨c, hc₁, hc₂⟩ := P.exists_const_ae_eq_of_pullback_ae_eq hs₁ hs₂ hsign_eq
  have := ae_restrict_neBot_of_isOpen P.first.isOpen_rayDomain P.first.nonempty_rayDomain
  obtain ⟨r₁₀, hr₁₀⟩ := hc₁.exists
  have hr₁₀' : Real.sign (V₁ r₁₀) = c := hr₁₀
  have hcases : c = -1 ∨ c = 0 ∨ c = 1 := by rw [← hr₁₀']; exact Real.sign_apply_eq (V₁ r₁₀)
  have hpos_of_sign : ∀ {R : Set ℝ} {V : ℝ → ℝ},
      ((fun r ↦ Real.sign (V r)) =ᵐ[volume.restrict R] fun _ ↦ (1 : ℝ)) →
      ∀ᵐ r ∂volume.restrict R, 0 < V r := by
    intro R V hc; filter_upwards [hc] with r hr
    rcases lt_trichotomy (V r) 0 with hn | hz | hp
    · change Real.sign (V r) = 1 at hr; rw [Real.sign_of_neg hn] at hr; norm_num at hr
    · change Real.sign (V r) = 1 at hr; rw [hz, Real.sign_zero] at hr; norm_num at hr
    · exact hp
  rcases hcases with rfl | rfl | rfl
  · refine Or.inr ⟨?_, ?_⟩
    · filter_upwards [hpos_of_sign (V := fun r ↦ -V₁ r) (by
        filter_upwards [hc₁] with r hr
        rw [Real.sign_neg]; have hr' : Real.sign (V₁ r) = -1 := hr; linarith)] with
        _ hr using neg_pos.mp hr
    · filter_upwards [hpos_of_sign (V := fun r ↦ -V₂ r) (by
        filter_upwards [hc₂] with r hr
        rw [Real.sign_neg]; have hr' : Real.sign (V₂ r) = -1 := hr; linarith)] with
        _ hr using neg_pos.mp hr
  · exfalso; apply h.not_ae_eq_zero_first
    filter_upwards [hc₁] with r hr using Real.sign_eq_zero_iff.mp hr
  · exact Or.inl ⟨hpos_of_sign hc₁, hpos_of_sign hc₂⟩

/-- **Main Kernel Condition Theorem** (spatial form): under `IsCurveIndependent P`, locally
integrable functions $V_1 \in L^1_{\mathrm{loc}}(R_1)$ and $V_2 \in L^1_{\mathrm{loc}}(R_2)$ form a
projection kernel pair for `P` if and only if $V_1$ and $V_2$ are almost everywhere nonzero and
`P.spatialKernelRatio x = V₂ (P.second.rayInv x) / V₁ (P.first.rayInv x)` holds for almost every
$x \in \Omega$. -/
theorem isProjKernelPair_iff_spatialKernelRatio (P : ProjPairOperator Ω) [IsCurveIndependent P]
    {V₁ V₂ : ℝ → ℝ} (hV₁ : LocallyIntegrableOn V₁ P.first.rayDomain volume)
    (hV₂ : LocallyIntegrableOn V₂ P.second.rayDomain volume) :
    P.IsProjKernelPair V₁ V₂ ↔
      (∀ᵐ r₁ ∂volume.restrict P.first.rayDomain, V₁ r₁ ≠ 0) ∧
        (∀ᵐ r₂ ∂volume.restrict P.second.rayDomain, V₂ r₂ ≠ 0) ∧
        (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          P.spatialKernelRatio x = V₂ (P.second.rayInv x) / V₁ (P.first.rayInv x)) := by
  refine ⟨fun h ↦ ?_, fun ⟨hne₁, hne₂, hratio⟩ ↦ ?_⟩
  · have hne : (∀ᵐ r₁ ∂volume.restrict P.first.rayDomain, V₁ r₁ ≠ 0) ∧
        (∀ᵐ r₂ ∂volume.restrict P.second.rayDomain, V₂ r₂ ≠ 0) := by
      rcases h.ae_pos_or_ae_neg with ⟨hp₁, hp₂⟩ | ⟨hn₁, hn₂⟩
      · exact ⟨by filter_upwards [hp₁] with _ hr using hr.ne',
          by filter_upwards [hp₂] with _ hr using hr.ne'⟩
      · exact ⟨by filter_upwards [hn₁] with _ hr using hr.ne,
          by filter_upwards [hn₂] with _ hr using hr.ne⟩
    refine ⟨hne.1, hne.2, ?_⟩
    have hmul := ae_pullback_mul_eq_of_forall_integral_eval_eq P hV₁ hV₂ h.integral_eval_eq
    filter_upwards [hmul, ae_pullback_of_ae_rayDomain P.first hne.1,
      ae_restrict_mem Ω.isOpen.measurableSet] with x hx hV₁x hxΩ
    have hden₂ :=
      (mul_pos (P.second.spatialWeight_pos hxΩ) (P.second.abs_planarInvJacDet_pos hxΩ)).ne'
    rw [P.spatialKernelRatio_apply, div_eq_div_iff hden₂ hV₁x]; linarith
  · have := ae_restrict_neBot_of_isOpen P.first.isOpen_rayDomain P.first.nonempty_rayDomain
    have := ae_restrict_neBot_of_isOpen P.second.isOpen_rayDomain P.second.nonempty_rayDomain
    have hnot₁ : ¬(V₁ =ᵐ[volume.restrict P.first.rayDomain] 0) := fun hz ↦ by
      obtain ⟨_, hf⟩ := (show ∀ᵐ r₁ ∂volume.restrict P.first.rayDomain, False by
        filter_upwards [hne₁, hz] with _ hne h0 using hne h0).exists
      exact hf
    have hnot₂ : ¬(V₂ =ᵐ[volume.restrict P.second.rayDomain] 0) := fun hz ↦ by
      obtain ⟨_, hf⟩ := (show ∀ᵐ r₂ ∂volume.restrict P.second.rayDomain, False by
        filter_upwards [hne₂, hz] with _ hne h0 using hne h0).exists
      exact hf
    rw [P.isProjKernelPair_def]; refine ⟨hV₁, hV₂, hnot₁, hnot₂, fun f ↦ ?_⟩
    rw [P.first.integral_eval_mul_eq hV₁ f, P.second.integral_eval_mul_eq hV₂ f]
    refine integral_congr_ae ?_
    filter_upwards [hratio, ae_pullback_of_ae_rayDomain P.first hne₁,
      ae_restrict_mem Ω.isOpen.measurableSet] with x hx hV₁x hxΩ
    have hden₂ :=
      (mul_pos (P.second.spatialWeight_pos hxΩ) (P.second.abs_planarInvJacDet_pos hxΩ)).ne'
    rw [P.spatialKernelRatio_apply, div_eq_div_iff hden₂ hV₁x] at hx; congr 1; linarith

/-- **Main Kernel Condition Theorem** (ray-pair form on $\Upsilon$): under `IsCurveIndependent P`,
locally integrable functions $V_1 \in L^1_{\mathrm{loc}}(R_1)$ and
$V_2 \in L^1_{\mathrm{loc}}(R_2)$ form a projection kernel pair for `P` if and only if $V_1$ and
$V_2$ are almost everywhere nonzero and `P.rayPairKernelRatio q = V₂ q.2 / V₁ q.1` holds for almost
every $q \in \Upsilon$. -/
theorem isProjKernelPair_iff_rayPairKernelRatio (P : ProjPairOperator Ω) [IsCurveIndependent P]
    {V₁ V₂ : ℝ → ℝ} (hV₁ : LocallyIntegrableOn V₁ P.first.rayDomain volume)
    (hV₂ : LocallyIntegrableOn V₂ P.second.rayDomain volume) :
    P.IsProjKernelPair V₁ V₂ ↔
      (∀ᵐ r₁ ∂volume.restrict P.first.rayDomain, V₁ r₁ ≠ 0) ∧
        (∀ᵐ r₂ ∂volume.restrict P.second.rayDomain, V₂ r₂ ≠ 0) ∧
        (∀ᵐ q ∂volume.restrict P.rayPairDomain,
          P.rayPairKernelRatio q = V₂ q.2 / V₁ q.1) := by
  rw [P.isProjKernelPair_iff_spatialKernelRatio hV₁ hV₂,
    P.ae_spatialKernelRatio_eq_iff_rayPairKernelRatio_eq]

/-- **Scalar Uniqueness of Projection Kernels**: under `IsCurveIndependent P`, any two projection
kernel pairs $(V_1, V_2)$ and $(V_1', V_2')$ differ almost everywhere on $R_1$ and $R_2$ by a common
nonzero real constant $c \ne 0$. -/
theorem IsProjKernelPair.exists_const_mul_ae_eq {P : ProjPairOperator Ω} [IsCurveIndependent P]
    {V₁ V₂ V₁' V₂' : ℝ → ℝ} (h : P.IsProjKernelPair V₁ V₂) (h' : P.IsProjKernelPair V₁' V₂') :
    ∃ c : ℝ, c ≠ 0 ∧
      (V₁' =ᵐ[volume.restrict P.first.rayDomain] fun r₁ ↦ c * V₁ r₁) ∧
      (V₂' =ᵐ[volume.restrict P.second.rayDomain] fun r₂ ↦ c * V₂ r₂) := by
  obtain ⟨hne₁, hne₂, hrat⟩ :=
    (P.isProjKernelPair_iff_spatialKernelRatio h.locallyIntegrableOn_first
      h.locallyIntegrableOn_second).mp h
  obtain ⟨hne'₁, _, hrat'⟩ :=
    (P.isProjKernelPair_iff_spatialKernelRatio h'.locallyIntegrableOn_first
      h'.locallyIntegrableOn_second).mp h'
  have hpull_eq :
      (fun x ↦ V₁' (P.first.rayInv x) / V₁ (P.first.rayInv x))
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
        (fun x ↦ V₂' (P.second.rayInv x) / V₂ (P.second.rayInv x)) := by
    filter_upwards [hrat, hrat', ae_pullback_of_ae_rayDomain P.first hne₁,
      ae_pullback_of_ae_rayDomain P.second hne₂,
      ae_pullback_of_ae_rayDomain P.first hne'₁] with x hx hx' h1 h2 h1'
    have heq := hx.symm.trans hx'
    rw [div_eq_div_iff h1 h1'] at heq; rw [div_eq_div_iff h1 h2]; linarith
  have hm₁ := (h'.locallyIntegrableOn_first.aestronglyMeasurable.aemeasurable.div
    h.locallyIntegrableOn_first.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hm₂ := (h'.locallyIntegrableOn_second.aestronglyMeasurable.aemeasurable.div
    h.locallyIntegrableOn_second.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  obtain ⟨c, hc₁, hc₂⟩ := P.exists_const_ae_eq_of_pullback_ae_eq hm₁ hm₂ hpull_eq
  have hmul₁ : V₁' =ᵐ[volume.restrict P.first.rayDomain] fun r₁ ↦ c * V₁ r₁ := by
    filter_upwards [hc₁, hne₁] with _ hr₁ hn₁ using (div_eq_iff hn₁).mp hr₁
  have hmul₂ : V₂' =ᵐ[volume.restrict P.second.rayDomain] fun r₂ ↦ c * V₂ r₂ := by
    filter_upwards [hc₂, hne₂] with _ hr₂ hn₂ using (div_eq_iff hn₂).mp hr₂
  have hc_ne : c ≠ 0 := fun hc0 ↦ h'.not_ae_eq_zero_first <| by
    filter_upwards [hmul₁] with _ hr₁ using by simp [hr₁, hc0]
  exact ⟨c, hc_ne, hmul₁, hmul₂⟩
end KernelCondition
end ProjPairOperator

/-! ### 2. Truncated Projections Have No Projection Kernels -/

section TruncatedProjections

/-- Smooth bump lower-bound lemma: if $R' \subseteq \mathbb{R}$ is measurable, $V'$ is almost
everywhere strongly measurable on $R'$, and $r \mapsto [\mathcal{P} f](r)\,V'(r)$ is integrable on
$R'$ for every test function $f \in \mathcal{D}(\Omega, \mathbb{R})$, then the zero extension
`R'.indicator V'` is locally integrable across the entire ray domain $R = \mathrm{rayDomain}$. -/
theorem SingleProjectionOperator.locallyIntegrableOn_indicator_of_integrableOn_eval_mul
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (P : SingleProjectionOperator Ω)
    {R' : Set ℝ} (hR_meas : MeasurableSet R') {V' : ℝ → ℝ}
    (hV_meas : AEStronglyMeasurable V' (volume.restrict R'))
    (hint : ∀ f : 𝓓(Ω, ℝ), IntegrableOn (fun r ↦ P.eval f r * V' r) R' volume) :
    LocallyIntegrableOn (R'.indicator V') P.rayDomain volume := by
  intro r₀ hr₀; obtain ⟨t₀, hp₀⟩ := P.mem_rayDomain_iff.mp hr₀
  let x₀ : EuclideanSpace ℝ (Fin 2) := P.curve (r₀, t₀)
  obtain ⟨ε, hε, hballΩ⟩ :=
    Metric.isOpen_iff.mp Ω.isOpen x₀ (P.target_eq ▸ P.curve.map_source hp₀)
  let b : ContDiffBump x₀ := ⟨ε / 4, ε / 2, by linarith, by linarith⟩
  have htsub : tsupport b ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [b.tsupport_eq]; change Metric.closedBall x₀ (ε / 2) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    exact (Metric.closedBall_subset_ball (by linarith)).trans hballΩ
  let f : 𝓓(Ω, ℝ) := ⟨b, b.contDiff, b.hasCompactSupport, htsub⟩
  let O : Set (ℝ × ℝ) := P.curve.source ∩ P.curve ⁻¹' Metric.ball x₀ (ε / 4)
  have hO_open : IsOpen O :=
    P.curve.continuousOn_toFun.isOpen_inter_preimage P.curve.open_source Metric.isOpen_ball
  obtain ⟨U₁, U₂, hU₁_open, hU₂_open, hr₀U₁, ht₀U₂, hprodO⟩ :=
    isOpen_prod_iff.mp hO_open r₀ t₀ ⟨hp₀, Metric.mem_ball_self (by linarith)⟩
  obtain ⟨η, hη, hJ_U₂⟩ := Metric.isOpen_iff.mp hU₂_open t₀ ht₀U₂
  rw [Real.ball_eq_Ioo] at hJ_U₂
  let J : Set ℝ := Set.Ioo (t₀ - η) (t₀ + η)
  obtain ⟨c_w, _, hc_w, _, hw⟩ := P.weight_bounds
  let m₀ : ℝ := c_w * (2 * η)
  have hm₀_pos : 0 < m₀ := by positivity
  have heval_ge : ∀ r ∈ U₁, m₀ ≤ P.eval f r := fun r hrU₁ ↦ by
    have hJ_slice : J ⊆ P.raySlice r := fun t htJ ↦
      P.mem_raySlice_iff.mpr (hprodO (mk_mem_prod hrU₁ (hJ_U₂ htJ))).1
    have hnonneg : ∀ t ∈ P.raySlice r, 0 ≤ f (P.curve (r, t)) * P.weight (r, t) := fun t ht ↦
      mul_nonneg (b.nonneg' _) (lt_of_lt_of_le hc_w (hw (r, t) (P.mem_raySlice_iff.mp ht)).1).le
    have hJ_ge : ∀ t ∈ J, c_w ≤ f (P.curve (r, t)) * P.weight (r, t) := fun t htJ ↦ by
      have hpO := hprodO (mk_mem_prod hrU₁ (hJ_U₂ htJ))
      rw [show f (P.curve (r, t)) = 1 from
        b.one_of_mem_closedBall (Metric.ball_subset_closedBall hpO.2), one_mul]
      exact (hw (r, t) hpO.1).1
    have hJ_fin : volume J ≠ ⊤ := (Metric.isBounded_Ioo (t₀ - η) (t₀ + η)).measure_lt_top.ne
    calc
      m₀ = ∫ _ in J, c_w := by
            rw [setIntegral_const, smul_eq_mul, mul_comm,
              Real.volume_real_Ioo_of_le (by linarith)]; ring
      _ ≤ ∫ t in J, f (P.curve (r, t)) * P.weight (r, t) :=
            setIntegral_mono_on (integrableOn_const hJ_fin)
              ((P.integrableOn_raySlice f r).mono_set hJ_slice) isOpen_Ioo.measurableSet hJ_ge
      _ ≤ ∫ t in P.raySlice r, f (P.curve (r, t)) * P.weight (r, t) :=
            setIntegral_mono_set (P.integrableOn_raySlice f r)
              ((ae_restrict_iff' (P.isOpen_raySlice r).measurableSet).mpr (ae_of_all _ hnonneg))
              (ae_of_all _ hJ_slice)
      _ = P.eval f r := (P.eval_apply f r).symm
  have hint_ind : Integrable (fun r ↦ P.eval f r * R'.indicator V' r) volume := by
    refine ((integrable_indicator_iff hR_meas).mpr (hint f)).congr (ae_of_all _ fun r ↦ ?_)
    by_cases hr : r ∈ R' <;> simp [hr]
  have hdom : IntegrableOn (fun r ↦ m₀⁻¹ * ‖P.eval f r * R'.indicator V' r‖) U₁ volume :=
    (hint_ind.norm.const_mul m₀⁻¹).integrableOn
  refine ⟨U₁, nhdsWithin_le_nhds (hU₁_open.mem_nhds hr₀U₁),
    hdom.mono' (((aestronglyMeasurable_indicator_iff hR_meas).mpr hV_meas).restrict) ?_⟩
  filter_upwards [ae_restrict_mem hU₁_open.measurableSet] with r hrU₁
  have hge := heval_ge r hrU₁
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (lt_of_lt_of_le hm₀_pos hge)]
  calc
    |R'.indicator V' r| = m₀⁻¹ * (m₀ * |R'.indicator V' r|) := by
      rw [← mul_assoc, inv_mul_cancel₀ hm₀_pos.ne', one_mul]
    _ ≤ m₀⁻¹ * (P.eval f r * |R'.indicator V' r|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hge (abs_nonneg _))
        (inv_nonneg.mpr hm₀_pos.le)

namespace ProjPairOperator
variable {Ω : Opens (EuclideanSpace ℝ (Fin 2))}

/-- **Truncated Projections Have No Projection Kernels** (zero-extended indicator form): under
`IsCurveIndependent P`, if measurable subsets $R_1' \subseteq R_1$ and $R_2' \subseteq R_2$ satisfy
$\mathrm{vol}(R_1 \setminus R_1') \ne 0$, then no nontrivial pair $(V_1', V_2')$ whose zero
extensions belong to $L^1_{\mathrm{loc}}(R_1)$ and $L^1_{\mathrm{loc}}(R_2)$ satisfies the truncated
range condition for all $f \in \mathcal{D}(\Omega, \mathbb{R})$. -/
theorem not_exists_truncated_projKernelPair_of_indicator (P : ProjPairOperator Ω)
    [IsCurveIndependent P] {R₁' R₂' : Set ℝ} (hR₁_meas : MeasurableSet R₁')
    (hR₂_meas : MeasurableSet R₂') (hR₁_sub : R₁' ⊆ P.first.rayDomain)
    (hR₂_sub : R₂' ⊆ P.second.rayDomain) (hcompl : volume (P.first.rayDomain \ R₁') ≠ 0) :
    ¬∃ V₁' V₂' : ℝ → ℝ,
      LocallyIntegrableOn (R₁'.indicator V₁') P.first.rayDomain volume ∧
      LocallyIntegrableOn (R₂'.indicator V₂') P.second.rayDomain volume ∧
      ¬(V₁' =ᵐ[volume.restrict R₁'] 0 ∧ V₂' =ᵐ[volume.restrict R₂'] 0) ∧
      ∀ f : 𝓓(Ω, ℝ),
        ∫ r₁ in R₁', P.first.eval f r₁ * V₁' r₁ = ∫ r₂ in R₂', P.second.eval f r₂ * V₂' r₂ := by
  rintro ⟨V₁', V₂', hloc₁, hloc₂, hnot_zero, hident⟩
  let V₁ : ℝ → ℝ := R₁'.indicator V₁'
  let V₂ : ℝ → ℝ := R₂'.indicator V₂'
  have hnot_ind_zero : ¬(V₁ =ᵐ[volume.restrict P.first.rayDomain] 0 ∧
      V₂ =ᵐ[volume.restrict P.second.rayDomain] 0) := by
    rintro ⟨hz₁, hz₂⟩; refine hnot_zero ⟨?_, ?_⟩
    · filter_upwards [ae_mono (Measure.restrict_mono hR₁_sub le_rfl) hz₁,
        ae_restrict_mem hR₁_meas] with r hr hmem using by simpa [V₁, indicator_of_mem hmem] using hr
    · filter_upwards [ae_mono (Measure.restrict_mono hR₂_sub le_rfl) hz₂,
        ae_restrict_mem hR₂_meas] with r hr hmem using by simpa [V₂, indicator_of_mem hmem] using hr
  have hkp : P.IsProjKernelPair V₁ V₂ := by
    rw [P.isProjKernelPair_iff_not_both_ae_zero]
    refine ⟨hloc₁, hloc₂, hnot_ind_zero, fun f ↦ ?_⟩
    have hi₁ : ∫ r₁ in P.first.rayDomain, P.first.eval f r₁ * V₁ r₁ =
        ∫ r₁ in R₁', P.first.eval f r₁ * V₁' r₁ := by
      have hc : (fun r₁ ↦ P.first.eval f r₁ * V₁ r₁) =
          R₁'.indicator fun r₁ ↦ P.first.eval f r₁ * V₁' r₁ := by
        ext r₁; by_cases hr₁ : r₁ ∈ R₁' <;> simp [V₁, hr₁]
      rw [hc, setIntegral_indicator hR₁_meas, inter_eq_self_of_subset_right hR₁_sub]
    have hi₂ : ∫ r₂ in P.second.rayDomain, P.second.eval f r₂ * V₂ r₂ =
        ∫ r₂ in R₂', P.second.eval f r₂ * V₂' r₂ := by
      have hc : (fun r₂ ↦ P.second.eval f r₂ * V₂ r₂) =
          R₂'.indicator fun r₂ ↦ P.second.eval f r₂ * V₂' r₂ := by
        ext r₂; by_cases hr₂ : r₂ ∈ R₂' <;> simp [V₂, hr₂]
      rw [hc, setIntegral_indicator hR₂_meas, inter_eq_self_of_subset_right hR₂_sub]
    rw [hi₁, hi₂, hident f]
  obtain ⟨hne₁, _, _⟩ := (P.isProjKernelPair_iff_spatialKernelRatio hloc₁ hloc₂).mp hkp
  rw [ae_restrict_iff' P.first.isOpen_rayDomain.measurableSet, ae_iff] at hne₁
  apply hcompl; refine measure_mono_null (fun r ⟨hrR₁, hrnot⟩ ↦ ?_) hne₁
  intro himp; exact himp hrR₁ (by simp [indicator_of_notMem hrnot])

/-- **Truncated Projections Have No Projection Kernels**: under `IsCurveIndependent P`, if
measurable subsets $R_1' \subseteq R_1$ and $R_2' \subseteq R_2$ satisfy
$\mathrm{vol}(R_1 \setminus R_1') \ne 0$, then there exist no functions
$V_1' \in L^1_{\mathrm{loc}}(R_1')$ and $V_2' \in L^1_{\mathrm{loc}}(R_2')$, not both almost
everywhere zero, whose pairings against $\mathcal{P}_1 f$ and $\mathcal{P}_2 f$ are integrable and
equal for all $f \in \mathcal{D}(\Omega, \mathbb{R})$. -/
theorem not_exists_truncated_projKernelPair (P : ProjPairOperator Ω) [IsCurveIndependent P]
    {R₁' R₂' : Set ℝ} (hR₁_meas : MeasurableSet R₁') (hR₂_meas : MeasurableSet R₂')
    (hR₁_sub : R₁' ⊆ P.first.rayDomain) (hR₂_sub : R₂' ⊆ P.second.rayDomain)
    (hcompl : volume (P.first.rayDomain \ R₁') ≠ 0) :
    ¬∃ V₁' V₂' : ℝ → ℝ,
      LocallyIntegrableOn V₁' R₁' volume ∧
      LocallyIntegrableOn V₂' R₂' volume ∧
      ¬(V₁' =ᵐ[volume.restrict R₁'] 0 ∧ V₂' =ᵐ[volume.restrict R₂'] 0) ∧
      ∀ f : 𝓓(Ω, ℝ),
        IntegrableOn (fun r₁ ↦ P.first.eval f r₁ * V₁' r₁) R₁' volume ∧
        IntegrableOn (fun r₂ ↦ P.second.eval f r₂ * V₂' r₂) R₂' volume ∧
        ∫ r₁ in R₁', P.first.eval f r₁ * V₁' r₁ = ∫ r₂ in R₂', P.second.eval f r₂ * V₂' r₂ := by
  rintro ⟨V₁', V₂', hloc₁, hloc₂, hnot_zero, hident⟩
  exact P.not_exists_truncated_projKernelPair_of_indicator hR₁_meas hR₂_meas hR₁_sub hR₂_sub hcompl
    ⟨V₁', V₂',
      P.first.locallyIntegrableOn_indicator_of_integrableOn_eval_mul hR₁_meas
        hloc₁.aestronglyMeasurable fun f ↦ (hident f).1,
      P.second.locallyIntegrableOn_indicator_of_integrableOn_eval_mul hR₂_meas
        hloc₂.aestronglyMeasurable fun f ↦ (hident f).2.1,
      hnot_zero, fun f ↦ (hident f).2.2⟩
end ProjPairOperator
end TruncatedProjections

/-! ### 3. Dense $L^2$ Range in the Absence of Projection Kernels -/

namespace ProjPairOperator
section DenseRange
variable {Ω : Opens (EuclideanSpace ℝ (Fin 2))}

/-- **Dense $L^2$ Range Theorem**: if a projection pair operator `P` admits no projection kernel
pair $(V_1, V_2)$, then the forward operator `P.toLp2` has dense range in
`ProjPairLp2 P` ($L^2(R_1) \times L^2(R_2)$). -/
theorem denseRange_toLp2_of_not_exists_projKernelPair {P : ProjPairOperator Ω}
    (hno : ¬∃ V₁ V₂, P.IsProjKernelPair V₁ V₂) : DenseRange P.toLp2 := by
  let K : Submodule ℝ (ProjPairLp2 P) := LinearMap.range P.toLp2.toLinearMap
  have hK_ortho : Kᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro W hWK; by_contra hW_ne
    have hortho : ∀ f : 𝓓(Ω, ℝ), ⟪P.toLp2 f, W⟫_ℝ = 0 := fun f ↦
      (K.mem_orthogonal W).mp hWK (P.toLp2 f) ⟨f, rfl⟩
    exact hno ⟨(WithLp.ofLp W).1, fun r₂ ↦ -(WithLp.ofLp W).2 r₂,
      P.isProjKernelPair_of_ortho_toLp2 hW_ne hortho⟩
  have hK_top : K.topologicalClosure = ⊤ := K.topologicalClosure_eq_top_iff.mpr hK_ortho
  intro g
  have hg : g ∈ (K.topologicalClosure : Set (ProjPairLp2 P)) := by rw [hK_top]; trivial
  rwa [K.topologicalClosure_coe, LinearMap.coe_range] at hg
/-- Quantitative $\delta$-approximation in $L^2(R_1) \times L^2(R_2)$ by smooth compactly supported
test functions when no projection kernel pair exists for `P`. -/
theorem exists_norm_sub_toLp2_le_of_not_exists_projKernelPair {P : ProjPairOperator Ω}
    (hno : ¬∃ V₁ V₂, P.IsProjKernelPair V₁ V₂) (g : ProjPairLp2 P) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : 𝓓(Ω, ℝ), ‖g - P.toLp2 f‖ ≤ δ :=
  (P.denseRange_toLp2_iff_forall_exists_norm_sub_le.mp
    (P.denseRange_toLp2_of_not_exists_projKernelPair hno)) g hδ
end DenseRange

/-! ### 4. Inconceivable-Data Exclusion and Positive $L^2$ Distance -/

section InconceivableData
variable {Ω : Opens (EuclideanSpace ℝ (Fin 2))}

/-- Under `IsCurveIndependent P`, if $(V_1, V_2)$ is a projection kernel pair for `P`, then any data
pair $(g_1, g_2)$ with $g_1 = 0$ a.e. on $R_1$, $g_2 \ge 0$ a.e. on $R_2$, $g_2$ not a.e. zero on
$R_2$, and $g_2 V_2$ integrable on $R_2$ violates `P.satisfiesRangeCondition V₁ V₂ (g₁, g₂)`. -/
theorem IsProjKernelPair.not_satisfiesRangeCondition_of_ae_zero_left_nonneg_right
    {P : ProjPairOperator Ω} [IsCurveIndependent P] {V₁ V₂ : ℝ → ℝ}
    (hV : P.IsProjKernelPair V₁ V₂) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : g₁ =ᵐ[volume.restrict P.first.rayDomain] 0)
    (hg₂_nonneg : 0 ≤ᵐ[volume.restrict P.second.rayDomain] g₂)
    (hg₂_ne : ¬(g₂ =ᵐ[volume.restrict P.second.rayDomain] 0))
    (hg₂_int : IntegrableOn (fun r₂ ↦ g₂ r₂ * V₂ r₂) P.second.rayDomain volume) :
    ¬P.satisfiesRangeCondition V₁ V₂ (g₁, g₂) := by
  rw [P.satisfiesRangeCondition_iff]
  have hint₁_zero : ∫ r₁ in P.first.rayDomain, g₁ r₁ * V₁ r₁ = 0 :=
    integral_eq_zero_of_ae (by filter_upwards [hg₁] with _ hr₁ using by simp [hr₁])
  rw [hint₁_zero]; intro hsymm
  have hint₂_zero : ∫ r₂ in P.second.rayDomain, g₂ r₂ * V₂ r₂ = 0 := hsymm.symm
  rcases hV.ae_pos_or_ae_neg with ⟨_, hV₂_pos⟩ | ⟨_, hV₂_neg⟩
  · have hnn : 0 ≤ᵐ[volume.restrict P.second.rayDomain] fun r₂ ↦ g₂ r₂ * V₂ r₂ := by
      filter_upwards [hg₂_nonneg, hV₂_pos] with _ hg₂r hV₂r using mul_nonneg hg₂r hV₂r.le
    apply hg₂_ne
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn hg₂_int).mp hint₂_zero, hV₂_pos] with
      _ h0 hpos using (mul_eq_zero.mp h0).resolve_right hpos.ne'
  · have hnn : 0 ≤ᵐ[volume.restrict P.second.rayDomain] fun r₂ ↦ -(g₂ r₂ * V₂ r₂) := by
      filter_upwards [hg₂_nonneg, hV₂_neg] with r hg₂r hV₂r
      have hg₂r' : 0 ≤ g₂ r := hg₂r
      have hle : g₂ r * V₂ r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hg₂r' hV₂r.le
      change 0 ≤ -(g₂ r * V₂ r); linarith
    have hneg_zero : ∫ r₂ in P.second.rayDomain, -(g₂ r₂ * V₂ r₂) = 0 := by
      rw [integral_neg, hint₂_zero, neg_zero]
    apply hg₂_ne
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn hg₂_int.neg).mp hneg_zero, hV₂_neg] with
      _ h0 hneg using (mul_eq_zero.mp (neg_eq_zero.mp h0)).resolve_right hneg.ne

/-- Under `IsCurveIndependent P`, if `P` admits a projection kernel pair $(V_1, V_2)$, then any data
pair $(g_1, g_2)$ with $g_1 = 0$ a.e. on $R_1$, $g_2 \ge 0$ a.e. on $R_2$, and $g_2$ not a.e. zero
on $R_2$ lies outside the exact forward range `Set.range P.eval`. -/
theorem IsProjKernelPair.notMem_range_eval_of_ae_zero_left_nonneg_right
    {P : ProjPairOperator Ω} [IsCurveIndependent P] {V₁ V₂ : ℝ → ℝ}
    (hV : P.IsProjKernelPair V₁ V₂) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : g₁ =ᵐ[volume.restrict P.first.rayDomain] 0)
    (hg₂_nonneg : 0 ≤ᵐ[volume.restrict P.second.rayDomain] g₂)
    (hg₂_ne : ¬(g₂ =ᵐ[volume.restrict P.second.rayDomain] 0)) :
    (g₁, g₂) ∉ Set.range P.eval := by
  rintro ⟨f, hf⟩
  rw [P.eval_apply] at hf
  have hf₂ : P.second.eval f = g₂ := congrArg Prod.snd hf
  have hg₂_int : IntegrableOn (fun r₂ ↦ g₂ r₂ * V₂ r₂) P.second.rayDomain volume := by
    rw [← hf₂]; exact P.second.integrableOn_eval_mul hV.locallyIntegrableOn_second f
  exact hV.not_satisfiesRangeCondition_of_ae_zero_left_nonneg_right hg₁ hg₂_nonneg hg₂_ne hg₂_int
    (by rw [← P.eval_apply] at hf; exact hf ▸ P.satisfiesRangeCondition_eval hV f)

/-- **Uniform Positive $L^2$ Distance for Inconceivable Data**: under `IsCurveIndependent P`, if
`P` admits square-integrable projection kernels $V_1 \in L^2(R_1)$ and $V_2 \in L^2(R_2)$, then any
$g = (g_1, g_2) \in L^2(R_1) \times L^2(R_2)$ with $g_1 = 0$, $g_2 \ge 0$ a.e. on $R_2$, and
$g_2 \ne 0$ in $L^2(R_2)$ has strictly positive uniform $L^2$ distance from `Set.range P.toLp2`:
there exists $\delta > 0$ such that $\delta \le \|g - \mathcal{P} f\|_{L^2(R_1) \times L^2(R_2)}$
for all $f \in \mathcal{D}(\Omega, \mathbb{R})$. -/
theorem IsProjKernelPair.exists_pos_le_norm_sub_toLp2_of_memLp_two
    {P : ProjPairOperator Ω} [IsCurveIndependent P] {V₁ V₂ : ℝ → ℝ}
    (hV : P.IsProjKernelPair V₁ V₂)
    (hV₁_lp : MemLp V₁ 2 (volume.restrict P.first.rayDomain))
    (hV₂_lp : MemLp V₂ 2 (volume.restrict P.second.rayDomain))
    {g : ProjPairLp2 P} (hg₁ : (WithLp.ofLp g).1 = 0)
    (hg₂_nonneg : 0 ≤ᵐ[volume.restrict P.second.rayDomain] (WithLp.ofLp g).2)
    (hg₂_ne : (WithLp.ofLp g).2 ≠ 0) :
    ∃ δ > 0, ∀ f : 𝓓(Ω, ℝ), δ ≤ ‖g - P.toLp2 f‖ := by
  let W : ProjPairLp2 P := WithLp.toLp 2 (hV₁_lp.toLp V₁, -hV₂_lp.toLp V₂)
  have hW_ne : W ≠ 0 := fun h0 ↦ hV.not_ae_eq_zero_first <| by
    have h1 : hV₁_lp.toLp V₁ = 0 := congrArg (fun z : ProjPairLp2 P ↦ (WithLp.ofLp z).1) h0
    have hcoe := hV₁_lp.coeFn_toLp; rw [h1] at hcoe
    exact hcoe.symm.trans (Lp.coeFn_zero ℝ 2 _)
  have hW_pos : 0 < ‖W‖ := norm_pos_iff.mpr hW_ne
  have hortho : ∀ f : 𝓓(Ω, ℝ), ⟪P.toLp2 f, W⟫_ℝ = 0 := fun f ↦ by
    rw [P.inner_toLp2_eq f W]
    have hi₁ : ∫ r₁ in P.first.rayDomain, P.first.eval f r₁ * (hV₁_lp.toLp V₁) r₁ =
        ∫ r₁ in P.first.rayDomain, P.first.eval f r₁ * V₁ r₁ :=
      integral_congr_ae (by filter_upwards [hV₁_lp.coeFn_toLp] with r₁ hr₁ using by rw [hr₁])
    have hi₂ : ∫ r₂ in P.second.rayDomain, P.second.eval f r₂ * (-hV₂_lp.toLp V₂ : Lp ℝ 2 _) r₂ =
        -(∫ r₂ in P.second.rayDomain, P.second.eval f r₂ * V₂ r₂) := by
      rw [← integral_neg]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_neg (hV₂_lp.toLp V₂), hV₂_lp.coeFn_toLp] with r₂ hneg hr₂
      change P.second.eval f r₂ * (-hV₂_lp.toLp V₂ : Lp ℝ 2 _) r₂ = -(P.second.eval f r₂ * V₂ r₂)
      have hneg' : (-hV₂_lp.toLp V₂ : Lp ℝ 2 _) r₂ = -(hV₂_lp.toLp V₂ r₂) := hneg
      rw [hneg', hr₂, mul_neg]
    change (∫ r₁ in P.first.rayDomain, P.first.eval f r₁ * (hV₁_lp.toLp V₁) r₁) +
      (∫ r₂ in P.second.rayDomain, P.second.eval f r₂ * (-hV₂_lp.toLp V₂ : Lp ℝ 2 _) r₂) = 0
    rw [hi₁, hi₂, hV.integral_eval_eq f, add_neg_cancel]
  have hg₂_not_ae_zero : ¬((WithLp.ofLp g).2 =ᵐ[volume.restrict P.second.rayDomain] 0) :=
    fun hz ↦ hg₂_ne (Lp.ext (hz.trans (Lp.coeFn_zero ℝ 2 _).symm))
  have hg₂_int : IntegrableOn (fun r₂ ↦ (WithLp.ofLp g).2 r₂ * V₂ r₂) P.second.rayDomain volume :=
    (Lp.memLp (WithLp.ofLp g).2).integrable_mul hV₂_lp
  have hnot_rc := hV.not_satisfiesRangeCondition_of_ae_zero_left_nonneg_right (g₁ := 0)
    (EventuallyEq.refl _ 0) hg₂_nonneg hg₂_not_ae_zero hg₂_int
  have hinner_g_eq : ⟪g, W⟫_ℝ = -(∫ r₂ in P.second.rayDomain, (WithLp.ofLp g).2 r₂ * V₂ r₂) := by
    rw [WithLp.prod_inner_apply]
    change ⟪(WithLp.ofLp g).1, hV₁_lp.toLp V₁⟫_ℝ + ⟪(WithLp.ofLp g).2, -hV₂_lp.toLp V₂⟫_ℝ = _
    rw [hg₁, inner_zero_left, zero_add, inner_neg_right, L2.inner_def]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [hV₂_lp.coeFn_toLp] with r₂ hr₂
    simp only [RCLike.inner_apply, RCLike.conj_to_real]; rw [hr₂, mul_comm]
  have hinner_g_ne : ⟪g, W⟫_ℝ ≠ 0 := by
    rw [hinner_g_eq, neg_ne_zero]; intro hz; apply hnot_rc
    rw [P.satisfiesRangeCondition_iff]
    change ∫ r₁ in P.first.rayDomain, (0 : ℝ) * V₁ r₁ =
      ∫ r₂ in P.second.rayDomain, (WithLp.ofLp g).2 r₂ * V₂ r₂
    simp only [zero_mul, integral_zero, hz]
  refine ⟨|⟪g, W⟫_ℝ| / ‖W‖, div_pos (abs_pos.mpr hinner_g_ne) hW_pos, fun f ↦ ?_⟩
  rw [div_le_iff₀ hW_pos, ← show ⟪g - P.toLp2 f, W⟫_ℝ = ⟪g, W⟫_ℝ by
    rw [inner_sub_left, hortho f, sub_zero]]
  exact abs_real_inner_le_norm (g - P.toLp2 f) W
end InconceivableData
end ProjPairOperator
end Papers.arxiv_2510_07480
