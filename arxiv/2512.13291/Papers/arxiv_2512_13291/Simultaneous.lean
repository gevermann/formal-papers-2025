module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Junquera, "A non-local quenching
   system with coupled and uncoupled singular absorption terms", arXiv:2512.13291,
   https://arxiv.org/abs/2512.13291. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13291.QuenchingCriteria

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Simultaneous and Non-Simultaneous Quenching Estimates (Section 4.1)

Formalization of Section 4.1 (Proposition 4.1, Remark 4.2, Lemma 4.3, and Corollaries 4.4–4.6)
of `arXiv:2512.13291` (see `Papers.arxiv_2512_13291.Shooting` for Section 4.2 and Theorem 1.2):

* `Papers.arxiv_2512_13291.primitivePsi`: primitive $\Psi_a(g)$ equal to $g^{1-a}/(1-a)$ for
  $a \neq 1$ and $\ln |g|$ for $a = 1$.
* `Papers.arxiv_2512_13291.key_primitive_estimate`: Proposition 4.1 (`prop.des.clave`).
* `Papers.arxiv_2512_13291.primitivePsi_bounded_of_lt_one`: Remark 4.2 (`proposicion vacia`).
* `Papers.arxiv_2512_13291.quenching_dichotomy_ge_one`: Lemma 4.3 (`max(p,q)>=1`).
* `Papers.arxiv_2512_13291.simultaneous_quenching_exponent_dichotomy`: Corollary 4.4.
* `Papers.arxiv_2512_13291.nonsimultaneous_quenching_point_exponents`: Corollary 4.5
  (`lema.auxiliar.nosim`).
* `Papers.arxiv_2512_13291.simultaneous_sequence_asymptotics`: Corollary 4.6
  (`lema-estimaciones`).

## Source correspondence

* `quenching_system_with_extra_terms_251021.tex` (arXiv:2512.13291):
  Section 4.1 (lines 622–720).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ContDiff ENNReal NNReal Interval

namespace Papers.arxiv_2512_13291

/-! ### Section 4.1: Primitive Function and Key Estimate (Proposition 4.1, Remark 4.2) -/

/-- Primitive $\Psi_a(g)$ appearing in the conservation-type estimate of Proposition 4.1:
$\Psi_a(g) = \ln |g|$ if $a = 1$, and $\Psi_a(g) = g^{1 - a} / (1 - a)$ if $a \neq 1$. -/
@[expose] def primitivePsi (a g : ℝ) : ℝ :=
  if a = 1 then Real.log |g| else g ^ (1 - a) / (1 - a)

/-- Definitional expansion of `primitivePsi`. -/
theorem primitivePsi_def (a g : ℝ) :
    primitivePsi a g = if a = 1 then Real.log |g| else g ^ (1 - a) / (1 - a) := rfl

@[simp, grind =]
theorem primitivePsi_one (g : ℝ) : primitivePsi 1 g = Real.log |g| :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

@[grind =]
theorem primitivePsi_one_of_pos {g : ℝ} (hg : 0 < g) : primitivePsi 1 g = Real.log g := by
  rw [primitivePsi_one, abs_of_pos hg]

theorem primitivePsi_of_ne_one {a : ℝ} (ha : a ≠ 1) (g : ℝ) :
    primitivePsi a g = g ^ (1 - a) / (1 - a) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h ha

section Helpers

private lemma isPosParams_swap {lam mu p q alpha beta : ℝ}
    (hp : IsPosParams lam mu p q alpha beta) : IsPosParams mu lam q p beta alpha :=
  (isPosParams_iff mu lam q p beta alpha).mpr
    ⟨hp.mu_pos, hp.lam_pos, hp.q_pos, hp.p_pos, hp.beta_pos, hp.alpha_pos⟩

private lemma isClassicalSolution_swap {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {hΩ_bdd : Bornology.IsBounded Ω} {J : EuclideanSpace ℝ (Fin N) → ℝ}
    {lam mu p q alpha beta : ℝ} {u₀ v₀ : C(closure Ω, ℝ)} {T : WithTop ℝ}
    {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ_bdd J lam mu p q alpha beta u₀ v₀ T u v) :
    IsClassicalSolution Ω hΩ_bdd J mu lam q p beta alpha v₀ u₀ T v u := by
  let : CompactSpace (closure Ω) :=
    isCompact_iff_compactSpace.mp
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure)
  rw [isClassicalSolution_iff] at hsol ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsol
  refine ⟨h1, (contDiff_snd.comp_contDiffOn h2).prodMk (contDiff_fst.comp_contDiffOn h2),
    h4, h3, fun s hs y ↦ ⟨(h5 s hs y).2, (h5 s hs y).1⟩,
    fun s hs y ↦ ⟨(h6 s hs y).2, (h6 s hs y).1⟩⟩

private lemma quenches_swap {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {T_fin : ℝ} {u v : ℝ → C(closure Ω, ℝ)} (hq : Quenches T_fin u v) :
    Quenches T_fin v u := by
  rw [quenches_iff] at hq ⊢
  refine ⟨hq.1, ?_, fun ε hε ↦ ?_⟩
  · filter_upwards [hq.2.1] with t ht
    rwa [min_comm]
  · refine (hq.2.2 ε hε).mono fun t ht ↦ ?_
    rwa [min_comm]

private lemma hasDerivAt_primitivePsi {a g : ℝ} (hg : 0 < g) :
    HasDerivAt (primitivePsi a) (g ^ (-a)) g := by
  by_cases ha : a = 1
  · subst ha
    have hlog : HasDerivAt Real.log g⁻¹ g := Real.hasDerivAt_log hg.ne'
    have hcongr : primitivePsi 1 =ᶠ[nhds g] Real.log := by
      filter_upwards [Ioi_mem_nhds hg] with x hx
      rw [primitivePsi_one_of_pos hx]
    rw [Real.rpow_neg_one]
    exact hlog.congr_of_eventuallyEq hcongr
  · have hsub_ne : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (1 - a) / (1 - a))
        ((1 - a) * g ^ (1 - a - 1) / (1 - a)) g :=
      (Real.hasDerivAt_rpow_const (Or.inl hg.ne')).div_const (1 - a)
    have heq : (1 - a) * g ^ (1 - a - 1) / (1 - a) = g ^ (-a) := by
      rw [mul_div_cancel_left₀ _ hsub_ne]
      congr 1; ring
    rw [heq] at hpow
    have hfn : primitivePsi a = fun x : ℝ ↦ x ^ (1 - a) / (1 - a) :=
      funext (primitivePsi_of_ne_one ha)
    rwa [hfn]

private lemma continuousOn_primitivePsi (a : ℝ) :
    ContinuousOn (primitivePsi a) (Set.Ioi 0) := fun _ hx ↦
  (hasDerivAt_primitivePsi hx).continuousAt.continuousWithinAt

private lemma strictMonoOn_primitivePsi (a : ℝ) : StrictMonoOn (primitivePsi a) (Set.Ioi 0) := by
  intro x hx y hy hxy
  rcases lt_trichotomy a 1 with ha | rfl | ha
  · have hpos : 0 < 1 - a := sub_pos.mpr ha
    rw [primitivePsi_of_ne_one ha.ne, primitivePsi_of_ne_one ha.ne]
    exact div_lt_div_of_pos_right (Real.rpow_lt_rpow hx.le hxy hpos) hpos
  · rw [primitivePsi_one_of_pos hx, primitivePsi_one_of_pos hy]
    exact Real.log_lt_log hx hxy
  · have hneg : 1 - a < 0 := sub_neg.mpr ha
    rw [primitivePsi_of_ne_one ha.ne', primitivePsi_of_ne_one ha.ne']
    simpa [div_eq_mul_inv] using
      mul_lt_mul_of_neg_right (Real.rpow_lt_rpow_of_neg hx hxy hneg) (inv_lt_zero.mpr hneg)

private lemma tendsto_primitivePsi_atBot_of_ge_one {a : ℝ} (ha : 1 ≤ a)
    {u : ℕ → ℝ} (hu_pos : ∀ n, 0 < u n) (hu_lim : Tendsto u atTop (nhds 0)) :
    Tendsto (fun n ↦ primitivePsi a (u n)) atTop atBot := by
  rcases eq_or_lt_of_le ha with rfl | hgt
  · have heq : (fun n ↦ primitivePsi 1 (u n)) = fun n ↦ Real.log (u n) :=
      funext fun n ↦ primitivePsi_one_of_pos (hu_pos n)
    rw [heq]
    exact Real.tendsto_log_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hu_lim, Eventually.of_forall hu_pos⟩)
  · have hneg : 1 - a < 0 := sub_neg.mpr hgt
    have hr_pos : 0 < a - 1 := sub_pos.mpr hgt
    have heq : (fun n ↦ primitivePsi a (u n)) = fun n ↦ (u n) ^ (1 - a) / (1 - a) :=
      funext fun n ↦ primitivePsi_of_ne_one hgt.ne' (u n)
    rw [heq]
    have hpow : Tendsto (fun n ↦ (u n) ^ (1 - a)) atTop atTop := by
      have hinv : Tendsto (fun n ↦ (u n)⁻¹) atTop atTop :=
        tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
          ⟨hu_lim, Eventually.of_forall hu_pos⟩)
      refine ((tendsto_rpow_atTop hr_pos).comp hinv).congr fun n ↦ ?_
      dsimp only [Function.comp_def]
      rw [Real.inv_rpow (hu_pos n).le, ← Real.rpow_neg (hu_pos n).le]
      congr 1; ring
    have hdiv : Tendsto (fun n ↦ (u n) ^ (1 - a) * (1 - a)⁻¹) atTop atBot :=
      hpow.atTop_mul_const_of_neg (inv_lt_zero.mpr hneg)
    simpa [div_eq_mul_inv] using hdiv

private lemma exists_primitivePsi_lt_of_ge_one {a : ℝ} (ha : 1 ≤ a) (B : ℝ) :
    ∃ η > 0, ∀ g ∈ Set.Ioo 0 η, primitivePsi a g < B := by
  have hlim : Tendsto (fun n : ℕ ↦ primitivePsi a (1 / ((n : ℝ) + 1))) atTop atBot :=
    tendsto_primitivePsi_atBot_of_ge_one ha (fun n ↦ by positivity)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlim.eventually (eventually_lt_atBot B))
  let η : ℝ := 1 / ((N₀ : ℝ) + 1)
  refine ⟨η, by positivity, fun g hg ↦ ?_⟩
  exact (strictMonoOn_primitivePsi a hg.1 (by positivity : (0 : ℝ) < η) hg.2).trans (hN₀ N₀ le_rfl)

private lemma exists_lower_bound_of_primitivePsi_ge {a : ℝ} (ha : 1 ≤ a) (B : ℝ) :
    ∃ δ > 0, ∀ g : ℝ, 0 < g → -B ≤ primitivePsi a g → δ ≤ g := by
  rcases eq_or_lt_of_le ha with rfl | hgt
  · refine ⟨Real.exp (-B), Real.exp_pos _, fun g hg hge ↦ ?_⟩
    rw [primitivePsi_one_of_pos hg] at hge
    calc Real.exp (-B) ≤ Real.exp (Real.log g) := Real.exp_le_exp.mpr hge
      _ = g := Real.exp_log hg
  · let r : ℝ := a - 1
    have hr : 0 < r := sub_pos.mpr hgt
    let C : ℝ := max (B * r) 0 + 1
    have hC : 0 < C := by positivity
    refine ⟨C ^ (-1 / r), Real.rpow_pos_of_pos hC _, fun g hg hge ↦ ?_⟩
    rw [primitivePsi_of_ne_one hgt.ne'] at hge
    have hsub : 1 - a = -r := by dsimp [r]; ring
    rw [hsub] at hge
    have hmul : g ^ (-r) ≤ B * r := by
      have h1 : g ^ (-r) / (-r) * (-r) ≤ (-B) * (-r) :=
        mul_le_mul_of_nonpos_right hge (neg_nonpos.mpr hr.le)
      rw [div_mul_cancel₀ _ (neg_ne_zero.mpr hr.ne')] at h1
      linarith [show (-B) * (-r) = B * r by ring]
    have hlt : g ^ (-r) ≤ C := hmul.trans ((le_max_left _ _).trans (by linarith))
    have hpow := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hg (-r)) hlt
      (div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ≤ 0) hr.le)
    rw [← Real.rpow_mul hg.le] at hpow
    have hexp : -r * (-1 / r) = 1 := by field_simp
    rwa [hexp, Real.rpow_one] at hpow

private lemma abs_nonlocalDiff_le_of_bounds {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {u : C(closure Ω, ℝ)} {M : ℝ} (hM : 1 ≤ M)
    (hu : ∀ y : closure Ω, 0 ≤ u y ∧ u y ≤ M) (x : closure Ω) :
    |nonlocalDiff Ω J u x| ≤ M := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  rw [nonlocalDiff_def]
  have hint_nn : 0 ≤ ∫ y in Ω, J (x.1 - y) * extendZero u y := by
    refine setIntegral_nonneg hΩ.measurableSet fun y hy ↦ ?_
    rw [extendZero_of_mem _ (subset_closure hy)]
    exact mul_nonneg (hJ.nonneg _) (hu _).1
  have hint_le : ∫ y in Ω, J (x.1 - y) * extendZero u y ≤ M * ∫ y in Ω, J (x.1 - y) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on ?_ ((hJ.integrable_sub_left x.1).integrableOn.const_mul M)
      hΩ.measurableSet fun y hy ↦ ?_
    · refine ((hJ.integrable_sub_left x.1).integrableOn.const_mul M).mono'
        ((hJ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul ?_) ?_
      · have hcont_dom : ContinuousOn (fun y : EuclideanSpace ℝ (Fin N) ↦ extendZero u y) Ω := by
          rw [continuousOn_iff_continuous_domRestrict]
          have hsub : Ω.domRestrict (extendZero u) = fun y : Ω ↦ u ⟨y.1, subset_closure y.2⟩ := by
            ext y; exact extendZero_of_mem u (subset_closure y.2)
          rw [hsub]
          exact u.continuous.comp (continuous_subtype_val.subtype_mk fun y : Ω ↦ subset_closure y.2)
        exact hcont_dom.aestronglyMeasurable hΩ.measurableSet
      · refine (ae_restrict_iff' hΩ.measurableSet).mpr (Eventually.of_forall fun y hy ↦ ?_)
        rw [extendZero_of_mem _ (subset_closure hy), Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (hJ.nonneg _), abs_of_nonneg (hu _).1, mul_comm]
        exact mul_le_mul_of_nonneg_right (hu _).2 (hJ.nonneg _)
    · rw [extendZero_of_mem _ (subset_closure hy), mul_comm]
      exact mul_le_mul_of_nonneg_right (hu _).2 (hJ.nonneg _)
  have hcomp_nn : 0 ≤ complementIntegral Ω J x.1 := complementIntegral_nonneg Ω hJ.nonneg x.1
  have hsum : (∫ y in Ω, J (x.1 - y)) + complementIntegral Ω J x.1 = 1 :=
    integral_domain_add_complementIntegral hΩ.measurableSet hJ x.1
  have htot_le : (∫ y in Ω, J (x.1 - y) * extendZero u y) + complementIntegral Ω J x.1 ≤ M := by
    calc (∫ y in Ω, J (x.1 - y) * extendZero u y) + complementIntegral Ω J x.1
        ≤ M * (∫ y in Ω, J (x.1 - y)) + 1 * complementIntegral Ω J x.1 := by linarith
      _ ≤ M * (∫ y in Ω, J (x.1 - y)) + M * complementIntegral Ω J x.1 := by
          linarith [mul_le_mul_of_nonneg_right hM hcomp_nn]
      _ = M * ((∫ y in Ω, J (x.1 - y)) + complementIntegral Ω J x.1) := by ring
      _ = M := by rw [hsum, mul_one]
  rw [abs_le]
  exact ⟨by linarith [(hu x).2], by linarith [(hu x).1]⟩

private lemma continuousOn_derivWithin_of_contDiffOn {f : ℝ → ℝ} {T : WithTop ℝ} {S : Set ℝ}
    (hT : 0 < T)
    (hcd : ContDiffOn ℝ ∞ f (timeInterval T))
    (hS : S ⊆ timeInterval T) :
    ContinuousOn (fun s ↦ derivWithin f (timeInterval T) s) S := by
  have hudiff := uniqueDiffOn_timeInterval hT
  have hfd : ContinuousOn (fun s ↦ fderivWithin ℝ f (timeInterval T) s 1) (timeInterval T) :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffOn
      (hcd.fderivWithin hudiff (m := (⊤ : ℕ∞)) (WithTop.coe_le_coe.mpr le_top))).continuousOn
  refine (hfd.mono hS).congr fun s hs ↦ ?_
  have hf : HasFDerivWithinAt f (fderivWithin ℝ f (timeInterval T) s) (timeInterval T) s :=
    (hcd.differentiableOn (by simp) s (hS hs)).hasFDerivWithinAt
  exact (hf.hasDerivWithinAt.derivWithin (hudiff s (hS hs))).symm

private lemma continuousOn_nonlocalDiff {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {w : ℝ → C(closure Ω, ℝ)} {t : ℝ} (hw : ContinuousOn w (Set.Icc 0 t)) (x : closure Ω) :
    ContinuousOn (fun s ↦ nonlocalDiff Ω J (w s) x) (Set.Icc 0 t) := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  refine ContinuousOn.congr (f := fun s ↦ kernelOp Ω hΩ.isBounded J hJ.continuous (w s - 1) x -
      (w s x - 1)) ?_ fun s _ ↦ nonlocalDiff_eq_kernelOp_sub hΩ.isBounded hΩ.measurableSet hJ _ _
  have hkw : ContinuousOn (fun s ↦ w s - 1) (Set.Icc 0 t) := hw.sub continuousOn_const
  exact (((ContinuousMap.evalCLM ℝ x).continuous.comp
    (kernelOp Ω hΩ.isBounded J hJ.continuous).continuous).comp_continuousOn hkw).sub
    (((ContinuousMap.evalCLM ℝ x).continuous.comp_continuousOn hw).sub continuousOn_const)

private lemma integral_rpow_neg_q_bound {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} {T_fin : ℝ} {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀
      (T_fin : WithTop ℝ) u v)
    {K : ℝ} (hK : 1 ≤ K)
    (hv_bnd : ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω, v t x ≤ K)
    (x : closure Ω) {t : ℝ} (ht : t ∈ Set.Ico 0 T_fin) :
    (∫ s in (0 : ℝ)..t, (u s x) ^ (-q)) ≤ K ^ (1 + beta) / mu * (T_fin + 1 / (1 + beta)) := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  have hcd_all : ContDiffOn ℝ ∞ (fun s ↦ (u s, v s)) (timeInterval (T_fin : WithTop ℝ)) :=
    ((isClassicalSolution_iff Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀
      (T_fin : WithTop ℝ) u v).mp hsol).2.1
  let evalX : C(closure Ω, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ x
  have hcd_v : ContDiffOn ℝ ∞ (fun s ↦ v s x) (timeInterval (T_fin : WithTop ℝ)) :=
    (evalX.contDiff.comp_contDiffOn (contDiff_snd.comp_contDiffOn hcd_all) :
      ContDiffOn ℝ ∞ (fun s ↦ evalX (v s)) (timeInterval (T_fin : WithTop ℝ)))
  have hIcc : Set.Icc 0 t ⊆ timeInterval (T_fin : WithTop ℝ) := fun s hs ↦ by
    rw [timeInterval_coe]; exact ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hcont_v : ContinuousOn (fun s ↦ v s x) (Set.Icc 0 t) := hcd_v.continuousOn.mono hIcc
  let dv : ℝ → ℝ := fun s ↦ derivWithin (fun r ↦ v r x) (timeInterval (T_fin : WithTop ℝ)) s
  have hcont_dv : ContinuousOn dv (Set.Icc 0 t) :=
    continuousOn_derivWithin_of_contDiffOn hsol.pos_time hcd_v hIcc
  have hcont_vb : ContinuousOn (fun s ↦ (v s x) ^ beta) (Set.Icc 0 t) :=
    hcont_v.rpow_const fun s hs ↦ Or.inl (hsol.v_pos (hIcc hs) x).ne'
  have hcont_diffv : ContinuousOn (fun s ↦ nonlocalDiff Ω J (v s) x) (Set.Icc 0 t) :=
    continuousOn_nonlocalDiff hΩ hJ (hsol.continuousOn_v.mono hIcc) x
  have hint_1 : IntervalIntegrable (fun s ↦ (v s x) ^ beta * nonlocalDiff Ω J (v s) x) volume 0 t :=
    (hcont_vb.mul hcont_diffv).intervalIntegrable_of_Icc ht.1
  have hint_2 : IntervalIntegrable (fun s ↦ (v s x) ^ beta * dv s) volume 0 t :=
    (hcont_vb.mul hcont_dv).intervalIntegrable_of_Icc ht.1
  have hiden : ∀ s ∈ Set.Icc 0 t,
      mu * (u s x) ^ (-q) = (v s x) ^ beta * nonlocalDiff Ω J (v s) x - (v s x) ^ beta * dv s := by
    intro s hs
    have hs_in : s ∈ timeInterval (T_fin : WithTop ℝ) := hIcc hs
    have hv_pos := hsol.v_pos hs_in x
    have hcancel : (v s x) ^ beta * (mu * (u s x) ^ (-q) * (v s x) ^ (-beta)) =
        mu * (u s x) ^ (-q) := by
      calc (v s x) ^ beta * (mu * (u s x) ^ (-q) * (v s x) ^ (-beta))
          = mu * (u s x) ^ (-q) * ((v s x) ^ beta * (v s x) ^ (-beta)) := by ring
        _ = mu * (u s x) ^ (-q) * (v s x) ^ (beta + -beta) := by rw [← Real.rpow_add hv_pos]
        _ = mu * (u s x) ^ (-q) := by simp
    dsimp [dv]
    rw [hsol.derivWithin_v hs_in x, mul_sub, hcancel]
    ring
  have hint_eq : mu * (∫ s in (0 : ℝ)..t, (u s x) ^ (-q)) =
      (∫ s in (0 : ℝ)..t, (v s x) ^ beta * nonlocalDiff Ω J (v s) x) -
      (∫ s in (0 : ℝ)..t, (v s x) ^ beta * dv s) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hint_1 hint_2]
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le ht.1] at hs; exact hiden s hs
  have h1b : 0 < 1 + beta := by linarith [hp.beta_pos]
  have hftc : (∫ s in (0 : ℝ)..t, (v s x) ^ beta * dv s) =
      ((v t x) ^ (1 + beta) - (v 0 x) ^ (1 + beta)) / (1 + beta) := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp
    · let F : ℝ → ℝ := fun s ↦ (v s x) ^ (1 + beta) / (1 + beta)
      have hsub_eq : F t - F 0 = ((v t x) ^ (1 + beta) - (v 0 x) ^ (1 + beta)) / (1 + beta) := by
        dsimp [F]; ring
      rw [← hsub_eq]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := F) ht_pos.le ?_ ?_ hint_2
      · exact (hcont_v.rpow_const fun s hs ↦ Or.inl (hsol.v_pos (hIcc hs) x).ne').div_const _
      · intro s hs
        have hs_in : s ∈ timeInterval (T_fin : WithTop ℝ) := hIcc ⟨hs.1.le, hs.2.le⟩
        have hhd_oo : HasDerivWithinAt (fun r ↦ v r x) (dv s) (Set.Ioo 0 t) s := by
          have h1 := (hsol.hasDerivWithinAt_v hs_in x).mono
            (fun (r : ℝ) (hr : r ∈ Set.Ioo 0 t) ↦ hIcc ⟨hr.1.le, hr.2.le⟩)
          rwa [← hsol.derivWithin_v hs_in x] at h1
        have hpow := ((hhd_oo.hasDerivAt (isOpen_Ioo.mem_nhds hs)).rpow_const
          (Or.inl (hsol.v_pos hs_in x).ne') (p := 1 + beta)).div_const (1 + beta)
        convert hpow using 1
        have hsub1 : 1 + beta - 1 = beta := by ring
        rw [hsub1]; field_simp
  have hdiff_le : (∫ s in (0 : ℝ)..t, (v s x) ^ beta * nonlocalDiff Ω J (v s) x) ≤
      K ^ (1 + beta) * T_fin := by
    have hpt : ∀ s ∈ Set.Icc 0 t, (v s x) ^ beta * nonlocalDiff Ω J (v s) x ≤ K ^ (1 + beta) := by
      intro s hs
      have hs_in : s ∈ timeInterval (T_fin : WithTop ℝ) := hIcc hs
      have hs_ico : s ∈ Set.Ico 0 T_fin := by rwa [timeInterval_coe] at hs_in
      have hv_pos := hsol.v_pos hs_in x
      have hK_pos : 0 < K := zero_lt_one.trans_le hK
      have habs_d := abs_nonlocalDiff_le_of_bounds hΩ hJ hK
        (fun y ↦ ⟨(hsol.v_pos hs_in y).le, hv_bnd s hs_ico y⟩) x
      calc (v s x) ^ beta * nonlocalDiff Ω J (v s) x
          ≤ (v s x) ^ beta * K := mul_le_mul_of_nonneg_left
            ((le_abs_self _).trans habs_d) (Real.rpow_nonneg hv_pos.le _)
        _ ≤ K ^ beta * K := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hv_pos.le (hv_bnd s hs_ico x) hp.beta_pos.le) hK_pos.le
        _ = K ^ (1 + beta) := by rw [add_comm, Real.rpow_add_one hK_pos.ne']
    have hmono := intervalIntegral.integral_mono_on ht.1 hint_1 intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left ht.2.le
      (Real.rpow_nonneg (zero_le_one.trans hK) _))
  have hftc_ge : -((K ^ (1 + beta)) / (1 + beta)) ≤
      ∫ s in (0 : ℝ)..t, (v s x) ^ beta * dv s := by
    rw [hftc, ← neg_div]
    have hv0_pos : 0 < v 0 x := hsol.v_pos (zero_mem_timeInterval hsol.pos_time) x
    have hvt_nn : 0 ≤ (v t x) ^ (1 + beta) :=
      Real.rpow_nonneg (hsol.v_pos (hIcc ⟨ht.1, le_rfl⟩) x).le _
    have hv0_le : (v 0 x) ^ (1 + beta) ≤ K ^ (1 + beta) :=
      Real.rpow_le_rpow hv0_pos.le (hv_bnd 0 ⟨le_rfl, WithTop.coe_pos.mp hsol.pos_time⟩ x) h1b.le
    exact div_le_div_of_nonneg_right (by linarith) h1b.le
  have hmul_le : mu * (∫ s in (0 : ℝ)..t, (u s x) ^ (-q)) ≤
      K ^ (1 + beta) * (T_fin + 1 / (1 + beta)) := by
    have h1 : K ^ (1 + beta) * T_fin + K ^ (1 + beta) / (1 + beta) =
        K ^ (1 + beta) * (T_fin + 1 / (1 + beta)) := by ring
    linarith
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀' hp.mu_pos).mpr hmul_le

private lemma integral_rpow_sub_nonlocalDiff_bound {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} {T_fin : ℝ} {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀
      (T_fin : WithTop ℝ) u v)
    {M K : ℝ} (hM : 1 ≤ M) (hK : 1 ≤ K)
    (hMN : ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω, u t x ≤ M ∧ v t x ≤ K)
    (x : closure Ω) {t : ℝ} (ht : t ∈ Set.Ico 0 T_fin) :
    |∫ s in (0 : ℝ)..t, mu * (u s x) ^ (alpha - q) * nonlocalDiff Ω J (u s) x| ≤
      M ^ (1 + alpha) * K ^ (1 + beta) * (T_fin + 1 / (1 + beta)) := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  have hIcc : Set.Icc 0 t ⊆ timeInterval (T_fin : WithTop ℝ) := fun s hs ↦ by
    rw [timeInterval_coe]; exact ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hcont_u : ContinuousOn (fun s ↦ u s x) (Set.Icc 0 t) :=
    ((ContinuousMap.evalCLM ℝ x).continuous.comp_continuousOn hsol.continuousOn_u).mono hIcc
  have hint_rhs : IntervalIntegrable
      (fun s ↦ mu * (u s x) ^ (alpha - q) * nonlocalDiff Ω J (u s) x) volume 0 t :=
    ((continuousOn_const.mul (hcont_u.rpow_const fun s hs ↦
      Or.inl (hsol.u_pos (hIcc hs) x).ne')).mul
      (continuousOn_nonlocalDiff hΩ hJ (hsol.continuousOn_u.mono hIcc) x)).intervalIntegrable_of_Icc
      ht.1
  have hint_uq : IntervalIntegrable (fun s ↦ (u s x) ^ (-q)) volume 0 t :=
    (hcont_u.rpow_const fun s hs ↦ Or.inl (hsol.u_pos (hIcc hs) x).ne').intervalIntegrable_of_Icc
      ht.1
  have hpt : ∀ s ∈ Set.Icc 0 t,
      |mu * (u s x) ^ (alpha - q) * nonlocalDiff Ω J (u s) x| ≤
        (mu * M ^ (1 + alpha)) * (u s x) ^ (-q) := by
    intro s hs
    have hs_in : s ∈ timeInterval (T_fin : WithTop ℝ) := hIcc hs
    have hs_ico : s ∈ Set.Ico 0 T_fin := by rwa [timeInterval_coe] at hs_in
    have hu_pos := hsol.u_pos hs_in x
    rw [abs_mul, abs_mul, abs_of_pos hp.mu_pos, abs_of_pos (Real.rpow_pos_of_pos hu_pos _)]
    have hsplit : (u s x) ^ (alpha - q) = (u s x) ^ alpha * (u s x) ^ (-q) := by
      rw [← Real.rpow_add hu_pos, sub_eq_add_neg]
    have hdiff_abs := abs_nonlocalDiff_le_of_bounds hΩ hJ hM
      (fun y ↦ ⟨(hsol.u_pos hs_in y).le, (hMN s hs_ico y).1⟩) x
    calc mu * (u s x) ^ (alpha - q) * |nonlocalDiff Ω J (u s) x|
        = mu * ((u s x) ^ alpha * |nonlocalDiff Ω J (u s) x|) * (u s x) ^ (-q) := by
            rw [hsplit]; ring
      _ ≤ mu * (M ^ alpha * M) * (u s x) ^ (-q) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul (Real.rpow_le_rpow hu_pos.le (hMN s hs_ico x).1 hp.alpha_pos.le)
              hdiff_abs (abs_nonneg _) (Real.rpow_nonneg hM_pos.le _))
            hp.mu_pos.le) (Real.rpow_nonneg hu_pos.le _)
      _ = (mu * M ^ (1 + alpha)) * (u s x) ^ (-q) := by
          rw [add_comm, Real.rpow_add_one hM_pos.ne']
  have hmono := intervalIntegral.integral_mono_on ht.1 hint_rhs.abs (hint_uq.const_mul _) hpt
  rw [intervalIntegral.integral_const_mul] at hmono
  have hq_bd := integral_rpow_neg_q_bound hΩ hJ hp hsol hK (fun s hs y ↦ (hMN s hs y).2) x ht
  have h1 := (intervalIntegral.abs_integral_le_integral_abs ht.1).trans
    (hmono.trans (mul_le_mul_of_nonneg_left hq_bd
      (mul_nonneg hp.mu_pos.le (Real.rpow_nonneg hM_pos.le _))))
  have hcancel : mu * M ^ (1 + alpha) * (K ^ (1 + beta) / mu * (T_fin + 1 / (1 + beta))) =
      M ^ (1 + alpha) * K ^ (1 + beta) * (T_fin + 1 / (1 + beta)) := by
    field_simp [hp.mu_pos.ne']
  rwa [hcancel] at h1

private lemma key_primitive_estimate_finite {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} {T_fin : ℝ} {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀
      (T_fin : WithTop ℝ) u v) :
    ∃ D > 0, ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω,
      |mu * primitivePsi (q - alpha) (u t x) - lam * primitivePsi (p - beta) (v t x)| ≤ D := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  let M : ℝ := max 1 ‖u₀‖
  let K : ℝ := max 1 ‖v₀‖
  have hM : 1 ≤ M := le_max_left 1 _
  have hK : 1 ≤ K := le_max_left 1 _
  have hMN_raw := solution_le_const_bound hΩ hJ hp hsol
  dsimp only at hMN_raw
  have hMN : ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω, u t x ≤ M ∧ v t x ≤ K := fun t ht x ↦
    hMN_raw t (by rw [timeInterval_coe]; exact ht) x
  have hcd_all : ContDiffOn ℝ ∞ (fun s ↦ (u s, v s)) (timeInterval (T_fin : WithTop ℝ)) :=
    ((isClassicalSolution_iff Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀
      (T_fin : WithTop ℝ) u v).mp hsol).2.1
  let g₀ : C(closure Ω, ℝ) :=
    ⟨fun x : closure Ω ↦ |mu * primitivePsi (q - alpha) (u₀ x) -
        lam * primitivePsi (p - beta) (v₀ x)|, by
      refine Continuous.abs (Continuous.sub ?_ ?_)
      · exact continuous_const.mul
          ((continuousOn_primitivePsi (q - alpha)).comp_continuous (ContinuousMap.continuous u₀)
            hsol.u₀_pos)
      · exact continuous_const.mul
          ((continuousOn_primitivePsi (p - beta)).comp_continuous (ContinuousMap.continuous v₀)
            hsol.v₀_pos)⟩
  let D₂ : ℝ := ‖g₀‖ + 1
  let D₁ : ℝ := M ^ (1 + alpha) * K ^ (1 + beta) * (T_fin + 1 / (1 + beta)) +
    K ^ (1 + beta) * M ^ (1 + alpha) * (T_fin + 1 / (1 + alpha))
  refine ⟨D₁ + D₂, by
    have h1 : 0 < 1 + beta := by linarith [hp.beta_pos]
    have h2 : 0 < 1 + alpha := by linarith [hp.alpha_pos]
    have hT : 0 < T_fin := WithTop.coe_pos.mp hsol.pos_time
    positivity, fun t ht x ↦ ?_⟩
  have hIcc : Set.Icc 0 t ⊆ timeInterval (T_fin : WithTop ℝ) := fun s hs ↦ by
    rw [timeInterval_coe]; exact ⟨hs.1, hs.2.trans_lt ht.2⟩
  let evalX : C(closure Ω, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ x
  have hcd_u : ContDiffOn ℝ ∞ (fun s ↦ u s x) (timeInterval (T_fin : WithTop ℝ)) :=
    (evalX.contDiff.comp_contDiffOn (contDiff_fst.comp_contDiffOn hcd_all) :
      ContDiffOn ℝ ∞ (fun s ↦ evalX (u s)) (timeInterval (T_fin : WithTop ℝ)))
  have hcd_v : ContDiffOn ℝ ∞ (fun s ↦ v s x) (timeInterval (T_fin : WithTop ℝ)) :=
    (evalX.contDiff.comp_contDiffOn (contDiff_snd.comp_contDiffOn hcd_all) :
      ContDiffOn ℝ ∞ (fun s ↦ evalX (v s)) (timeInterval (T_fin : WithTop ℝ)))
  have hcont_u : ContinuousOn (fun s ↦ u s x) (Set.Icc 0 t) := hcd_u.continuousOn.mono hIcc
  have hcont_v : ContinuousOn (fun s ↦ v s x) (Set.Icc 0 t) := hcd_v.continuousOn.mono hIcc
  let du : ℝ → ℝ := fun s ↦ derivWithin (fun r ↦ u r x) (timeInterval (T_fin : WithTop ℝ)) s
  let dv : ℝ → ℝ := fun s ↦ derivWithin (fun r ↦ v r x) (timeInterval (T_fin : WithTop ℝ)) s
  let lhs_fn : ℝ → ℝ := fun s ↦ mu * (u s x) ^ (alpha - q) * du s -
    lam * (v s x) ^ (beta - p) * dv s
  have hint_rhs1 : IntervalIntegrable
      (fun s ↦ mu * (u s x) ^ (alpha - q) * nonlocalDiff Ω J (u s) x) volume 0 t :=
    ((continuousOn_const.mul (hcont_u.rpow_const fun s hs ↦
      Or.inl (hsol.u_pos (hIcc hs) x).ne')).mul
      (continuousOn_nonlocalDiff hΩ hJ (hsol.continuousOn_u.mono hIcc) x)).intervalIntegrable_of_Icc
      ht.1
  have hint_rhs2 : IntervalIntegrable
      (fun s ↦ lam * (v s x) ^ (beta - p) * nonlocalDiff Ω J (v s) x) volume 0 t :=
    ((continuousOn_const.mul (hcont_v.rpow_const fun s hs ↦
      Or.inl (hsol.v_pos (hIcc hs) x).ne')).mul
      (continuousOn_nonlocalDiff hΩ hJ (hsol.continuousOn_v.mono hIcc) x)).intervalIntegrable_of_Icc
      ht.1
  have hcancel_pde : ∀ s ∈ Set.Icc 0 t, lhs_fn s =
      mu * (u s x) ^ (alpha - q) * nonlocalDiff Ω J (u s) x -
      lam * (v s x) ^ (beta - p) * nonlocalDiff Ω J (v s) x := by
    intro s hs
    have hs_in : s ∈ timeInterval (T_fin : WithTop ℝ) := hIcc hs
    have hu_pos := hsol.u_pos hs_in x
    have hv_pos := hsol.v_pos hs_in x
    have hc1 : (u s x) ^ (alpha - q) * (lam * (v s x) ^ (-p) * (u s x) ^ (-alpha)) =
        lam * (u s x) ^ (-q) * (v s x) ^ (-p) := by
      calc (u s x) ^ (alpha - q) * (lam * (v s x) ^ (-p) * (u s x) ^ (-alpha))
          = lam * (v s x) ^ (-p) * ((u s x) ^ (alpha - q) * (u s x) ^ (-alpha)) := by ring
        _ = lam * (v s x) ^ (-p) * (u s x) ^ (alpha - q + -alpha) := by rw [← Real.rpow_add hu_pos]
        _ = lam * (u s x) ^ (-q) * (v s x) ^ (-p) := by
            rw [show alpha - q + -alpha = -q by ring]; ring
    have hc2 : (v s x) ^ (beta - p) * (mu * (u s x) ^ (-q) * (v s x) ^ (-beta)) =
        mu * (u s x) ^ (-q) * (v s x) ^ (-p) := by
      calc (v s x) ^ (beta - p) * (mu * (u s x) ^ (-q) * (v s x) ^ (-beta))
          = mu * (u s x) ^ (-q) * ((v s x) ^ (beta - p) * (v s x) ^ (-beta)) := by ring
        _ = mu * (u s x) ^ (-q) * (v s x) ^ (beta - p + -beta) := by rw [← Real.rpow_add hv_pos]
        _ = mu * (u s x) ^ (-q) * (v s x) ^ (-p) := by rw [show beta - p + -beta = -p by ring]
    dsimp [lhs_fn, du, dv]
    rw [hsol.derivWithin_u hs_in x, hsol.derivWithin_v hs_in x, mul_sub, mul_sub]
    linear_combination -mu * hc1 + lam * hc2
  have hint_lhs : IntervalIntegrable lhs_fn volume 0 t :=
    (hint_rhs1.sub hint_rhs2).congr fun s hs ↦ by
      rw [Set.uIoc_of_le ht.1] at hs; exact (hcancel_pde s ⟨hs.1.le, hs.2⟩).symm
  have hftc_lhs : (∫ s in (0 : ℝ)..t, lhs_fn s) =
      (mu * primitivePsi (q - alpha) (u t x) - lam * primitivePsi (p - beta) (v t x)) -
      (mu * primitivePsi (q - alpha) (u₀ x) - lam * primitivePsi (p - beta) (v₀ x)) := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [hsol.u_init, hsol.v_init]
    · let F : ℝ → ℝ := fun s ↦
        mu * primitivePsi (q - alpha) (u s x) - lam * primitivePsi (p - beta) (v s x)
      have hval : (∫ s in (0 : ℝ)..t, lhs_fn s) = F t - F 0 := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
          (f := F) ht_pos.le ?_ ?_ hint_lhs
        · refine (continuousOn_const.mul ?_).sub (continuousOn_const.mul ?_)
          · exact ((continuousOn_primitivePsi (q - alpha)).comp hcont_u
              (fun s hs ↦ hsol.u_pos (hIcc hs) x) :
              ContinuousOn (fun s ↦ primitivePsi (q - alpha) (u s x)) (Set.Icc 0 t))
          · exact ((continuousOn_primitivePsi (p - beta)).comp hcont_v
              (fun s hs ↦ hsol.v_pos (hIcc hs) x) :
              ContinuousOn (fun s ↦ primitivePsi (p - beta) (v s x)) (Set.Icc 0 t))
        · intro s hs
          have hs_in : s ∈ timeInterval (T_fin : WithTop ℝ) := hIcc ⟨hs.1.le, hs.2.le⟩
          have hhd_u_oo : HasDerivWithinAt (fun r ↦ u r x) (du s) (Set.Ioo 0 t) s := by
            have h1 := (hsol.hasDerivWithinAt_u hs_in x).mono
              (fun (r : ℝ) (hr : r ∈ Set.Ioo 0 t) ↦ hIcc ⟨hr.1.le, hr.2.le⟩)
            rwa [← hsol.derivWithin_u hs_in x] at h1
          have hhd_v_oo : HasDerivWithinAt (fun r ↦ v r x) (dv s) (Set.Ioo 0 t) s := by
            have h1 := (hsol.hasDerivWithinAt_v hs_in x).mono
              (fun (r : ℝ) (hr : r ∈ Set.Ioo 0 t) ↦ hIcc ⟨hr.1.le, hr.2.le⟩)
            rwa [← hsol.derivWithin_v hs_in x] at h1
          have h1 : HasDerivAt (fun r ↦ mu * primitivePsi (q - alpha) (u r x))
              (mu * ((u s x) ^ (-(q - alpha)) * du s)) s :=
            (HasDerivAt.comp (h₂ := primitivePsi (q - alpha)) s
              (hasDerivAt_primitivePsi (a := q - alpha) (hsol.u_pos hs_in x))
              (hhd_u_oo.hasDerivAt (isOpen_Ioo.mem_nhds hs))).const_mul mu
          have h2 : HasDerivAt (fun r ↦ lam * primitivePsi (p - beta) (v r x))
              (lam * ((v s x) ^ (-(p - beta)) * dv s)) s :=
            (HasDerivAt.comp (h₂ := primitivePsi (p - beta)) s
              (hasDerivAt_primitivePsi (a := p - beta) (hsol.v_pos hs_in x))
              (hhd_v_oo.hasDerivAt (isOpen_Ioo.mem_nhds hs))).const_mul lam
          convert h1.sub h2 using 1
          dsimp [lhs_fn]
          rw [show -(q - alpha) = alpha - q by ring, show -(p - beta) = beta - p by ring]; ring
      dsimp [F] at hval
      rwa [hsol.u_init, hsol.v_init] at hval
  have hbound1 := integral_rpow_sub_nonlocalDiff_bound hΩ hJ hp hsol hM hK hMN x ht
  have hbound2 := integral_rpow_sub_nonlocalDiff_bound hΩ hJ (isPosParams_swap hp)
    (isClassicalSolution_swap hsol) hK hM (fun s hs y ↦ ⟨(hMN s hs y).2, (hMN s hs y).1⟩) x ht
  have hint_congr : (∫ s in (0 : ℝ)..t, lhs_fn s) =
      (∫ s in (0 : ℝ)..t, mu * (u s x) ^ (alpha - q) * nonlocalDiff Ω J (u s) x) -
      (∫ s in (0 : ℝ)..t, lam * (v s x) ^ (beta - p) * nonlocalDiff Ω J (v s) x) := by
    rw [← intervalIntegral.integral_sub hint_rhs1 hint_rhs2]
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le ht.1] at hs; exact hcancel_pde s hs
  have hD₁_bound : |∫ s in (0 : ℝ)..t, lhs_fn s| ≤ D₁ := by
    rw [hint_congr]
    exact (abs_sub _ _).trans (add_le_add hbound1 hbound2)
  have hD₂_bound : |mu * primitivePsi (q - alpha) (u₀ x) -
      lam * primitivePsi (p - beta) (v₀ x)| ≤ D₂ := by
    have h1 : g₀ x ≤ ‖g₀‖ := (le_abs_self _).trans (g₀.norm_coe_le_norm x)
    dsimp [g₀, D₂] at h1 ⊢; linarith
  have htri : |mu * primitivePsi (q - alpha) (u t x) - lam * primitivePsi (p - beta) (v t x)| ≤
      |∫ s in (0 : ℝ)..t, lhs_fn s| +
      |mu * primitivePsi (q - alpha) (u₀ x) - lam * primitivePsi (p - beta) (v₀ x)| := by
    rw [hftc_lhs]
    have h1 := abs_add_le
      ((mu * primitivePsi (q - alpha) (u t x) - lam * primitivePsi (p - beta) (v t x)) -
       (mu * primitivePsi (q - alpha) (u₀ x) - lam * primitivePsi (p - beta) (v₀ x)))
      (mu * primitivePsi (q - alpha) (u₀ x) - lam * primitivePsi (p - beta) (v₀ x))
    simpa [sub_add_cancel] using h1
  linarith

private lemma global_solution_pos_lower_bound {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀ ⊤ u v) :
    ∃ c > 0, ∀ t ∈ timeInterval ⊤, ∀ x : closure Ω, c ≤ u t x := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  let M : ℝ := max 1 ‖u₀‖
  let K : ℝ := max 1 ‖v₀‖
  have hM : 1 ≤ M := le_max_left 1 _
  have hK : 1 ≤ K := le_max_left 1 _
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  have hK_pos : 0 < K := zero_lt_one.trans_le hK
  have hMN_raw := solution_le_const_bound hΩ hJ hp hsol
  dsimp only at hMN_raw
  let base : ℝ := lam * K ^ (-p) / (2 * M)
  have hbase_pos : 0 < base :=
    div_pos (mul_pos hp.lam_pos (Real.rpow_pos_of_pos hK_pos _)) (mul_pos two_pos hM_pos)
  let c_u : ℝ := base ^ (1 / alpha)
  have hc_pos : 0 < c_u := Real.rpow_pos_of_pos hbase_pos _
  refine ⟨c_u, hc_pos, fun t₀ ht₀ x ↦ ?_⟩
  by_contra hlt_u
  push Not at hlt_u
  have hderiv_le : ∀ s ∈ timeInterval ⊤, u s x ≤ c_u →
      derivWithin (fun r ↦ u r x) (timeInterval ⊤) s ≤ -M := by
    intro s hs hus_le
    have hu_pos : 0 < u s x := hsol.u_pos hs x
    have hv_pos : 0 < v s x := hsol.v_pos hs x
    have hdiff_le : nonlocalDiff Ω J (u s) x ≤ M :=
      (le_abs_self _).trans (abs_nonlocalDiff_le_of_bounds hΩ hJ hM
        (fun y ↦ ⟨(hsol.u_pos hs y).le, (hMN_raw s hs y).1⟩) x)
    have hv_rpow : K ^ (-p) ≤ (v s x) ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos hv_pos (hMN_raw s hs x).2 (neg_nonpos.mpr hp.p_pos.le)
    have hc_pow : c_u ^ (-alpha) = 2 * M / (lam * K ^ (-p)) := by
      dsimp [c_u]
      rw [← Real.rpow_mul hbase_pos.le]
      have hexp : 1 / alpha * (-alpha) = -1 := by field_simp [hp.alpha_pos.ne']
      rw [hexp, Real.rpow_neg_one, inv_div]
    have hu_rpow : 2 * M / (lam * K ^ (-p)) ≤ (u s x) ^ (-alpha) := by
      rw [← hc_pow]
      exact Real.rpow_le_rpow_of_nonpos hu_pos hus_le (neg_nonpos.mpr hp.alpha_pos.le)
    have hprod_ge : 2 * M ≤ lam * (v s x) ^ (-p) * (u s x) ^ (-alpha) := by
      have h1 : lam * K ^ (-p) * (2 * M / (lam * K ^ (-p))) = 2 * M :=
        mul_div_cancel₀ _ (mul_pos hp.lam_pos (Real.rpow_pos_of_pos hK_pos _)).ne'
      have h2 := mul_le_mul
        (mul_le_mul_of_nonneg_left hv_rpow hp.lam_pos.le)
        hu_rpow
        (div_nonneg (mul_nonneg two_pos.le hM_pos.le)
          (mul_nonneg hp.lam_pos.le (Real.rpow_nonneg hK_pos.le _)))
        (mul_nonneg hp.lam_pos.le (Real.rpow_nonneg hv_pos.le _))
      linarith
    rw [hsol.derivWithin_u hs x]
    linarith
  let s₁ : ℝ := t₀ + c_u + 1
  have ht₀_ge : 0 ≤ t₀ := (mem_timeInterval_iff.mp ht₀).1
  have ht₀_lt_s₁ : t₀ < s₁ := by dsimp [s₁]; linarith
  have hIcc_sub : Set.Icc t₀ s₁ ⊆ timeInterval ⊤ := fun s hs ↦
    mem_timeInterval_iff.mpr ⟨ht₀_ge.trans hs.1, WithTop.coe_lt_top s⟩
  let evalX : C(closure Ω, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ x
  have hcd_all : ContDiffOn ℝ ∞ (fun s ↦ (u s, v s)) (timeInterval ⊤) :=
    ((isClassicalSolution_iff Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀ ⊤ u v).mp hsol).2.1
  have hcd_u : ContDiffOn ℝ ∞ (fun s ↦ u s x) (timeInterval ⊤) :=
    (evalX.contDiff.comp_contDiffOn (contDiff_fst.comp_contDiffOn hcd_all) :
      ContDiffOn ℝ ∞ (fun s ↦ evalX (u s)) (timeInterval ⊤))
  have hcont_u : ContinuousOn (fun s ↦ u s x) (Set.Icc t₀ s₁) :=
    hcd_u.continuousOn.mono hIcc_sub
  have hstay_below : ∀ s ∈ Set.Icc t₀ s₁, u s x < c_u := by
    by_contra hbad
    push Not at hbad
    let Z : Set ℝ := {s ∈ Set.Icc t₀ s₁ | c_u ≤ u s x}
    have hZ_eq : Z = Set.Icc t₀ s₁ ∩ (fun s ↦ u s x) ⁻¹' Set.Ici c_u := by
      ext s; simp [Z]
    have hZ_comp : IsCompact Z := by
      rw [hZ_eq]
      exact isCompact_Icc.of_isClosed_subset
        (hcont_u.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) Set.inter_subset_left
    have hZ_ne : Z.Nonempty := by
      obtain ⟨s, hs, hge⟩ := hbad
      exact ⟨s, hs, hge⟩
    let s_star : ℝ := sInf Z
    have hs_star_mem : s_star ∈ Z := hZ_comp.sInf_mem hZ_ne
    have ht₀_lt_star : t₀ < s_star := by
      refine lt_of_le_of_ne hs_star_mem.1.1 fun h_eq ↦ ?_
      linarith [h_eq ▸ hs_star_mem.2]
    have hbefore_star : ∀ s ∈ Set.Ico t₀ s_star, u s x < c_u := by
      intro s hs
      by_contra hge
      push Not at hge
      have hs_Z : s ∈ Z := ⟨⟨hs.1, hs.2.le.trans hs_star_mem.1.2⟩, hge⟩
      exact not_lt_of_ge (csInf_le hZ_comp.bddBelow hs_Z) hs.2
    have hstar_in : s_star ∈ timeInterval ⊤ := hIcc_sub hs_star_mem.1
    have hs_star_pos : 0 < s_star := ht₀_ge.trans_lt ht₀_lt_star
    have hcont_at : ContinuousAt (fun r ↦ u r x) s_star :=
      hcd_u.continuousOn.continuousAt (by rw [timeInterval_top]; exact Ici_mem_nhds hs_star_pos)
    have hle_star : u s_star x ≤ c_u := by
      have hlim : Tendsto (fun r ↦ u r x) (nhdsWithin s_star (Set.Iio s_star))
          (nhds (u s_star x)) :=
        hcont_at.tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT ht₀_lt_star] with r hr
      exact (hbefore_star r ⟨hr.1.le, hr.2⟩).le
    have hu_eq : u s_star x = c_u := le_antisymm hle_star hs_star_mem.2
    have hdu_neg : derivWithin (fun r ↦ u r x) (timeInterval ⊤) s_star < 0 :=
      (hderiv_le s_star hstar_in hle_star).trans_lt (by linarith)
    have hhd_at : HasDerivAt (fun r ↦ u r x)
        (derivWithin (fun r ↦ u r x) (timeInterval ⊤) s_star) s_star := by
      have h1 := hsol.hasDerivWithinAt_u hstar_in x
      rw [← hsol.derivWithin_u hstar_in x] at h1
      exact h1.hasDerivAt (by rw [timeInterval_top]; exact Ici_mem_nhds hs_star_pos)
    have hsl : Tendsto (slope (fun r ↦ u r x) s_star) (nhdsWithin s_star (Set.Iio s_star))
        (nhds (derivWithin (fun r ↦ u r x) (timeInterval ⊤) s_star)) :=
      (hasDerivAt_iff_tendsto_slope.mp hhd_at).mono_left
        (nhdsWithin_mono s_star fun _ hr ↦ ne_of_lt hr)
    have hslope_nn : ∀ᶠ r in nhdsWithin s_star (Set.Iio s_star),
        0 ≤ slope (fun s ↦ u s x) s_star r := by
      filter_upwards [Ioo_mem_nhdsLT ht₀_lt_star] with r hr
      rw [slope_def_field, hu_eq]
      exact div_nonneg_of_nonpos
        (sub_nonpos.mpr (hbefore_star r ⟨hr.1.le, hr.2⟩).le) (sub_nonpos.mpr hr.2.le)
    have hdu_nn : 0 ≤ derivWithin (fun r ↦ u r x) (timeInterval ⊤) s_star :=
      ge_of_tendsto hsl hslope_nn
    linarith
  let du : ℝ → ℝ := fun s ↦ derivWithin (fun r ↦ u r x) (timeInterval ⊤) s
  have hcont_du : ContinuousOn du (Set.Icc t₀ s₁) :=
    continuousOn_derivWithin_of_contDiffOn hsol.pos_time hcd_u hIcc_sub
  have hint_du : IntervalIntegrable du volume t₀ s₁ :=
    hcont_du.intervalIntegrable_of_Icc ht₀_lt_s₁.le
  have hftc : (∫ s in t₀..s₁, du s) = u s₁ x - u t₀ x := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₀_lt_s₁.le hcont_u ?_ hint_du
    intro s hs
    have hs_in : s ∈ timeInterval ⊤ := hIcc_sub ⟨hs.1.le, hs.2.le⟩
    have hs_pos : 0 < s := ht₀_ge.trans_lt hs.1
    have h1 := hsol.hasDerivWithinAt_u hs_in x
    rw [← hsol.derivWithin_u hs_in x] at h1
    exact h1.hasDerivAt (by rw [timeInterval_top]; exact Ici_mem_nhds hs_pos)
  have hpt_le : ∀ s ∈ Set.Icc t₀ s₁, du s ≤ -M := fun s hs ↦
    hderiv_le s (hIcc_sub hs) (hstay_below s hs).le
  have hint_le : (∫ s in t₀..s₁, du s) ≤ -M * (s₁ - t₀) := by
    have hmono := intervalIntegral.integral_mono_on ht₀_lt_s₁.le hint_du
      intervalIntegrable_const hpt_le
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hmono
  have hu_s₁_neg : u s₁ x < 0 := by
    have h1 : u s₁ x ≤ u t₀ x - M * (c_u + 1) := by
      have hs₁_sub : s₁ - t₀ = c_u + 1 := by dsimp [s₁]; ring
      linarith
    have h2 : c_u + 1 ≤ M * (c_u + 1) := by nlinarith
    linarith
  exact not_lt_of_gt (hsol.u_pos (hIcc_sub ⟨ht₀_lt_s₁.le, le_rfl⟩) x) hu_s₁_neg

end Helpers

/-- Key conservation-type primitive estimate (Proposition 4.1, `prop.des.clave`):
for any classical solution $(u, v)$ on $[0, T)$ with $T \in (0, +\infty]$,
there exists $D > 0$ such that
$|\mu \Psi_{q-\alpha}(u(x, t)) - \lambda \Psi_{p-\beta}(v(x, t))| \le D$
for every $(x, t) \in \overline{\Omega} \times [0, T)$. -/
theorem key_primitive_estimate {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} {T : WithTop ℝ} {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀ T u v) :
    ∃ D > 0, ∀ t ∈ timeInterval T, ∀ x : closure Ω,
      |mu * primitivePsi (q - alpha) (u t x) - lam * primitivePsi (p - beta) (v t x)| ≤ D := by
  cases T with
  | coe T_fin =>
    obtain ⟨D, hD, hest⟩ := key_primitive_estimate_finite hΩ hJ hp hsol
    refine ⟨D, hD, fun t ht x ↦ hest t (by rwa [timeInterval_coe] at ht) x⟩
  | top =>
    let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
    let M : ℝ := max 1 ‖u₀‖
    let K : ℝ := max 1 ‖v₀‖
    have hMN_raw := solution_le_const_bound hΩ hJ hp hsol
    dsimp only at hMN_raw
    obtain ⟨c_u, hc_u, hu_lb⟩ := global_solution_pos_lower_bound hΩ hJ hp hsol
    obtain ⟨c_v, hc_v, hv_lb⟩ := global_solution_pos_lower_bound hΩ hJ (isPosParams_swap hp)
      (isClassicalSolution_swap hsol)
    obtain ⟨B_u, hB_u⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((continuousOn_primitivePsi (q - alpha)).mono
        (fun _ hy ↦ hc_u.trans_le hy.1 : Set.Icc c_u M ⊆ Set.Ioi 0))
    obtain ⟨B_v, hB_v⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((continuousOn_primitivePsi (p - beta)).mono
        (fun _ hy ↦ hc_v.trans_le hy.1 : Set.Icc c_v K ⊆ Set.Ioi 0))
    refine ⟨mu * max B_u 0 + lam * max B_v 0 + 1, by
      have := hp.mu_pos; have := hp.lam_pos; positivity, fun t ht x ↦ ?_⟩
    have hu_bnd : |primitivePsi (q - alpha) (u t x)| ≤ max B_u 0 :=
      (hB_u (u t x) ⟨hu_lb t ht x, (hMN_raw t ht x).1⟩).trans (le_max_left _ _)
    have hv_bnd : |primitivePsi (p - beta) (v t x)| ≤ max B_v 0 :=
      (hB_v (v t x) ⟨hv_lb t ht x, (hMN_raw t ht x).2⟩).trans (le_max_left _ _)
    have h1 := abs_sub (mu * primitivePsi (q - alpha) (u t x))
      (lam * primitivePsi (p - beta) (v t x))
    rw [abs_mul, abs_mul, abs_of_pos hp.mu_pos, abs_of_pos hp.lam_pos] at h1
    have h2 : mu * |primitivePsi (q - alpha) (u t x)| +
        lam * |primitivePsi (p - beta) (v t x)| ≤
        mu * max B_u 0 + lam * max B_v 0 :=
      add_le_add (mul_le_mul_of_nonneg_left hu_bnd hp.mu_pos.le)
        (mul_le_mul_of_nonneg_left hv_bnd hp.lam_pos.le)
    linarith

/-- Boundedness of the primitive $\Psi_a(g)$ on $(0, M]$ when $a < 1$ (Remark 4.2,
`proposicion vacia`). -/
theorem primitivePsi_bounded_of_lt_one {a M : ℝ} (ha : a < 1) (_hM : 0 < M) :
    ∀ g ∈ Set.Ioc 0 M,
      0 ≤ primitivePsi a g ∧ primitivePsi a g ≤ M ^ (1 - a) / (1 - a) := by
  intro g hg
  have hpos : 0 < 1 - a := sub_pos.mpr ha
  rw [primitivePsi_of_ne_one ha.ne]
  exact ⟨div_nonneg (Real.rpow_nonneg hg.1.le _) hpos.le,
    div_le_div_of_nonneg_right (Real.rpow_le_rpow hg.1.le hg.2 hpos.le) hpos.le⟩

/-! ### Section 4.1 (cont.): Dichotomy for $\max\{p-\beta, q-\alpha\} \ge 1$ (Lemma 4.3,
Corollaries 4.4–4.6) -/

section QuenchingHelpers

/-- Joint finite-time quenching of a positive pair $(u, v)$ implies that at least one
component quenches at $T_{\mathrm{fin}}$. -/
theorem quenchesComponent_or_of_quenches {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {T_fin : ℝ} {u v : ℝ → C(closure Ω, ℝ)}
    (hq : Quenches T_fin u v)
    (hpos : ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω, 0 < u t x ∧ 0 < v t x)
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω) :
    QuenchesComponent T_fin u ∨ QuenchesComponent T_fin v := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hnu, hnv⟩ := hnot
  have hqu := (quenches_iff T_fin u v).mp hq
  have hIco : Set.Ico 0 T_fin ∈ nhdsWithin T_fin (Set.Iio T_fin) := Ico_mem_nhdsLT hqu.1
  have hnn_u : ∀ᶠ t in nhdsWithin T_fin (Set.Iio T_fin), 0 ≤ spatialMin (u t) := by
    filter_upwards [hIco] with t ht
    exact (spatialMin_pos_of_pos hΩ_ne hΩ_bdd (u t) fun x ↦ (hpos t ht x).1).le
  have hnn_v : ∀ᶠ t in nhdsWithin T_fin (Set.Iio T_fin), 0 ≤ spatialMin (v t) := by
    filter_upwards [hIco] with t ht
    exact (spatialMin_pos_of_pos hΩ_ne hΩ_bdd (v t) fun x ↦ (hpos t ht x).2).le
  simp only [quenchesComponent_iff, hqu.1, hnn_u, hnn_v, true_and, not_forall,
    Filter.not_frequently, not_lt] at hnu hnv
  obtain ⟨ε₁, hε₁, hev₁⟩ := hnu
  obtain ⟨ε₂, hε₂, hev₂⟩ := hnv
  obtain ⟨t, ht_ge, ht_lt⟩ := ((hev₁.and hev₂).and_frequently
    (hqu.2.2 (min ε₁ ε₂) (lt_min hε₁ hε₂))).exists
  have h1 : min ε₁ ε₂ ≤ min (spatialMin (u t)) (spatialMin (v t)) :=
    le_min ((min_le_left _ _).trans ht_ge.1) ((min_le_right _ _).trans ht_ge.2)
  linarith

private lemma quenchesComponent_of_quenches_of_lower_bound {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {T_fin : ℝ} {u v : ℝ → C(closure Ω, ℝ)}
    (hq : Quenches T_fin u v) (hΩ_ne : Ω.Nonempty)
    {δ : ℝ} (hδ : 0 < δ) (hv_ge : ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω, δ ≤ v t x) :
    QuenchesComponent T_fin u := by
  have hqu := (quenches_iff T_fin u v).mp hq
  have hIco : Set.Ico 0 T_fin ∈ nhdsWithin T_fin (Set.Iio T_fin) := Ico_mem_nhdsLT hqu.1
  rw [quenchesComponent_iff]
  refine ⟨hqu.1, ?_, fun ε hε ↦ ?_⟩
  · filter_upwards [hqu.2.1] with t ht
    exact (le_min_iff.mp ht).1
  · refine ((hqu.2.2 (min ε δ) (lt_min hε hδ)).and_eventually hIco).mono fun t ⟨ht_lt, ht_ico⟩ ↦ ?_
    have hv_min : δ ≤ spatialMin (v t) := le_spatialMin hΩ_ne (v t) (hv_ge t ht_ico)
    rcases min_lt_iff.mp ht_lt with hlt1 | hlt2
    · exact hlt1.trans_le (min_le_left _ _)
    · linarith [min_le_right ε δ]

private lemma not_quenchesComponent_of_lower_bound {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {T_fin : ℝ} {w : ℝ → C(closure Ω, ℝ)}
    (hT : 0 < T_fin) (hΩ_ne : Ω.Nonempty)
    {δ : ℝ} (hδ : 0 < δ) (hw_ge : ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω, δ ≤ w t x) :
    ¬ QuenchesComponent T_fin w := by
  intro hw
  have hwu := (quenchesComponent_iff T_fin w).mp hw
  have hIco : Set.Ico 0 T_fin ∈ nhdsWithin T_fin (Set.Iio T_fin) := Ico_mem_nhdsLT hT
  obtain ⟨t, ht_lt, ht_ico⟩ := ((hwu.2.2 δ hδ).and_eventually hIco).exists
  have hw_min : δ ≤ spatialMin (w t) := le_spatialMin hΩ_ne (w t) (hw_ge t ht_ico)
  linarith

private lemma exists_lower_bound_of_antitone_not_quenchesComponent {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {T_fin : ℝ} {w : ℝ → C(closure Ω, ℝ)}
    (hT : 0 < T_fin) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hw_pos : ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω, 0 < w t x)
    (hw_anti : ∀ x : closure Ω, AntitoneOn (fun t ↦ w t x) (Set.Ico 0 T_fin))
    (hnq : ¬ QuenchesComponent T_fin w) :
    ∃ c > 0, ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω, c ≤ w t x := by
  have hIco : Set.Ico 0 T_fin ∈ nhdsWithin T_fin (Set.Iio T_fin) := Ico_mem_nhdsLT hT
  have hnn : ∀ᶠ t in nhdsWithin T_fin (Set.Iio T_fin), 0 ≤ spatialMin (w t) := by
    filter_upwards [hIco] with t ht
    exact (spatialMin_pos_of_pos hΩ_ne hΩ_bdd (w t) (hw_pos t ht)).le
  simp only [quenchesComponent_iff, hT, hnn, true_and, not_forall, Filter.not_frequently,
    not_lt] at hnq
  obtain ⟨c, hc, hev⟩ := hnq
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let t₁ : ℝ := max 0 (T_fin - r / 2)
  have ht₁_ico : t₁ ∈ Set.Ico 0 T_fin := ⟨le_max_left _ _, max_lt hT (by linarith)⟩
  refine ⟨c, hc, fun t ht x ↦ ?_⟩
  have hball : ∀ s ∈ Set.Ico 0 T_fin, t₁ ≤ s → s ∈ Metric.ball T_fin r ∩ Set.Iio T_fin := by
    intro s hs hle
    refine ⟨?_, hs.2⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2), neg_sub]
    have : T_fin - r / 2 ≤ t₁ := le_max_right _ _
    linarith
  rcases le_total t t₁ with hle | hge
  · exact (hr_sub (hball t₁ ht₁_ico le_rfl)).trans
      ((spatialMin_le hΩ_bdd (w t₁) x).trans (hw_anti x ht ht₁_ico hle))
  · exact (hr_sub (hball t ht hge)).trans (spatialMin_le hΩ_bdd (w t) x)

private lemma not_mem_quenchingSetU_of_lower_bound {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {T_fin : ℝ} {w : ℝ → C(closure Ω, ℝ)}
    {δ : ℝ} (hδ : 0 < δ) (hw_ge : ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω, δ ≤ w t x)
    (x : closure Ω) : x ∉ quenchingSetU Ω T_fin w := by
  rw [mem_quenchingSetU_iff]
  rintro ⟨t, xs, ht_mem, _, _, hlim⟩
  have hge : δ ≤ 0 :=
    ge_of_tendsto hlim (Eventually.of_forall fun n ↦ hw_ge (t n) (ht_mem n) (xs n))
  linarith

private lemma lt_of_primitivePsi_bound {a b mu lam D ε : ℝ}
    (hb : 1 ≤ b) (hmu : 0 < mu) (hlam : 0 < lam) (hε : 0 < ε) :
    ∃ η > 0, ∀ u_val v_val : ℝ, 0 < u_val → 0 < v_val →
      |mu * primitivePsi a u_val - lam * primitivePsi b v_val| ≤ D →
      v_val < η → u_val < ε := by
  let B : ℝ := (D + mu * |primitivePsi a ε|) / lam
  obtain ⟨η, hη, hη_spec⟩ := exists_primitivePsi_lt_of_ge_one hb (-B)
  refine ⟨η, hη, fun u_val v_val hu_pos hv_pos hest hv_lt ↦ ?_⟩
  have hpsi_v : primitivePsi b v_val < -B := hη_spec _ ⟨hv_pos, hv_lt⟩
  have he := (abs_le.mp hest).2
  have hpsi_u_lt : primitivePsi a u_val < primitivePsi a ε := by
    have h1 : lam * primitivePsi b v_val < -lam * B := by
      have := mul_lt_mul_of_pos_left hpsi_v hlam; linarith
    have hlamB : lam * B = D + mu * |primitivePsi a ε| := mul_div_cancel₀ _ hlam.ne'
    have h2 : mu * primitivePsi a u_val < mu * primitivePsi a ε := by
      have h3 := neg_abs_le (primitivePsi a ε)
      have h4 : 0 ≤ mu * (primitivePsi a ε + |primitivePsi a ε|) :=
        mul_nonneg hmu.le (by linarith)
      linarith
    exact lt_of_mul_lt_mul_left h2 hmu.le
  by_contra hge
  push Not at hge
  rcases eq_or_lt_of_le hge with heq | hgt
  · rw [heq] at hpsi_u_lt; exact lt_irrefl _ hpsi_u_lt
  · exact not_lt_of_gt hpsi_u_lt (strictMonoOn_primitivePsi a hε hu_pos hgt)

private lemma lower_bound_of_primitivePsi_bound_lt_one {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {T_fin : ℝ} {u v : ℝ → C(closure Ω, ℝ)}
    {a b mu lam D M : ℝ} (hb : 1 ≤ b) (ha : a < 1) (hmu : 0 < mu) (hlam : 0 < lam)
    (hM_pos : 0 < M)
    (hu_pos : ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω, 0 < u t x)
    (hv_pos : ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω, 0 < v t x)
    (hu_le : ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω, u t x ≤ M)
    (hest : ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω,
      |mu * primitivePsi a (u t x) - lam * primitivePsi b (v t x)| ≤ D) :
    ∃ δ > 0, ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω, δ ≤ v t x := by
  let Cu : ℝ := M ^ (1 - a) / (1 - a)
  obtain ⟨δ, hδ, hδ_spec⟩ := exists_lower_bound_of_primitivePsi_ge hb ((D + mu * Cu) / lam)
  refine ⟨δ, hδ, fun t ht x ↦ hδ_spec (v t x) (hv_pos t ht x) ?_⟩
  have hu_bnd := primitivePsi_bounded_of_lt_one ha hM_pos (u t x) ⟨hu_pos t ht x, hu_le t ht x⟩
  have he := (abs_le.mp (hest t ht x)).2
  have hcu_nn : 0 ≤ mu * Cu :=
    mul_nonneg hmu.le (div_nonneg (Real.rpow_nonneg hM_pos.le _) (sub_pos.mpr ha).le)
  have hmu_nn : 0 ≤ mu * primitivePsi a (u t x) := mul_nonneg hmu.le hu_bnd.1
  calc -((D + mu * Cu) / lam)
      = (-D - mu * Cu) / lam := by ring
    _ ≤ (mu * primitivePsi a (u t x) - D) / lam :=
        div_le_div_of_nonneg_right (by linarith) hlam.le
    _ ≤ primitivePsi b (v t x) :=
        (div_le_iff₀' hlam).mpr (by linarith [he])

private lemma quenchesComponent_of_ge_one_pair {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsNonlocalDomain Ω)
    {T_fin : ℝ} {u v : ℝ → C(closure Ω, ℝ)} {a b mu lam D : ℝ}
    (hb : 1 ≤ b) (hmu : 0 < mu) (hlam : 0 < lam) (hq : Quenches T_fin u v)
    (hu_pos : ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω, 0 < u t x)
    (hv_pos : ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω, 0 < v t x)
    (hest : ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω,
      |mu * primitivePsi a (u t x) - lam * primitivePsi b (v t x)| ≤ D) :
    QuenchesComponent T_fin u := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  have hqu := (quenches_iff T_fin u v).mp hq
  have hIco : Set.Ico 0 T_fin ∈ nhdsWithin T_fin (Set.Iio T_fin) := Ico_mem_nhdsLT hqu.1
  rw [quenchesComponent_iff]
  refine ⟨hqu.1, by filter_upwards [hqu.2.1] with t ht; exact (le_min_iff.mp ht).1, fun ε hε ↦ ?_⟩
  obtain ⟨η, hη, hη_spec⟩ := lt_of_primitivePsi_bound hb hmu hlam hε
  refine ((hqu.2.2 (min ε η) (lt_min hε hη)).and_eventually hIco).mono fun t ⟨ht_lt, ht_ico⟩ ↦ ?_
  rcases min_lt_iff.mp ht_lt with hu_lt | hv_lt
  · exact hu_lt.trans_le (min_le_left ε η)
  · obtain ⟨x, hx⟩ := exists_spatialMin_eq hΩ.nonempty hΩ.isBounded (v t)
    exact (spatialMin_le hΩ.isBounded (u t) x).trans_lt (hη_spec _ _
      (hu_pos t ht_ico x) (hv_pos t ht_ico x) (hest t ht_ico x)
      ((hx ▸ hv_lt).trans_le (min_le_right ε η)))

private lemma quenchingSetU_subset_of_ge_one {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {T_fin : ℝ} {u v : ℝ → C(closure Ω, ℝ)}
    {a b mu lam D : ℝ} (ha : 1 ≤ a) (hmu : 0 < mu) (hlam : 0 < lam)
    (hu_pos : ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω, 0 < u t x)
    (hv_pos : ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω, 0 < v t x)
    (hest : ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω,
      |mu * primitivePsi a (u t x) - lam * primitivePsi b (v t x)| ≤ D) :
    quenchingSetU Ω T_fin u ⊆ quenchingSetU Ω T_fin v := by
  intro x hx
  rw [mem_quenchingSetU_iff] at hx ⊢
  rcases hx with ⟨t, xs, ht_mem, ht_lim, hxs_lim, hu_lim⟩
  refine ⟨t, xs, ht_mem, ht_lim, hxs_lim, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨η, hη, hη_spec⟩ := lt_of_primitivePsi_bound ha hlam hmu hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hu_lim η hη
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hup := hu_pos (t n) (ht_mem n) (xs n)
  have hvp := hv_pos (t n) (ht_mem n) (xs n)
  have hest' : |lam * primitivePsi b (v (t n) (xs n)) - mu * primitivePsi a (u (t n) (xs n))| ≤ D :=
    by rw [abs_sub_comm]; exact hest (t n) (ht_mem n) (xs n)
  have hv_lt := hη_spec _ _ hvp hup hest'
    (by simpa [Real.dist_eq, abs_of_pos hup] using hN₀ n hn)
  simpa [Real.dist_eq, abs_of_pos hvp] using hv_lt

private lemma asympEquivSeq_rpow_of_primitivePsi_bound {lam mu a b D : ℝ}
    {u_seq v_seq : ℕ → ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (ha : 1 < a) (hb : 1 < b)
    (hu_pos : ∀ n, 0 < u_seq n) (hu_lim : Tendsto u_seq atTop (nhds 0))
    (hest : ∀ n, |mu * primitivePsi a (u_seq n) - lam * primitivePsi b (v_seq n)| ≤ D) :
    AsympEquivSeq (fun n ↦ (u_seq n) ^ (1 - a)) (fun n ↦ (v_seq n) ^ (1 - b)) := by
  let ru : ℝ := a - 1
  let rv : ℝ := b - 1
  have hru : 0 < ru := sub_pos.mpr ha
  have hrv : 0 < rv := sub_pos.mpr hb
  have heu : 1 - a = -ru := by dsimp [ru]; ring
  have hev : 1 - b = -rv := by dsimp [rv]; ring
  have hpsi_u : ∀ n, primitivePsi a (u_seq n) = -((u_seq n) ^ (-ru) / ru) := fun n ↦ by
    rw [primitivePsi_of_ne_one (ne_of_gt ha), heu, div_neg]
  have hpsi_v : ∀ n, primitivePsi b (v_seq n) = -((v_seq n) ^ (-rv) / rv) := fun n ↦ by
    rw [primitivePsi_of_ne_one (ne_of_gt hb), hev, div_neg]
  have hlim_u : Tendsto (fun n ↦ (u_seq n) ^ (-ru)) atTop atTop := by
    have hinv : Tendsto (fun n ↦ (u_seq n)⁻¹) atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hu_lim, Eventually.of_forall hu_pos⟩)
    refine ((tendsto_rpow_atTop hru).comp hinv).congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    rw [Real.inv_rpow (hu_pos n).le, ← Real.rpow_neg (hu_pos n).le]
  obtain ⟨N₀, hN₀⟩ :=
    eventually_atTop.mp (hlim_u.eventually (eventually_ge_atTop (2 * D * ru / mu)))
  rw [asympEquivSeq_iff]
  refine ⟨mu * rv / (2 * lam * ru), by positivity, 3 * mu * rv / (2 * lam * ru), by positivity,
    N₀, fun n hn ↦ ?_⟩
  rw [heu, hev]
  have he := abs_le.mp (hest n)
  rw [hpsi_u n, hpsi_v n] at he
  have hD_le : 2 * D ≤ mu * (u_seq n) ^ (-ru) / ru :=
    (le_div_iff₀ hru).mpr (by linarith [(div_le_iff₀' hmu).mp (hN₀ n hn)])
  have hm1 : mu * -((u_seq n) ^ (-ru) / ru) = -(mu * (u_seq n) ^ (-ru) / ru) := by ring
  have hm2 : lam * -((v_seq n) ^ (-rv) / rv) = -(lam * (v_seq n) ^ (-rv) / rv) := by ring
  have hlo : mu * (u_seq n) ^ (-ru) / (2 * ru) ≤ lam * (v_seq n) ^ (-rv) / rv := by
    have h3 : mu * (u_seq n) ^ (-ru) / (2 * ru) = (mu * (u_seq n) ^ (-ru) / ru) / 2 := by ring_nf
    linarith
  have hhi : lam * (v_seq n) ^ (-rv) / rv ≤ 3 * mu * (u_seq n) ^ (-ru) / (2 * ru) := by
    have h3 : 3 * mu * (u_seq n) ^ (-ru) / (2 * ru) =
        3 * (mu * (u_seq n) ^ (-ru) / ru) / 2 := by ring_nf
    linarith
  refine ⟨?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_right hlo (div_nonneg hrv.le hlam.le)
    have hc1 : lam * (v_seq n) ^ (-rv) / rv * (rv / lam) = (v_seq n) ^ (-rv) := by
      field_simp [hlam.ne', hrv.ne']
    have hc2 : mu * (u_seq n) ^ (-ru) / (2 * ru) * (rv / lam) =
        mu * rv / (2 * lam * ru) * (u_seq n) ^ (-ru) := by field_simp [hlam.ne', hru.ne']
    rwa [hc1, hc2] at hmul
  · have hmul := mul_le_mul_of_nonneg_right hhi (div_nonneg hrv.le hlam.le)
    have hc1 : lam * (v_seq n) ^ (-rv) / rv * (rv / lam) = (v_seq n) ^ (-rv) := by
      field_simp [hlam.ne', hrv.ne']
    have hc2 : 3 * mu * (u_seq n) ^ (-ru) / (2 * ru) * (rv / lam) =
        3 * mu * rv / (2 * lam * ru) * (u_seq n) ^ (-ru) := by field_simp [hlam.ne', hru.ne']
    rwa [hc1, hc2] at hmul

private lemma asympEquivSeq_log_rpow_of_primitivePsi_bound {lam mu b D : ℝ}
    {u_seq v_seq : ℕ → ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hb : 1 < b)
    (hu_pos : ∀ n, 0 < u_seq n) (hu_lim : Tendsto u_seq atTop (nhds 0))
    (hest : ∀ n, |mu * primitivePsi 1 (u_seq n) - lam * primitivePsi b (v_seq n)| ≤ D) :
    AsympEquivSeq (fun n ↦ -Real.log (u_seq n)) (fun n ↦ (v_seq n) ^ (1 - b)) := by
  let rv : ℝ := b - 1
  have hrv : 0 < rv := sub_pos.mpr hb
  have hev : 1 - b = -rv := by dsimp [rv]; ring
  have hpsi_v : ∀ n, primitivePsi b (v_seq n) = -((v_seq n) ^ (-rv) / rv) := fun n ↦ by
    rw [primitivePsi_of_ne_one (ne_of_gt hb), hev, div_neg]
  have hlim_log : Tendsto (fun n ↦ -Real.log (u_seq n)) atTop atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hu_lim, Eventually.of_forall hu_pos⟩))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hlim_log.eventually (eventually_ge_atTop (2 * D / mu)))
  rw [asympEquivSeq_iff]
  refine ⟨mu * rv / (2 * lam), by positivity, 3 * mu * rv / (2 * lam), by positivity,
    N₀, fun n hn ↦ ?_⟩
  rw [hev]
  have he := abs_le.mp (hest n)
  rw [primitivePsi_one_of_pos (hu_pos n), hpsi_v n] at he
  have hD_le : 2 * D ≤ mu * (-Real.log (u_seq n)) := (div_le_iff₀' hmu).mp (hN₀ n hn)
  have hm : lam * -((v_seq n) ^ (-rv) / rv) = -(lam * (v_seq n) ^ (-rv) / rv) := by ring
  have hlo : mu * (-Real.log (u_seq n)) / 2 ≤ lam * (v_seq n) ^ (-rv) / rv := by linarith
  have hhi : lam * (v_seq n) ^ (-rv) / rv ≤ 3 * mu * (-Real.log (u_seq n)) / 2 := by linarith
  refine ⟨?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_right hlo (div_nonneg hrv.le hlam.le)
    have hc1 : lam * (v_seq n) ^ (-rv) / rv * (rv / lam) = (v_seq n) ^ (-rv) := by
      field_simp [hlam.ne', hrv.ne']
    have hc2 : mu * (-Real.log (u_seq n)) / 2 * (rv / lam) =
        mu * rv / (2 * lam) * (-Real.log (u_seq n)) := by field_simp [hlam.ne']
    rwa [hc1, hc2] at hmul
  · have hmul := mul_le_mul_of_nonneg_right hhi (div_nonneg hrv.le hlam.le)
    have hc1 : lam * (v_seq n) ^ (-rv) / rv * (rv / lam) = (v_seq n) ^ (-rv) := by
      field_simp [hlam.ne', hrv.ne']
    have hc2 : 3 * mu * (-Real.log (u_seq n)) / 2 * (rv / lam) =
        3 * mu * rv / (2 * lam) * (-Real.log (u_seq n)) := by field_simp [hlam.ne']
    rwa [hc1, hc2] at hmul

end QuenchingHelpers

/-- Dichotomy when $\max\{p-\beta, q-\alpha\} \ge 1$ (Lemma 4.3, `max(p,q)>=1`):
1. If $p-\beta \ge 1 > q-\alpha$, only $u$ quenches and $v$ is uniformly bounded away from $0$.
2. If $q-\alpha \ge 1 > p-\beta$, only $v$ quenches and $u$ is uniformly bounded away from $0$.
3. If $p-\beta, q-\alpha \ge 1$, quenching is simultaneous and $Q(u) = Q(v)$. -/
theorem quenching_dichotomy_ge_one {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} {T_fin : ℝ} {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀
      (T_fin : WithTop ℝ) u v)
    (hq : Quenches T_fin u v)
    (_hmax : 1 ≤ max (p - beta) (q - alpha)) :
    (1 ≤ p - beta ∧ q - alpha < 1 →
      QuenchesComponent T_fin u ∧ ¬ QuenchesComponent T_fin v ∧
      ∃ δ > 0, ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω, δ ≤ v t x) ∧
    (1 ≤ q - alpha ∧ p - beta < 1 →
      QuenchesComponent T_fin v ∧ ¬ QuenchesComponent T_fin u ∧
      ∃ δ > 0, ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω, δ ≤ u t x) ∧
    (1 ≤ p - beta ∧ 1 ≤ q - alpha →
      IsSimultaneousQuenching T_fin u v ∧
      quenchingSetU Ω T_fin u = quenchingSetV Ω T_fin v) := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  obtain ⟨D, _, hest⟩ := key_primitive_estimate hΩ hJ hp hsol
  rw [timeInterval_coe] at hest
  let M : ℝ := max 1 ‖u₀‖
  let K : ℝ := max 1 ‖v₀‖
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_left 1 _)
  have hK_pos : 0 < K := zero_lt_one.trans_le (le_max_left 1 _)
  have hMN_raw := solution_le_const_bound hΩ hJ hp hsol
  dsimp only at hMN_raw
  have hMN : ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω, u t x ≤ M ∧ v t x ≤ K := fun t ht x ↦
    hMN_raw t (by rw [timeInterval_coe]; exact ht) x
  have hpos : ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω, 0 < u t x ∧ 0 < v t x := fun t ht x ↦ by
    have ht' : t ∈ timeInterval (T_fin : WithTop ℝ) := by rwa [timeInterval_coe]
    exact ⟨hsol.u_pos ht' x, hsol.v_pos ht' x⟩
  have hest_sw : ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω,
      |lam * primitivePsi (p - beta) (v t x) - mu * primitivePsi (q - alpha) (u t x)| ≤ D :=
    fun t ht x ↦ by rw [abs_sub_comm]; exact hest t ht x
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hp_ge, hq_lt⟩
    obtain ⟨δ, hδ, hv_ge⟩ := lower_bound_of_primitivePsi_bound_lt_one hp_ge hq_lt hp.mu_pos
      hp.lam_pos hM_pos (fun t ht x ↦ (hpos t ht x).1) (fun t ht x ↦ (hpos t ht x).2)
      (fun t ht x ↦ (hMN t ht x).1) hest
    exact ⟨quenchesComponent_of_quenches_of_lower_bound hq hΩ.nonempty hδ hv_ge,
      not_quenchesComponent_of_lower_bound hq.pos_time hΩ.nonempty hδ hv_ge, ⟨δ, hδ, hv_ge⟩⟩
  · rintro ⟨hq_ge, hp_lt⟩
    obtain ⟨δ, hδ, hu_ge⟩ := lower_bound_of_primitivePsi_bound_lt_one hq_ge hp_lt hp.lam_pos
      hp.mu_pos hK_pos (fun t ht x ↦ (hpos t ht x).2) (fun t ht x ↦ (hpos t ht x).1)
      (fun t ht x ↦ (hMN t ht x).2) hest_sw
    exact ⟨quenchesComponent_of_quenches_of_lower_bound (quenches_swap hq) hΩ.nonempty hδ hu_ge,
      not_quenchesComponent_of_lower_bound hq.pos_time hΩ.nonempty hδ hu_ge, ⟨δ, hδ, hu_ge⟩⟩
  · rintro ⟨hp_ge, hq_ge⟩
    refine ⟨(isSimultaneousQuenching_iff _ _ _).mpr
      ⟨quenchesComponent_of_ge_one_pair hΩ hp_ge hp.mu_pos hp.lam_pos hq
          (fun t ht x ↦ (hpos t ht x).1) (fun t ht x ↦ (hpos t ht x).2) hest,
       quenchesComponent_of_ge_one_pair hΩ hq_ge hp.lam_pos hp.mu_pos (quenches_swap hq)
          (fun t ht x ↦ (hpos t ht x).2) (fun t ht x ↦ (hpos t ht x).1) hest_sw⟩,
      Set.Subset.antisymm
        (quenchingSetU_subset_of_ge_one hq_ge hp.mu_pos hp.lam_pos
          (fun t ht x ↦ (hpos t ht x).1) (fun t ht x ↦ (hpos t ht x).2) hest)
        (quenchingSetU_subset_of_ge_one hp_ge hp.lam_pos hp.mu_pos
          (fun t ht x ↦ (hpos t ht x).2) (fun t ht x ↦ (hpos t ht x).1) hest_sw)⟩

/-- Exponent dichotomy for simultaneous quenching (Corollary 4.4):
if $(u, v)$ suffers simultaneous quenching, then either $p-\beta, q-\alpha \ge 1$ or
$p-\beta, q-\alpha < 1$. -/
theorem simultaneous_quenching_exponent_dichotomy {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} {T_fin : ℝ} {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀
      (T_fin : WithTop ℝ) u v)
    (hsim : IsSimultaneousQuenching T_fin u v) :
    (1 ≤ p - beta ∧ 1 ≤ q - alpha) ∨ (p - beta < 1 ∧ q - alpha < 1) := by
  have hsim' := (isSimultaneousQuenching_iff T_fin u v).mp hsim
  by_cases hp_ge : 1 ≤ p - beta
  · by_cases hq_ge : 1 ≤ q - alpha
    · exact Or.inl ⟨hp_ge, hq_ge⟩
    · push Not at hq_ge
      have hmax : 1 ≤ max (p - beta) (q - alpha) := hp_ge.trans (le_max_left _ _)
      exact absurd hsim'.2 ((quenching_dichotomy_ge_one hΩ hJ hp hsol hsim.quenches hmax).1
        ⟨hp_ge, hq_ge⟩).2.1
  · push Not at hp_ge
    by_cases hq_ge : 1 ≤ q - alpha
    · have hmax : 1 ≤ max (p - beta) (q - alpha) := hq_ge.trans (le_max_right _ _)
      exact absurd hsim'.1 ((quenching_dichotomy_ge_one hΩ hJ hp hsol hsim.quenches hmax).2.1
        ⟨hq_ge, hp_ge⟩).2.1
    · push Not at hq_ge
      exact Or.inr ⟨hp_ge, hq_ge⟩

/-- Pointwise single-component quenching forces the corresponding coupled exponent difference
below $1$ (Corollary 4.5, `lema.auxiliar.nosim`). -/
theorem nonsimultaneous_quenching_point_exponents {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} {T_fin : ℝ} {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀
      (T_fin : WithTop ℝ) u v)
    (hq : Quenches T_fin u v) {x₀ : closure Ω} (_hx₀ : x₀ ∈ quenchingSet Ω T_fin u v) :
    (x₀ ∈ quenchingSetU Ω T_fin u ∧ x₀ ∉ quenchingSetV Ω T_fin v → q - alpha < 1) ∧
    (x₀ ∈ quenchingSetV Ω T_fin v ∧ x₀ ∉ quenchingSetU Ω T_fin u → p - beta < 1) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hx_u, hx_not_v⟩
    by_contra hq_ge
    push Not at hq_ge
    have hmax : 1 ≤ max (p - beta) (q - alpha) := hq_ge.trans (le_max_right _ _)
    by_cases hp_ge : 1 ≤ p - beta
    · exact hx_not_v (((quenching_dichotomy_ge_one hΩ hJ hp hsol hq hmax).2.2 ⟨hp_ge, hq_ge⟩).2 ▸
        hx_u)
    · push Not at hp_ge
      obtain ⟨δ, hδ, hu_ge⟩ :=
        ((quenching_dichotomy_ge_one hΩ hJ hp hsol hq hmax).2.1 ⟨hq_ge, hp_ge⟩).2.2
      exact not_mem_quenchingSetU_of_lower_bound hδ hu_ge x₀ hx_u
  · rintro ⟨hx_v, hx_not_u⟩
    by_contra hp_ge
    push Not at hp_ge
    have hmax : 1 ≤ max (p - beta) (q - alpha) := hp_ge.trans (le_max_left _ _)
    by_cases hq_ge : 1 ≤ q - alpha
    · exact hx_not_u (((quenching_dichotomy_ge_one hΩ hJ hp hsol hq hmax).2.2
        ⟨hp_ge, hq_ge⟩).2.symm ▸ hx_v)
    · push Not at hq_ge
      obtain ⟨δ, hδ, hv_ge⟩ :=
        ((quenching_dichotomy_ge_one hΩ hJ hp hsol hq hmax).1 ⟨hp_ge, hq_ge⟩).2.2
      exact not_mem_quenchingSetU_of_lower_bound hδ hv_ge x₀ hx_v

/-- Two-sided asymptotic relations between $u(x_n, t_n)$ and $v(x_n, t_n)$ along any
simultaneously quenching sequence when $p-\beta, q-\alpha \ge 1$ (Corollary 4.6,
`lema-estimaciones`). -/
theorem simultaneous_sequence_asymptotics {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} {T_fin : ℝ} {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀
      (T_fin : WithTop ℝ) u v)
    {t : ℕ → ℝ} {xs : ℕ → closure Ω}
    (ht_mem : ∀ n, t n ∈ Set.Ico 0 T_fin)
    (hu_lim : Tendsto (fun n ↦ u (t n) (xs n)) atTop (nhds 0))
    (hv_lim : Tendsto (fun n ↦ v (t n) (xs n)) atTop (nhds 0)) :
    (1 < p - beta ∧ 1 < q - alpha →
      AsympEquivSeq (fun n ↦ (u (t n) (xs n)) ^ (1 - q + alpha))
        (fun n ↦ (v (t n) (xs n)) ^ (1 - p + beta))) ∧
    (1 < p - beta ∧ q - alpha = 1 →
      AsympEquivSeq (fun n ↦ -Real.log (u (t n) (xs n)))
        (fun n ↦ (v (t n) (xs n)) ^ (1 - p + beta))) ∧
    (1 < q - alpha ∧ p - beta = 1 →
      AsympEquivSeq (fun n ↦ (u (t n) (xs n)) ^ (1 - q + alpha))
        (fun n ↦ -Real.log (v (t n) (xs n)))) ∧
    (p - beta = 1 ∧ q - alpha = 1 →
      AsympEquivSeq (fun n ↦ (u (t n) (xs n)) ^ mu)
        (fun n ↦ (v (t n) (xs n)) ^ lam)) := by
  obtain ⟨D, _, hest⟩ := key_primitive_estimate hΩ hJ hp hsol
  rw [timeInterval_coe] at hest
  have hu_pos : ∀ n, 0 < u (t n) (xs n) := fun n ↦
    hsol.u_pos (by rw [timeInterval_coe]; exact ht_mem n) (xs n)
  have hv_pos : ∀ n, 0 < v (t n) (xs n) := fun n ↦
    hsol.v_pos (by rw [timeInterval_coe]; exact ht_mem n) (xs n)
  have he1 : 1 - (q - alpha) = 1 - q + alpha := by ring
  have he2 : 1 - (p - beta) = 1 - p + beta := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hp_gt, hq_gt⟩
    simpa [he1, he2] using asympEquivSeq_rpow_of_primitivePsi_bound hp.lam_pos hp.mu_pos hq_gt hp_gt
      hu_pos hu_lim (fun n ↦ hest (t n) (ht_mem n) (xs n))
  · rintro ⟨hp_gt, hq_eq⟩
    have hest' : ∀ n, |mu * primitivePsi 1 (u (t n) (xs n)) -
        lam * primitivePsi (p - beta) (v (t n) (xs n))| ≤ D := fun n ↦ by
      rw [← hq_eq]; exact hest (t n) (ht_mem n) (xs n)
    simpa [he2] using asympEquivSeq_log_rpow_of_primitivePsi_bound hp.lam_pos hp.mu_pos hp_gt
      hu_pos hu_lim hest'
  · rintro ⟨hq_gt, hp_eq⟩
    have hest' : ∀ n, |lam * primitivePsi 1 (v (t n) (xs n)) -
        mu * primitivePsi (q - alpha) (u (t n) (xs n))| ≤ D := fun n ↦ by
      rw [← hp_eq, abs_sub_comm]; exact hest (t n) (ht_mem n) (xs n)
    simpa [he1] using (asympEquivSeq_log_rpow_of_primitivePsi_bound hp.mu_pos hp.lam_pos hq_gt
      hv_pos hv_lim hest').symm
  · rintro ⟨hp_eq, hq_eq⟩
    rw [asympEquivSeq_iff]
    refine ⟨Real.exp (-D), Real.exp_pos _, Real.exp D, Real.exp_pos _, 0, fun n _ ↦ ?_⟩
    have he := abs_le.mp (hest (t n) (ht_mem n) (xs n))
    rw [hq_eq, hp_eq, primitivePsi_one_of_pos (hu_pos n), primitivePsi_one_of_pos (hv_pos n)] at he
    have h1 : Real.exp (-D) * (u (t n) (xs n)) ^ mu ≤ (v (t n) (xs n)) ^ lam := by
      rw [Real.rpow_def_of_pos (hu_pos n), Real.rpow_def_of_pos (hv_pos n), ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have h2 : (v (t n) (xs n)) ^ lam ≤ Real.exp D * (u (t n) (xs n)) ^ mu := by
      rw [Real.rpow_def_of_pos (hu_pos n), Real.rpow_def_of_pos (hv_pos n), ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    exact ⟨h1, h2⟩

end Papers.arxiv_2512_13291
