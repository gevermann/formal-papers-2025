module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Bonafini, Giulia Cavagnari, Antonio
   Marigonda, "Optimal control for multiagent systems with simultaneous aggregation",
   arXiv:2503.09168, https://arxiv.org/abs/2503.09168v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09168.Defs
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Compactness

/-!
# Counterexample for Literal Theorem 3.6 Without Velocity Bounds

This module formalizes a counterexample to the literal statement of Theorem 3.6 (Existence of
minimizers) in Mauro Bonafini, Giulia Cavagnari, and Antonio Marigonda,
*"Optimal control for multiagent systems with simultaneous aggregation"* (`arXiv:2503.09168v1`),
establishing under standard Lean axioms why an additional uniform velocity-growth or
$L^q$-derivative bound is necessary beyond Definition 2.1's $W_2$-compactness and finite second
moments of $\boldsymbol{S}_{[0, T]}(\mu)$.

## Main declarations

- `Papers.arxiv_2503_09168.coneCurve`, `coneCurveDeriv`, `coneLimit`, `coneSet`,
  `isCompact_coneSet`, `coneF`, `coneL`: data on $[0, 1]$ in $\mathbb{R}^3$ whose lifted solution
  set $\boldsymbol{S}_{[0,1]}(\delta_0)$ is nonempty and $W_2$-compact, with closed trajectory
  solution graph and infimal cost $0$, yet no optimal multiagent plan exists because the uniform
  $L^q$-derivative / linear-growth bound fails.
- `Papers.arxiv_2503_09168.counterexample_thm_existence_minimizers`: disproof of the literal
  formulation of Theorem 3.6 without a uniform $L^q$-derivative or velocity-growth bound.
-/

public section

namespace Papers.arxiv_2503_09168

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Topology

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ## Shared Topological and Measure-Theoretic Helpers -/

/-- A closed subset of $[a, b]$ ($a < b$) holding Lebesgue-a.e. holds everywhere on $[a, b]$. -/
theorem forall_Icc_of_isClosed_ae {a b : ℝ} (hab : a < b) {A : Set (Set.Icc a b)}
    (hA : IsClosed A)
    (hae : ∀ᵐ t ∂volume.restrict (Set.Icc a b), ∀ ht : t ∈ Set.Icc a b, ⟨t, ht⟩ ∈ A) :
    ∀ t : Set.Icc a b, t ∈ A := by
  intro t₀; by_contra ht₀
  obtain ⟨r, _, hr_sub⟩ := Metric.isOpen_iff.mp hA.isOpen_compl t₀ ht₀
  let u₁ : ℝ := max a (t₀.1 - r / 2); let u₂ : ℝ := min b (t₀.1 + r / 2)
  have hu_lt : u₁ < u₂ := by
    have := t₀.2.1; have := t₀.2.2
    simp only [u₁, u₂, max_lt_iff, lt_min_iff]
    exact ⟨⟨hab, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hsub : Set.Ioo u₁ u₂ ⊆ Set.Icc a b := fun t ht ↦
    ⟨(le_max_left a _).trans ht.1.le, ht.2.le.trans (min_le_left b _)⟩
  have hnull : volume.restrict (Set.Icc a b) (Set.Ioo u₁ u₂) = 0 := by
    refine nonpos_iff_eq_zero.mp ((measure_mono fun t ht ↦ ?_).trans (ae_iff.mp hae).le)
    intro hforall
    have hball : dist (⟨t, hsub ht⟩ : Set.Icc a b) t₀ < r := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
      exact ⟨by linarith [(le_max_right a _).trans_lt ht.1],
        by linarith [ht.2.trans_le (min_le_right b _)]⟩
    exact hr_sub hball (hforall (hsub ht))
  rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub, Real.volume_Ioo]
    at hnull
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hu_lt)).ne' hnull

/-- If $\gamma(t) \in \{ \gamma_0(t) : \gamma_0 \in K \}$ for a.e. $t \in [a, b]$ with $K$ compact
and $a < b$, then this holds at every $t \in [a, b]$. -/
theorem forall_eval_mem_of_ae_mem_compact {a b : ℝ} (hab : a < b) {d : ℕ}
    {K : Set (PathSpace a b d)} (hK : IsCompact K) (γ : PathSpace a b d)
    (hae : ∀ᵐ t ∂volume.restrict (Set.Icc a b),
      ∀ ht : t ∈ Set.Icc a b, ∃ γ₀ ∈ K, γ ⟨t, ht⟩ = γ₀ ⟨t, ht⟩) :
    ∀ t : Set.Icc a b, ∃ γ₀ ∈ K, γ t = γ₀ t := by
  let evalJoint : PathSpace a b d × Set.Icc a b → Set.Icc a b × Euc d := fun p ↦ (p.2, p.1 p.2)
  let S : Set (Set.Icc a b × Euc d) := evalJoint '' (K ×ˢ Set.univ)
  have hS_closed : IsClosed S := ((hK.prod isCompact_univ).image
    (continuous_snd.prodMk (continuous_eval.comp (continuous_fst.prodMk continuous_snd)))).isClosed
  have hA : IsClosed {t : Set.Icc a b | (t, γ t) ∈ S} :=
    hS_closed.preimage (continuous_id.prodMk γ.continuous)
  have hall := forall_Icc_of_isClosed_ae hab hA <| by
    filter_upwards [hae] with t ht htIcc
    rcases ht htIcc with ⟨γ₀, hγ₀K, hγeq⟩
    exact ⟨(γ₀, ⟨t, htIcc⟩), ⟨hγ₀K, Set.mem_univ _⟩, Prod.ext rfl hγeq.symm⟩
  intro t
  rcases hall t with ⟨⟨γ₀, s⟩, ⟨hγ₀K, _⟩, heq⟩
  have hs : s = t := congr_arg Prod.fst heq; subst hs
  exact ⟨γ₀, hγ₀K, (congr_arg Prod.snd heq).symm⟩

/-- A continuous real function on a preconnected set taking values only in $\{0\} \cup \{1/(n+1)\}$
must be constant. -/
theorem constant_of_continuous_mem_recip_zero {X : Type*} [TopologicalSpace X]
    {s : Set X} (hs : IsPreconnected s) {ρ : X → ℝ} (hρ_cont : ContinuousOn ρ s)
    (hρ_val : ∀ x ∈ s, ρ x = 0 ∨ ∃ n : ℕ, ρ x = 1 / ((n : ℝ) + 1)) :
    ∀ x ∈ s, ∀ y ∈ s, ρ x = ρ y := by
  have himg := hs.image ρ hρ_cont
  intro x hx y hy; by_contra hne
  wlog hlt : ρ x < ρ y generalizing x y
  · exact this y hy x hx (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
  have hx_nn : 0 ≤ ρ x := by
    rcases hρ_val x hx with hx0 | ⟨n, hxn⟩ <;> [linarith; exact hxn ▸ by positivity]
  rcases hρ_val y hy with hy0 | ⟨m, hym⟩
  · linarith
  · let c : ℝ := (1 / ((m : ℝ) + 2) + 1 / ((m : ℝ) + 1)) / 2
    have h12 : (1 : ℝ) / ((m : ℝ) + 2) < 1 / ((m : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hax_le : ρ x ≤ 1 / ((m : ℝ) + 2) := by
      rcases hρ_val x hx with hx0 | ⟨n, hxn⟩
      · rw [hx0]; positivity
      · have hm_lt_n : m < n := by
          by_contra! hnm
          have hle := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (n : ℝ) + 1)
            (by gcongr : (n : ℝ) + 1 ≤ (m : ℝ) + 1)
          linarith [hym, hxn]
        exact hxn ▸ one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.succ_le_succ hm_lt_n)
    have hc_mem : c ∈ ρ '' s :=
      himg.Icc_subset (Set.mem_image_of_mem ρ hx) (Set.mem_image_of_mem ρ hy)
        ⟨hax_le.trans (by dsimp only [c]; linarith [h12]),
         by dsimp only [c]; rw [hym]; linarith [h12]⟩
    obtain ⟨z, hz, hzc⟩ := hc_mem
    rcases hρ_val z hz with hz0 | ⟨k, hzk⟩
    · have hc_pos : 0 < c := by dsimp only [c]; positivity
      linarith [hz0, hzc]
    · have h_eq : 1 / ((k : ℝ) + 1) = (1 / ((m : ℝ) + 2) + 1 / ((m : ℝ) + 1)) / 2 :=
        hzk.symm.trans hzc
      have hk1 : (m : ℝ) + 1 < (k : ℝ) + 1 :=
        (one_div_lt_one_div (by positivity) (by positivity)).mp (by linarith)
      have hk2 : (k : ℝ) + 1 < (m : ℝ) + 2 :=
        (one_div_lt_one_div (by positivity) (by positivity)).mp (by linarith)
      have : m < k := by exact_mod_cast (by linarith : (m : ℝ) < k)
      have : k < m + 1 := by exact_mod_cast (by linarith : (k : ℝ) < m + 1)
      omega

/-- Two continuous curves on $[a, b]$ ($a < b$) agreeing on $(a, b]$ agree everywhere on $[a, b]$.
-/
theorem eq_at_left_of_eq_pos {a b : ℝ} (hab : a < b) {d : ℕ} {γ₁ γ₂ : PathSpace a b d}
    (hpos : ∀ t : Set.Icc a b, a < (t : ℝ) → γ₁ t = γ₂ t) : γ₁ = γ₂ := by
  let s : ℕ → Set.Icc a b := fun k ↦ ⟨a + (b - a) / ((k : ℝ) + 2),
    ⟨by linarith [div_nonneg (sub_nonneg.mpr hab.le) (by positivity : (0 : ℝ) ≤ k + 2)],
     by linarith [div_le_self (sub_nonneg.mpr hab.le) (by linarith : (1 : ℝ) ≤ (k : ℝ) + 2)]⟩⟩
  have hs_lim : Tendsto s atTop (𝓝 ⟨a, Set.left_mem_Icc.mpr hab.le⟩) := by
    rw [tendsto_subtype_rng]
    have hdiv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [s, div_eq_mul_inv] using tendsto_const_nhds.add (hdiv.const_mul (b - a))
  have hL : Tendsto (fun k ↦ γ₁ (s k)) atTop (𝓝 (γ₁ ⟨a, Set.left_mem_Icc.mpr hab.le⟩)) :=
    (γ₁.continuous.tendsto _).comp hs_lim
  have hR : Tendsto (fun k ↦ γ₂ (s k)) atTop (𝓝 (γ₂ ⟨a, Set.left_mem_Icc.mpr hab.le⟩)) :=
    (γ₂.continuous.tendsto _).comp hs_lim
  have heq : (fun k ↦ γ₁ (s k)) = fun k ↦ γ₂ (s k) := funext fun k ↦
    hpos (s k) (by
      dsimp only [s]; linarith [div_pos (sub_pos.mpr hab) (by positivity : (0 : ℝ) < k + 2)])
  have h_left : γ₁ ⟨a, Set.left_mem_Icc.mpr hab.le⟩ = γ₂ ⟨a, Set.left_mem_Icc.mpr hab.le⟩ :=
    tendsto_nhds_unique (heq ▸ hL) hR
  refine ContinuousMap.ext fun t ↦ ?_
  rcases eq_or_lt_of_le t.2.1 with ht0 | ht_pos
  · have ht_eq : t = ⟨a, Set.left_mem_Icc.mpr hab.le⟩ := Subtype.ext ht0.symm
    rw [ht_eq, h_left]
  · exact hpos t ht_pos

/-- A probability measure supported a.e. inside the closed ball of radius $2$ has finite second
moment. -/
theorem hasFiniteMoment_of_norm_ae_le {X : Type*} [NormedAddCommGroup X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : ProbabilityMeasure X)
    (hae : ∀ᵐ x ∂(μ : Measure X), ‖x‖ ≤ 2) :
    TauCeti.HasFiniteMoment 2 (μ : Measure X) := by
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top (by norm_num)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) 0]
  have hle : ∀ᵐ x ∂(μ : Measure X), edist (0 : X) x ^ (2 : ℝ≥0∞).toReal ≤ 4 := by
    filter_upwards [hae] with x hx
    have h1 : edist (0 : X) x ≤ 2 := by
      rw [edist_dist, dist_zero_left]; simpa using ENNReal.ofReal_le_ofReal hx
    exact (ENNReal.rpow_le_rpow h1 (by positivity)).trans_eq
      (by rw [show (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]; norm_num)
  have h_const : ∫⁻ _ : X, (4 : ℝ≥0∞) ∂(μ : Measure X) = 4 := by
    rw [lintegral_const, measure_univ, mul_one]
  exact ((lintegral_mono_ae hle).trans_eq h_const).trans_lt (by norm_num) |>.ne

/-- The Dirac measure at $0 \in \mathbb{R}^d$ viewed in $\mathscr{P}_2(\mathbb{R}^d)$. -/
noncomputable def diracW2 (d : ℕ) : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) :=
  TauCeti.WassersteinSpace.mk (diracProba (0 : EuclideanSpace ℝ (Fin d)))
    (TauCeti.hasFiniteMoment_dirac 2 (0 : EuclideanSpace ℝ (Fin d)))

/-- The underlying probability measure of `diracW2 d` is `diracProba 0`. -/
theorem diracW2_coe (d : ℕ) :
    ((diracW2 d : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))) :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) =
      diracProba (0 : EuclideanSpace ℝ (Fin d)) :=
  TauCeti.WassersteinSpace.coe_mk _ _

/-! ## Counterexample 1: Disproof of Literal Theorem 3.6 Without Velocity Bound -/

/-- Underlying real-time curve
$\gamma_n(t) = (t, \frac{t}{n}\cos(n^3 t), \frac{t}{n}\sin(n^3 t)) \in \mathbb{R}^3$. -/
noncomputable def coneCurveFun (n : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[t, (t / (n : ℝ)) * Real.cos ((n : ℝ) ^ 3 * t),
    (t / (n : ℝ)) * Real.sin ((n : ℝ) ^ 3 * t)]

/-- Explicit derivative
$\dot{\gamma}_n(t) = (1, \frac{1}{n}\cos(n^3 t) - n^2 t \sin(n^3 t),
\frac{1}{n}\sin(n^3 t) + n^2 t \cos(n^3 t)) \in \mathbb{R}^3$. -/
noncomputable def coneCurveDeriv (n : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[1, (1 / (n : ℝ)) * Real.cos ((n : ℝ) ^ 3 * t) - (n : ℝ) ^ 2 * t * Real.sin ((n : ℝ) ^ 3 * t),
    (1 / (n : ℝ)) * Real.sin ((n : ℝ) ^ 3 * t) + (n : ℝ) ^ 2 * t * Real.cos ((n : ℝ) ^ 3 * t)]

@[simp] theorem coneCurveFun_apply_zero (n : ℕ) (t : ℝ) : coneCurveFun n t 0 = t := by rfl
@[simp] theorem coneCurveFun_apply_one (n : ℕ) (t : ℝ) :
    coneCurveFun n t 1 = (t / (n : ℝ)) * Real.cos ((n : ℝ) ^ 3 * t) := by rfl
@[simp] theorem coneCurveFun_apply_two (n : ℕ) (t : ℝ) :
    coneCurveFun n t 2 = (t / (n : ℝ)) * Real.sin ((n : ℝ) ^ 3 * t) := by rfl
@[simp] theorem coneCurveDeriv_apply_zero (n : ℕ) (t : ℝ) : coneCurveDeriv n t 0 = 1 := by rfl
@[simp] theorem coneCurveDeriv_apply_one (n : ℕ) (t : ℝ) :
    coneCurveDeriv n t 1 = (1 / (n : ℝ)) * Real.cos ((n : ℝ) ^ 3 * t) -
      (n : ℝ) ^ 2 * t * Real.sin ((n : ℝ) ^ 3 * t) := by rfl
@[simp] theorem coneCurveDeriv_apply_two (n : ℕ) (t : ℝ) :
    coneCurveDeriv n t 2 = (1 / (n : ℝ)) * Real.sin ((n : ℝ) ^ 3 * t) +
      (n : ℝ) ^ 2 * t * Real.cos ((n : ℝ) ^ 3 * t) := by rfl

private theorem euc3_eq_sum_single (a b c : ℝ) :
    (!₂[a, b, c] : Euc 3) = a • EuclideanSpace.single (0 : Fin 3) 1 +
      b • EuclideanSpace.single (1 : Fin 3) 1 + c • EuclideanSpace.single (2 : Fin 3) 1 := by
  ext i; fin_cases i <;> simp [EuclideanSpace.single]

/-- Differentiability of `coneCurveFun n` at every `t : ℝ` with derivative `coneCurveDeriv n t`. -/
theorem hasDerivAt_coneCurveFun (n : ℕ) (t : ℝ) :
    HasDerivAt (coneCurveFun n) (coneCurveDeriv n t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ s / (n : ℝ)) (1 / (n : ℝ)) t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const ((n : ℝ)⁻¹)
  have harg : HasDerivAt (fun s : ℝ ↦ (n : ℝ) ^ 3 * s) ((n : ℝ) ^ 3) t := by
    simpa using (hasDerivAt_id t).const_mul ((n : ℝ) ^ 3)
  have h1 : HasDerivAt (fun s : ℝ ↦ (s / (n : ℝ)) * Real.cos ((n : ℝ) ^ 3 * s))
      (coneCurveDeriv n t 1) t := by
    refine (hlin.mul ((Real.hasDerivAt_cos _).comp t harg)).congr_deriv ?_
    rw [coneCurveDeriv_apply_one]
    by_cases hn : (n : ℝ) = 0
    · simp [hn]
    · dsimp only [Function.comp_apply]; field_simp [hn]; ring
  have h2 : HasDerivAt (fun s : ℝ ↦ (s / (n : ℝ)) * Real.sin ((n : ℝ) ^ 3 * s))
      (coneCurveDeriv n t 2) t := by
    refine (hlin.mul ((Real.hasDerivAt_sin _).comp t harg)).congr_deriv ?_
    rw [coneCurveDeriv_apply_two]
    by_cases hn : (n : ℝ) = 0
    · simp [hn]
    · dsimp only [Function.comp_apply]; field_simp [hn]
  have hsum := (((hasDerivAt_id t).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
    (h1.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))).add
    (h2.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
  rw [← euc3_eq_sum_single] at hsum
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  simp only [Pi.add_apply, coneCurveFun, euc3_eq_sum_single, id_eq]

/-- Continuity of `coneCurveFun n`. -/
theorem continuous_coneCurveFun (n : ℕ) : Continuous (coneCurveFun n) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_coneCurveFun n t).continuousAt

/-- The spiraling cone trajectory $\gamma_n \in \Gamma_{[0, 1]}$ in $\mathbb{R}^3$. -/
noncomputable def coneCurve (n : ℕ) : PathSpace 0 1 3 where
  toFun t := coneCurveFun n t.1
  continuous_toFun := (continuous_coneCurveFun n).comp continuous_subtype_val

theorem coneCurve_apply (n : ℕ) (t : Set.Icc (0 : ℝ) 1) :
    coneCurve n t = coneCurveFun n t.1 := by rfl

theorem coneCurve_zero (n : ℕ) :
    coneCurve n ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = (0 : EuclideanSpace ℝ (Fin 3)) := by
  ext i; fin_cases i <;> simp [coneCurve_apply]

/-- The limit straight-line trajectory $\gamma_\infty(t) = (t, 0, 0) \in \Gamma_{[0, 1]}$. -/
noncomputable def coneLimit : PathSpace 0 1 3 where
  toFun t := !₂[(t : ℝ), 0, 0]
  continuous_toFun := by
    have h_eq : (fun t : Set.Icc (0 : ℝ) 1 ↦ (!₂[(t : ℝ), 0, 0] : Euc 3)) =
        fun t : Set.Icc (0 : ℝ) 1 ↦ coneCurveFun 0 t.1 := by ext t i; fin_cases i <;> simp
    rw [h_eq]; exact (continuous_coneCurveFun 0).comp continuous_subtype_val

theorem coneLimit_apply (t : Set.Icc (0 : ℝ) 1) : coneLimit t = !₂[(t : ℝ), 0, 0] := by rfl
@[simp] theorem coneLimit_apply_zero (t : Set.Icc (0 : ℝ) 1) : coneLimit t 0 = (t : ℝ) := by rfl
@[simp] theorem coneLimit_apply_one (t : Set.Icc (0 : ℝ) 1) : coneLimit t 1 = 0 := by rfl
@[simp] theorem coneLimit_apply_two (t : Set.Icc (0 : ℝ) 1) : coneLimit t 2 = 0 := by rfl

theorem coneLimit_zero :
    coneLimit ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = (0 : EuclideanSpace ℝ (Fin 3)) := by
  ext i; fin_cases i <;> simp

private theorem hasDerivAt_extendCurve_coneCurve (n : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (extendCurve 0 1 zero_le_one (coneCurve n)) (coneCurveDeriv n t) t :=
  (hasDerivAt_coneCurveFun n t).congr_of_eventuallyEq <| by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    rw [extendCurve_of_mem 0 1 zero_le_one _ hs, coneCurve_apply]

private theorem hasDerivAt_extendCurve_coneLimit {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (extendCurve 0 1 zero_le_one coneLimit) !₂[1, 0, 0] t := by
  have hd0 : coneCurveDeriv 0 t = !₂[1, 0, 0] := by ext i; fin_cases i <;> simp
  have hhas : HasDerivAt (fun s : ℝ ↦ !₂[s, 0, 0]) !₂[1, 0, 0] t := by
    rw [← hd0]
    exact (hasDerivAt_coneCurveFun 0 t).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by ext i; fin_cases i <;> simp)
  refine hhas.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  rw [extendCurve_of_mem 0 1 zero_le_one _ hs, coneLimit_apply]

private theorem dist_coneCurve_coneLimit {n : ℕ} (_ : 1 ≤ n) (t : Set.Icc (0 : ℝ) 1) :
    dist (coneCurve n t) (coneLimit t) = (t : ℝ) / (n : ℝ) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp only [coneCurve_apply, coneCurveFun_apply_zero, coneCurveFun_apply_one,
    coneCurveFun_apply_two, coneLimit_apply_zero, coneLimit_apply_one, coneLimit_apply_two,
    sub_self, sq_abs, Real.dist_eq, sub_zero, zero_pow two_ne_zero, zero_add]
  have hcos_sin : ((t : ℝ) / (n : ℝ) * Real.cos ((n : ℝ) ^ 3 * t)) ^ 2 +
      ((t : ℝ) / (n : ℝ) * Real.sin ((n : ℝ) ^ 3 * t)) ^ 2 = ((t : ℝ) / (n : ℝ)) ^ 2 := by
    calc _ = ((t : ℝ) / (n : ℝ)) ^ 2 *
          (Real.cos ((n : ℝ) ^ 3 * t) ^ 2 + Real.sin ((n : ℝ) ^ 3 * t) ^ 2) := by ring
      _ = ((t : ℝ) / (n : ℝ)) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [hcos_sin, Real.sqrt_sq (div_nonneg t.2.1 (Nat.cast_nonneg n))]

/-- Uniform convergence $\gamma_{n+1} \to \gamma_\infty$ in $\Gamma_{[0, 1]}$. -/
theorem tendsto_coneCurve : Tendsto (fun n : ℕ ↦ coneCurve (n + 1)) atTop (𝓝 coneLimit) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hle : dist (coneCurve (n + 1)) coneLimit ≤ 1 / ((n + 1 : ℕ) : ℝ) :=
    (ContinuousMap.dist_le (by positivity)).mpr fun t ↦ by
      rw [dist_coneCurve_coneLimit (Nat.succ_pos n) t]
      exact div_le_div_of_nonneg_right t.2.2 (by positivity)
  have hdiv : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
  exact (hle.trans hdiv).trans_lt hN

/-- The compact trajectory family $\{\gamma_\infty\} \cup \{\gamma_{n+1} : n \in \mathbb{N}\}$ in
$\Gamma_{[0, 1]}$. -/
noncomputable def coneSet : Set (PathSpace 0 1 3) :=
  Set.insert coneLimit (Set.range fun n : ℕ ↦ coneCurve (n + 1))

theorem coneSet_def :
    coneSet = Set.insert coneLimit (Set.range fun n : ℕ ↦ coneCurve (n + 1)) := by rfl

/-- Compactness of `coneSet` in $\Gamma_{[0, 1]}$. -/
theorem isCompact_coneSet : IsCompact coneSet := tendsto_coneCurve.isCompact_insert_range

private theorem norm_coneSet_le {γ : PathSpace 0 1 3} (hγ : γ ∈ coneSet) : ‖γ‖ ≤ 2 := by
  refine (ContinuousMap.norm_le γ (by norm_num)).mpr fun t ↦ ?_
  have h01 : ‖coneLimit t‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [coneLimit_apply_zero, coneLimit_apply_one, coneLimit_apply_two, norm_zero,
      zero_pow two_ne_zero, add_zero, Real.norm_eq_abs, sq_abs]
    exact (Real.sqrt_sq t.2.1).trans_le t.2.2
  rcases hγ with rfl | ⟨n, rfl⟩
  · exact h01.trans (by norm_num)
  · have htri := norm_add_le (coneCurve (n + 1) t - coneLimit t) (coneLimit t)
    rw [sub_add_cancel, ← dist_eq_norm, dist_coneCurve_coneLimit (Nat.succ_pos n)] at htri
    have hdiv : (t : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 :=
      (div_le_one (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))).mpr
        (t.2.2.trans (by exact_mod_cast Nat.succ_pos n))
    linarith

/-- Dynamics multifunction $F$ for the first counterexample: the velocity field traces the cone
family `coneSet` on $[0, 1] \times \mathbb{R}^3$. -/
noncomputable def coneF :
    Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 3) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3)) :=
  fun t x _ ↦ {v | (∃ n : ℕ, 1 ≤ n ∧ x = coneCurve n t ∧ v = coneCurveDeriv n t.1) ∨
    (x = coneLimit t ∧ v = !₂[1, 0, 0])}

theorem coneF_def :
    coneF = fun t x _ ↦ {v | (∃ n : ℕ, 1 ≤ n ∧ x = coneCurve n t ∧ v = coneCurveDeriv n t.1) ∨
      (x = coneLimit t ∧ v = !₂[1, 0, 0])} := by rfl

@[simp] theorem mem_coneF_iff (t : Set.Icc (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin 3))
    (θ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 3))) (v : EuclideanSpace ℝ (Fin 3)) :
    v ∈ coneF t x θ ↔
      (∃ n : ℕ, 1 ≤ n ∧ x = coneCurve n t ∧ v = coneCurveDeriv n t.1) ∨
        (x = coneLimit t ∧ v = !₂[1, 0, 0]) := by rfl

private theorem norm_le_two_mul_of_mem_coneF {t : Set.Icc (0 : ℝ) 1} {x : Euc 3}
    {θ : TauCeti.WassersteinSpace 2 (Euc 3)} {v : Euc 3} (hv : v ∈ coneF t x θ) :
    ‖x‖ ≤ 2 * (t : ℝ) := by
  have hlim : ‖coneLimit t‖ = (t : ℝ) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [coneLimit_apply_zero, coneLimit_apply_one, coneLimit_apply_two, norm_zero,
      zero_pow two_ne_zero, add_zero, Real.norm_eq_abs, sq_abs]
    exact Real.sqrt_sq t.2.1
  rcases (mem_coneF_iff t x θ v).mp hv with ⟨n, hn, rfl, _⟩ | ⟨rfl, _⟩
  · have htri := norm_add_le (coneCurve n t - coneLimit t) (coneLimit t)
    rw [sub_add_cancel, ← dist_eq_norm, dist_coneCurve_coneLimit hn t, hlim] at htri
    linarith [div_le_self t.2.1 (by exact_mod_cast hn : (1 : ℝ) ≤ n)]
  · linarith [t.2.1]

private theorem trajectorySolutions_coneF_eq_empty_of_ne
    (θ : Set.Icc (0 : ℝ) 1 → TauCeti.WassersteinSpace 2 (Euc 3)) {x : Euc 3} (hx : x ≠ 0) :
    trajectorySolutions 0 1 zero_le_one coneF θ x = ∅ := by
  ext γ; simp only [Set.mem_empty_iff_false, iff_false]; intro hγ
  rcases (mem_trajectorySolutions_iff 0 1 zero_le_one coneF θ x γ).mp hγ with ⟨_, hinit, hF⟩
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    (γ.continuous.continuousAt (x := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩)) (‖x‖ / 2)
    (half_pos hx_pos)
  let b₀ : ℝ := min 1 (min (δ / 2) (‖x‖ / 4))
  have hb₀_pos : 0 < b₀ := lt_min zero_lt_one (lt_min (half_pos hδ_pos) (by positivity))
  have hsub : Set.Ioo 0 b₀ ⊆ Set.Icc (0 : ℝ) 1 := fun t ht ↦
    ⟨ht.1.le, ht.2.le.trans (min_le_left _ _)⟩
  have hnull : volume.restrict (Set.Icc (0 : ℝ) 1) (Set.Ioo 0 b₀) = 0 := by
    refine nonpos_iff_eq_zero.mp ((measure_mono fun t ht ↦ ?_).trans (ae_iff.mp hF).le)
    intro hforall
    have h2t := norm_le_two_mul_of_mem_coneF (hforall (hsub ht))
    have hdt : dist (⟨t, hsub ht⟩ : Set.Icc (0 : ℝ) 1)
        ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith)))
    have hdist_γ := hδ hdt; rw [hinit, dist_eq_norm] at hdist_γ
    have htri : ‖x‖ - ‖γ ⟨t, hsub ht⟩‖ ≤ ‖γ ⟨t, hsub ht⟩ - x‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le x _
    linarith [ht.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))]
  rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub,
    Real.volume_Ioo, sub_zero] at hnull
  exact (ENNReal.ofReal_pos.mpr hb₀_pos).ne' hnull

private theorem mem_trajectorySolutions_coneSet
    (θ : Set.Icc (0 : ℝ) 1 → TauCeti.WassersteinSpace 2 (Euc 3)) {γ : PathSpace 0 1 3}
    (hγ : γ ∈ coneSet) : γ ∈ trajectorySolutions 0 1 zero_le_one coneF θ 0 := by
  rw [mem_trajectorySolutions_iff]
  rcases hγ with rfl | ⟨n, rfl⟩
  · refine ⟨(continuous_extendCurve 0 1 zero_le_one coneLimit).continuousOn
      |>.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable (s := ∅) Set.countable_empty
      (fun t ht ↦ hasDerivAt_extendCurve_coneLimit (by simpa using ht.1)) intervalIntegrable_const,
      coneLimit_zero, ?_⟩
    filter_upwards [ae_restrict_of_ae MeasureTheory.Ioo_ae_eq_Icc,
      self_mem_ae_restrict measurableSet_Icc] with t htIoo htIcc ht
    rw [derivEval_eq_of_hasDerivWithinAt zero_lt_one ⟨t, ht⟩ coneLimit
      (hasDerivAt_extendCurve_coneLimit (htIoo.mpr htIcc)).hasDerivWithinAt]
    exact (mem_coneF_iff ⟨t, ht⟩ _ _ _).mpr (Or.inr ⟨rfl, rfl⟩)
  · have hcont : Continuous (coneCurveDeriv (n + 1)) := by
      have h_eq : coneCurveDeriv (n + 1) = (EuclideanSpace.equiv (Fin 3) ℝ).symm ∘
          fun t : ℝ ↦ ![1,
            (1 / ((n + 1 : ℕ) : ℝ)) * Real.cos (((n + 1 : ℕ) : ℝ) ^ 3 * t) -
              ((n + 1 : ℕ) : ℝ) ^ 2 * t * Real.sin (((n + 1 : ℕ) : ℝ) ^ 3 * t),
            (1 / ((n + 1 : ℕ) : ℝ)) * Real.sin (((n + 1 : ℕ) : ℝ) ^ 3 * t) +
              ((n + 1 : ℕ) : ℝ) ^ 2 * t * Real.cos (((n + 1 : ℕ) : ℝ) ^ 3 * t)] := by
        ext t i; fin_cases i <;> rfl
      rw [h_eq]
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
      fin_cases i <;> fun_prop
    refine ⟨(continuous_extendCurve 0 1 zero_le_one _).continuousOn
      |>.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable (s := ∅) Set.countable_empty
      (fun t ht ↦ hasDerivAt_extendCurve_coneCurve (n + 1) (by simpa using ht.1))
      (hcont.intervalIntegrable 0 1), coneCurve_zero (n + 1), ?_⟩
    filter_upwards [ae_restrict_of_ae MeasureTheory.Ioo_ae_eq_Icc,
      self_mem_ae_restrict measurableSet_Icc] with t htIoo htIcc ht
    rw [derivEval_eq_of_hasDerivWithinAt zero_lt_one ⟨t, ht⟩ (coneCurve (n + 1))
      (hasDerivAt_extendCurve_coneCurve (n + 1) (htIoo.mpr htIcc)).hasDerivWithinAt]
    exact (mem_coneF_iff ⟨t, ht⟩ _ _ _).mpr (Or.inl ⟨n + 1, Nat.succ_pos n, rfl, rfl⟩)

private theorem trajectorySolutions_coneF_eq_coneSet
    (θ : Set.Icc (0 : ℝ) 1 → TauCeti.WassersteinSpace 2 (Euc 3)) :
    trajectorySolutions 0 1 zero_le_one coneF θ 0 = coneSet := by
  ext γ; refine ⟨fun hγ ↦ ?_, mem_trajectorySolutions_coneSet θ⟩
  rcases (mem_trajectorySolutions_iff 0 1 zero_le_one coneF θ 0 γ).mp hγ with ⟨_, _, hF⟩
  have hall := forall_eval_mem_of_ae_mem_compact zero_lt_one isCompact_coneSet γ <| by
    filter_upwards [hF] with t ht htIcc
    rcases (mem_coneF_iff ⟨t, htIcc⟩ _ _ _).mp (ht htIcc) with ⟨n, hn, hx, _⟩ | ⟨hx, _⟩
    · rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn) with ⟨m, rfl⟩
      exact ⟨coneCurve (m + 1), Or.inr ⟨m, rfl⟩, hx⟩
    · exact ⟨coneLimit, Or.inl rfl, hx⟩
  let ρ : ℝ → ℝ := fun t ↦
    dist (extendCurve 0 1 zero_le_one γ t) (extendCurve 0 1 zero_le_one coneLimit t) / t
  have hρ_cont : ContinuousOn ρ (Set.Ioc 0 1) :=
    ((continuous_extendCurve 0 1 zero_le_one γ).dist
      (continuous_extendCurve 0 1 zero_le_one coneLimit)).continuousOn.div continuousOn_id
      fun _ ht ↦ ht.1.ne'
  have hρ_val : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ρ t = 0 ∨ ∃ n : ℕ, ρ t = 1 / ((n : ℝ) + 1) := fun t ht ↦ by
    have htIcc := Set.Ioc_subset_Icc_self ht
    rcases hall ⟨t, htIcc⟩ with ⟨γ₀, hγ₀K, hγt⟩
    dsimp only [ρ]; rw [extendCurve_of_mem 0 1 zero_le_one γ htIcc,
      extendCurve_of_mem 0 1 zero_le_one coneLimit htIcc, hγt]
    rcases hγ₀K with rfl | ⟨n, rfl⟩
    · left; simp
    · right; refine ⟨n, ?_⟩
      rw [dist_coneCurve_coneLimit (Nat.succ_pos n), Nat.cast_succ]; field_simp [ht.1.ne']
  have hconst := constant_of_continuous_mem_recip_zero isPreconnected_Ioc hρ_cont hρ_val
  have ht1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  rcases hρ_val 1 ht1 with hzero | ⟨n, hn⟩
  · have h_eq := eq_at_left_of_eq_pos zero_lt_one (γ₁ := γ) (γ₂ := coneLimit) fun t ht ↦ by
      have ht0 := (hconst t.1 ⟨ht, t.2.2⟩ 1 ht1).trans hzero
      dsimp only [ρ] at ht0; rw [extendCurve_coe, extendCurve_coe] at ht0
      exact dist_eq_zero.mp ((div_eq_zero_iff.mp ht0).resolve_right ht.ne')
    rw [h_eq]; exact Or.inl rfl
  · have h_eq := eq_at_left_of_eq_pos zero_lt_one (γ₁ := γ) (γ₂ := coneCurve (n + 1)) fun t ht ↦ by
      have hρt := (hconst t.1 ⟨ht, t.2.2⟩ 1 ht1).trans hn
      rcases hall t with ⟨γ₀, hγ₀K, hγt⟩
      rcases hγ₀K with rfl | ⟨m, rfl⟩
      · have h0 : ρ (t : ℝ) = 0 := by
          dsimp only [ρ]; rw [extendCurve_coe, extendCurve_coe, hγt, dist_self, zero_div]
        rw [h0] at hρt; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      · have hdist : ρ (t : ℝ) = 1 / ((m : ℝ) + 1) := by
          dsimp only [ρ]
          rw [extendCurve_coe, extendCurve_coe, hγt, dist_coneCurve_coneLimit (Nat.succ_pos m),
            Nat.cast_succ]
          field_simp [ht.ne']
        rw [hdist] at hρt
        have hmn : m = n := by
          have hne1 : (m : ℝ) + 1 ≠ 0 := by positivity
          have hne2 : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hne1, hne2] at hρt; exact_mod_cast (by linarith : (m : ℝ) = n)
        subst hmn; exact hγt
    rw [h_eq]; exact Or.inr ⟨n, rfl⟩

/-- The cone dynamics `coneF` has a closed trajectory solution graph in
$\mathbb{R}^3 \times \Gamma_{[0, 1]}$. -/
theorem hasClosedSolutionGraph_coneF : HasClosedSolutionGraph 0 1 zero_le_one coneF := by
  rw [hasClosedSolutionGraph_iff]; intro θ _hθ
  have heq : {p : Euc 3 × PathSpace 0 1 3 |
      p.2 ∈ trajectorySolutions 0 1 zero_le_one coneF θ p.1} = {(0 : Euc 3)} ×ˢ coneSet := by
    ext ⟨x, γ⟩; simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff]
    refine ⟨fun hγ ↦ ?_, fun ⟨hx, hγ⟩ ↦ by rwa [hx, trajectorySolutions_coneF_eq_coneSet]⟩
    by_cases hx : x = 0
    · subst hx; rw [trajectorySolutions_coneF_eq_coneSet] at hγ; exact ⟨rfl, hγ⟩
    · rw [trajectorySolutions_coneF_eq_empty_of_ne θ hx] at hγ; exact False.elim hγ
  rw [heq]; exact isClosed_singleton.prod isCompact_coneSet.isClosed

private theorem coneF_liftedSolutions_eq_empty_of_ne (μ' : TauCeti.WassersteinSpace 2 (Euc 3))
    (hμ' : (μ' : ProbabilityMeasure (Euc 3)) ≠ diracProba (0 : Euc 3)) :
    liftedSolutions 0 1 zero_le_one coneF μ' = ∅ := by
  ext η; simp only [Set.mem_empty_iff_false, iff_false]; intro hη
  have hae_zero : ∀ᵐ γ ∂(η : Measure (PathSpace 0 1 3)),
      γ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = (0 : Euc 3) := by
    refine (liftedSolutions_subset_ae hη
      (hasFiniteMoment_evalPushforward_of_mem_liftedSolutions hη)).mono fun γ hγ ↦ ?_
    by_contra hne; rw [trajectorySolutions_coneF_eq_empty_of_ne _ hne] at hγ; exact hγ
  apply hμ'; rw [← evalPushforward_initial_of_mem_liftedSolutions hη]
  apply ProbabilityMeasure.toMeasure_injective; rw [evalPushforward_toMeasure]
  have heq : (evalMap 0 1 3 ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) =ᵐ[(η : Measure _)]
      fun _ ↦ (0 : Euc 3) := hae_zero.mono fun γ hγ ↦ by simpa [evalMap_apply] using hγ
  change (η : Measure (PathSpace 0 1 3)).map
      (evalMap 0 1 3 ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) = Measure.dirac (0 : Euc 3)
  rw [Measure.map_congr heq, Measure.map_const, measure_univ, one_smul]

private theorem mem_liftedSolutions_coneF_dirac_iff (η : ProbabilityMeasure (PathSpace 0 1 3)) :
    η ∈ liftedSolutions 0 1 zero_le_one coneF (diracW2 3) ↔
      (η : Measure (PathSpace 0 1 3)) coneSetᶜ = 0 := by
  constructor
  · intro hη
    have hae :=
      liftedSolutions_subset_ae hη (hasFiniteMoment_evalPushforward_of_mem_liftedSolutions hη)
    rw [Set.compl_def, ← ae_iff]
    refine hae.mono fun γ hγ ↦ ?_
    by_cases hx : γ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0
    · rwa [hx, trajectorySolutions_coneF_eq_coneSet] at hγ
    · rw [trajectorySolutions_coneF_eq_empty_of_ne _ hx] at hγ; exact False.elim hγ
  · intro hnull
    have hae_K : ∀ᵐ γ ∂(η : Measure (PathSpace 0 1 3)), γ ∈ coneSet := ae_iff.mpr hnull
    have hη_fin : TauCeti.HasFiniteMoment 2 (η : Measure (PathSpace 0 1 3)) :=
      hasFiniteMoment_of_norm_ae_le η ((ae_iff.mpr hnull).mono fun _ ↦ norm_coneSet_le)
    refine (mem_liftedSolutions_iff_ae_of_isClosed hasClosedSolutionGraph_coneF (diracW2 3) η
      hη_fin).mpr ⟨fun t ↦ hasFiniteMoment_of_norm_ae_le _ ?_, ?_, ?_⟩
    · rw [evalPushforward_toMeasure, ae_map_iff (measurable_evalMap 0 1 3 t).aemeasurable
        (isClosed_le continuous_norm continuous_const).measurableSet]
      exact hae_K.mono fun γ hγ ↦ by
        rw [evalMap_apply]
        exact (ContinuousMap.norm_coe_le_norm γ t).trans (norm_coneSet_le hγ)
    · rw [diracW2_coe]; apply ProbabilityMeasure.toMeasure_injective; rw [evalPushforward_toMeasure]
      change (η : Measure (PathSpace 0 1 3)).map
          (evalMap 0 1 3 ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) = Measure.dirac (0 : Euc 3)
      have heq : (evalMap 0 1 3 ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) =ᵐ[(η : Measure _)]
          fun _ ↦ (0 : Euc 3) := hae_K.mono fun γ hγ ↦ by
        rw [evalMap_apply]
        rcases hγ with rfl | ⟨n, rfl⟩
        · exact coneLimit_zero
        · exact coneCurve_zero (n + 1)
      rw [Measure.map_congr heq, Measure.map_const, measure_univ, one_smul]
    · refine hae_K.mono fun γ hγ ↦ ?_
      have h0 : γ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = (0 : Euc 3) := by
        rcases hγ with rfl | ⟨n, rfl⟩
        · exact coneLimit_zero
        · exact coneCurve_zero (n + 1)
      rw [h0, trajectorySolutions_coneF_eq_coneSet]; exact hγ

private theorem coneF_liftedSolutions_properties (μ' : TauCeti.WassersteinSpace 2 (Euc 3)) :
    (∀ η ∈ liftedSolutions 0 1 zero_le_one coneF μ',
      TauCeti.HasFiniteMoment 2 (η : Measure (PathSpace 0 1 3))) ∧
    IsCompact {w : TauCeti.WassersteinSpace 2 (PathSpace 0 1 3) |
      (w : ProbabilityMeasure (PathSpace 0 1 3)) ∈ liftedSolutions 0 1 zero_le_one coneF μ'} := by
  by_cases hμ' : (μ' : ProbabilityMeasure (Euc 3)) = diracProba (0 : Euc 3)
  · have hμ'_eq : μ' = diracW2 3 := TauCeti.WassersteinSpace.ext (by rw [diracW2_coe]; exact hμ')
    subst hμ'_eq
    refine ⟨fun η hη ↦ hasFiniteMoment_of_norm_ae_le η
      ((ae_iff.mpr ((mem_liftedSolutions_coneF_dirac_iff η).mp hη)).mono fun _ ↦ norm_coneSet_le),
      ?_⟩
    open TauCeti.WassersteinSpace in
    rw [isCompact_iff_isClosed_isTightMeasureSet_and_exists_setLIntegral_edist_rpow_le
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) 0]
    refine ⟨?_, ?_, ?_⟩
    · have hS_closed : IsClosed (liftedSolutions 0 1 zero_le_one coneF (diracW2 3)) := by
        refine IsSeqClosed.isClosed fun η_seq η h_mem h_lim ↦ ?_
        rw [mem_liftedSolutions_coneF_dirac_iff]
        have h1 : ∀ n, (η_seq n : Measure (PathSpace 0 1 3)) coneSet = 1 := fun n ↦ by
          have h := measure_add_measure_compl isCompact_coneSet.isClosed.measurableSet
            (μ := (η_seq n : Measure (PathSpace 0 1 3)))
          rwa [measure_univ, (mem_liftedSolutions_coneF_dirac_iff _).mp (h_mem n), add_zero] at h
        have h_lim_le :=
          ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h_lim isCompact_coneSet.isClosed
        have h_one : (η : Measure (PathSpace 0 1 3)) coneSet = 1 := le_antisymm prob_le_one <| by
          simpa only [h1, Filter.limsup_const] using h_lim_le
        rw [measure_compl isCompact_coneSet.isClosed.measurableSet (measure_ne_top _ _),
          h_one, measure_univ, tsub_self]
      exact hS_closed.preimage TauCeti.WassersteinSpace.continuous_toProbabilityMeasure
    · rw [MeasureTheory.isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
      intro ε _; refine ⟨coneSet, isCompact_coneSet, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      rw [(mem_liftedSolutions_coneF_dirac_iff _).mp hw]; exact bot_le
    · intro ε _; refine ⟨3, fun w hw ↦ ?_⟩
      have hnull : ((w : ProbabilityMeasure (PathSpace 0 1 3)) : Measure (PathSpace 0 1 3))
          {γ | (3 : ℝ≥0) ≤ nndist 0 γ} = 0 := by
        refine nonpos_iff_eq_zero.mp ((measure_mono fun γ hγ ↦ ?_).trans
          ((mem_liftedSolutions_coneF_dirac_iff _).mp hw).le)
        intro hγK
        have h1 : (3 : ℝ) ≤ dist (0 : PathSpace 0 1 3) γ := by exact_mod_cast hγ
        rw [dist_zero_left] at h1; linarith [norm_coneSet_le hγK]
      rw [setLIntegral_measure_zero _ _ hnull]; exact bot_le
  · have hemp := coneF_liftedSolutions_eq_empty_of_ne μ' hμ'
    refine ⟨fun η hη ↦ False.elim (by rw [hemp] at hη; exact hη), ?_⟩
    rw [show {w : TauCeti.WassersteinSpace 2 (PathSpace 0 1 3) |
        (w : ProbabilityMeasure (PathSpace 0 1 3)) ∈
          liftedSolutions 0 1 zero_le_one coneF μ'} = ∅ from by ext w; simp [hemp]]
    exact isCompact_empty

/-- Running Lagrangian
$L(t, x, z, \nu) = \max(0, 1 - (x_1 z_2 - x_2 z_1))$ for the first counterexample. -/
noncomputable def coneL :
    Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      ProbabilityMeasure (EuclideanSpace ℝ (Fin 3)) → ℝ≥0∞ :=
  fun _ x z _ ↦ ENNReal.ofReal (max 0 (1 - (x 1 * z 2 - x 2 * z 1)))

theorem coneL_def :
    coneL = fun (_ : Set.Icc (0 : ℝ) 1) (x z : EuclideanSpace ℝ (Fin 3))
        (_ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 3))) ↦
      ENNReal.ofReal (max 0 (1 - (x 1 * z 2 - x 2 * z 1))) := by
  rfl

@[simp] theorem coneL_apply (t : Set.Icc (0 : ℝ) 1) (x z : EuclideanSpace ℝ (Fin 3))
    (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin 3))) :
    coneL t x z ν = ENNReal.ofReal (max 0 (1 - (x 1 * z 2 - x 2 * z 1))) := by
  rfl

/-- The running Lagrangian `coneL` satisfies all admissibility hypotheses of Definition 2.3. -/
theorem isAdmissibleRunningCost_coneL : IsAdmissibleRunningCost 0 1 3 coneL := by
  have hcont_eval : ∀ i : Fin 3, Continuous (fun x : Euc 3 ↦ x i) :=
    fun i ↦ (EuclideanSpace.proj i : Euc 3 →L[ℝ] ℝ).continuous
  let g : Euc 3 × Euc 3 → ℝ≥0∞ :=
    fun q ↦ ENNReal.ofReal (max 0 (1 - (q.1 1 * q.2 2 - q.1 2 * q.2 1)))
  have hg_cont : Continuous g := ENNReal.continuous_ofReal.comp
    (continuous_const.max (continuous_const.sub
      (((hcont_eval 1).comp continuous_fst |>.mul ((hcont_eval 2).comp continuous_snd)).sub
       ((hcont_eval 2).comp continuous_fst |>.mul ((hcont_eval 1).comp continuous_snd)))))
  have h_meas : Measurable (fun p : Set.Icc (0 : ℝ) 1 × Euc 3 × Euc 3 ×
      ProbabilityMeasure (Euc 3) ↦ coneL p.1 p.2.1 p.2.2.1 p.2.2.2) :=
    hg_cont.measurable.comp
      ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  refine ⟨h_meas, Filter.Eventually.of_forall fun _ _ ↦ ?_,
    fun _ _ _ ↦ measurable_const.aemeasurable, fun _ x _ ↦ ?_⟩
  · exact LowerSemicontinuous.isSeqLowerSemicontinuous
      (hg_cont.comp (continuous_fst.prodMk
        (continuous_fst.comp continuous_snd))).lowerSemicontinuous
  · rw [isConvexENNReal_iff]; intro z₁ z₂ a b ha hb hab; simp only [coneL_apply]
    rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
      ← ENNReal.ofReal_add (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _))]
    refine ENNReal.ofReal_le_ofReal (max_le (add_nonneg (mul_nonneg ha (le_max_left _ _))
      (mul_nonneg hb (le_max_left _ _))) ?_)
    have h_aff : 1 - (x 1 * (a • z₁ + b • z₂) 2 - x 2 * (a • z₁ + b • z₂) 1) =
        a * (1 - (x 1 * z₁ 2 - x 2 * z₁ 1)) + b * (1 - (x 1 * z₂ 2 - x 2 * z₂ 1)) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc 1 - (x 1 * (a * z₁ 2 + b * z₂ 2) - x 2 * (a * z₁ 1 + b * z₂ 1))
          = (a + b) - (x 1 * (a * z₁ 2 + b * z₂ 2) - x 2 * (a * z₁ 1 + b * z₂ 1)) := by rw [hab]
        _ = _ := by ring
    rw [h_aff]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)

private theorem coneCurve_cross_eq (n : ℕ) (t : ℝ) :
    coneCurveFun n t 1 * coneCurveDeriv n t 2 - coneCurveFun n t 2 * coneCurveDeriv n t 1 =
      (n : ℝ) * t ^ 2 := by
  by_cases hn : (n : ℝ) = 0
  · simp [hn]
  · simp only [coneCurveFun_apply_one, coneCurveFun_apply_two,
      coneCurveDeriv_apply_one, coneCurveDeriv_apply_two]
    calc _ = (n : ℝ) * t ^ 2 *
          (Real.cos ((n : ℝ) ^ 3 * t) ^ 2 + Real.sin ((n : ℝ) ^ 3 * t) ^ 2) := by
          field_simp [hn]; ring
      _ = (n : ℝ) * t ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

private theorem totalCost_coneL_dirac_coneCurve_le (n : ℕ) :
    totalCost 0 1 zero_le_one (fun _ ↦ 1) (fun _ ↦ 1) coneL (fun _ ↦ 0)
        (diracProba (coneCurve (n + 1))) ≤ ENNReal.ofReal (1 / Real.sqrt ((n : ℝ) + 1)) := by
  rw [totalCost_def, finalCost_def, runningCost_def]; simp only [mul_zero, lintegral_zero, add_zero]
  change ∫⁻ γ, _ ∂Measure.dirac (coneCurve (n + 1)) ≤ _; rw [lintegral_dirac]
  let c : ℝ := min 1 (1 / Real.sqrt ((n : ℝ) + 1))
  have hsub : Set.Ico 0 c ⊆ Set.Icc (0 : ℝ) 1 := fun t ht ↦
    ⟨ht.1, ht.2.le.trans (min_le_left _ _)⟩
  have hae : (fun t : ℝ ↦ if ht : t ∈ Set.Icc (0 : ℝ) 1 then
      1 * coneL ⟨t, ht⟩ (coneCurve (n + 1) ⟨t, ht⟩)
        (derivEval 0 1 zero_le_one ⟨t, ht⟩ (coneCurve (n + 1)))
        (evalPushforward 0 1 ⟨t, ht⟩ (diracProba (coneCurve (n + 1)))) else 0)
      ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] (Set.Ico 0 c).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    filter_upwards [ae_restrict_of_ae MeasureTheory.Ioo_ae_eq_Icc,
      self_mem_ae_restrict measurableSet_Icc] with t htIoo htIcc
    have hderiv := derivEval_eq_of_hasDerivWithinAt zero_lt_one ⟨t, htIcc⟩ (coneCurve (n + 1))
      (hasDerivAt_extendCurve_coneCurve (n + 1) (htIoo.mpr htIcc)).hasDerivWithinAt
    simp only [htIcc, ↓reduceDIte, one_mul, coneL_apply, hderiv, coneCurve_apply]
    have hcross : coneCurveFun (n + 1) t 1 * coneCurveDeriv (n + 1) t 2 -
        coneCurveFun (n + 1) t 2 * coneCurveDeriv (n + 1) t 1 = ((n : ℝ) + 1) * t ^ 2 := by
      simpa using coneCurve_cross_eq (n + 1) t
    rw [hcross]
    by_cases htc : t < c
    · rw [Set.indicator_of_mem (⟨htIcc.1, htc⟩ : t ∈ Set.Ico 0 c)]
      refine (ENNReal.ofReal_le_ofReal (max_le zero_le_one ?_)).trans_eq ENNReal.ofReal_one
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) (sq_nonneg t)]
    · rw [Set.indicator_of_notMem (fun (h : t ∈ Set.Ico 0 c) ↦ htc h.2)]
      have hsqrt_ge : 1 ≤ Real.sqrt ((n : ℝ) + 1) :=
        Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      have hc_eq : c = 1 / Real.sqrt ((n : ℝ) + 1) :=
        min_eq_right ((div_le_one (by positivity)).mpr hsqrt_ge)
      have hle : 1 / Real.sqrt ((n : ℝ) + 1) ≤ t := by rw [← hc_eq]; exact not_lt.mp htc
      have h1 : 1 ≤ Real.sqrt ((n : ℝ) + 1) * t := by
        calc (1 : ℝ) = Real.sqrt ((n : ℝ) + 1) * (1 / Real.sqrt ((n : ℝ) + 1)) := by field_simp
          _ ≤ Real.sqrt ((n : ℝ) + 1) * t := mul_le_mul_of_nonneg_left hle (by positivity)
      have hsq : 1 ≤ ((n : ℝ) + 1) * t ^ 2 := by
        have h2 := sq_le_sq' (by linarith) h1
        rwa [one_pow, mul_pow, Real.sq_sqrt (by positivity)] at h2
      rw [max_eq_left (by linarith), ENNReal.ofReal_zero]
  refine (lintegral_mono_ae hae).trans ?_
  rw [lintegral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
    Set.inter_eq_left.mpr hsub, setLIntegral_const, Real.volume_Ico, sub_zero, one_mul]
  exact ENNReal.ofReal_le_ofReal (min_le_right _ _)

private theorem inner_coneL_pos_of_mem_coneSet {γ : PathSpace 0 1 3} (hγ : γ ∈ coneSet)
    (η : ProbabilityMeasure (PathSpace 0 1 3)) :
    0 < ∫⁻ t in Set.Icc (0 : ℝ) 1, if ht : t ∈ Set.Icc (0 : ℝ) 1 then
      (1 : ℝ≥0∞) * coneL ⟨t, ht⟩ (γ ⟨t, ht⟩) (derivEval 0 1 zero_le_one ⟨t, ht⟩ γ)
        (evalPushforward 0 1 ⟨t, ht⟩ η) else 0 := by
  rcases hγ with rfl | ⟨n, rfl⟩
  · have hae : (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞))
        ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
        fun t ↦ if ht : t ∈ Set.Icc (0 : ℝ) 1 then
          1 * coneL ⟨t, ht⟩ (coneLimit ⟨t, ht⟩) (derivEval 0 1 zero_le_one ⟨t, ht⟩ coneLimit)
            (evalPushforward 0 1 ⟨t, ht⟩ η) else 0 := by
      filter_upwards [ae_restrict_of_ae MeasureTheory.Ioo_ae_eq_Icc,
        self_mem_ae_restrict measurableSet_Icc] with t htIoo htIcc
      rw [Set.indicator_of_mem (htIoo.mpr htIcc)]; simp [htIcc]
    refine lt_of_lt_of_le ?_ (lintegral_mono_ae hae)
    rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr Set.Ioo_subset_Icc_self, setLIntegral_const, Real.volume_Ioo,
      sub_zero, one_mul, ENNReal.ofReal_one]
    exact zero_lt_one
  · let δ : ℝ := min 1 (1 / (2 * Real.sqrt ((n : ℝ) + 1)))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
    have hsub : Set.Ioo 0 δ ⊆ Set.Icc (0 : ℝ) 1 := fun t ht ↦
      ⟨ht.1.le, ht.2.le.trans (min_le_left _ _)⟩
    have hae : (Set.Ioo 0 δ).indicator (fun _ ↦ ENNReal.ofReal (3 / 4))
        ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
        fun t ↦ if ht : t ∈ Set.Icc (0 : ℝ) 1 then
          1 * coneL ⟨t, ht⟩ (coneCurve (n + 1) ⟨t, ht⟩)
            (derivEval 0 1 zero_le_one ⟨t, ht⟩ (coneCurve (n + 1)))
            (evalPushforward 0 1 ⟨t, ht⟩ η) else 0 := by
      filter_upwards [ae_restrict_of_ae MeasureTheory.Ioo_ae_eq_Icc,
        self_mem_ae_restrict measurableSet_Icc] with t htIoo htIcc
      by_cases htδ : t ∈ Set.Ioo 0 δ
      · rw [Set.indicator_of_mem htδ]
        have hderiv := derivEval_eq_of_hasDerivWithinAt zero_lt_one ⟨t, htIcc⟩ (coneCurve (n + 1))
          (hasDerivAt_extendCurve_coneCurve (n + 1) (htIoo.mpr htIcc)).hasDerivWithinAt
        simp only [htIcc, ↓reduceDIte, one_mul, coneL_apply, hderiv, coneCurve_apply]
        have hcross : coneCurveFun (n + 1) t 1 * coneCurveDeriv (n + 1) t 2 -
            coneCurveFun (n + 1) t 2 * coneCurveDeriv (n + 1) t 1 = ((n : ℝ) + 1) * t ^ 2 := by
          simpa using coneCurve_cross_eq (n + 1) t
        rw [hcross]
        have h1 : t * (2 * Real.sqrt ((n : ℝ) + 1)) < 1 :=
          (lt_div_iff₀ (by positivity)).mp (htδ.2.trans_le (min_le_right _ _))
        have hsq : ((n : ℝ) + 1) * t ^ 2 < 1 / 4 := by
          have h2 : (Real.sqrt ((n : ℝ) + 1) * t) ^ 2 < (1 / 2) ^ 2 :=
            sq_lt_sq' (by linarith [mul_nonneg (Real.sqrt_nonneg ((n : ℝ) + 1)) htδ.1.le])
              (by linarith)
          rw [mul_pow, Real.sq_sqrt (by positivity)] at h2; linarith
        exact ENNReal.ofReal_le_ofReal ((by linarith : 3 / 4 ≤ 1 - ((n : ℝ) + 1) * t ^ 2).trans
          (le_max_right _ _))
      · rw [Set.indicator_of_notMem htδ]; exact bot_le
    refine lt_of_lt_of_le ?_ (lintegral_mono_ae hae)
    rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr hsub, setLIntegral_const, Real.volume_Ioo, sub_zero,
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_pos.mpr (by positivity)

/-- **Counterexample to literal Theorem 3.6 without velocity-growth / $L^q$-derivative bound**:
There exist admissible data $(F, \psi, \phi, L, G, \mu)$ on $[0, 1]$ in $\mathbb{R}^3$ such that
`HasClosedSolutionGraph 0 1 zero_le_one F` holds, $\boldsymbol{S}_{[0, 1]}(\mu)$ is nonempty,
for every $\mu' \in \mathscr{P}_2(\mathbb{R}^3)$ every $\boldsymbol{\eta} \in
\boldsymbol{S}_{[0, 1]}(\mu')$ has finite second moment and the lifted solution set is
$W_2$-compact, the infimal cost is $0$, yet every $\boldsymbol{\eta} \in
\boldsymbol{S}_{[0, 1]}(\mu)$ has strictly positive cost and no optimal multiagent plan exists. -/
theorem counterexample_thm_existence_minimizers :
    ∃ (F : Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 3) →
        TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3)))
      (ψ phi : ℝ → ℝ≥0∞)
      (L : Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
        ProbabilityMeasure (EuclideanSpace ℝ (Fin 3)) → ℝ≥0∞)
      (G : EuclideanSpace ℝ (Fin 3) × ProbabilityMeasure (EuclideanSpace ℝ (Fin 3)) → ℝ≥0∞)
      (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 3))),
      IsAdmissibleWeight ψ ∧ IsAdmissibleWeight phi ∧
      IsAdmissibleRunningCost 0 1 3 L ∧ IsAdmissibleFinalCost 3 G ∧
      HasClosedSolutionGraph 0 1 zero_le_one F ∧
      (liftedSolutions 0 1 zero_le_one F μ).Nonempty ∧
      (∀ μ' : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 3)),
        (∀ η ∈ liftedSolutions 0 1 zero_le_one F μ',
          TauCeti.HasFiniteMoment 2 (η : Measure (PathSpace 0 1 3))) ∧
        IsCompact {w : TauCeti.WassersteinSpace 2 (PathSpace 0 1 3) |
          (w : ProbabilityMeasure (PathSpace 0 1 3)) ∈
            liftedSolutions 0 1 zero_le_one F μ'}) ∧
      (⨅ η ∈ liftedSolutions 0 1 zero_le_one F μ, totalCost 0 1 zero_le_one ψ phi L G η) = 0 ∧
      (∀ η ∈ liftedSolutions 0 1 zero_le_one F μ,
        0 < totalCost 0 1 zero_le_one ψ phi L G η) ∧
      ¬ ∃ η_opt : ProbabilityMeasure (PathSpace 0 1 3),
        IsOptimalMultiagentPlan 1 zero_le_one F ψ phi L G μ η_opt := by
  let ψ : ℝ → ℝ≥0∞ := fun _ ↦ 1
  let G : Euc 3 × ProbabilityMeasure (Euc 3) → ℝ≥0∞ := fun _ ↦ 0
  let μ : TauCeti.WassersteinSpace 2 (Euc 3) := diracW2 3
  have hψ : IsAdmissibleWeight ψ :=
    ⟨continuous_const.lowerSemicontinuous.lowerSemicontinuousOn _, fun _ _ _ _ _ ↦ le_rfl⟩
  have hG : IsAdmissibleFinalCost 3 G :=
    ⟨measurable_const,
      LowerSemicontinuous.isSeqLowerSemicontinuous continuous_const.lowerSemicontinuous⟩
  have h_mem_cone : ∀ γ ∈ coneSet, diracProba γ ∈ liftedSolutions 0 1 zero_le_one coneF μ :=
    fun γ hγ ↦ by
      rw [mem_liftedSolutions_coneF_dirac_iff]
      change Measure.dirac γ coneSetᶜ = 0
      rw [Measure.dirac_apply' _ isCompact_coneSet.isClosed.measurableSet.compl]; simp [hγ]
  have hS_ne : (liftedSolutions 0 1 zero_le_one coneF μ).Nonempty :=
    ⟨diracProba coneLimit, h_mem_cone coneLimit (Or.inl rfl)⟩
  have h_inf_zero :
      (⨅ η ∈ liftedSolutions 0 1 zero_le_one coneF μ,
        totalCost 0 1 zero_le_one ψ ψ coneL G η) = 0 := by
    refine le_antisymm ?_ bot_le
    refine le_of_tendsto_of_tendsto'
      (f := fun _ : ℕ ↦ ⨅ η ∈ liftedSolutions 0 1 zero_le_one coneF μ,
        totalCost 0 1 zero_le_one ψ ψ coneL G η)
      (g := fun n : ℕ ↦ ENNReal.ofReal (1 / Real.sqrt ((n : ℝ) + 1)))
      (tendsto_const_nhds (f := atTop)) ?_ fun n ↦ (iInf₂_le (diracProba (coneCurve (n + 1)))
        (h_mem_cone (coneCurve (n + 1)) (Or.inr ⟨n, rfl⟩))).trans
        (totalCost_coneL_dirac_coneCurve_le n)
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.tendsto 0 |>.comp (tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
  have h_pos : ∀ η ∈ liftedSolutions 0 1 zero_le_one coneF μ,
      0 < totalCost 0 1 zero_le_one ψ ψ coneL G η := fun η hη ↦ by
    have hcone_one : (η : Measure (PathSpace 0 1 3)) coneSet = 1 := by
      have hu := measure_add_measure_compl isCompact_coneSet.isClosed.measurableSet
        (μ := (η : Measure (PathSpace 0 1 3)))
      rw [measure_univ, (mem_liftedSolutions_coneF_dirac_iff η).mp hη, add_zero] at hu
      exact hu
    obtain ⟨γ₀, hγ₀K, hγ₀_pos⟩ : ∃ γ₀ ∈ coneSet, 0 < (η : Measure (PathSpace 0 1 3)) {γ₀} := by
      by_contra! hzero
      have hle_sum : (η : Measure (PathSpace 0 1 3)) coneSet = 0 := by
        rw [← Set.biUnion_of_singleton coneSet]
        exact (measure_biUnion_null_iff ((Set.countable_range _).insert _)).mpr
          fun γ hγ ↦ nonpos_iff_eq_zero.mp (hzero γ hγ)
      rw [hcone_one] at hle_sum; exact one_ne_zero hle_sum
    let I : PathSpace 0 1 3 → ℝ≥0∞ := fun γ ↦
      ∫⁻ t in Set.Icc (0 : ℝ) 1, if ht : t ∈ Set.Icc (0 : ℝ) 1 then
        ψ (multiplicity 0 1 ⟨t, ht⟩ (γ ⟨t, ht⟩) η) * coneL ⟨t, ht⟩ (γ ⟨t, ht⟩)
          (derivEval 0 1 zero_le_one ⟨t, ht⟩ γ) (evalPushforward 0 1 ⟨t, ht⟩ η) else 0
    have h_le_run : I γ₀ * (η : Measure (PathSpace 0 1 3)) {γ₀} ≤
        runningCost 0 1 zero_le_one ψ coneL η := by
      calc I γ₀ * (η : Measure (PathSpace 0 1 3)) {γ₀}
          = ∫⁻ γ, ({γ₀} : Set (PathSpace 0 1 3)).indicator (fun _ ↦ I γ₀) γ
              ∂(η : Measure (PathSpace 0 1 3)) := by
            rw [lintegral_indicator_const (measurableSet_singleton γ₀)]
        _ = ∫⁻ γ, ({γ₀} : Set (PathSpace 0 1 3)).indicator I γ
              ∂(η : Measure (PathSpace 0 1 3)) :=
            lintegral_congr fun γ ↦ by by_cases hγ : γ = γ₀ <;> simp [hγ]
        _ ≤ runningCost 0 1 zero_le_one ψ coneL η := by
            rw [runningCost_def]; exact lintegral_mono fun γ ↦ Set.indicator_le_self _ _ γ
    exact lt_of_lt_of_le (ENNReal.mul_pos (inner_coneL_pos_of_mem_coneSet hγ₀K η).ne'
      hγ₀_pos.ne') (h_le_run.trans (by rw [totalCost_def]; exact le_self_add))
  refine ⟨coneF, ψ, ψ, coneL, G, μ, hψ, hψ, isAdmissibleRunningCost_coneL, hG,
    hasClosedSolutionGraph_coneF, hS_ne, coneF_liftedSolutions_properties, h_inf_zero, h_pos, ?_⟩
  rintro ⟨η_opt, hη_opt⟩
  rcases (isOptimalMultiagentPlan_iff 1 zero_le_one coneF ψ ψ coneL G μ η_opt).mp hη_opt with
    ⟨hη_mem, hη_min⟩
  exact (h_pos η_opt hη_mem).not_ge (h_inf_zero ▸ le_iInf₂ fun η hη ↦ hη_min η hη)

end Papers.arxiv_2503_09168

end
