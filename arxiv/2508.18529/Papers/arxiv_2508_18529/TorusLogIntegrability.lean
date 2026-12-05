module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vignon Oussa, "Translation--Modulation
   Identities, Ergodic Log-Products and a Conditional Obstruction for Schwartz Functions",
   arXiv:2508.18529, https://arxiv.org/abs/2508.18529. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_18529.CosetTorusHaar

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Analysis.MvPolynomial.TorusGelfond.MahlerMeasure
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Logarithmic Trigonometric Integrability and Birkhoff Bounds on Monothetic Subgroups

Using the coset-torus Haar decomposition from `CosetTorusHaar`, this module establishes
harmonic-analytic integrability, zero-locus nullity, pointwise ergodic convergence, and upper
Birkhoff estimates for logarithmic trigonometric linear forms on
$H = \overline{\langle u \rangle} \subseteq (S^1)^n$ (`TauCeti.closedZpowers u`):

- **Logarithmic $L^1$ integrability and zero-locus nullity**: pulling back `torusLinearForm w`
  along each coset slice $\psi_r : \mathbb{T}^d \to H$ reduces $\lVert \mathrm{torusLinearForm}\,w\,
  (\psi_r(\theta)) \rVert$ to a multivariate polynomial modulo a unimodular monomial factor,
  yielding unconditional $L^1(\mu)$ integrability of $h \mapsto \log \lVert \sum_k w_k h_k \rVert$
  and $\mu$-nullity of its zero locus whenever it is nonvanishing along all integer powers of
  `torusExpVec y` (or non-identically-vanishing when $H$ is connected).
- **Truncated continuous observables, upper Birkhoff bounds, and a.e. Birkhoff convergence**:
  dominated convergence on the continuous truncations $\log \max(\lVert \cdot \rVert, e^{-M})$
  establishes unconditional eventual upper bounds on forward and backward Birkhoff averages along
  every nonvanishing orbit, while Birkhoff's pointwise ergodic theorem gives $\mu$-a.e. convergence
  to the space average.

## Main declarations

* `Papers.«arxiv-2508.18529».torusLinearForm`: trigonometric linear form on $(S^1)^n$.
* `Papers.«arxiv-2508.18529».integrable_log_norm_torusLinearForm`: unconditional $L^1(\mu)$
  integrability of $h \mapsto \log \lVert \mathrm{torusLinearForm}\,w\,h \rVert$.
* `Papers.«arxiv-2508.18529».haarProb_setOf_torusLinearForm_eq_zero_of_forall_zpow_ne_zero`,
  `Papers.«arxiv-2508.18529».haarProb_setOf_torusLinearForm_eq_zero_of_preconnectedSpace`:
  $\mu$-nullity of the zero locus on arbitrary and connected monothetic subgroups.
* `Papers.«arxiv-2508.18529».tendsto_integral_log_max_norm_torusLinearForm`,
  `Papers.«arxiv-2508.18529».eventually_birkhoffAverage_log_norm_torusLinearForm_lt`,
  `Papers.«arxiv-2508.18529».eventually_birkhoffAverage_invRotation_log_norm_torusLinearForm_lt`,
  `Papers.«arxiv-2508.18529».ae_tendsto_birkhoffAverage_log_norm_torusLinearForm`:
  truncated integral convergence, unconditional forward/backward Birkhoff upper bounds, and
  $\mu$-almost-everywhere Birkhoff convergence.

## Source correspondence

* `hrt.tex` (`arXiv:2508.18529`, 2025-12-13 revision, Section 2 and
  Section 3.1--3.2):
  - `\label{eq:p-A-representation}`, `\label{eq:phi-def}`, `\label{eq:C-def}` (lines 120--167):
    `torusLinearForm`, `integrable_log_norm_torusLinearForm`,
    `haarProb_setOf_torusLinearForm_eq_zero_of_forall_zpow_ne_zero`,
    `haarProb_setOf_torusLinearForm_eq_zero_of_preconnectedSpace`.
  - `\label{eq:Lyapunov}` and Section 3.1--3.2 upper Birkhoff estimates (lines 183--225):
    `tendsto_integral_log_max_norm_torusLinearForm`,
    `eventually_birkhoffAverage_log_norm_torusLinearForm_lt`,
    `eventually_birkhoffAverage_invRotation_log_norm_torusLinearForm_lt`,
    `ae_tendsto_birkhoffAverage_log_norm_torusLinearForm`.

## Formalization notes

* Zero-locus nullity on disconnected $H$ (lines 158--160): when $H = \overline{\langle u \rangle}$
  is disconnected (for example $u = (1, -1) \in (S^1)^2$, $H = \{(1, 1), (1, -1)\}$), a
  trigonometric linear form such as $h_1 + h_2$ can be nonzero at $(1, 1)$ while vanishing on the
  entire coset component $\{(1, -1)\}$ of $\mu$-measure $1/2$. Non-identically-vanishing on $H$
  suffices when $H$ is connected
  (`haarProb_setOf_torusLinearForm_eq_zero_of_preconnectedSpace`), while in general nonvanishing
  along all integer powers $u^j$
  (`haarProb_setOf_torusLinearForm_eq_zero_of_forall_zpow_ne_zero`, which holds whenever
  $\xi \in \Theta_{\widehat{f}}$) guarantees nonvanishing on every coset component of $H$ and hence
  $\mu$-nullity of the zero locus.
* Upper-semicontinuous Birkhoff passage in `\label{eq:Lyapunov}` (lines 183--190): unique ergodicity
  applies directly to continuous observables in $C(H, \mathbb{R})$, whereas
  $\varphi_\xi(h) = \log \lvert \langle e^{\xi A} h c, \mathbf{1} \rangle \rvert$ has logarithmic
  singularities at zeros of the trigonometric polynomial on $H$. Truncating from below via
  $\log \max(\lvert \cdot \rvert, e^{-M})$ yields continuous majorants whose space averages
  converge to $C(\xi)$ by dominated convergence, establishing the unconditional upper Birkhoff
  bounds used in the $C(\xi) < 0$ exponential-growth argument.
-/

@[expose] public section
noncomputable section

open Filter Set Function MeasureTheory
open scoped Topology ENNReal

namespace Papers.arxiv_2508_18529

/-! ### Trigonometric linear forms, log-integrability, and zero-locus nullity -/

section TorusLinearForm

/-- The trigonometric linear form $z \mapsto \sum_{k=1}^n w_k z_k$ on $(S^1)^n$ with complex
coefficients $w \in \mathbb{C}^n$. -/
noncomputable def torusLinearForm {n : ℕ} (w : Fin n → ℂ) (z : Fin n → Circle) : ℂ :=
  ∑ k, w k * (z k : ℂ)

/-- Definitional formula for `torusLinearForm`. -/
lemma torusLinearForm_def {n : ℕ} (w : Fin n → ℂ) (z : Fin n → Circle) :
    torusLinearForm w z = ∑ k, w k * (z k : ℂ) :=
  rfl

/-- Evaluation of `torusLinearForm w` at $z \in (S^1)^n$. -/
@[simp, grind =]
lemma torusLinearForm_apply {n : ℕ} (w : Fin n → ℂ) (z : Fin n → Circle) :
    torusLinearForm w z = ∑ k, w k * (z k : ℂ) :=
  rfl

/-- Continuity of `torusLinearForm w` on $(S^1)^n$. -/
@[fun_prop]
theorem continuous_torusLinearForm {n : ℕ} (w : Fin n → ℂ) :
    Continuous (torusLinearForm w) := by
  unfold torusLinearForm
  fun_prop

private lemma measure_finset_sum_apply {X ι : Type*} [MeasurableSpace X] (s : Finset ι)
    (μ : ι → Measure X) (A : Set X) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.sum_cons, FunLike.coe_add, Pi.add_apply, ih, Finset.sum_cons]

private lemma integrable_finset_sum_measure' {X ι : Type*} [MeasurableSpace X] (s : Finset ι)
    (μ : ι → Measure X) {f : X → ℝ} (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add_measure
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma exists_mvPolynomial_norm_eq_on_coset {n d : ℕ} (w : Fin n → ℂ)
    (c : Fin n → Circle) (m : Fin n → Fin d → ℤ) (ψ : UnitAddTorus (Fin d) → Fin n → Circle)
    (hψ : ∀ (θ : UnitAddTorus (Fin d)) (k : Fin n),
      (ψ θ k : ℂ) = (c k : ℂ) * ∏ r : Fin d, (fourier 1 (θ r)) ^ (m k r)) :
    ∃ Q : MvPolynomial (Fin d) ℂ,
      ∀ θ : UnitAddTorus (Fin d),
        ‖MvPolynomial.toUnitAddTorus (Fin d) Q θ‖ = ‖torusLinearForm w (ψ θ)‖ := by
  let M : Fin d → ℕ := fun r ↦ Finset.univ.sup fun k : Fin n ↦ (-m k r).toNat
  have hM_nonneg : ∀ (k : Fin n) (r : Fin d), 0 ≤ m k r + (M r : ℤ) := fun k r ↦ by
    have hle : (-m k r).toNat ≤ M r :=
      Finset.le_sup (f := fun j : Fin n ↦ (-m j r).toNat) (Finset.mem_univ k)
    omega
  let ePos : Fin n → Fin d → ℕ := fun k r ↦ (m k r + (M r : ℤ)).toNat
  have hePos : ∀ (k : Fin n) (r : Fin d), (ePos k r : ℤ) = m k r + (M r : ℤ) := fun k r ↦
    Int.toNat_of_nonneg (hM_nonneg k r)
  let Q : MvPolynomial (Fin d) ℂ :=
    ∑ k : Fin n, MvPolynomial.C (w k * (c k : ℂ)) * ∏ r : Fin d, MvPolynomial.X r ^ ePos k r
  refine ⟨Q, fun θ ↦ ?_⟩
  have hQ_eval : MvPolynomial.toUnitAddTorus (Fin d) Q θ =
      (∏ r : Fin d, (fourier 1 (θ r)) ^ M r) * torusLinearForm w (ψ θ) := by
    rw [MvPolynomial.toUnitAddTorus_apply, torusLinearForm_apply, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, MvPolynomial.eval_C, map_prod, hψ θ k]
    have hprod_split : (∏ r : Fin d, MvPolynomial.eval (fun i ↦ fourier 1 (θ i))
        (MvPolynomial.X r ^ ePos k r)) =
        (∏ r : Fin d, (fourier 1 (θ r)) ^ (m k r)) * ∏ r : Fin d, (fourier 1 (θ r)) ^ M r := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      have hne : fourier 1 (θ r) ≠ 0 := by
        rw [fourier_one]
        exact Circle.coe_ne_zero _
      rw [map_pow, MvPolynomial.eval_X, ← zpow_natCast (fourier 1 (θ r)) (ePos k r),
        hePos k r, zpow_add₀ hne, zpow_natCast]
    rw [hprod_split]
    ring
  rw [hQ_eval, norm_mul, norm_prod, Finset.prod_eq_one fun r _ ↦ by
    rw [norm_pow, fourier_one, Circle.norm_coe, one_pow], one_mul]

/-- **Unconditional $L^1$ log-integrability on a monothetic torus subgroup**: for every coefficient
vector $w \in \mathbb{C}^n$ and frequency vector $y \in \mathbb{R}^n$, the logarithmic observable
$h \mapsto \log \lVert \sum_{k=1}^n w_k h_k \rVert$ is integrable with respect to
`TauCeti.haarProb (TauCeti.closedZpowers (torusExpVec y))`. -/
theorem integrable_log_norm_torusLinearForm {n : ℕ} (w : Fin n → ℂ) (y : Fin n → ℝ) :
    Integrable
      (fun h : TauCeti.closedZpowers (torusExpVec y) ↦ Real.log ‖torusLinearForm w h.1‖)
      (TauCeti.haarProb (TauCeti.closedZpowers (torusExpVec y))) := by
  obtain ⟨d, q, hq_pos, m, ψ, hψ_cont, hψ_eval, _, _, hμ_eq⟩ := exists_coset_torus_haar_decomp y
  let F : TauCeti.closedZpowers (torusExpVec y) → ℝ :=
    fun h ↦ Real.log ‖torusLinearForm w h.1‖
  have hF_meas : Measurable F :=
    Real.measurable_log.comp
      ((continuous_torusLinearForm w).comp continuous_subtype_val).norm.measurable
  rw [hμ_eq]
  have hq_inv_ne_top : ((q : ℝ≥0∞)⁻¹) ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hq_pos.ne')
  refine Integrable.smul_measure ?_ hq_inv_ne_top
  refine integrable_finset_sum_measure' Finset.univ _ fun rem _ ↦ ?_
  rw [integrable_map_measure hF_meas.aestronglyMeasurable (hψ_cont rem).aemeasurable]
  obtain ⟨Q, hQ_norm⟩ := exists_mvPolynomial_norm_eq_on_coset w
    (fun k ↦ torusExpVec y k ^ rem.1) m (fun θ ↦ (ψ rem θ).1) (hψ_eval rem)
  have hcongr : F ∘ ψ rem = fun θ : UnitAddTorus (Fin d) ↦
      Real.log ‖MvPolynomial.toUnitAddTorus (Fin d) Q θ‖ := by
    ext θ
    dsimp only [Function.comp_apply, F]
    rw [hQ_norm θ]
  rw [hcongr]
  by_cases hQ : Q = 0
  · subst hQ
    simp
  · exact MvPolynomial.integrable_log_norm_toUnitAddTorus hQ

private lemma measure_pushforward_zero_locus_eq_zero {n d q : ℕ} {w : Fin n → ℂ} {y : Fin n → ℝ}
    {m : Fin n → Fin d → ℤ}
    {ψ : Fin q → UnitAddTorus (Fin d) → TauCeti.closedZpowers (torusExpVec y)}
    (hψ_cont : ∀ rem : Fin q, Continuous (ψ rem))
    (hψ_eval : ∀ (rem : Fin q) (θ : UnitAddTorus (Fin d)) (k : Fin n),
      ((ψ rem θ).1 k : ℂ) = ((torusExpVec y k ^ rem.1 : Circle) : ℂ) *
        ∏ r : Fin d, (fourier 1 (θ r)) ^ (m k r))
    (hμ_eq : TauCeti.haarProb (TauCeti.closedZpowers (torusExpVec y)) =
      ((q : ℝ≥0∞)⁻¹) • ∑ rem : Fin q, (volume : Measure (UnitAddTorus (Fin d))).map (ψ rem))
    (hnz_coset : ∀ rem : Fin q, ∃ θ : UnitAddTorus (Fin d), torusLinearForm w (ψ rem θ).1 ≠ 0) :
    TauCeti.haarProb (TauCeti.closedZpowers (torusExpVec y))
      {h | torusLinearForm w h.1 = 0} = 0 := by
  let Z : Set (TauCeti.closedZpowers (torusExpVec y)) := {h | torusLinearForm w h.1 = 0}
  have hZ_meas : MeasurableSet Z :=
    (isClosed_eq ((continuous_torusLinearForm w).comp continuous_subtype_val)
      continuous_const).measurableSet
  change TauCeti.haarProb (TauCeti.closedZpowers (torusExpVec y)) Z = 0
  rw [hμ_eq]
  simp only [smul_apply, measure_finset_sum_apply, smul_eq_mul]
  suffices hsum : ∀ rem : Fin q,
      ((volume : Measure (UnitAddTorus (Fin d))).map (ψ rem)) Z = 0 by
    simp [hsum]
  intro rem
  rw [Measure.map_apply (hψ_cont rem).measurable hZ_meas]
  obtain ⟨Q, hQ_norm⟩ := exists_mvPolynomial_norm_eq_on_coset w
    (fun k ↦ torusExpVec y k ^ rem.1) m (fun θ ↦ (ψ rem θ).1) (hψ_eval rem)
  obtain ⟨θ₀, hθ₀⟩ := hnz_coset rem
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    have h0 := hQ_norm θ₀
    simp only [hQ0, map_zero, ContinuousMap.coe_zero, Pi.zero_apply, norm_zero] at h0
    exact hθ₀ (norm_eq_zero.mp h0.symm)
  have hpre :
      ψ rem ⁻¹' Z = {θ : UnitAddTorus (Fin d) | MvPolynomial.toUnitAddTorus (Fin d) Q θ = 0} := by
    ext θ
    simp only [Z, Set.mem_preimage, Set.mem_ofPred_eq]
    rw [← norm_eq_zero, ← hQ_norm θ, norm_eq_zero]
  rw [hpre]
  exact MvPolynomial.volume_setOfPred_toUnitAddTorus_eq_zero hQ_ne

/-- **Zero-locus nullity from two-sided orbit nonvanishing**: if the trigonometric linear form
$\sum_k w_k z_k$ never vanishes along the two-sided generator orbit $\{(\mathrm{torusExpVec}\,y)^j :
j \in \mathbb{Z}\}$, then its zero locus in `TauCeti.closedZpowers (torusExpVec y)` has
`TauCeti.haarProb` measure zero. -/
theorem haarProb_setOf_torusLinearForm_eq_zero_of_forall_zpow_ne_zero {n : ℕ}
    {w : Fin n → ℂ} {y : Fin n → ℝ}
    (hnz : ∀ j : ℤ, torusLinearForm w ((torusExpVec y) ^ j) ≠ 0) :
    TauCeti.haarProb (TauCeti.closedZpowers (torusExpVec y))
      {h | torusLinearForm w h.1 = 0} = 0 := by
  obtain ⟨d, q, _, m, ψ, hψ_cont, hψ_eval, hψ_zero, _, hμ_eq⟩ := exists_coset_torus_haar_decomp y
  exact measure_pushforward_zero_locus_eq_zero hψ_cont hψ_eval hμ_eq fun rem ↦
    ⟨0, by rw [hψ_zero rem]; exact hnz (rem.1 : ℤ)⟩

/-- **Zero-locus nullity on connected monothetic subgroups**: when
`TauCeti.closedZpowers (torusExpVec y)` is preconnected, the zero locus of `torusLinearForm w` has
`TauCeti.haarProb` measure zero as soon as `torusLinearForm w` is nonzero at at least one point of
the subgroup. -/
theorem haarProb_setOf_torusLinearForm_eq_zero_of_preconnectedSpace {n : ℕ}
    {w : Fin n → ℂ} {y : Fin n → ℝ}
    [hprec : PreconnectedSpace (TauCeti.closedZpowers (torusExpVec y))]
    (hne : ∃ h : TauCeti.closedZpowers (torusExpVec y), torusLinearForm w h.1 ≠ 0) :
    TauCeti.haarProb (TauCeti.closedZpowers (torusExpVec y))
      {h | torusLinearForm w h.1 = 0} = 0 := by
  obtain ⟨d, q, _, m, ψ, hψ_cont, hψ_eval, _, hψ_surj, hμ_eq⟩ := exists_coset_torus_haar_decomp y
  obtain ⟨h₀, hh₀⟩ := hne
  exact measure_pushforward_zero_locus_eq_zero hψ_cont hψ_eval hμ_eq fun rem ↦ by
    obtain ⟨θ₀, hθ₀⟩ := hψ_surj hprec rem h₀
    exact ⟨θ₀, by rwa [hθ₀]⟩

end TorusLinearForm

/-! ### Truncated continuous observables, Birkhoff upper bounds, and a.e. convergence -/

section BirkhoffEstimates

private def truncatedLogTorusLinearForm {n : ℕ} (w : Fin n → ℂ) (y : Fin n → ℝ) (M : ℕ) :
    C(TauCeti.closedZpowers (torusExpVec y), ℝ) where
  toFun h := Real.log (max ‖torusLinearForm w h.1‖ (Real.exp (-(M : ℝ))))
  continuous_toFun := by
    refine Continuous.log ?_ fun h ↦ ?_
    · exact (((continuous_torusLinearForm w).comp continuous_subtype_val).norm).max continuous_const
    · exact ((Real.exp_pos _).trans_le (le_max_right _ _)).ne'

/-- **Dominated convergence of truncated logarithmic space averages**: when the zero locus of
`torusLinearForm w` on `TauCeti.closedZpowers (torusExpVec y)` has `TauCeti.haarProb` measure zero,
the integrals of the continuous truncations $h \mapsto \log \max(\lVert \sum_k w_k h_k \rVert,
e^{-M})$ converge as $M \to \infty$ to $\int_H \log \lVert \sum_k w_k h_k \rVert\, d\mu$. -/
theorem tendsto_integral_log_max_norm_torusLinearForm {n : ℕ} {w : Fin n → ℂ} {y : Fin n → ℝ}
    (hnull : TauCeti.haarProb (TauCeti.closedZpowers (torusExpVec y))
      {h | torusLinearForm w h.1 = 0} = 0) :
    Tendsto
      (fun M : ℕ ↦ ∫ h, Real.log (max ‖torusLinearForm w h.1‖ (Real.exp (-(M : ℝ))))
        ∂TauCeti.haarProb (TauCeti.closedZpowers (torusExpVec y)))
      atTop
      (𝓝 (∫ h, Real.log ‖torusLinearForm w h.1‖
        ∂TauCeti.haarProb (TauCeti.closedZpowers (torusExpVec y)))) := by
  have hae_ne : ∀ᵐ h ∂TauCeti.haarProb (TauCeti.closedZpowers (torusExpVec y)),
      torusLinearForm w h.1 ≠ 0 :=
    compl_mem_ae_iff.mpr hnull
  refine tendsto_integral_of_dominated_convergence
    (fun h ↦ |Real.log ‖torusLinearForm w h.1‖|) ?_ ?_ ?_ ?_
  · exact fun M ↦ (truncatedLogTorusLinearForm w y M).continuous.aestronglyMeasurable
  · exact (integrable_log_norm_torusLinearForm w y).abs
  · intro M
    filter_upwards [hae_ne] with h hh
    rw [Real.norm_eq_abs]
    set r : ℝ := ‖torusLinearForm w h.1‖
    set δ : ℝ := Real.exp (-(M : ℝ))
    have hr_pos : 0 < r := norm_pos_iff.mpr hh
    have hδ_pos : 0 < δ := Real.exp_pos _
    have hδ_le_one : δ ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg M))
    rcases le_or_gt δ r with hle | hlt
    · rw [max_eq_left hle]
    · rw [max_eq_right hlt.le]
      have hlog_δ_nonpos : Real.log δ ≤ 0 := Real.log_nonpos hδ_pos.le hδ_le_one
      have hlog_r_le : Real.log r ≤ Real.log δ := Real.log_le_log hr_pos hlt.le
      rw [abs_of_nonpos hlog_δ_nonpos, abs_of_nonpos (hlog_r_le.trans hlog_δ_nonpos)]
      linarith
  · filter_upwards [hae_ne] with h hh
    have hr_pos : 0 < ‖torusLinearForm w h.1‖ := norm_pos_iff.mpr hh
    have hexp_zero : Tendsto (fun M : ℕ ↦ Real.exp (-(M : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hexp_zero.eventually (gt_mem_nhds hr_pos)] with M hM
    rw [max_eq_left hM.le]

private lemma eventually_birkhoffAverage_log_norm_lt_of_tendstoUniformly {n : ℕ}
    {w : Fin n → ℂ} {y : Fin n → ℝ}
    {T : TauCeti.closedZpowers (torusExpVec y) → TauCeti.closedZpowers (torusExpVec y)}
    (htend : ∀ f : C(TauCeti.closedZpowers (torusExpVec y), ℝ),
      TendstoUniformly (fun k h ↦ birkhoffAverage ℝ T f k h)
        (fun _ ↦ ∫ h, f h ∂TauCeti.haarProb (TauCeti.closedZpowers (torusExpVec y))) atTop)
    {h₀ : TauCeti.closedZpowers (torusExpVec y)} {ε : ℝ}
    (hnull : TauCeti.haarProb (TauCeti.closedZpowers (torusExpVec y))
      {h | torusLinearForm w h.1 = 0} = 0)
    (horb : ∀ j : ℕ, torusLinearForm w ((T^[j] h₀).1) ≠ 0) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      birkhoffAverage ℝ T (fun h ↦ Real.log ‖torusLinearForm w h.1‖) N h₀ <
        (∫ h, Real.log ‖torusLinearForm w h.1‖
          ∂TauCeti.haarProb (TauCeti.closedZpowers (torusExpVec y))) + ε := by
  set C : ℝ := ∫ h, Real.log ‖torusLinearForm w h.1‖
    ∂TauCeti.haarProb (TauCeti.closedZpowers (torusExpVec y))
  have hlim := tendsto_integral_log_max_norm_torusLinearForm hnull
  have hevM : ∀ᶠ M : ℕ in atTop,
      (∫ h, truncatedLogTorusLinearForm w y M h
        ∂TauCeti.haarProb (TauCeti.closedZpowers (torusExpVec y))) < C + ε / 2 :=
    hlim.eventually (gt_mem_nhds (by linarith))
  obtain ⟨M, hM⟩ := hevM.exists
  have hMC : (∫ h, truncatedLogTorusLinearForm w y M h
      ∂TauCeti.haarProb (TauCeti.closedZpowers (torusExpVec y))) < C + ε := by linarith
  have hpt : Tendsto (fun N : ℕ ↦ birkhoffAverage ℝ T (truncatedLogTorusLinearForm w y M) N h₀)
      atTop (𝓝 (∫ h, truncatedLogTorusLinearForm w y M h
        ∂TauCeti.haarProb (TauCeti.closedZpowers (torusExpVec y)))) :=
    (htend (truncatedLogTorusLinearForm w y M)).tendsto_at h₀
  filter_upwards [hpt.eventually (gt_mem_nhds hMC)] with N hN
  refine lt_of_le_of_lt ?_ hN
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg N))
  exact Real.log_le_log (norm_pos_iff.mpr (horb j)) (le_max_left _ _)

/-- **Forward Birkhoff upper bound**: if the zero locus of `torusLinearForm w` has
`TauCeti.haarProb` measure zero and `torusLinearForm w` never vanishes along the forward orbit of
$h_0$ under `monotheticRotation (torusExpVec y)`, then for every $\varepsilon > 0$ the forward
Birkhoff averages of $h \mapsto \log \lVert \sum_k w_k h_k \rVert$ at $h_0$ are eventually strictly
bounded above by $\int_H \log \lVert \sum_k w_k h_k \rVert\, d\mu + \varepsilon$. -/
theorem eventually_birkhoffAverage_log_norm_torusLinearForm_lt {n : ℕ} {w : Fin n → ℂ}
    {y : Fin n → ℝ} {h₀ : TauCeti.closedZpowers (torusExpVec y)} {ε : ℝ}
    (hnull : TauCeti.haarProb (TauCeti.closedZpowers (torusExpVec y))
      {h | torusLinearForm w h.1 = 0} = 0)
    (horb : ∀ j : ℕ, torusLinearForm w (((monotheticRotation (torusExpVec y))^[j] h₀).1) ≠ 0)
    (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      birkhoffAverage ℝ (monotheticRotation (torusExpVec y))
        (fun h ↦ Real.log ‖torusLinearForm w h.1‖) N h₀ <
        (∫ h, Real.log ‖torusLinearForm w h.1‖
          ∂TauCeti.haarProb (TauCeti.closedZpowers (torusExpVec y))) + ε :=
  eventually_birkhoffAverage_log_norm_lt_of_tendstoUniformly
    (tendstoUniformly_birkhoffAverage_monotheticRotation (torusExpVec y)) hnull horb hε

/-- **Backward Birkhoff upper bound**: if the zero locus of `torusLinearForm w` has
`TauCeti.haarProb` measure zero and `torusLinearForm w` never vanishes along the backward orbit of
$h_0$ under `monotheticInvRotation (torusExpVec y)`, then for every $\varepsilon > 0$ the backward
Birkhoff averages of $h \mapsto \log \lVert \sum_k w_k h_k \rVert$ at $h_0$ are eventually strictly
bounded above by $\int_H \log \lVert \sum_k w_k h_k \rVert\, d\mu + \varepsilon$. -/
theorem eventually_birkhoffAverage_invRotation_log_norm_torusLinearForm_lt {n : ℕ}
    {w : Fin n → ℂ} {y : Fin n → ℝ} {h₀ : TauCeti.closedZpowers (torusExpVec y)} {ε : ℝ}
    (hnull : TauCeti.haarProb (TauCeti.closedZpowers (torusExpVec y))
      {h | torusLinearForm w h.1 = 0} = 0)
    (horb : ∀ j : ℕ, torusLinearForm w (((monotheticInvRotation (torusExpVec y))^[j] h₀).1) ≠ 0)
    (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      birkhoffAverage ℝ (monotheticInvRotation (torusExpVec y))
        (fun h ↦ Real.log ‖torusLinearForm w h.1‖) N h₀ <
        (∫ h, Real.log ‖torusLinearForm w h.1‖
          ∂TauCeti.haarProb (TauCeti.closedZpowers (torusExpVec y))) + ε :=
  eventually_birkhoffAverage_log_norm_lt_of_tendstoUniformly
    (tendstoUniformly_birkhoffAverage_monotheticInvRotation (torusExpVec y)) hnull horb hε

/-- **Pointwise ergodic convergence for `torusLinearForm`**: for
`TauCeti.haarProb (TauCeti.closedZpowers (torusExpVec y))`-almost every $h \in H$, the forward
Birkhoff averages of $h' \mapsto \log \lVert \sum_k w_k h'_k \rVert$ under
`monotheticRotation (torusExpVec y)` converge to $\int_H \log \lVert \sum_k w_k h'_k \rVert\, d\mu$.
-/
theorem ae_tendsto_birkhoffAverage_log_norm_torusLinearForm {n : ℕ} (w : Fin n → ℂ)
    (y : Fin n → ℝ) :
    ∀ᵐ h ∂TauCeti.haarProb (TauCeti.closedZpowers (torusExpVec y)),
      Tendsto
        (fun N : ℕ ↦ birkhoffAverage ℝ (monotheticRotation (torusExpVec y))
          (fun h' ↦ Real.log ‖torusLinearForm w h'.1‖) N h)
        atTop
        (𝓝 (∫ h', Real.log ‖torusLinearForm w h'.1‖
          ∂TauCeti.haarProb (TauCeti.closedZpowers (torusExpVec y)))) :=
  (ergodic_monotheticRotation (torusExpVec y)).ae_tendsto_birkhoffAverage_integral
    (integrable_log_norm_torusLinearForm w y)

end BirkhoffEstimates

end Papers.arxiv_2508_18529

end
