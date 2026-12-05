module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Antonio Bueno, Rafael
   López, "Extension of a problem of Euler in $\mathbb{H}^2$ and in $\mathbb{S}^2$",
   arXiv:2510.00544, https://arxiv.org/abs/2510.00544. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.Maps.Proper.Basic
public import Papers.arxiv_2510_00544.Hyperbolic.ConstCurvature

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Maximum Principle, Closed Stationary Curves, and Unboundedness in the Hyperbolic Plane

Formalizes Section 2.3 of `arXiv:2510.00544v1`: the weighted curvature `hypWeightedCurvature` for
the radial density `e^φ = dist(·, hypNorthPole)^α`, the gradient identity for `α * log dist`,
orientation reversal symmetries, weighted curvature of centered circles, the comparison and local
coincidence maximum principle in `HypPlane`, distance extremum bounds via circle contact, the
classification of closed `α`-stationary curves as centered circles, and unboundedness for
`-1 ≤ α`.

## Main declarations

- `hypWeightedCurvature`, `hypWeightedCurvature_def`, `hasDerivAt_alpha_mul_log_dist`,
  `hypWeightedCurvature_eq_zero_iff_stationary`
- `hypSpeed_comp_sub`, `hypInwardNormal_comp_sub`, `hypCurvature_comp_sub`,
  `hypWeightedCurvature_comp_sub`, `isHyperbolicStationaryOn_comp_sub_iff`,
  `isHyperbolicStationary_comp_sub_iff`
- `hypWeightedCurvature_circle_inward`, `hypWeightedCurvature_circle_outward`
- `HypLiesAbove`, `hypLiesAbove_def`, `hyp_maximumPrinciple_le`,
  `hyp_maximumPrinciple_eq_of_const_weightedCurvature`
- `hyp_alpha_le_of_localMax_dist`, `hyp_alpha_ge_of_localMin_dist`
- `hyperbolic_closed_stationary_eq_circle`
- `hyperbolic_stationary_unbounded_of_isClosed_image`,
  `hyperbolic_stationary_unbounded_of_proper_punctured`, `hyperbolic_stationary_unbounded_of_proper`

## Source correspondence

Read against `stationary-curves-s2h2-submission.tex`
(`arXiv:2510.00544v1`), Section 2.3 (lines 289–341):
- `\eqref{eq11}`, `\eqref{kk}`, and gradient derivation: `hypWeightedCurvature`,
  `hasDerivAt_alpha_mul_log_dist`, `hypWeightedCurvature_eq_zero_iff_stationary`,
  `hypWeightedCurvature_circle_inward`, `hypWeightedCurvature_circle_outward`.
- Proposition (maximum principle): `HypLiesAbove`, `hyp_maximumPrinciple_le`,
  `hyp_maximumPrinciple_eq_of_const_weightedCurvature`.
- Circle contact bounds: `hyp_alpha_le_of_localMax_dist`, `hyp_alpha_ge_of_localMin_dist`.
- Theorem `t1`: `hyperbolic_closed_stationary_eq_circle`.
- Corollary (unboundedness for `α ≥ -1`): `hyperbolic_stationary_unbounded_of_isClosed_image`,
  `hyperbolic_stationary_unbounded_of_proper_punctured`,
  `hyperbolic_stationary_unbounded_of_proper`.
-/

@[expose] public section

namespace Papers.arxiv_2510_00544

open Filter Metric Set Topology
open scoped ContDiff InnerProductSpace

/-! ### Local Lorentzian, analytic, and compactness helpers -/

private lemma lorentzSpace_ext {p q : LorentzSpace}
    (h1 : p.1 = q.1) (h20 : p.2 0 = q.2 0) (h21 : p.2 1 = q.2 1) : p = q :=
  Prod.ext h1 (by ext i; fin_cases i <;> assumption)

private lemma lorentzForm_plane (p q : LorentzSpace) :
    TauCeti.lorentzForm p q = p.2 0 * q.2 0 + p.2 1 * q.2 1 - p.1 * q.1 := by
  rw [TauCeti.lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma lorentzCross_neg_left (x y : LorentzSpace) :
    TauCeti.Hyperboloid.lorentzCross (-x) y = -TauCeti.Hyperboloid.lorentzCross x y := by
  rw [← neg_one_smul ℝ x, TauCeti.Hyperboloid.lorentzCross_smul_left, neg_one_smul]

private lemma hasDerivAt_lorentzForm {f g : ℝ → LorentzSpace} {f' g' : LorentzSpace} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ TauCeti.lorentzForm (f s) (g s))
      (TauCeti.lorentzForm f' (g t) + TauCeti.lorentzForm (f t) g') t :=
  ((TauCeti.lorentzForm (E := EuclideanSpace ℝ (Fin 2))).hasFDerivAt.comp_hasDerivAt t
    hf).clm_apply hg

private lemma deriv_data_of_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {t : ℝ} (hf : ContDiffAt ℝ 2 f t) :
    (∀ᶠ s in 𝓝 t, DifferentiableAt ℝ f s) ∧ DifferentiableAt ℝ (deriv f) t := by
  obtain ⟨f', ⟨s, hs, hff'⟩, hf'⟩ := contDiffAt_succ_iff_hasFDerivAt.mp hf
  exact ⟨Filter.eventually_of_mem hs fun y hy ↦ (hff' y hy).differentiableAt,
    ((hf'.differentiableAt one_ne_zero).clm_apply (differentiableAt_const 1)).congr_of_eventuallyEq
      (Filter.eventually_of_mem hs fun y hy ↦ (hff' y hy).hasDerivAt.deriv)⟩

private lemma contDiffAt_comp_sub_iff (γ : ℝ → HypPlane) (c t : ℝ) :
    ContDiffAt ℝ 2 (fun s ↦ (γ (c - s)).toHyperboloid.1) t ↔
      ContDiffAt ℝ 2 (fun s ↦ (γ s).toHyperboloid.1) (c - t) := by
  constructor
  · intro h
    have h1 : ContDiffAt ℝ 2 (fun s ↦ (γ (c - s)).toHyperboloid.1) (c - (c - t)) := by
      simpa only [sub_sub_cancel] using h
    have h2 := h1.comp (c - t) ((contDiff_const.sub contDiff_id).contDiffAt (n := 2))
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp)
  · exact fun h ↦ h.comp t ((contDiff_const.sub contDiff_id).contDiffAt (n := 2))

private lemma lorentzForm_vel_pos_eq_zero {γ : ℝ → HypPlane} {t : ℝ}
    (hγ : DifferentiableAt ℝ (fun s ↦ (γ s).toHyperboloid.1) t) :
    TauCeti.lorentzForm (deriv (fun s ↦ (γ s).toHyperboloid.1) t) (γ t).toHyperboloid.1 = 0 := by
  have hconst : (fun r ↦ TauCeti.minkowskiNormSq (γ r).toHyperboloid.1) = fun _ ↦ (1 : ℝ) :=
    funext fun r ↦ (γ r).minkowskiNormSq_eq_one
  have hderiv := (TauCeti.hasFDerivAt_minkowskiNormSq (γ t).toHyperboloid.1).comp_hasDerivAt t
    hγ.hasDerivAt
  change HasDerivAt (fun r ↦ TauCeti.minkowskiNormSq (γ r).toHyperboloid.1) _ t at hderiv
  have hzero : deriv (fun r ↦ TauCeti.minkowskiNormSq (γ r).toHyperboloid.1) t = 0 := by
    rw [congrArg (fun f ↦ deriv f t) hconst]; simp
  rw [hderiv.deriv] at hzero
  have hzero' : (-2 : ℝ) * TauCeti.lorentzForm (γ t).toHyperboloid.1
      (deriv (fun r ↦ (γ r).toHyperboloid.1) t) = 0 := by simpa using hzero
  rw [TauCeti.lorentzForm_comm]; linarith

private lemma lorentzForm_vel_self_eq_speed_sq {γ : ℝ → HypPlane} {t : ℝ}
    (hγ : DifferentiableAt ℝ (fun s ↦ (γ s).toHyperboloid.1) t) :
    TauCeti.lorentzForm (deriv (fun s ↦ (γ s).toHyperboloid.1) t)
      (deriv (fun s ↦ (γ s).toHyperboloid.1) t) = hypSpeed γ t ^ 2 := by
  rw [hypSpeed_def, Real.sq_sqrt]
  set p := (γ t).toHyperboloid.1; set v := deriv (fun s ↦ (γ s).toHyperboloid.1) t
  have hp : p.1 ^ 2 = 1 + (p.2 0 ^ 2 + p.2 1 ^ 2) := by
    have h := (γ t).time_sq; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simpa only [Real.norm_eq_abs, sq_abs] using h
  have hpv : p.1 * v.1 = p.2 0 * v.2 0 + p.2 1 * v.2 1 := by
    have h := lorentzForm_vel_pos_eq_zero hγ; rw [lorentzForm_plane] at h; linarith
  rw [lorentzForm_plane]
  have hcs : (p.2 0 * v.2 0 + p.2 1 * v.2 1) ^ 2 ≤
      (p.2 0 ^ 2 + p.2 1 ^ 2) * (v.2 0 ^ 2 + v.2 1 ^ 2) := by
    nlinarith [sq_nonneg (p.2 0 * v.2 1 - p.2 1 * v.2 0)]
  have hlt : p.1 ^ 2 * v.1 ^ 2 ≤ p.1 ^ 2 * (v.2 0 ^ 2 + v.2 1 ^ 2) :=
    calc p.1 ^ 2 * v.1 ^ 2 = (p.1 * v.1) ^ 2 := by ring
      _ = (p.2 0 * v.2 0 + p.2 1 * v.2 1) ^ 2 := by rw [hpv]
      _ ≤ (p.2 0 ^ 2 + p.2 1 ^ 2) * (v.2 0 ^ 2 + v.2 1 ^ 2) := hcs
      _ ≤ (1 + (p.2 0 ^ 2 + p.2 1 ^ 2)) * (v.2 0 ^ 2 + v.2 1 ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = p.1 ^ 2 * (v.2 0 ^ 2 + v.2 1 ^ 2) := by rw [hp]
  have hp1_pos : 0 < p.1 ^ 2 := by nlinarith [sq_nonneg (p.2 0), sq_nonneg (p.2 1)]
  nlinarith

private lemma lorentzForm_secondDeriv_pos {γ : ℝ → HypPlane} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 (fun s ↦ (γ s).toHyperboloid.1) t) :
    TauCeti.lorentzForm (deriv (deriv (fun s ↦ (γ s).toHyperboloid.1)) t)
      (γ t).toHyperboloid.1 = -(hypSpeed γ t ^ 2) := by
  obtain ⟨hd1, hd2⟩ := deriv_data_of_contDiffAt hγ
  have hderiv := hasDerivAt_lorentzForm hd2.hasDerivAt hd1.self_of_nhds.hasDerivAt
  have hzero : deriv (fun s ↦ TauCeti.lorentzForm (deriv (fun r ↦ (γ r).toHyperboloid.1) s)
      (γ s).toHyperboloid.1) t = 0 := by
    rw [Filter.EventuallyEq.deriv_eq (hd1.mono fun s hs ↦ lorentzForm_vel_pos_eq_zero hs)]; simp
  rw [hderiv.deriv, lorentzForm_vel_self_eq_speed_sq hd1.self_of_nhds] at hzero; linarith

private lemma hypFrame_orthonormal {γ : ℝ → HypPlane} {t : ℝ}
    (hγ : DifferentiableAt ℝ (fun s ↦ (γ s).toHyperboloid.1) t) (hsp : hypSpeed γ t ≠ 0) :
    let p := (γ t).toHyperboloid.1
    let T := (hypSpeed γ t)⁻¹ • deriv (fun s ↦ (γ s).toHyperboloid.1) t
    let n := hypInwardNormal γ t
    TauCeti.lorentzForm p p = -1 ∧ TauCeti.lorentzForm T T = 1 ∧ TauCeti.lorentzForm n n = 1 ∧
      TauCeti.lorentzForm p T = 0 ∧ TauCeti.lorentzForm p n = 0 ∧
      TauCeti.lorentzForm T n = 0 := by
  refine ⟨(γ t).lorentzForm_self_eq_neg_one, ?_,
    TauCeti.Hyperboloid.isSpacelikeUnit_iff.mp (isSpacelikeUnit_hypInwardNormal hγ hsp),
    ?_, ?_, ?_⟩
  · simp only [map_smul, smul_apply, smul_eq_mul, lorentzForm_vel_self_eq_speed_sq hγ]
    field_simp [hsp]
  · rw [map_smul, smul_eq_mul, TauCeti.lorentzForm_comm,
      lorentzForm_vel_pos_eq_zero hγ, mul_zero]
  · rw [TauCeti.lorentzForm_comm]; exact lorentzForm_hypInwardNormal_pos γ t
  · simp only [map_smul, smul_apply, smul_eq_mul, TauCeti.lorentzForm_comm _ (hypInwardNormal γ t),
      lorentzForm_hypInwardNormal_vel γ t, mul_zero]

private lemma eq_zero_of_lorentzForm_orthonormal_eq_zero {e₀ e₁ e₂ u : LorentzSpace}
    (h00 : TauCeti.lorentzForm e₀ e₀ = -1) (h11 : TauCeti.lorentzForm e₁ e₁ = 1)
    (h22 : TauCeti.lorentzForm e₂ e₂ = 1) (h01 : TauCeti.lorentzForm e₀ e₁ = 0)
    (h02 : TauCeti.lorentzForm e₀ e₂ = 0) (h12 : TauCeti.lorentzForm e₁ e₂ = 0)
    (hu0 : TauCeti.lorentzForm u e₀ = 0) (hu1 : TauCeti.lorentzForm u e₁ = 0)
    (hu2 : TauCeti.lorentzForm u e₂ = 0) : u = 0 := by
  have h10 : TauCeti.lorentzForm e₁ e₀ = 0 := by rw [TauCeti.lorentzForm_comm, h01]
  have h20 : TauCeti.lorentzForm e₂ e₀ = 0 := by rw [TauCeti.lorentzForm_comm, h02]
  have h21 : TauCeti.lorentzForm e₂ e₁ = 0 := by rw [TauCeti.lorentzForm_comm, h12]
  let b : Fin 3 → LorentzSpace := ![e₀, e₁, e₂]
  have hcoords : ∀ c : Fin 3 → ℝ,
      TauCeti.lorentzForm (∑ i : Fin 3, c i • b i) e₀ = -c 0 ∧
      TauCeti.lorentzForm (∑ i : Fin 3, c i • b i) e₁ = c 1 ∧
      TauCeti.lorentzForm (∑ i : Fin 3, c i • b i) e₂ = c 2 := fun c ↦ by
    refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [Fin.sum_univ_three, b, Matrix.cons_val_zero, Matrix.cons_val_one, map_add,
        map_smul, add_apply, smul_apply, smul_eq_mul]
      change c 0 * TauCeti.lorentzForm e₀ _ + c 1 * TauCeti.lorentzForm e₁ _ +
        c 2 * TauCeti.lorentzForm e₂ _ = _
      simp only [h00, h11, h22, h01, h02, h12, h10, h20, h21]; ring
  have hli : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    obtain ⟨h0, h1, h2⟩ := hcoords c
    rw [hc, map_zero, zero_apply] at h0 h1 h2
    have hc0 : c 0 = 0 := by linarith
    have hc1 : c 1 = 0 := by linarith
    have hc2 : c 2 = 0 := by linarith
    fin_cases i <;> [exact hc0; exact hc1; exact hc2]
  have hfin : Module.finrank ℝ LorentzSpace = 3 := by
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    ((hli.span_eq_top_of_card_eq_finrank (by simp [hfin])) ▸ Submodule.mem_top :
      u ∈ Submodule.span ℝ (Set.range b))
  rw [Finsupp.sum_fintype c (fun i a ↦ a • b i) (fun _ ↦ zero_smul ℝ _)] at hu0 hu1 hu2 ⊢
  obtain ⟨h0, h1, h2⟩ := hcoords c
  have hc0 : c 0 = 0 := by linarith
  have hc1 : c 1 = 0 := by linarith
  have hc2 : c 2 = 0 := by linarith
  rw [Fin.sum_univ_three]; simp [hc0, hc1, hc2]

private lemma lorentzCross_neg_lorentzCross_right {p T : LorentzSpace}
    (hp : TauCeti.lorentzForm p p = -1) (hTp : TauCeti.lorentzForm T p = 0) :
    TauCeti.Hyperboloid.lorentzCross (-TauCeti.Hyperboloid.lorentzCross T p) p = T := by
  rw [lorentzForm_plane] at hp hTp
  refine lorentzSpace_ext ?_ ?_ ?_
  · simp only [TauCeti.Hyperboloid.lorentzCross_fst, Prod.snd_neg, PiLp.neg_apply,
      TauCeti.Hyperboloid.lorentzCross_snd_zero, TauCeti.Hyperboloid.lorentzCross_snd_one]
    linear_combination -T.1 * hp + p.1 * hTp
  · simp only [TauCeti.Hyperboloid.lorentzCross_snd_zero, Prod.fst_neg, Prod.snd_neg,
      PiLp.neg_apply, TauCeti.Hyperboloid.lorentzCross_fst,
      TauCeti.Hyperboloid.lorentzCross_snd_one]
    linear_combination -T.2 0 * hp + p.2 0 * hTp
  · simp only [TauCeti.Hyperboloid.lorentzCross_snd_one, Prod.fst_neg, Prod.snd_neg,
      PiLp.neg_apply, TauCeti.Hyperboloid.lorentzCross_fst,
      TauCeti.Hyperboloid.lorentzCross_snd_zero]
    linear_combination -T.2 1 * hp + p.2 1 * hTp

private lemma lorentzCross_hypInwardNormal_pos {γ : ℝ → HypPlane} {t : ℝ}
    (hγ : DifferentiableAt ℝ (fun s ↦ (γ s).toHyperboloid.1) t) :
    TauCeti.Hyperboloid.lorentzCross (hypInwardNormal γ t) (γ t).toHyperboloid.1 =
      (hypSpeed γ t)⁻¹ • deriv (fun s ↦ (γ s).toHyperboloid.1) t := by
  rw [hypInwardNormal_def, hypNormal_def, lorentzCross_neg_left,
    TauCeti.Hyperboloid.lorentzCross_smul_left, ← smul_neg, ← lorentzCross_neg_left,
    lorentzCross_neg_lorentzCross_right (γ t).lorentzForm_self_eq_neg_one
      (lorentzForm_vel_pos_eq_zero hγ)]

private lemma continuousAt_hypPlane_of_val {X : Type*} [TopologicalSpace X]
    {f : X → HypPlane} {x : X} (hf : ContinuousAt (fun y ↦ (f y).toHyperboloid.1) x) :
    ContinuousAt f x := by
  rw [Metric.continuousAt_iff']; intro ε hε
  let g : X → ℝ := fun y ↦ -TauCeti.lorentzForm (f y).toHyperboloid.1 (f x).toHyperboloid.1
  have hg_cont : ContinuousAt g x :=
    ((TauCeti.lorentzForm (E := EuclideanSpace ℝ (Fin 2))).continuous₂.continuousAt.comp
      (hf.prodMk continuousAt_const)).neg
  have hg_ge : ∀ y, g y ∈ Set.Ici (1 : ℝ) := fun y ↦ by
    dsimp only [g]; rw [← TauCeti.HyperboloidSpace.cosh_dist (f y) (f x)]
    exact Real.one_le_cosh _
  have hg_x : g x = 1 := by dsimp only [g]; rw [(f x).lorentzForm_self_eq_neg_one]; norm_num
  have htend : Tendsto (fun y ↦ Real.arcosh (g y)) (𝓝 x) (𝓝 0) := by
    have h1 : Tendsto g (𝓝 x) (𝓝[Set.Ici 1] 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within g (hg_x ▸ hg_cont.tendsto)
        (Eventually.of_forall hg_ge)
    have h2 := (Real.continuousOn_arcosh 1 (le_rfl : (1 : ℝ) ∈ Set.Ici 1)).tendsto.comp h1
    rwa [Real.arcosh_zero] at h2
  refine (Metric.tendsto_nhds.mp htend ε hε).mono fun y hy ↦ ?_
  have hd : dist (f y) (f x) = Real.arcosh (g y) := by
    dsimp only [g]
    rw [← TauCeti.HyperboloidSpace.cosh_dist (f y) (f x), Real.arcosh_cosh dist_nonneg]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.arcosh_nonneg (hg_ge y))] at hy
  rwa [hd]

private lemma continuous_hypPsi : Continuous (fun q : ℝ × ℝ ↦ hypPsi q.1 q.2) :=
  continuous_iff_continuousAt.mpr fun q ↦
    continuousAt_hypPlane_of_val (contDiff_hypPsiVec.continuous.continuousAt (x := q))

private lemma hypPsi_add_int_mul_two_pi (u v : ℝ) (k : ℤ) :
    hypPsi u (v + (k : ℝ) * (2 * Real.pi)) = hypPsi u v := by
  apply TauCeti.HyperboloidSpace.ext; rw [val_hypPsi, val_hypPsi]
  exact lorentzSpace_ext rfl
    (by simp [hypPsiVec_snd_zero, Real.cos_add_int_mul_two_pi])
    (by simp [hypPsiVec_snd_one, Real.sin_add_int_mul_two_pi])

private lemma exists_angle_mem_Icc_two_pi (v : ℝ) :
    ∃ k : ℤ, v + (k : ℝ) * (2 * Real.pi) ∈ Set.Icc 0 (2 * Real.pi) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨-⌊v / (2 * Real.pi)⌋, ?_, ?_⟩
  · have h1 := (le_div_iff₀ h2pi).mp (Int.floor_le (v / (2 * Real.pi)))
    simp only [Int.cast_neg]; linarith
  · have h1 := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (v / (2 * Real.pi)))
    simp only [Int.cast_neg]; linarith

private lemma isCompact_closedBall_hypNorthPole (R : ℝ) :
    IsCompact (Metric.closedBall hypNorthPole R) := by
  by_cases hR : R < 0
  · rw [Metric.closedBall_eq_empty.mpr hR]; exact isCompact_empty
  push Not at hR
  have himg : (fun q : ℝ × ℝ ↦ hypPsi q.1 q.2) '' (Set.Icc 0 R ×ˢ Set.Icc 0 (2 * Real.pi)) =
      Metric.closedBall hypNorthPole R := by
    ext p; constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨hu0, huR⟩, _⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_hypPsi_northPole hu0]; exact huR
    · intro hp; rw [Metric.mem_closedBall] at hp
      obtain ⟨u, hu0, v, rfl⟩ := exists_hypPsi_eq p
      rw [dist_hypPsi_northPole hu0] at hp
      obtain ⟨k, hk⟩ := exists_angle_mem_Icc_two_pi v
      exact ⟨(u, v + (k : ℝ) * (2 * Real.pi)), ⟨⟨hu0, hp⟩, hk⟩, hypPsi_add_int_mul_two_pi u v k⟩
  rw [← himg]; exact (isCompact_Icc.prod isCompact_Icc).image continuous_hypPsi

private lemma isCompact_annulus_punctured {r₀ R : ℝ} (hr₀ : 0 < r₀) :
    IsCompact {p : {q : HypPlane // q ≠ hypNorthPole} |
      r₀ ≤ dist p.1 hypNorthPole ∧ dist p.1 hypNorthPole ≤ R} := by
  by_cases hR : R < r₀
  · have hemp : {p : {q : HypPlane // q ≠ hypNorthPole} |
        r₀ ≤ dist p.1 hypNorthPole ∧ dist p.1 hypNorthPole ≤ R} = ∅ := by
      ext p; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩; linarith
    rw [hemp]; exact isCompact_empty
  push Not at hR
  let φ : ℝ × ℝ → {q : HypPlane // q ≠ hypNorthPole} := fun q ↦
    ⟨hypPsi (max r₀ q.1) q.2,
      hypPsi_eq_northPole_iff.not.mpr (lt_of_lt_of_le hr₀ (le_max_left _ _)).ne'⟩
  have hφ_cont : Continuous φ :=
    (continuous_hypPsi.comp
      ((continuous_const.max continuous_fst).prodMk continuous_snd)).subtype_mk _
  have himg : φ '' (Set.Icc r₀ R ×ˢ Set.Icc 0 (2 * Real.pi)) =
      {p : {q : HypPlane // q ≠ hypNorthPole} |
        r₀ ≤ dist p.1 hypNorthPole ∧ dist p.1 hypNorthPole ≤ R} := by
    ext ⟨p, hp⟩; constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hu2⟩, _⟩, hpeq⟩
      have hp_eq : hypPsi u v = p := by
        simpa [φ, max_eq_right hu1] using congrArg Subtype.val hpeq
      change r₀ ≤ dist p hypNorthPole ∧ dist p hypNorthPole ≤ R
      rw [← hp_eq, dist_hypPsi_northPole (hr₀.le.trans hu1)]; exact ⟨hu1, hu2⟩
    · rintro ⟨hp1, hp2⟩
      obtain ⟨u, hu0, v, huv⟩ := exists_hypPsi_eq_of_ne_northPole hp
      have hu_eq : u = dist p hypNorthPole := by rw [← huv, dist_hypPsi_northPole hu0.le]
      obtain ⟨k, hk⟩ := exists_angle_mem_Icc_two_pi v
      refine ⟨(u, v + (k : ℝ) * (2 * Real.pi)),
        ⟨⟨hu_eq ▸ hp1, hu_eq ▸ hp2⟩, hk⟩, Subtype.ext ?_⟩
      simp only [φ, max_eq_right (hu_eq ▸ hp1)]
      exact (hypPsi_add_int_mul_two_pi u v k).trans huv
  rw [← himg]; exact (isCompact_Icc.prod isCompact_Icc).image hφ_cont

private lemma strictMonoOn_mul_coth : StrictMonoOn (fun x : ℝ ↦ x * Real.coth x) (Set.Ioi 0) := by
  have hsinh_cosh : ∀ s > 0, s < Real.sinh s * Real.cosh s := fun s hs ↦ by
    let g : ℝ → ℝ := fun x ↦ Real.sinh x * Real.cosh x - x
    have hg_mono : StrictMonoOn g (Set.Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop : Continuous g).continuousOn
        fun x hx ↦ ?_
      rw [interior_Ici] at hx
      have hd : HasDerivAt g (Real.cosh x ^ 2 + Real.sinh x ^ 2 - 1) x := by
        convert ((Real.hasDerivAt_sinh x).mul (Real.hasDerivAt_cosh x)).sub (hasDerivAt_id' x)
          using 1; ring
      rw [hd.deriv]
      have hcs := Real.cosh_sq_sub_sinh_sq x
      have hsh : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
      nlinarith [sq_pos_of_pos hsh]
    have h0lt := hg_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hs.le hs
    simp only [g, Real.sinh_zero, zero_mul, sub_zero] at h0lt; linarith
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun x hx ↦
    (continuous_id.continuousAt.mul (Real.continuousAt_coth hx.ne')).continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  have hsh : Real.sinh x ≠ 0 := Real.sinh_ne_zero.mpr hx.ne'
  have hd : HasDerivAt (fun s ↦ s * Real.coth s)
      ((Real.sinh x * Real.cosh x - x) / Real.sinh x ^ 2) x := by
    convert (hasDerivAt_id' x).mul (Real.hasDerivAt_coth hx.ne') using 1
    rw [Real.coth_def]; field_simp [hsh]; ring
  rw [hd.deriv]; exact div_pos (sub_pos.mpr (hsinh_cosh x hx)) (sq_pos_of_ne_zero hsh)

/-! ### Section 1: Weighted curvature, gradient identity, reversal, and centered circles -/

/-- Weighted curvature `κ^φ(t) = κ(t) - α ⟨n(t), ξ(γ(t))⟩_{-1} / dist (γ t) hypNorthPole` for
the radial density `e^φ = dist(·, hypNorthPole)^α` in `HypPlane`. -/
noncomputable def hypWeightedCurvature (α : ℝ) (γ : ℝ → HypPlane) (t : ℝ) : ℝ :=
  hypCurvature γ t -
    α * TauCeti.lorentzForm (hypInwardNormal γ t) (hypRayTangent (γ t)) /
      dist (γ t) hypNorthPole

/-- Definitional unfolding of `hypWeightedCurvature`. -/
theorem hypWeightedCurvature_def (α : ℝ) (γ : ℝ → HypPlane) (t : ℝ) :
    hypWeightedCurvature α γ t = hypCurvature γ t -
      α * TauCeti.lorentzForm (hypInwardNormal γ t) (hypRayTangent (γ t)) /
        dist (γ t) hypNorthPole := rfl

private lemma hasDerivAt_dist_northPole {γ : ℝ → HypPlane} {t : ℝ}
    (hγ : DifferentiableAt ℝ (fun s ↦ (γ s).toHyperboloid.1) t) (hN : γ t ≠ hypNorthPole) :
    HasDerivAt (fun s ↦ dist (γ s) hypNorthPole)
      (TauCeti.lorentzForm (deriv (fun s ↦ (γ s).toHyperboloid.1) t) (hypRayTangent (γ t))) t := by
  have hd_pos : 0 < dist (γ t) hypNorthPole := dist_pos.mpr hN
  have hz_gt : 1 < (γ t).toHyperboloid.1.1 := by
    rw [← TauCeti.HyperboloidSpace.cosh_dist_origin_right (γ t)]
    exact Real.one_lt_cosh.mpr hd_pos.ne'
  have hdist_eq : (fun s ↦ dist (γ s) hypNorthPole) =
      fun s ↦ Real.arcosh (γ s).toHyperboloid.1.1 := funext fun s ↦ by
    rw [dist_comm, hypNorthPole_def, TauCeti.HyperboloidSpace.dist_origin_left]
  rw [hdist_eq]
  have hfst : HasDerivAt (fun s ↦ (γ s).toHyperboloid.1.1)
      (deriv (fun s ↦ (γ s).toHyperboloid.1) t).1 t :=
    (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))).hasFDerivAt.comp_hasDerivAt t
      hγ.hasDerivAt
  refine ((Real.hasDerivAt_arcosh hz_gt).comp t hfst).congr_deriv ?_
  have hsqrt : Real.sqrt ((γ t).toHyperboloid.1.1 ^ 2 - 1) =
      Real.sinh (dist (γ t) hypNorthPole) := by
    rw [← Real.sinh_arcosh hz_gt.le, ← TauCeti.HyperboloidSpace.dist_origin_left (γ t),
      dist_comm, ← hypNorthPole_def]
  rw [hsqrt, hypRayTangent_def, map_smul, map_add, map_smul, smul_eq_mul, smul_eq_mul,
    lorentzForm_vel_pos_eq_zero hγ, mul_zero, add_zero, lorentzForm_plane]
  simp only [PiLp.zero_apply, mul_zero, add_zero, zero_sub, mul_one]; ring

/-- Gradient identity for the radial log-distance density: along any curve `γ` differentiable at
`t` with `γ t ≠ hypNorthPole`, the derivative of `s ↦ α * Real.log (dist (γ s) hypNorthPole)` at
`t` equals `α * ⟨γ'(t), hypRayTangent (γ t)⟩_{-1} / dist (γ t) hypNorthPole`. -/
theorem hasDerivAt_alpha_mul_log_dist (α : ℝ) {γ : ℝ → HypPlane} {t : ℝ}
    (hγ : DifferentiableAt ℝ (fun s ↦ (γ s).toHyperboloid.1) t) (hN : γ t ≠ hypNorthPole) :
    HasDerivAt (fun s ↦ α * Real.log (dist (γ s) hypNorthPole))
      (α * TauCeti.lorentzForm (deriv (fun s ↦ (γ s).toHyperboloid.1) t)
        (hypRayTangent (γ t)) / dist (γ t) hypNorthPole) t := by
  have hd_ne : dist (γ t) hypNorthPole ≠ 0 := (dist_pos.mpr hN).ne'
  refine (((hasDerivAt_dist_northPole hγ hN).log hd_ne).const_mul α).congr_deriv ?_; ring

/-- Speed is invariant under parameter reversal `s ↦ γ (c - s)`. -/
theorem hypSpeed_comp_sub (γ : ℝ → HypPlane) (c t : ℝ) :
    hypSpeed (fun s ↦ γ (c - s)) t = hypSpeed γ (c - t) := by
  rw [hypSpeed_def, hypSpeed_def]
  have hd : deriv (fun s ↦ (γ (c - s)).toHyperboloid.1) t =
      -deriv (fun s ↦ (γ s).toHyperboloid.1) (c - t) :=
    deriv_comp_const_sub (fun s ↦ (γ s).toHyperboloid.1) c t
  simp only [hd, map_neg, neg_apply, neg_neg]

/-- The inward unit normal negates under parameter reversal `s ↦ γ (c - s)`. -/
theorem hypInwardNormal_comp_sub (γ : ℝ → HypPlane) (c t : ℝ) :
    hypInwardNormal (fun s ↦ γ (c - s)) t = -hypInwardNormal γ (c - t) := by
  rw [hypInwardNormal_def, hypNormal_def, hypInwardNormal_def, hypNormal_def, hypSpeed_comp_sub]
  have hd : deriv (fun s ↦ (γ (c - s)).toHyperboloid.1) t =
      -deriv (fun s ↦ (γ s).toHyperboloid.1) (c - t) :=
    deriv_comp_const_sub (fun s ↦ (γ s).toHyperboloid.1) c t
  rw [hd, lorentzCross_neg_left, smul_neg, neg_neg]

/-- Geodesic curvature negates under parameter reversal `s ↦ γ (c - s)`. -/
theorem hypCurvature_comp_sub (γ : ℝ → HypPlane) (c t : ℝ) :
    hypCurvature (fun s ↦ γ (c - s)) t = -hypCurvature γ (c - t) := by
  rw [hypCurvature_def, hypCurvature_def, hypInwardNormal_comp_sub, hypSpeed_comp_sub]
  have hd1 : deriv (fun s ↦ (γ (c - s)).toHyperboloid.1) =
      fun s ↦ -deriv (fun r ↦ (γ r).toHyperboloid.1) (c - s) :=
    funext fun s ↦ deriv_comp_const_sub (fun r ↦ (γ r).toHyperboloid.1) c s
  have hd2 : deriv (deriv (fun s ↦ (γ (c - s)).toHyperboloid.1)) t =
      deriv (deriv (fun s ↦ (γ s).toHyperboloid.1)) (c - t) := by
    rw [hd1, deriv.fun_neg, deriv_comp_const_sub (deriv (fun r ↦ (γ r).toHyperboloid.1)) c t,
      neg_neg]
  rw [hd2, map_neg, neg_div]

/-- Weighted curvature negates under parameter reversal `s ↦ γ (c - s)`. -/
theorem hypWeightedCurvature_comp_sub (α : ℝ) (γ : ℝ → HypPlane) (c t : ℝ) :
    hypWeightedCurvature α (fun s ↦ γ (c - s)) t = -hypWeightedCurvature α γ (c - t) := by
  rw [hypWeightedCurvature_def, hypWeightedCurvature_def, hypCurvature_comp_sub,
    hypInwardNormal_comp_sub, map_neg, neg_apply]; ring

/-- Compact-interval `α`-stationarity is preserved under parameter reversal `s ↦ γ (c - s)`. -/
theorem isHyperbolicStationaryOn_comp_sub_iff {α c a b : ℝ} {γ : ℝ → HypPlane} :
    IsHyperbolicStationaryOn α (fun s ↦ γ (c - s)) a b ↔
      IsHyperbolicStationaryOn α γ (c - b) (c - a) := by
  have hmp : ∀ {γ' : ℝ → HypPlane} {a' b' : ℝ},
      IsHyperbolicStationaryOn α (fun s ↦ γ' (c - s)) a' b' →
      IsHyperbolicStationaryOn α γ' (c - b') (c - a') := fun {γ' a' b'} h ↦ by
    have hsub : ∀ {P : ℝ → Prop},
        (∀ t ∈ Set.Icc a' b', P (c - t)) → ∀ s ∈ Set.Icc (c - b') (c - a'), P s :=
      fun hP s hs ↦ by simpa using hP (c - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    obtain ⟨hab, hN, hC2, hreg, _⟩ := (isHyperbolicStationaryOn_def α _ a' b').mp h
    have hcurv := (isHyperbolicStationaryOn_iff_curvature hab hN hC2 hreg).mp h
    refine (isHyperbolicStationaryOn_iff_curvature (by linarith) (hsub hN)
      (hsub fun t ht ↦ (contDiffAt_comp_sub_iff γ' c t).mp (hC2 t ht))
      (hsub fun t ht ↦ hypSpeed_comp_sub γ' c t ▸ hreg t ht)).mpr (hsub fun t ht ↦ ?_)
    have hc := hcurv t ht
    rw [hypCurvature_comp_sub, hypInwardNormal_comp_sub, map_neg, neg_apply, mul_neg, neg_div] at hc
    linarith
  refine ⟨hmp, fun h ↦ ?_⟩
  have h1 := hmp (γ' := fun s ↦ γ (c - s)) (a' := c - b) (b' := c - a) (by simpa using h)
  simpa [sub_sub_cancel] using h1

/-- Interval `α`-stationarity is preserved under parameter reversal `s ↦ γ (c - s)`. -/
theorem isHyperbolicStationary_comp_sub_iff {α c : ℝ} {γ : ℝ → HypPlane} {I : Set ℝ} :
    IsHyperbolicStationary α (fun s ↦ γ (c - s)) I ↔
      IsHyperbolicStationary α γ ((fun s ↦ c - s) '' I) := by
  have hmp : ∀ {γ' : ℝ → HypPlane} {J : Set ℝ},
      IsHyperbolicStationary α (fun s ↦ γ' (c - s)) J →
      IsHyperbolicStationary α γ' ((fun s ↦ c - s) '' J) := fun {γ' J} h ↦ by
    obtain ⟨hN, hC2, hreg, hOn⟩ := (isHyperbolicStationary_def α _ J).mp h
    refine (isHyperbolicStationary_def α _ _).mpr ⟨?_, ?_, ?_, ?_⟩
    · rintro s ⟨t, ht, rfl⟩; exact hN t ht
    · rintro s ⟨t, ht, rfl⟩; exact (contDiffAt_comp_sub_iff γ' c t).mp (hC2 t ht)
    · rintro s ⟨t, ht, rfl⟩; exact hypSpeed_comp_sub γ' c t ▸ hreg t ht
    · intro a b hab hsub
      have hsub' : Set.Icc (c - b) (c - a) ⊆ J := fun t ht ↦ by
        obtain ⟨u, hu, hu_eq⟩ := hsub (show c - t ∈ Set.Icc a b from
          ⟨by linarith [ht.2], by linarith [ht.1]⟩)
        rwa [show t = u by linarith]
      simpa [sub_sub_cancel] using
        isHyperbolicStationaryOn_comp_sub_iff.mp (hOn (c - b) (c - a) (by linarith) hsub')
  refine ⟨hmp, fun h ↦ ?_⟩
  have h1 := hmp (γ' := fun s ↦ γ (c - s)) (J := (fun s ↦ c - s) '' I) (by simpa using h)
  simpa [Set.image_image] using h1

/-- A regular `C^2` curve `γ` avoiding `hypNorthPole` on a nondegenerate convex interval `I` is
`α`-stationary on `I` iff its weighted curvature `hypWeightedCurvature α γ` vanishes on `I`. -/
theorem hypWeightedCurvature_eq_zero_iff_stationary {α : ℝ} {γ : ℝ → HypPlane} {I : Set ℝ}
    (hI : Convex ℝ I) {a₀ b₀ : ℝ} (hab₀ : a₀ < b₀) (hsub₀ : Set.Icc a₀ b₀ ⊆ I)
    (hN : ∀ t ∈ I, γ t ≠ hypNorthPole)
    (hγ : ∀ t ∈ I, ContDiffAt ℝ 2 (fun s ↦ (γ s).toHyperboloid.1) t)
    (hreg : ∀ t ∈ I, 0 < hypSpeed γ t) :
    IsHyperbolicStationary α γ I ↔ ∀ t ∈ I, hypWeightedCurvature α γ t = 0 := by
  rw [isHyperbolicStationary_iff_curvature hI hab₀ hsub₀ hN hγ hreg]
  exact forall₂_congr fun t _ ↦ by rw [hypWeightedCurvature_def, sub_eq_zero]

/-- Weighted curvature of the inward-oriented centered circle `t ↦ hypPsi r t` (`r > 0`). -/
theorem hypWeightedCurvature_circle_inward (α : ℝ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    hypWeightedCurvature α (fun s ↦ hypPsi r s) t = (α + r * Real.coth r) / r := by
  obtain ⟨hcurv, hinner, _⟩ := hypCircle_centered_northPole_stationary_iff α hr
  rw [hypWeightedCurvature_def, hcurv t, hinner t, dist_hypPsi_northPole hr.le t]
  field_simp [hr.ne']; ring

/-- Weighted curvature of the outward-oriented centered circle `t ↦ hypPsi r (-t)` (`r > 0`). -/
theorem hypWeightedCurvature_circle_outward (α : ℝ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    hypWeightedCurvature α (fun s ↦ hypPsi r (-s)) t = -(α + r * Real.coth r) / r := by
  have heq : (fun s ↦ hypPsi r (-s)) = fun s ↦ (fun u ↦ hypPsi r u) (0 - s) :=
    funext fun s ↦ by simp
  rw [heq, hypWeightedCurvature_comp_sub, hypWeightedCurvature_circle_inward α hr, neg_div]

/-! ### Section 2: Geometric comparison, maximum principle, and circle contact bounds -/

/-- Intrinsic geometric ordering `γ₁ ≥ γ₂` around `(s₀, t₀)` with respect to the unit tangent
`T₀ = (hypSpeed γ₁ s₀)⁻¹ • γ₁'(s₀)` and inward normal `n₀ = hypInwardNormal γ₁ s₀`: locally near
`(s₀, t₀)`, points with equal tangential projection onto `T₀` have `γ₁` lying above `γ₂` in the
`n₀` direction. -/
def HypLiesAbove (γ₁ : ℝ → HypPlane) (s₀ : ℝ) (γ₂ : ℝ → HypPlane) (t₀ : ℝ) : Prop :=
  let T₀ : LorentzSpace := (hypSpeed γ₁ s₀)⁻¹ • deriv (fun s ↦ (γ₁ s).toHyperboloid.1) s₀
  let n₀ : LorentzSpace := hypInwardNormal γ₁ s₀
  ∃ U ∈ 𝓝 s₀, ∃ V ∈ 𝓝 t₀, ∀ s ∈ U, ∀ t ∈ V,
    TauCeti.lorentzForm (γ₁ s).toHyperboloid.1 T₀ =
      TauCeti.lorentzForm (γ₂ t).toHyperboloid.1 T₀ →
    TauCeti.lorentzForm (γ₂ t).toHyperboloid.1 n₀ ≤
      TauCeti.lorentzForm (γ₁ s).toHyperboloid.1 n₀

/-- Definitional unfolding of `HypLiesAbove`. -/
theorem hypLiesAbove_def (γ₁ : ℝ → HypPlane) (s₀ : ℝ) (γ₂ : ℝ → HypPlane) (t₀ : ℝ) :
    HypLiesAbove γ₁ s₀ γ₂ t₀ ↔
      ∃ U ∈ 𝓝 s₀, ∃ V ∈ 𝓝 t₀, ∀ s ∈ U, ∀ t ∈ V,
        TauCeti.lorentzForm (γ₁ s).toHyperboloid.1
            ((hypSpeed γ₁ s₀)⁻¹ • deriv (fun s ↦ (γ₁ s).toHyperboloid.1) s₀) =
          TauCeti.lorentzForm (γ₂ t).toHyperboloid.1
            ((hypSpeed γ₁ s₀)⁻¹ • deriv (fun s ↦ (γ₁ s).toHyperboloid.1) s₀) →
        TauCeti.lorentzForm (γ₂ t).toHyperboloid.1 (hypInwardNormal γ₁ s₀) ≤
          TauCeti.lorentzForm (γ₁ s).toHyperboloid.1 (hypInwardNormal γ₁ s₀) := Iff.rfl

private lemma tendsto_two_mul_div_sq_of_hasDerivAt {f : ℝ → ℝ} {s₀ c : ℝ}
    (hf0 : f s₀ = 0) (hf_diff : ∀ᶠ s in 𝓝 s₀, DifferentiableAt ℝ f s)
    (hf'0 : deriv f s₀ = 0) (hf'' : HasDerivAt (deriv f) c s₀) :
    Tendsto (fun s ↦ 2 * f s / (s - s₀) ^ 2) (𝓝[≠] s₀) (𝓝 c) := by
  let g : ℝ → ℝ := fun s ↦ f s - (c / 2) * (s - s₀) ^ 2
  have hg_diff : ∀ᶠ s in 𝓝 s₀, HasDerivAt g (deriv f s - c * (s - s₀)) s :=
    hf_diff.mono fun s hs ↦ by
      have h1 : HasDerivAt (fun r ↦ (c / 2) * (r - s₀) ^ 2) (c * (s - s₀)) s := by
        convert (((hasDerivAt_id' s).sub_const s₀).pow 2).const_mul (c / 2) using 1; ring
      exact hs.hasDerivAt.sub h1
  have hg'_deriv : HasDerivAt (fun s ↦ deriv f s - c * (s - s₀)) 0 s₀ := by
    have h1 : HasDerivAt (fun s ↦ c * (s - s₀)) c s₀ := by
      convert ((hasDerivAt_id' s₀).sub_const s₀).const_mul c using 1; ring
    convert hf''.sub h1 using 1; ring
  have hslope : Tendsto (fun s ↦ (deriv f s - c * (s - s₀)) / (s - s₀)) (𝓝[≠] s₀) (𝓝 0) :=
    (hasDerivAt_iff_tendsto_slope.mp hg'_deriv).congr'
      (Eventually.of_forall fun s ↦ by simp [slope_def_field, hf'0])
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp hg_diff
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp ((Metric.tendsto_nhds.mp hslope) (ε / 4) (by positivity)))
  refine eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr
    ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hne ↦ ?_⟩)
  have hs_ne : s - s₀ ≠ 0 := sub_ne_zero.mpr hne
  have hbound : ∀ u ∈ Set.uIcc s₀ s, DifferentiableAt ℝ g u ∧
      ‖deriv g u‖ ≤ (ε / 4) * |s - s₀| := fun u hu ↦ by
    have hu_le : |u - s₀| ≤ |s - s₀| := by
      rcases le_total s₀ s with hle | hle
      · rw [Set.uIcc_of_le hle] at hu
        rw [abs_of_nonneg (sub_nonneg.mpr hu.1), abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith [hu.2]
      · rw [Set.uIcc_of_ge hle] at hu
        rw [abs_of_nonpos (sub_nonpos.mpr hu.2), abs_of_nonpos (sub_nonpos.mpr hle)]
        linarith [hu.1]
    have hu1 : dist u s₀ < δ₁ := by
      rw [Real.dist_eq] at hs ⊢; exact hu_le.trans_lt (hs.trans_le (min_le_left _ _))
    refine ⟨(hball₁ hu1).differentiableAt, ?_⟩
    rw [(hball₁ hu1).deriv, Real.norm_eq_abs]
    rcases eq_or_ne u s₀ with rfl | hu_ne
    · simp only [hf'0, sub_self, mul_zero, abs_zero]; positivity
    · have hu2 : dist u s₀ < δ₂ := by
        rw [Real.dist_eq] at hs ⊢; exact hu_le.trans_lt (hs.trans_le (min_le_right _ _))
      have h2 := hball₂ hu2 hu_ne
      rw [Real.dist_eq, sub_zero, abs_div] at h2
      have h3 : |deriv f u - c * (u - s₀)| ≤ (ε / 4) * |u - s₀| :=
        ((div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hu_ne))).mp h2).le
      exact h3.trans (mul_le_mul_of_nonneg_left hu_le (by positivity))
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := g) (C := (ε / 4) * |s - s₀|)
    (fun u hu ↦ (hbound u hu).1) (fun u hu ↦ (hbound u hu).2)
    (convex_uIcc s₀ s) left_mem_uIcc right_mem_uIcc
  have hg0 : g s₀ = 0 := by simp [g, hf0]
  rw [hg0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  have hsq : |s - s₀| * |s - s₀| = (s - s₀) ^ 2 := by rw [← sq, sq_abs]
  have hdist : dist (2 * f s / (s - s₀) ^ 2) c = 2 * |g s| / (s - s₀) ^ 2 := by
    rw [Real.dist_eq]
    have heq : 2 * f s / (s - s₀) ^ 2 - c = 2 * g s / (s - s₀) ^ 2 := by
      dsimp only [g]; field_simp [hs_ne]
    rw [heq, abs_div, abs_mul, abs_of_pos zero_lt_two, abs_of_pos (sq_pos_of_ne_zero hs_ne)]
  rw [hdist]
  have hpos_sq : 0 < (s - s₀) ^ 2 := sq_pos_of_ne_zero hs_ne
  refine (div_lt_iff₀ hpos_sq).mpr ?_
  calc 2 * |g s| ≤ 2 * ((ε / 4) * |s - s₀| * |s - s₀|) := by linarith
    _ = (ε / 2) * (|s - s₀| * |s - s₀|) := by ring
    _ = (ε / 2) * (s - s₀) ^ 2 := by rw [hsq]
    _ < ε * (s - s₀) ^ 2 := mul_lt_mul_of_pos_right (half_lt_self hε) hpos_sq

private lemma tendsto_lorentz_quad_ratio {γ : ℝ → HypPlane} {s₀ : ℝ}
    (hγ : ContDiffAt ℝ 2 (fun s ↦ (γ s).toHyperboloid.1) s₀) (hsp : 0 < hypSpeed γ s₀) :
    let T₀ := (hypSpeed γ s₀)⁻¹ • deriv (fun s ↦ (γ s).toHyperboloid.1) s₀
    let n₀ := hypInwardNormal γ s₀
    Tendsto (fun s ↦ 2 * TauCeti.lorentzForm (γ s).toHyperboloid.1 n₀ /
        TauCeti.lorentzForm (γ s).toHyperboloid.1 T₀ ^ 2)
      (𝓝[≠] s₀) (𝓝 (hypCurvature γ s₀)) := by
  intro T₀ n₀
  obtain ⟨hd1, hd2⟩ := deriv_data_of_contDiffAt hγ
  let x : ℝ → ℝ := fun s ↦ TauCeti.lorentzForm (γ s).toHyperboloid.1 T₀
  let y : ℝ → ℝ := fun s ↦ TauCeti.lorentzForm (γ s).toHyperboloid.1 n₀
  have hx0 : x s₀ = 0 := by
    dsimp only [x, T₀]
    rw [map_smul, smul_eq_mul, TauCeti.lorentzForm_comm,
      lorentzForm_vel_pos_eq_zero hd1.self_of_nhds, mul_zero]
  have hx' : HasDerivAt x (hypSpeed γ s₀) s₀ := by
    refine (hasDerivAt_lorentzForm hd1.self_of_nhds.hasDerivAt
      (hasDerivAt_const s₀ T₀)).congr_deriv ?_
    rw [map_zero, add_zero]; dsimp only [T₀]
    rw [map_smul, smul_eq_mul, lorentzForm_vel_self_eq_speed_sq hd1.self_of_nhds]
    field_simp [hsp.ne']
  have hy0 : y s₀ = 0 := by
    dsimp only [y, n₀]; rw [TauCeti.lorentzForm_comm]; exact lorentzForm_hypInwardNormal_pos γ s₀
  have hy_deriv : ∀ᶠ s in 𝓝 s₀,
      HasDerivAt y (TauCeti.lorentzForm (deriv (fun r ↦ (γ r).toHyperboloid.1) s) n₀) s :=
    hd1.mono fun s hs ↦ by
      simpa only [map_zero, add_zero] using hasDerivAt_lorentzForm hs.hasDerivAt
        (hasDerivAt_const s n₀)
  have hy'0 : deriv y s₀ = 0 := by
    rw [hy_deriv.self_of_nhds.deriv]; dsimp only [n₀]
    rw [TauCeti.lorentzForm_comm]; exact lorentzForm_hypInwardNormal_vel γ s₀
  have hy'' : HasDerivAt (deriv y) (hypSpeed γ s₀ ^ 2 * hypCurvature γ s₀) s₀ := by
    have h := (hasDerivAt_lorentzForm hd2.hasDerivAt (hasDerivAt_const s₀ n₀)).congr_of_eventuallyEq
      (hy_deriv.mono fun s hs ↦ hs.deriv)
    refine h.congr_deriv ?_
    rw [map_zero, add_zero, hypCurvature_def]; dsimp only [n₀]; field_simp [hsp.ne']
  have hnum := tendsto_two_mul_div_sq_of_hasDerivAt hy0
    (hy_deriv.mono fun s hs ↦ hs.differentiableAt) hy'0 hy''
  have hden : Tendsto (fun s ↦ (x s / (s - s₀)) ^ 2) (𝓝[≠] s₀) (𝓝 (hypSpeed γ s₀ ^ 2)) :=
    ((hasDerivAt_iff_tendsto_slope.mp hx').congr'
      (Eventually.of_forall fun s ↦ by simp [slope_def_field, hx0])).pow 2
  have hdiv := hnum.div hden (pow_ne_zero 2 hsp.ne')
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hsp.ne')] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ s₀)
  have hne : s - s₀ ≠ 0 := sub_ne_zero.mpr hs
  dsimp only [Pi.div_apply, x, y]; field_simp [hne]

/-- Comparison maximum principle: if `γ₁` and `γ₂` are regular `C^2` curves tangent at
`γ₁(s₀) = γ₂(t₀)` with matching inward normals `hypInwardNormal γ₁ s₀ = hypInwardNormal γ₂ t₀`
and `HypLiesAbove γ₁ s₀ γ₂ t₀`, then `hypCurvature γ₂ t₀ ≤ hypCurvature γ₁ s₀` and
`hypWeightedCurvature α γ₂ t₀ ≤ hypWeightedCurvature α γ₁ s₀`. -/
theorem hyp_maximumPrinciple_le (α : ℝ) {γ₁ γ₂ : ℝ → HypPlane} {s₀ t₀ : ℝ}
    (hγ₁ : ContDiffAt ℝ 2 (fun s ↦ (γ₁ s).toHyperboloid.1) s₀)
    (hγ₂ : ContDiffAt ℝ 2 (fun t ↦ (γ₂ t).toHyperboloid.1) t₀)
    (hsp₁ : 0 < hypSpeed γ₁ s₀) (hsp₂ : 0 < hypSpeed γ₂ t₀)
    (heq : γ₁ s₀ = γ₂ t₀)
    (hn : hypInwardNormal γ₁ s₀ = hypInwardNormal γ₂ t₀)
    (habove : HypLiesAbove γ₁ s₀ γ₂ t₀) :
    hypCurvature γ₂ t₀ ≤ hypCurvature γ₁ s₀ ∧
      hypWeightedCurvature α γ₂ t₀ ≤ hypWeightedCurvature α γ₁ s₀ := by
  obtain ⟨hd1₁, -⟩ := deriv_data_of_contDiffAt hγ₁
  obtain ⟨hd1₂, -⟩ := deriv_data_of_contDiffAt hγ₂
  let T₀ := (hypSpeed γ₁ s₀)⁻¹ • deriv (fun s ↦ (γ₁ s).toHyperboloid.1) s₀
  let n₀ := hypInwardNormal γ₁ s₀
  have hT_eq : (hypSpeed γ₂ t₀)⁻¹ • deriv (fun t ↦ (γ₂ t).toHyperboloid.1) t₀ = T₀ := by
    dsimp only [T₀]
    rw [← lorentzCross_hypInwardNormal_pos hd1₁.self_of_nhds,
      ← lorentzCross_hypInwardNormal_pos hd1₂.self_of_nhds, hn, heq]
  let x₁ : ℝ → ℝ := fun s ↦ TauCeti.lorentzForm (γ₁ s).toHyperboloid.1 T₀
  let y₁ : ℝ → ℝ := fun s ↦ TauCeti.lorentzForm (γ₁ s).toHyperboloid.1 n₀
  let x₂ : ℝ → ℝ := fun t ↦ TauCeti.lorentzForm (γ₂ t).toHyperboloid.1 T₀
  let y₂ : ℝ → ℝ := fun t ↦ TauCeti.lorentzForm (γ₂ t).toHyperboloid.1 n₀
  have hx₁0 : x₁ s₀ = 0 := by
    dsimp only [x₁, T₀]; rw [map_smul, smul_eq_mul, TauCeti.lorentzForm_comm,
      lorentzForm_vel_pos_eq_zero hd1₁.self_of_nhds, mul_zero]
  have hx₂0 : x₂ t₀ = 0 := by dsimp only [x₂]; rw [← heq]; exact hx₁0
  have hx₁' : HasDerivAt x₁ (hypSpeed γ₁ s₀) s₀ := by
    refine (hasDerivAt_lorentzForm hd1₁.self_of_nhds.hasDerivAt
      (hasDerivAt_const s₀ T₀)).congr_deriv ?_
    rw [map_zero, add_zero]; dsimp only [T₀]
    rw [map_smul, smul_eq_mul, lorentzForm_vel_self_eq_speed_sq hd1₁.self_of_nhds]
    field_simp [hsp₁.ne']
  have hx₂' : HasDerivAt x₂ (hypSpeed γ₂ t₀) t₀ := by
    refine (hasDerivAt_lorentzForm hd1₂.self_of_nhds.hasDerivAt
      (hasDerivAt_const t₀ T₀)).congr_deriv ?_
    rw [map_zero, add_zero, ← hT_eq]
    rw [map_smul, smul_eq_mul, lorentzForm_vel_self_eq_speed_sq hd1₂.self_of_nhds]
    field_simp [hsp₂.ne']
  obtain ⟨U, hU, V, hV, hUV⟩ := habove
  have hx₂_cont_nhds : ∀ᶠ t in 𝓝 t₀, ContinuousAt x₂ t :=
    hd1₂.mono fun t ht ↦
      (TauCeti.lorentzForm (E := EuclideanSpace ℝ (Fin 2))).continuous₂.continuousAt.comp
        (ht.continuousAt.prodMk continuousAt_const)
  obtain ⟨δV, hδV, hballV⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hV hx₂_cont_nhds)
  have hpos_of_deriv : ∀ {f : ℝ → ℝ} {a d : ℝ},
      f a = 0 → HasDerivAt f d a → 0 < d → ∀ᶠ s in 𝓝[>] a, 0 < f s := fun {f a d} hf0 hf' hd ↦ by
    have h1 := ((hasDerivAt_iff_tendsto_slope.mp hf').mono_left
      (nhdsWithin_mono a (show Set.Ioi a ⊆ {a}ᶜ from fun s hs ↦ ne_of_gt hs))).eventually
      (Ioi_mem_nhds hd)
    filter_upwards [h1, self_mem_nhdsWithin] with s hs (hs_gt : a < s)
    simp only [slope_def_field, hf0, sub_zero] at hs
    exact (div_pos_iff_of_pos_right (sub_pos.mpr hs_gt)).mp hs
  have hpos_x₁ := hpos_of_deriv hx₁0 hx₁' hsp₁
  have hpos_x₂ := hpos_of_deriv hx₂0 hx₂' hsp₂
  have hpair : ∀ k : ℕ, ∃ s t : ℝ, s ∈ U ∧ t ∈ V ∧ s₀ < s ∧ s - s₀ < 1 / ((k : ℝ) + 1) ∧
      t₀ < t ∧ t - t₀ < 1 / ((k : ℝ) + 1) ∧ x₁ s = x₂ t ∧ 0 < x₁ s := fun k ↦ by
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := Nat.one_div_pos_of_nat
    obtain ⟨ε₂, hε₂, hε₂_prop⟩ :=
      Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hpos_x₂)
    let η : ℝ := min (min (ε₂ / 2) (δV / 2)) (1 / (2 * ((k : ℝ) + 1)))
    have hη_pos : 0 < η := by positivity
    have hx₂_pos : 0 < x₂ (t₀ + η) := hε₂_prop (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hη_pos]
      exact (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε₂)))
      (lt_add_of_pos_right t₀ hη_pos)
    have hlt_x₁ : ∀ᶠ s in 𝓝 s₀, x₁ s < x₂ (t₀ + η) :=
      hx₁'.continuousAt.tendsto.eventually (Iio_mem_nhds (hx₁0 ▸ hx₂_pos))
    have hmem_nhds : ∀ᶠ s in 𝓝[>] s₀,
        s ∈ U ∧ x₁ s < x₂ (t₀ + η) ∧ s - s₀ < 1 / ((k : ℝ) + 1) ∧ 0 < x₁ s := by
      have hsub : ∀ᶠ s in 𝓝 s₀, s - s₀ < 1 / ((k : ℝ) + 1) := by
        refine Metric.eventually_nhds_iff.mpr ⟨1 / ((k : ℝ) + 1), hk, fun s hs ↦ ?_⟩
        rw [Real.dist_eq] at hs; exact (le_abs_self _).trans_lt hs
      have hnh : ∀ᶠ s in 𝓝[>] s₀, s ∈ U ∧ x₁ s < x₂ (t₀ + η) ∧ s - s₀ < 1 / ((k : ℝ) + 1) :=
        nhdsWithin_le_nhds (Filter.inter_mem hU (hlt_x₁.and hsub))
      exact (hnh.and hpos_x₁).mono fun s ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, h4⟩
    obtain ⟨s, ⟨hsU, hs_lt, hs_close, hs_pos⟩, hs_gt⟩ :=
      (hmem_nhds.and self_mem_nhdsWithin).exists
    have hIcc_ball : ∀ t ∈ Set.Icc t₀ (t₀ + η), t ∈ Metric.ball t₀ δV := fun t ht ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      have h1 : t - t₀ ≤ η := by linarith [ht.2]
      exact h1.trans_lt
        ((min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδV)))
    have hx₂_contOn : ContinuousOn x₂ (Set.Icc t₀ (t₀ + η)) := fun t ht ↦
      (hballV (hIcc_ball t ht)).2.continuousWithinAt
    obtain ⟨t, ht_Icc, ht_eq⟩ := intermediate_value_Icc
      (le_add_of_nonneg_right hη_pos.le) hx₂_contOn ⟨by rw [hx₂0]; exact hs_pos.le, hs_lt.le⟩
    have ht_gt : t₀ < t := lt_of_le_of_ne ht_Icc.1 (fun h ↦ by rw [← h, hx₂0] at ht_eq; linarith)
    have ht_V : t ∈ V := (hballV (hIcc_ball t ht_Icc)).1
    have ht_close : t - t₀ < 1 / ((k : ℝ) + 1) := by
      have h1 : t - t₀ ≤ η := by linarith [ht_Icc.2]
      have h2 : η ≤ 1 / (2 * ((k : ℝ) + 1)) := min_le_right _ _
      have h3 : 1 / (2 * ((k : ℝ) + 1)) < 1 / ((k : ℝ) + 1) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
      linarith
    exact ⟨s, t, hsU, ht_V, hs_gt, hs_close, ht_gt, ht_close, ht_eq.symm, hs_pos⟩
  choose s_seq t_seq hsU htV hs_gt hs_close ht_gt ht_close hxeq hxpos using hpair
  have htend_of_seq : ∀ {a : ℝ} {u : ℕ → ℝ}, (∀ k, a < u k) →
      (∀ k, u k - a < 1 / ((k : ℝ) + 1)) → Tendsto u atTop (𝓝[≠] a) := fun {a u} hgt hcl ↦ by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u ?_
      (Eventually.of_forall fun k ↦ (hgt k).ne')
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hgt k))]
    have hle : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)
    exact lt_trans (lt_of_lt_of_le (hcl k) hle) hN
  have hlim₁ : Tendsto (fun k ↦ 2 * y₁ (s_seq k) / x₁ (s_seq k) ^ 2) atTop
      (𝓝 (hypCurvature γ₁ s₀)) :=
    (tendsto_lorentz_quad_ratio hγ₁ hsp₁).comp (htend_of_seq hs_gt hs_close)
  have hlim₂ : Tendsto (fun k ↦ 2 * y₂ (t_seq k) / x₂ (t_seq k) ^ 2) atTop
      (𝓝 (hypCurvature γ₂ t₀)) := by
    have h := (tendsto_lorentz_quad_ratio hγ₂ hsp₂).comp (htend_of_seq ht_gt ht_close)
    simpa only [Function.comp_def, hT_eq, ← hn] using h
  have hcurv_le : hypCurvature γ₂ t₀ ≤ hypCurvature γ₁ s₀ := by
    refine le_of_tendsto_of_tendsto hlim₂ hlim₁ (Eventually.of_forall fun k ↦ ?_)
    have hy_le : y₂ (t_seq k) ≤ y₁ (s_seq k) := hUV (s_seq k) (hsU k) (t_seq k) (htV k) (hxeq k)
    dsimp only; rw [← hxeq k]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  refine ⟨hcurv_le, ?_⟩
  rw [hypWeightedCurvature_def, hypWeightedCurvature_def, heq, hn]; linarith

private lemma lorentzCross_contDiff :
    ContDiff ℝ ⊤ (fun q : LorentzSpace × LorentzSpace ↦
      TauCeti.Hyperboloid.lorentzCross q.2 q.1) := by
  let p0 : LorentzSpace →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2)))
  let p1 : LorentzSpace →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2)))
  let pt : LorentzSpace →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))
  have hp0 : ContDiff ℝ ⊤ (fun q : LorentzSpace × LorentzSpace ↦ p0 q.1) :=
    p0.contDiff.comp contDiff_fst
  have hp1 : ContDiff ℝ ⊤ (fun q : LorentzSpace × LorentzSpace ↦ p1 q.1) :=
    p1.contDiff.comp contDiff_fst
  have hpt : ContDiff ℝ ⊤ (fun q : LorentzSpace × LorentzSpace ↦ pt q.1) :=
    pt.contDiff.comp contDiff_fst
  have hq0 : ContDiff ℝ ⊤ (fun q : LorentzSpace × LorentzSpace ↦ p0 q.2) :=
    p0.contDiff.comp contDiff_snd
  have hq1 : ContDiff ℝ ⊤ (fun q : LorentzSpace × LorentzSpace ↦ p1 q.2) :=
    p1.contDiff.comp contDiff_snd
  have hqt : ContDiff ℝ ⊤ (fun q : LorentzSpace × LorentzSpace ↦ pt q.2) :=
    pt.contDiff.comp contDiff_snd
  rw [show (fun q : LorentzSpace × LorentzSpace ↦ TauCeti.Hyperboloid.lorentzCross q.2 q.1) =
      fun q ↦ (-(p0 q.2 * p1 q.1 - p1 q.2 * p0 q.1)) •
          ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) +
        (p1 q.2 * pt q.1 - pt q.2 * p1 q.1) • (0, !₂[1, 0]) +
        (pt q.2 * p0 q.1 - p0 q.2 * pt q.1) • (0, !₂[0, 1]) from funext fun q ↦
    lorentzSpace_ext (by simp [p0, p1, pt]) (by simp [p0, p1, pt]) (by simp [p0, p1, pt])]
  exact (((((hq0.mul hp1).sub (hq1.mul hp0)).neg.smul contDiff_const).add
    (((hq1.mul hpt).sub (hqt.mul hp1)).smul contDiff_const)).add
    (((hqt.mul hp0).sub (hq0.mul hpt)).smul contDiff_const))

/-- Local coincidence maximum principle: if two unit-speed `C^2` curves `γ₁` and `γ₂` agree at `s₀`
away from `hypNorthPole` with matching inward normals and the same constant weighted curvature `C`
in a neighborhood of `s₀`, then `γ₁` and `γ₂` coincide on a neighborhood of `s₀`. -/
theorem hyp_maximumPrinciple_eq_of_const_weightedCurvature (α C : ℝ) {γ₁ γ₂ : ℝ → HypPlane}
    {s₀ : ℝ}
    (hγ₁ : ∀ᶠ s in 𝓝 s₀, ContDiffAt ℝ 2 (fun r ↦ (γ₁ r).toHyperboloid.1) s)
    (hγ₂ : ∀ᶠ s in 𝓝 s₀, ContDiffAt ℝ 2 (fun r ↦ (γ₂ r).toHyperboloid.1) s)
    (hu₁ : ∀ᶠ s in 𝓝 s₀, hypSpeed γ₁ s = 1)
    (hu₂ : ∀ᶠ s in 𝓝 s₀, hypSpeed γ₂ s = 1)
    (heq : γ₁ s₀ = γ₂ s₀) (hN : γ₁ s₀ ≠ hypNorthPole)
    (hn : hypInwardNormal γ₁ s₀ = hypInwardNormal γ₂ s₀)
    (hκ₁ : ∀ᶠ s in 𝓝 s₀, hypWeightedCurvature α γ₁ s = C)
    (hκ₂ : ∀ᶠ s in 𝓝 s₀, hypWeightedCurvature α γ₂ s = C) :
    ∀ᶠ s in 𝓝 s₀, γ₁ s = γ₂ s := by
  let nVec : LorentzSpace × LorentzSpace → LorentzSpace :=
    fun q ↦ -TauCeti.Hyperboloid.lorentzCross q.2 q.1
  let V : LorentzSpace × LorentzSpace → LorentzSpace × LorentzSpace := fun q ↦
    (q.2, q.1 + (C + α * (nVec q).1 /
      (Real.sinh (Real.arcosh q.1.1) * Real.arcosh q.1.1)) • nVec q)
  let f₁ : ℝ → LorentzSpace × LorentzSpace :=
    fun s ↦ ((γ₁ s).toHyperboloid.1, deriv (fun r ↦ (γ₁ r).toHyperboloid.1) s)
  let f₂ : ℝ → LorentzSpace × LorentzSpace :=
    fun s ↦ ((γ₂ s).toHyperboloid.1, deriv (fun r ↦ (γ₂ r).toHyperboloid.1) s)
  have hf_eq : f₁ s₀ = f₂ s₀ := by
    dsimp only [f₁, f₂]
    refine Prod.ext (congrArg (fun p : HypPlane ↦ p.toHyperboloid.1) heq) ?_
    have h1 := lorentzCross_hypInwardNormal_pos
      (deriv_data_of_contDiffAt hγ₁.self_of_nhds).1.self_of_nhds
    have h2 := lorentzCross_hypInwardNormal_pos
      (deriv_data_of_contDiffAt hγ₂.self_of_nhds).1.self_of_nhds
    rw [hu₁.self_of_nhds, inv_one, one_smul] at h1
    rw [hu₂.self_of_nhds, inv_one, one_smul] at h2
    rw [← h1, ← h2, hn, heq]
  have hz_gt : 1 < (f₁ s₀).1.1 := by
    change 1 < (γ₁ s₀).toHyperboloid.1.1
    rw [← TauCeti.HyperboloidSpace.cosh_dist_origin_right (γ₁ s₀)]
    exact Real.one_lt_cosh.mpr (dist_pos.mpr hN).ne'
  have hV_c1 : ContDiffAt ℝ 1 V (f₁ s₀) := by
    have hn_c1 : ContDiffAt ℝ 1 nVec (f₁ s₀) := (lorentzCross_contDiff.of_le le_top).neg.contDiffAt
    have hq1_c1 : ContDiffAt ℝ 1 (fun q : LorentzSpace × LorentzSpace ↦ q.1.1) (f₁ s₀) :=
      ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))).contDiff.comp
        contDiff_fst).contDiffAt
    have harc_c1 : ContDiffAt ℝ 1 (fun q : LorentzSpace × LorentzSpace ↦ Real.arcosh q.1.1)
        (f₁ s₀) :=
      ContDiffAt.comp (g := Real.arcosh) (f₁ s₀) (Real.contDiffAt_arcosh (n := 1) hz_gt) hq1_c1
    have harc_pos : 0 < Real.arcosh (f₁ s₀).1.1 := Real.arcosh_pos hz_gt
    have hden_ne : Real.sinh (Real.arcosh (f₁ s₀).1.1) * Real.arcosh (f₁ s₀).1.1 ≠ 0 :=
      mul_ne_zero (Real.sinh_pos_iff.mpr harc_pos).ne' harc_pos.ne'
    have hnum_c1 : ContDiffAt ℝ 1 (fun q : LorentzSpace × LorentzSpace ↦ α * (nVec q).1)
        (f₁ s₀) :=
      contDiffAt_const.mul
        ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))).contDiff.contDiffAt.comp
          (f₁ s₀) hn_c1)
    have hden_c1 : ContDiffAt ℝ 1
        (fun q : LorentzSpace × LorentzSpace ↦
          Real.sinh (Real.arcosh q.1.1) * Real.arcosh q.1.1) (f₁ s₀) :=
      (Real.contDiff_sinh.contDiffAt.comp (f₁ s₀) harc_c1).mul harc_c1
    exact contDiffAt_snd.prodMk (contDiffAt_fst.add
      ((contDiffAt_const.add (hnum_c1.div hden_c1 hden_ne)).smul hn_c1))
  obtain ⟨K, S, hS, hLip⟩ := hV_c1.exists_lipschitzOnWith
  have hsol : ∀ {γ : ℝ → HypPlane},
      (∀ᶠ s in 𝓝 s₀, ContDiffAt ℝ 2 (fun r ↦ (γ r).toHyperboloid.1) s) →
      (∀ᶠ s in 𝓝 s₀, hypSpeed γ s = 1) →
      γ s₀ ≠ hypNorthPole →
      (∀ᶠ s in 𝓝 s₀, hypWeightedCurvature α γ s = C) →
      ∀ᶠ s in 𝓝 s₀,
        HasDerivAt (fun r ↦ ((γ r).toHyperboloid.1, deriv (fun u ↦ (γ u).toHyperboloid.1) r))
          (V ((γ s).toHyperboloid.1, deriv (fun u ↦ (γ u).toHyperboloid.1) s)) s := by
    intro γ hγ hu hNγ hκ
    have hN_nhds : ∀ᶠ s in 𝓝 s₀, γ s ≠ hypNorthPole :=
      (continuousAt_hypPlane_of_val hγ.self_of_nhds.continuousAt).eventually
        (isOpen_ne.mem_nhds hNγ)
    have hnhds := (eventually_eventually_nhds.mpr (hγ.and hu)).and
      (hγ.and (hu.and (hN_nhds.and hκ)))
    refine hnhds.mono fun s ⟨hloc, hγs, hus, hNs, hκs⟩ ↦ ?_
    obtain ⟨hd1, hd2⟩ := deriv_data_of_contDiffAt hγs
    refine HasDerivAt.prodMk hd1.self_of_nhds.hasDerivAt (hd2.hasDerivAt.congr_deriv ?_)
    set p := (γ s).toHyperboloid.1
    set T := deriv (fun u ↦ (γ u).toHyperboloid.1) s
    set n := hypInwardNormal γ s
    have hn_eq : n = nVec (p, T) := by
      dsimp only [n, nVec, p, T]
      rw [hypInwardNormal_def, hypNormal_def, hus, inv_one, one_smul]
    obtain ⟨h00, h11, h22, h01, h02, h12⟩ :=
      hypFrame_orthonormal hd1.self_of_nhds (by rw [hus]; exact one_ne_zero)
    rw [hus, inv_one, one_smul] at h11 h01 h12
    change TauCeti.lorentzForm p p = -1 at h00
    change TauCeti.lorentzForm T T = 1 at h11
    change TauCeti.lorentzForm n n = 1 at h22
    change TauCeti.lorentzForm p T = 0 at h01
    change TauCeti.lorentzForm p n = 0 at h02
    change TauCeti.lorentzForm T n = 0 at h12
    have hacc_p : TauCeti.lorentzForm (deriv (deriv (fun u ↦ (γ u).toHyperboloid.1)) s) p = -1 := by
      rw [lorentzForm_secondDeriv_pos hγs, hus, one_pow]
    have hacc_T : TauCeti.lorentzForm (deriv (deriv (fun u ↦ (γ u).toHyperboloid.1)) s) T = 0 := by
      have h1_nhds : (fun u ↦ TauCeti.lorentzForm (deriv (fun r ↦ (γ r).toHyperboloid.1) u)
          (deriv (fun r ↦ (γ r).toHyperboloid.1) u)) =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) :=
        hloc.mono fun u ⟨hγu, huu⟩ ↦ by
          dsimp only
          rw [lorentzForm_vel_self_eq_speed_sq (deriv_data_of_contDiffAt hγu).1.self_of_nhds,
            huu, one_pow]
      have hz : deriv (fun u ↦ TauCeti.lorentzForm (deriv (fun r ↦ (γ r).toHyperboloid.1) u)
          (deriv (fun r ↦ (γ r).toHyperboloid.1) u)) s = 0 := by
        rw [Filter.EventuallyEq.deriv_eq h1_nhds]; simp
      rw [(hasDerivAt_lorentzForm hd2.hasDerivAt hd2.hasDerivAt).deriv,
        TauCeti.lorentzForm_comm T] at hz; linarith
    have hacc_n : TauCeti.lorentzForm (deriv (deriv (fun u ↦ (γ u).toHyperboloid.1)) s) n =
        hypCurvature γ s := by
      rw [hypCurvature_def, hus, one_pow, div_one]
    have hcurv_eq : hypCurvature γ s =
        C + α * (nVec (p, T)).1 / (Real.sinh (Real.arcosh p.1) * Real.arcosh p.1) := by
      have hdist : dist (γ s) hypNorthPole = Real.arcosh p.1 := by
        rw [dist_comm, hypNorthPole_def, TauCeti.HyperboloidSpace.dist_origin_left]
      have hxi : TauCeti.lorentzForm n (hypRayTangent (γ s)) =
          n.1 / Real.sinh (Real.arcosh p.1) := by
        rw [hypRayTangent_def, hdist, map_smul, map_add, map_smul, smul_eq_mul, smul_eq_mul,
          lorentzForm_hypInwardNormal_pos γ s, mul_zero, add_zero, lorentzForm_plane]
        simp only [PiLp.zero_apply, mul_zero, add_zero, zero_sub, mul_one]; ring
      rw [hypWeightedCurvature_def, hxi, hdist, hn_eq] at hκs
      rw [← hκs]; ring
    have hsub0 : deriv (deriv (fun u ↦ (γ u).toHyperboloid.1)) s -
        (p + hypCurvature γ s • n) = 0 := by
      refine eq_zero_of_lorentzForm_orthonormal_eq_zero h00 h11 h22 h01 h02 h12 ?_ ?_ ?_
      · simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul,
          hacc_p, h00, TauCeti.lorentzForm_comm n p, h02]; ring
      · simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul,
          hacc_T, h01, TauCeti.lorentzForm_comm n T, h12]; ring
      · simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul,
          hacc_n, h02, h22]; ring
    dsimp only [V]; rw [sub_eq_zero.mp hsub0, ← hcurv_eq, ← hn_eq]
  have hf₁_mem : ∀ᶠ s in 𝓝 s₀, f₁ s ∈ S :=
    (hγ₁.self_of_nhds.continuousAt.prodMk
      (deriv_data_of_contDiffAt hγ₁.self_of_nhds).2.continuousAt).eventually hS
  have hS₂ : S ∈ 𝓝 (f₂ s₀) := hf_eq ▸ hS
  have hf₂_mem : ∀ᶠ s in 𝓝 s₀, f₂ s ∈ S :=
    (hγ₂.self_of_nhds.continuousAt.prodMk
      (deriv_data_of_contDiffAt hγ₂.self_of_nhds).2.continuousAt).eventually hS₂
  have huniq : f₁ =ᶠ[𝓝 s₀] f₂ :=
    ODE_solution_unique_of_eventually (v := fun _ ↦ V) (s := fun _ ↦ S) (K := K)
      (Eventually.of_forall fun _ ↦ hLip)
      ((hsol hγ₁ hu₁ hN hκ₁).and hf₁_mem)
      ((hsol hγ₂ hu₂ (heq ▸ hN) hκ₂).and hf₂_mem) hf_eq
  exact huniq.mono fun s hs ↦ TauCeti.HyperboloidSpace.ext (congrArg Prod.fst hs)

private lemma le_of_sqrt_cosh_add_sinh_le {r x a b : ℝ} (hr : 0 < r)
    (ha : |a| < Real.sinh r / Real.cosh r) (hb : |b| < Real.sinh r / Real.cosh r)
    (hle : Real.sqrt (1 + x ^ 2 + a ^ 2) * Real.cosh r + a * Real.sinh r ≤
      Real.sqrt (1 + x ^ 2 + b ^ 2) * Real.cosh r + b * Real.sinh r) : a ≤ b := by
  set s₁ := Real.sqrt (1 + x ^ 2 + a ^ 2); set s₂ := Real.sqrt (1 + x ^ 2 + b ^ 2)
  have hs₁ : 1 ≤ s₁ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hs₂ : 1 ≤ s₂ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hdiff : (s₁ - s₂) * (s₁ + s₂) = (a - b) * (a + b) := by
    have h1 : s₁ ^ 2 = 1 + x ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)
    have h2 : s₂ ^ 2 = 1 + x ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
    linear_combination h1 - h2
  have hsum_pos : 0 < s₁ + s₂ := by linarith
  have hfactor : 0 < (s₁ + s₂) * Real.sinh r + (a + b) * Real.cosh r := by
    have hch : 0 < Real.cosh r := Real.cosh_pos r
    have ha1 : -(Real.sinh r / Real.cosh r) < a := (abs_lt.mp ha).1
    have hb1 : -(Real.sinh r / Real.cosh r) < b := (abs_lt.mp hb).1
    rw [← neg_div] at ha1 hb1
    have ha' : -Real.sinh r < a * Real.cosh r := (div_lt_iff₀ hch).mp ha1
    have hb' : -Real.sinh r < b * Real.cosh r := (div_lt_iff₀ hch).mp hb1
    have hsh : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
    nlinarith
  have hprod : (a - b) * ((s₁ + s₂) * Real.sinh r + (a + b) * Real.cosh r) ≤ 0 := by
    have hmul : (s₁ + s₂) * (s₁ * Real.cosh r + a * Real.sinh r -
        (s₂ * Real.cosh r + b * Real.sinh r)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hsum_pos.le (by linarith)
    linarith [show (a - b) * ((s₁ + s₂) * Real.sinh r + (a + b) * Real.cosh r) =
      (s₁ + s₂) * (s₁ * Real.cosh r + a * Real.sinh r - (s₂ * Real.cosh r + b * Real.sinh r))
      from by linear_combination -Real.cosh r * hdiff]
  by_contra hgt; push Not at hgt; exact not_lt.mpr hprod (mul_pos (sub_pos.mpr hgt) hfactor)

private lemma cosh_dist_northPole_in_frame {p₀ : HypPlane} {T₀ n₀ : LorentzSpace}
    (hp₀ : p₀ ≠ hypNorthPole)
    (h11 : TauCeti.lorentzForm T₀ T₀ = 1) (h22 : TauCeti.lorentzForm n₀ n₀ = 1)
    (h01 : TauCeti.lorentzForm p₀.toHyperboloid.1 T₀ = 0)
    (h02 : TauCeti.lorentzForm p₀.toHyperboloid.1 n₀ = 0)
    (h12 : TauCeti.lorentzForm T₀ n₀ = 0)
    {σ : ℝ} (hnξ : hypRayTangent p₀ = σ • n₀) (q : HypPlane) :
    Real.cosh (dist q hypNorthPole) =
      Real.sqrt (1 + TauCeti.lorentzForm q.toHyperboloid.1 T₀ ^ 2 +
          TauCeti.lorentzForm q.toHyperboloid.1 n₀ ^ 2) * Real.cosh (dist p₀ hypNorthPole) +
        σ * TauCeti.lorentzForm q.toHyperboloid.1 n₀ * Real.sinh (dist p₀ hypNorthPole) := by
  set p := p₀.toHyperboloid.1; set r := dist p₀ hypNorthPole
  set z := -TauCeti.lorentzForm q.toHyperboloid.1 p
  set x := TauCeti.lorentzForm q.toHyperboloid.1 T₀
  set y := TauCeti.lorentzForm q.toHyperboloid.1 n₀
  have h00 : TauCeti.lorentzForm p p = -1 := p₀.lorentzForm_self_eq_neg_one
  have hdecomp : q.toHyperboloid.1 = z • p + x • T₀ + y • n₀ := by
    refine sub_eq_zero.mp (eq_zero_of_lorentzForm_orthonormal_eq_zero h00 h11 h22 h01 h02 h12
      ?_ ?_ ?_)
    · simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul,
        h00, TauCeti.lorentzForm_comm T₀ p, h01, TauCeti.lorentzForm_comm n₀ p, h02, z]; ring
    · simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul,
        h01, h11, TauCeti.lorentzForm_comm n₀ T₀, h12, x]; ring
    · simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul,
        h02, h12, h22, y]; ring
  have hz_pos : 0 ≤ z := by
    dsimp only [z, p]; rw [← TauCeti.HyperboloidSpace.cosh_dist q p₀]; exact (Real.cosh_pos _).le
  have hz_sq : z ^ 2 = 1 + x ^ 2 + y ^ 2 := by
    have hqq := q.lorentzForm_self_eq_neg_one
    rw [hdecomp] at hqq
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h00, h11, h22, h01, h02, h12,
      TauCeti.lorentzForm_comm T₀ p, TauCeti.lorentzForm_comm n₀ p,
      TauCeti.lorentzForm_comm n₀ T₀] at hqq
    linarith
  have hz_eq : z = Real.sqrt (1 + x ^ 2 + y ^ 2) := by rw [← hz_sq, Real.sqrt_sq hz_pos]
  have hN_eq : ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) =
      Real.cosh r • p - (σ * Real.sinh r) • n₀ := by
    have hsh : Real.sinh r ≠ 0 := (Real.sinh_pos_iff.mpr (dist_pos.mpr hp₀)).ne'
    have hpN : TauCeti.lorentzForm p (1, 0) = -Real.cosh r := by
      have h := TauCeti.HyperboloidSpace.cosh_dist p₀ hypNorthPole
      rw [val_hypNorthPole] at h; linarith
    have hray : σ • n₀ = -(Real.sinh r)⁻¹ • ((1, 0) + (-Real.cosh r) • p) := by
      have h := hypRayTangent_def p₀; rw [hnξ] at h; dsimp only [r, p] at hpN ⊢; rwa [hpN] at h
    have h1 := congrArg (fun v : LorentzSpace ↦ (-Real.sinh r) • v) hray
    simp only [smul_smul, neg_mul, mul_neg, neg_neg, mul_inv_cancel₀ hsh, one_smul] at h1
    calc ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))
        = ((1, 0) + (-Real.cosh r) • p) + Real.cosh r • p := by simp [neg_smul]
      _ = (-(Real.sinh r * σ)) • n₀ + Real.cosh r • p := by rw [← h1]
      _ = Real.cosh r • p - (σ * Real.sinh r) • n₀ := by
        rw [sub_eq_add_neg, add_comm, neg_smul, mul_comm]
  have hch := TauCeti.HyperboloidSpace.cosh_dist q hypNorthPole
  rw [val_hypNorthPole, hN_eq, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hch
  have hq : Real.cosh (dist q hypNorthPole) = z * Real.cosh r + σ * y * Real.sinh r := by
    dsimp only [z, y, p]; linarith
  rw [hq, hz_eq]

private lemma hypInwardNormal_circle_inward {r : ℝ} (hr : 0 < r) (v₀ : ℝ) :
    hypInwardNormal (fun s ↦ hypPsi r s) v₀ = -hypRayTangent (hypPsi r v₀) := by
  apply lorentzCoordEquiv.injective
  have hsh : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
  have hsp : hypSpeed (fun s ↦ hypPsi r s) v₀ = Real.sinh r := by
    rw [hypSpeed_hypPsi (u := fun _ ↦ r) (v := fun s ↦ s)
      (differentiableAt_const r) differentiableAt_id]
    simp [Real.sqrt_sq hsh.le]
  rw [map_neg, lorentzCoordEquiv_hypRayTangent_hypPsi hr v₀,
    lorentzCoordEquiv_hypInwardNormal (u := fun _ ↦ r) (v := fun s ↦ s)
      (differentiableAt_const r) differentiableAt_id, hsp]
  ext i; fin_cases i <;> simp <;> field_simp [hsh.ne']

private lemma hypInwardNormal_eq_pm_rayTangent_of_extr {γ : ℝ → HypPlane} {s₀ : ℝ}
    (hγ : ContDiffAt ℝ 2 (fun s ↦ (γ s).toHyperboloid.1) s₀) (hsp : 0 < hypSpeed γ s₀)
    (hN : γ s₀ ≠ hypNorthPole)
    (hextr : IsLocalExtr (fun s ↦ dist (γ s) hypNorthPole) s₀) :
    hypInwardNormal γ s₀ = -hypRayTangent (γ s₀) ∨
      hypInwardNormal γ s₀ = hypRayTangent (γ s₀) := by
  have hd1 := (deriv_data_of_contDiffAt hγ).1.self_of_nhds
  have hvel_ξ : TauCeti.lorentzForm (deriv (fun s ↦ (γ s).toHyperboloid.1) s₀)
      (hypRayTangent (γ s₀)) = 0 := hextr.hasDerivAt_eq_zero (hasDerivAt_dist_northPole hd1 hN)
  obtain ⟨h00, h11, h22, h01, h02, h12⟩ := hypFrame_orthonormal hd1 hsp.ne'
  set n := hypInwardNormal γ s₀; set ξ := hypRayTangent (γ s₀)
  set c : ℝ := TauCeti.lorentzForm ξ n
  have hξ_eq : ξ = c • n := by
    refine sub_eq_zero.mp (eq_zero_of_lorentzForm_orthonormal_eq_zero h00 h11 h22 h01 h02 h12
      ?_ ?_ ?_)
    · simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
        TauCeti.lorentzForm_comm n, h02, mul_zero, sub_zero]
      rw [TauCeti.lorentzForm_comm]
      exact TauCeti.Hyperboloid.lorentzForm_eq_zero_of_mem_tangent _ (hypRayTangent_mem_tangent _)
    · simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
      rw [TauCeti.lorentzForm_comm ξ, hvel_ξ, lorentzForm_hypInwardNormal_vel]; ring
    · simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, h22, mul_one, sub_self, c]
  have hc_sq : c ^ 2 = 1 := by
    have h1 := TauCeti.Hyperboloid.isSpacelikeUnit_iff.mp (isSpacelikeUnit_hypRayTangent hN)
    change TauCeti.lorentzForm ξ ξ = 1 at h1
    rw [hξ_eq] at h1; simp only [map_smul, smul_apply, smul_eq_mul, h22] at h1; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using hc_sq : c ^ 2 = (1 : ℝ) ^ 2) with hc1 | hc1
  · right; rw [hc1, one_smul] at hξ_eq; exact hξ_eq.symm
  · left; rw [hc1, neg_one_smul] at hξ_eq; rw [hξ_eq, neg_neg]

private lemma hyp_liesAbove_circle_of_extr {γ c : ℝ → HypPlane} {s₀ t₀ σ : ℝ}
    (hγ : ContDiffAt ℝ 2 (fun s ↦ (γ s).toHyperboloid.1) s₀)
    (hc : ContDiffAt ℝ 2 (fun t ↦ (c t).toHyperboloid.1) t₀)
    (hsp : 0 < hypSpeed γ s₀) (hN : γ s₀ ≠ hypNorthPole)
    (heq : γ s₀ = c t₀) (hdist_c : ∀ t, dist (c t) hypNorthPole = dist (γ s₀) hypNorthPole)
    (hσ : σ = 1 ∨ σ = -1) (hnξ : hypRayTangent (γ s₀) = σ • hypInwardNormal γ s₀)
    (hextr : ∀ᶠ s in 𝓝 s₀,
      σ * Real.cosh (dist (γ s₀) hypNorthPole) ≤ σ * Real.cosh (dist (γ s) hypNorthPole)) :
    HypLiesAbove γ s₀ c t₀ := by
  have hd1 := (deriv_data_of_contDiffAt hγ).1.self_of_nhds
  obtain ⟨_, h11, h22, h01, h02, h12⟩ := hypFrame_orthonormal hd1 hsp.ne'
  set r := dist (γ s₀) hypNorthPole
  have hr : 0 < r := dist_pos.mpr hN
  have hth_pos : 0 < Real.sinh r / Real.cosh r :=
    div_pos (Real.sinh_pos_iff.mpr hr) (Real.cosh_pos r)
  let n₀ := hypInwardNormal γ s₀
  have hU1 : ∀ᶠ s in 𝓝 s₀, |TauCeti.lorentzForm (γ s).toHyperboloid.1 n₀| <
      Real.sinh r / Real.cosh r :=
    (((TauCeti.lorentzForm (E := EuclideanSpace ℝ (Fin 2))).continuous₂.continuousAt.comp
      (hγ.continuousAt.prodMk continuousAt_const)).abs).eventually
      (Iio_mem_nhds (by
        change |TauCeti.lorentzForm (γ s₀).toHyperboloid.1 (hypInwardNormal γ s₀)| < _
        rw [h02, abs_zero]; exact hth_pos))
  have hV1 : ∀ᶠ t in 𝓝 t₀, |TauCeti.lorentzForm (c t).toHyperboloid.1 n₀| <
      Real.sinh r / Real.cosh r :=
    (((TauCeti.lorentzForm (E := EuclideanSpace ℝ (Fin 2))).continuous₂.continuousAt.comp
      (hc.continuousAt.prodMk continuousAt_const)).abs).eventually
      (Iio_mem_nhds (by
        change |TauCeti.lorentzForm (c t₀).toHyperboloid.1 (hypInwardNormal γ s₀)| < _
        rw [← heq, h02, abs_zero]; exact hth_pos))
  refine ⟨_, hU1.and hextr, _, hV1, fun s ⟨hs_abs, hs_ex⟩ t ht_abs hx_eq ↦ ?_⟩
  have h1 := cosh_dist_northPole_in_frame hN h11 h22 h01 h02 h12 hnξ (γ s)
  have h2 := cosh_dist_northPole_in_frame hN h11 h22 h01 h02 h12 hnξ (c t)
  rw [hdist_c t] at h2
  rcases hσ with rfl | rfl
  · simp only [one_mul] at hs_ex h1 h2
    have hle : Real.sqrt (1 + TauCeti.lorentzForm (c t).toHyperboloid.1
          ((hypSpeed γ s₀)⁻¹ • deriv (fun r ↦ (γ r).toHyperboloid.1) s₀) ^ 2 +
          TauCeti.lorentzForm (c t).toHyperboloid.1 n₀ ^ 2) * Real.cosh r +
        TauCeti.lorentzForm (c t).toHyperboloid.1 n₀ * Real.sinh r ≤
        Real.sqrt (1 + TauCeti.lorentzForm (c t).toHyperboloid.1
          ((hypSpeed γ s₀)⁻¹ • deriv (fun r ↦ (γ r).toHyperboloid.1) s₀) ^ 2 +
          TauCeti.lorentzForm (γ s).toHyperboloid.1 n₀ ^ 2) * Real.cosh r +
        TauCeti.lorentzForm (γ s).toHyperboloid.1 n₀ * Real.sinh r := by
      dsimp only [r, n₀] at h1 h2 hs_ex ⊢; rw [hx_eq] at h1; linarith
    exact le_of_sqrt_cosh_add_sinh_le hr ht_abs hs_abs hle
  · simp only [neg_one_mul] at hs_ex h1 h2
    have hle : Real.sqrt (1 + TauCeti.lorentzForm (γ s).toHyperboloid.1
          ((hypSpeed γ s₀)⁻¹ • deriv (fun r ↦ (γ r).toHyperboloid.1) s₀) ^ 2 +
          (-TauCeti.lorentzForm (γ s).toHyperboloid.1 n₀) ^ 2) * Real.cosh r +
        (-TauCeti.lorentzForm (γ s).toHyperboloid.1 n₀) * Real.sinh r ≤
        Real.sqrt (1 + TauCeti.lorentzForm (γ s).toHyperboloid.1
          ((hypSpeed γ s₀)⁻¹ • deriv (fun r ↦ (γ r).toHyperboloid.1) s₀) ^ 2 +
          (-TauCeti.lorentzForm (c t).toHyperboloid.1 n₀) ^ 2) * Real.cosh r +
        (-TauCeti.lorentzForm (c t).toHyperboloid.1 n₀) * Real.sinh r := by
      dsimp only [r, n₀] at h1 h2 hs_ex ⊢; rw [← hx_eq] at h2
      simp only [neg_sq, neg_mul]; linarith
    have hle' := le_of_sqrt_cosh_add_sinh_le hr (by rw [abs_neg]; exact hs_abs)
      (by rw [abs_neg]; exact ht_abs) hle
    linarith

private lemma hyp_orient_reversal_at {α : ℝ} {γ : ℝ → HypPlane} {s₀ : ℝ}
    (hγ : ContDiffAt ℝ 2 (fun s ↦ (γ s).toHyperboloid.1) s₀)
    (hsp : 0 < hypSpeed γ s₀) (hw : hypWeightedCurvature α γ s₀ = 0) :
    let γ' : ℝ → HypPlane := fun s ↦ γ (2 * s₀ - s)
    ContDiffAt ℝ 2 (fun s ↦ (γ' s).toHyperboloid.1) s₀ ∧ 0 < hypSpeed γ' s₀ ∧
      γ' s₀ = γ s₀ ∧ hypWeightedCurvature α γ' s₀ = 0 ∧
      hypInwardNormal γ' s₀ = -hypInwardNormal γ s₀ ∧
      Tendsto (fun s ↦ 2 * s₀ - s) (𝓝 s₀) (𝓝 s₀) := by
  have hs0 : 2 * s₀ - s₀ = s₀ := by ring
  refine ⟨(contDiffAt_comp_sub_iff γ (2 * s₀) s₀).mpr (hs0.symm ▸ hγ), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hypSpeed_comp_sub, hs0]; exact hsp
  · simp [hs0]
  · rw [hypWeightedCurvature_comp_sub, hs0, hw, neg_zero]
  · rw [hypInwardNormal_comp_sub, hs0]
  · have h : ContinuousAt (fun s : ℝ ↦ 2 * s₀ - s) s₀ :=
      continuousAt_const.sub continuousAt_id
    simpa [hs0] using h.tendsto

/-- Local maximum distance bound: if a regular `C^2` curve `γ` with vanishing `α`-weighted
curvature at `s₀` attains a local maximum of `t ↦ dist (γ t) hypNorthPole` at `s₀` with
`γ s₀ ≠ hypNorthPole`, then `α ≤ -dist (γ s₀) hypNorthPole * Real.coth (dist (γ s₀) hypNorthPole)`.
-/
theorem hyp_alpha_le_of_localMax_dist {α : ℝ} {γ : ℝ → HypPlane} {s₀ : ℝ}
    (hγ : ContDiffAt ℝ 2 (fun s ↦ (γ s).toHyperboloid.1) s₀)
    (hsp : 0 < hypSpeed γ s₀) (hN : γ s₀ ≠ hypNorthPole)
    (hw : hypWeightedCurvature α γ s₀ = 0)
    (hmax : ∀ᶠ s in 𝓝 s₀, dist (γ s) hypNorthPole ≤ dist (γ s₀) hypNorthPole) :
    α ≤ -dist (γ s₀) hypNorthPole * Real.coth (dist (γ s₀) hypNorthPole) := by
  suffices hmain : ∀ {γ' : ℝ → HypPlane},
      ContDiffAt ℝ 2 (fun s ↦ (γ' s).toHyperboloid.1) s₀ → 0 < hypSpeed γ' s₀ →
      γ' s₀ = γ s₀ → hypWeightedCurvature α γ' s₀ = 0 →
      hypInwardNormal γ' s₀ = -hypRayTangent (γ' s₀) →
      (∀ᶠ s in 𝓝 s₀, dist (γ' s) hypNorthPole ≤ dist (γ' s₀) hypNorthPole) →
      α ≤ -dist (γ' s₀) hypNorthPole * Real.coth (dist (γ' s₀) hypNorthPole) by
    rcases hypInwardNormal_eq_pm_rayTangent_of_extr hγ hsp hN (Or.inr hmax) with h | h
    · exact hmain hγ hsp rfl hw h hmax
    · obtain ⟨hγ', hsp', heq', hw', hn', htend⟩ := hyp_orient_reversal_at hγ hsp hw
      refine heq' ▸ hmain hγ' hsp' heq' hw' ?_ (by simpa [heq'] using htend.eventually hmax)
      dsimp only at heq' ⊢; rw [hn', h, heq']
  intro γ' hγ' hsp' heq' hw' hn' hmax'
  have hN' : γ' s₀ ≠ hypNorthPole := heq' ▸ hN
  set r := dist (γ' s₀) hypNorthPole
  have hr : 0 < r := dist_pos.mpr hN'
  obtain ⟨u₀, hu₀, v₀, hv₀⟩ := exists_hypPsi_eq_of_ne_northPole hN'
  have hu₀_eq : u₀ = r := by dsimp only [r]; rw [← hv₀, dist_hypPsi_northPole hu₀.le]
  subst hu₀_eq
  let c : ℝ → HypPlane := fun t ↦ hypPsi r t
  have hc_c2 : ContDiffAt ℝ 2 (fun t ↦ (c t).toHyperboloid.1) v₀ :=
    (contDiff_hypPsiVec.of_le le_top).contDiffAt (n := 2).comp v₀
      (contDiffAt_const.prodMk contDiffAt_id)
  have hsh : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
  have hc_sp : 0 < hypSpeed c v₀ := by
    rw [hypSpeed_hypPsi (u := fun _ ↦ r) (v := fun t ↦ t)
      (differentiableAt_const r) differentiableAt_id]
    simpa [Real.sqrt_sq hsh.le] using hsh
  have hn_eq : hypInwardNormal γ' s₀ = hypInwardNormal c v₀ := by
    rw [hn', ← hv₀, hypInwardNormal_circle_inward hr v₀]
  have habove := hyp_liesAbove_circle_of_extr hγ' hc_c2 hsp' hN' hv₀.symm
    (fun t ↦ dist_hypPsi_northPole hr.le t) (Or.inr rfl) (by rw [hn', neg_one_smul, neg_neg])
    (hmax'.mono fun s hs ↦ by
      simp only [neg_one_mul, neg_le_neg_iff]
      exact Real.cosh_le_cosh.mpr (by
        rw [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg]; exact hs))
  have hmp := (hyp_maximumPrinciple_le α hγ' hc_c2 hsp' hc_sp hv₀.symm hn_eq habove).2
  rw [hw', hypWeightedCurvature_circle_inward α hr v₀] at hmp
  have h1 := mul_nonpos_of_nonpos_of_nonneg hmp hr.le
  rw [div_mul_cancel₀ _ hr.ne'] at h1; linarith

/-- Local minimum distance bound: if a regular `C^2` curve `γ` with vanishing `α`-weighted
curvature at `s₀` attains a local minimum of `t ↦ dist (γ t) hypNorthPole` at `s₀` with
`γ s₀ ≠ hypNorthPole`, then `-dist (γ s₀) hypNorthPole * Real.coth (dist (γ s₀) hypNorthPole) ≤ α`.
-/
theorem hyp_alpha_ge_of_localMin_dist {α : ℝ} {γ : ℝ → HypPlane} {s₀ : ℝ}
    (hγ : ContDiffAt ℝ 2 (fun s ↦ (γ s).toHyperboloid.1) s₀)
    (hsp : 0 < hypSpeed γ s₀) (hN : γ s₀ ≠ hypNorthPole)
    (hw : hypWeightedCurvature α γ s₀ = 0)
    (hmin : ∀ᶠ s in 𝓝 s₀, dist (γ s₀) hypNorthPole ≤ dist (γ s) hypNorthPole) :
    -dist (γ s₀) hypNorthPole * Real.coth (dist (γ s₀) hypNorthPole) ≤ α := by
  suffices hmain : ∀ {γ' : ℝ → HypPlane},
      ContDiffAt ℝ 2 (fun s ↦ (γ' s).toHyperboloid.1) s₀ → 0 < hypSpeed γ' s₀ →
      γ' s₀ = γ s₀ → hypWeightedCurvature α γ' s₀ = 0 →
      hypInwardNormal γ' s₀ = hypRayTangent (γ' s₀) →
      (∀ᶠ s in 𝓝 s₀, dist (γ' s₀) hypNorthPole ≤ dist (γ' s) hypNorthPole) →
      -dist (γ' s₀) hypNorthPole * Real.coth (dist (γ' s₀) hypNorthPole) ≤ α by
    rcases hypInwardNormal_eq_pm_rayTangent_of_extr hγ hsp hN (Or.inl hmin) with h | h
    · obtain ⟨hγ', hsp', heq', hw', hn', htend⟩ := hyp_orient_reversal_at hγ hsp hw
      refine heq' ▸ hmain hγ' hsp' heq' hw' ?_ (by simpa [heq'] using htend.eventually hmin)
      dsimp only at heq' ⊢; rw [hn', h, neg_neg, heq']
    · exact hmain hγ hsp rfl hw h hmin
  intro γ' hγ' hsp' heq' hw' hn' hmin'
  have hN' : γ' s₀ ≠ hypNorthPole := heq' ▸ hN
  set r := dist (γ' s₀) hypNorthPole
  have hr : 0 < r := dist_pos.mpr hN'
  obtain ⟨u₀, hu₀, v₀, hv₀⟩ := exists_hypPsi_eq_of_ne_northPole hN'
  have hu₀_eq : u₀ = r := by dsimp only [r]; rw [← hv₀, dist_hypPsi_northPole hu₀.le]
  subst hu₀_eq
  let c : ℝ → HypPlane := fun t ↦ hypPsi r (-t)
  have hc_c2 : ContDiffAt ℝ 2 (fun t ↦ (c t).toHyperboloid.1) (-v₀) :=
    (contDiff_hypPsiVec.of_le le_top).contDiffAt (n := 2).comp (-v₀)
      (contDiffAt_const.prodMk contDiffAt_id.neg)
  have hsh : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
  have heq_c : c = fun s ↦ (fun u ↦ hypPsi r u) (0 - s) := funext fun s ↦ by simp [c]
  have hc_sp : 0 < hypSpeed c (-v₀) := by
    rw [heq_c, hypSpeed_comp_sub, zero_sub, neg_neg,
      hypSpeed_hypPsi (u := fun _ ↦ r) (v := fun t ↦ t) (differentiableAt_const r)
        differentiableAt_id]
    simpa [Real.sqrt_sq hsh.le] using hsh
  have hn_eq : hypInwardNormal γ' s₀ = hypInwardNormal c (-v₀) := by
    rw [heq_c, hypInwardNormal_comp_sub, zero_sub, neg_neg,
      hypInwardNormal_circle_inward hr v₀, neg_neg, hv₀, hn']
  have hc_eq : γ' s₀ = c (-v₀) := by simp [c, hv₀]
  have habove := hyp_liesAbove_circle_of_extr hγ' hc_c2 hsp' hN' hc_eq
    (fun t ↦ dist_hypPsi_northPole hr.le (-t)) (Or.inl rfl) (by rw [hn', one_smul])
    (hmin'.mono fun s hs ↦ by
      simp only [one_mul]
      exact Real.cosh_le_cosh.mpr (by
        rw [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg]; exact hs))
  have hmp := (hyp_maximumPrinciple_le α hγ' hc_c2 hsp' hc_sp hc_eq hn_eq habove).2
  rw [hw', hypWeightedCurvature_circle_outward α hr (-v₀)] at hmp
  have h1 := mul_nonpos_of_nonpos_of_nonneg hmp hr.le
  rw [div_mul_cancel₀ _ hr.ne'] at h1; linarith

/-! ### Section 3: Classification of closed stationary curves -/

/-- Every periodic `α`-stationary curve `γ` (`Function.Periodic γ L`, `0 < L`) on `ℝ` lies on a
single circle centered at `hypNorthPole` of radius `r > 0`, satisfies `α = -r * Real.coth r < -1`,
and covers the entire circle `{p : HypPlane | dist p hypNorthPole = r}`. -/
theorem hyperbolic_closed_stationary_eq_circle {α L : ℝ} (hL : 0 < L) {γ : ℝ → HypPlane}
    (hper : Function.Periodic γ L) (hstat : IsHyperbolicStationary α γ Set.univ) :
    ∃ r > 0, (∀ t : ℝ, dist (γ t) hypNorthPole = r) ∧ α = -r * Real.coth r ∧ α < -1 ∧
      Set.range γ = {p : HypPlane | dist p hypNorthPole = r} := by
  obtain ⟨hN, hγ, hreg, _⟩ := (isHyperbolicStationary_def α γ Set.univ).mp hstat
  have hw := (hypWeightedCurvature_eq_zero_iff_stationary convex_univ (a₀ := 0) (b₀ := 1)
    zero_lt_one (subset_univ _) hN hγ hreg).mp hstat
  have hγ_cont : Continuous γ :=
    continuous_iff_continuousAt.mpr fun t ↦ continuousAt_hypPlane_of_val (hγ t trivial).continuousAt
  have hd_cont : Continuous (fun t ↦ dist (γ t) hypNorthPole) := hγ_cont.dist continuous_const
  have hne_Icc : (Set.Icc (0 : ℝ) L).Nonempty := ⟨0, left_mem_Icc.mpr hL.le⟩
  obtain ⟨t₁, _, ht₁_min⟩ := isCompact_Icc.exists_isMinOn hne_Icc hd_cont.continuousOn
  obtain ⟨t₂, _, ht₂_max⟩ := isCompact_Icc.exists_isMaxOn hne_Icc hd_cont.continuousOn
  have hred : ∀ t : ℝ, ∃ t' ∈ Set.Icc (0 : ℝ) L, γ t = γ t' := fun t ↦ by
    let k : ℤ := ⌊t / L⌋
    refine ⟨t - (k : ℝ) * L, ⟨?_, ?_⟩, ?_⟩
    · have := (le_div_iff₀ hL).mp (Int.floor_le (t / L)); linarith
    · have := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (t / L)); linarith
    · simpa [sub_add_cancel] using hper.int_mul k (t - (k : ℝ) * L)
  have hmin_all : ∀ t : ℝ, dist (γ t₁) hypNorthPole ≤ dist (γ t) hypNorthPole := fun t ↦ by
    obtain ⟨t', ht', heq⟩ := hred t; rw [heq]; exact ht₁_min ht'
  have hmax_all : ∀ t : ℝ, dist (γ t) hypNorthPole ≤ dist (γ t₂) hypNorthPole := fun t ↦ by
    obtain ⟨t', ht', heq⟩ := hred t; rw [heq]; exact ht₂_max ht'
  set r₁ := dist (γ t₁) hypNorthPole; set r₂ := dist (γ t₂) hypNorthPole
  have hr₁ : 0 < r₁ := dist_pos.mpr (hN t₁ trivial)
  have hr₂ : 0 < r₂ := dist_pos.mpr (hN t₂ trivial)
  have hr₁₂ : r₁ ≤ r₂ := hmin_all t₂
  have hge : -r₁ * Real.coth r₁ ≤ α :=
    hyp_alpha_ge_of_localMin_dist (hγ t₁ trivial) (hreg t₁ trivial) (hN t₁ trivial)
      (hw t₁ trivial) (Eventually.of_forall hmin_all)
  have hle : α ≤ -r₂ * Real.coth r₂ :=
    hyp_alpha_le_of_localMax_dist (hγ t₂ trivial) (hreg t₂ trivial) (hN t₂ trivial)
      (hw t₂ trivial) (Eventually.of_forall hmax_all)
  have hr_eq : r₁ = r₂ := by
    by_contra hne; have hlt := strictMonoOn_mul_coth hr₁ hr₂ (lt_of_le_of_ne hr₁₂ hne)
    linarith
  have hdist : ∀ t : ℝ, dist (γ t) hypNorthPole = r₁ := fun t ↦
    le_antisymm (hr_eq ▸ hmax_all t) (hmin_all t)
  have hα_eq : α = -r₁ * Real.coth r₁ := by rw [← hr_eq] at hle; linarith
  have hα_lt : α < -1 := by
    have h1 : 1 < r₁ * Real.coth r₁ := by
      rw [← Real.mulCoth_of_ne_zero hr₁.ne']; exact Real.one_lt_mulCoth_of_ne_zero hr₁.ne'
    linarith
  refine ⟨r₁, hr₁, hdist, hα_eq, hα_lt, ?_⟩
  ext p; constructor
  · rintro ⟨t, rfl⟩; exact hdist t
  · intro hp
    change dist p hypNorthPole = r₁ at hp
    obtain ⟨u, v, hu, hv, hlift⟩ := exists_hypPsi_lift convex_univ (mem_univ (0 : ℝ)) hN hγ
    have hu_eq : ∀ t : ℝ, u t = r₁ := fun t ↦ by
      have h2 := hdist t
      rw [(hlift t trivial).2, dist_hypPsi_northPole (hlift t trivial).1.le] at h2; exact h2
    have hdv_ne : ∀ t : ℝ, deriv v t ≠ 0 := fun t hdv ↦ by
      have hdu : deriv u t = 0 := by rw [show u = fun _ ↦ r₁ from funext hu_eq, deriv_const]
      have hγ_eq : (fun s ↦ (γ s).toHyperboloid.1) =
          fun s ↦ (hypPsi (u s) (v s)).toHyperboloid.1 :=
        funext fun s ↦ congrArg (fun q : HypPlane ↦ q.toHyperboloid.1) (hlift s trivial).2
      have hsp_eq : hypSpeed γ t = hypSpeed (fun s ↦ hypPsi (u s) (v s)) t := by
        simp only [hypSpeed_def, hγ_eq]
      have hsp_pos := hreg t trivial
      rw [hsp_eq, hypSpeed_hypPsi ((hu t trivial).differentiableAt (by decide))
        ((hv t trivial).differentiableAt (by decide)), hdu, hdv] at hsp_pos
      simp at hsp_pos
    have hv_ne : v L ≠ v 0 := fun hv_eq ↦ by
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_zero hL
        (continuous_iff_continuousAt.mpr fun t ↦ (hv t trivial).continuousAt).continuousOn
        hv_eq.symm (fun t _ ↦ ((hv t trivial).differentiableAt (by decide)).hasDerivAt)
      exact hdv_ne c hc
    have hcos_eq : Real.cos (v L - v 0) = 1 := by
      have hγL : hypPsi r₁ (v L) = hypPsi r₁ (v 0) := by
        have h1 : γ L = γ 0 := by simpa using hper 0
        calc hypPsi r₁ (v L) = hypPsi (u L) (v L) := by rw [hu_eq L]
          _ = γ L := (hlift L trivial).2.symm
          _ = γ 0 := h1
          _ = hypPsi (u 0) (v 0) := (hlift 0 trivial).2
          _ = hypPsi r₁ (v 0) := by rw [hu_eq 0]
      have hval := congrArg (fun q : HypPlane ↦ q.toHyperboloid.1) hγL
      rw [val_hypPsi, val_hypPsi] at hval
      have hsh : Real.sinh r₁ ≠ 0 := (Real.sinh_pos_iff.mpr hr₁).ne'
      have hc : Real.cos (v L) = Real.cos (v 0) := mul_left_cancel₀ hsh
        (by simpa [hypPsiVec_snd_zero] using congrArg (fun q : LorentzSpace ↦ q.2 0) hval)
      have hs : Real.sin (v L) = Real.sin (v 0) := mul_left_cancel₀ hsh
        (by simpa [hypPsiVec_snd_one] using congrArg (fun q : LorentzSpace ↦ q.2 1) hval)
      rw [Real.cos_sub, hc, hs]; simpa [sq] using Real.cos_sq_add_sin_sq (v 0)
    have hspan : 2 * Real.pi ≤ |v L - v 0| := by
      by_contra hlt; push Not at hlt; have hbounds := abs_lt.mp hlt
      exact sub_ne_zero.mpr hv_ne
        ((Real.cos_eq_one_iff_of_lt_of_lt hbounds.1 hbounds.2).mp hcos_eq)
    have hp_ne : p ≠ hypNorthPole := fun h ↦ by rw [h, dist_self] at hp; exact hr₁.ne hp
    obtain ⟨u_p, hu_p, θ, hθ⟩ := exists_hypPsi_eq_of_ne_northPole hp_ne
    have hup_eq : u_p = r₁ := by rw [← hθ, dist_hypPsi_northPole hu_p.le] at hp; exact hp
    subst hup_eq
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    let m : ℝ := min (v 0) (v L); let M : ℝ := max (v 0) (v L)
    have hmM : 2 * Real.pi ≤ M - m := by
      dsimp only [m, M]
      rcases le_total (v 0) (v L) with hle | hle
      · rw [max_eq_right hle, min_eq_left hle]
        rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hspan
      · rw [max_eq_left hle, min_eq_right hle]
        rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hspan; linarith
    let k : ℤ := ⌈(m - θ) / (2 * Real.pi)⌉
    have hlo : m ≤ θ + (k : ℝ) * (2 * Real.pi) := by
      have := (div_le_iff₀ h2pi).mp (Int.le_ceil ((m - θ) / (2 * Real.pi))); linarith
    have hhi : θ + (k : ℝ) * (2 * Real.pi) ≤ M := by
      have h1 := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one ((m - θ) / (2 * Real.pi))) h2pi
      rw [add_mul, one_mul, div_mul_cancel₀ _ h2pi.ne'] at h1; linarith
    have hmem_uIcc : θ + (k : ℝ) * (2 * Real.pi) ∈ Set.uIcc (v 0) (v L) := by
      rw [← Set.Icc_min_max]; exact ⟨hlo, hhi⟩
    have hv_cont : ContinuousOn v (Set.uIcc 0 L) :=
      (continuous_iff_continuousAt.mpr fun t ↦ (hv t trivial).continuousAt).continuousOn
    obtain ⟨t, _, ht_eq⟩ := intermediate_value_uIcc hv_cont hmem_uIcc
    exact ⟨t, by rw [(hlift t trivial).2, hu_eq t, ht_eq, hypPsi_add_int_mul_two_pi, hθ]⟩

/-! ### Section 4: Unboundedness of stationary curves for `-1 ≤ α` -/

private lemma hyp_false_of_isMax_dist_on_open {α : ℝ} (hα : -1 ≤ α)
    {γ : ℝ → HypPlane} {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hstat : IsHyperbolicStationary α γ I) {t₂ : ℝ} (ht₂ : t₂ ∈ I)
    (hmax_all : ∀ s ∈ I, dist (γ s) hypNorthPole ≤ dist (γ t₂) hypNorthPole) : False := by
  obtain ⟨hN, hγ, hreg, _⟩ := (isHyperbolicStationary_def α γ I).mp hstat
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hI_open t₂ ht₂
  have hsub : Set.Icc (t₂ - δ / 2) (t₂ + δ / 2) ⊆ I := fun s hs ↦
    hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
  have hw := (hypWeightedCurvature_eq_zero_iff_stationary hI_conv (a₀ := t₂ - δ / 2)
    (b₀ := t₂ + δ / 2) (by linarith) hsub hN hγ hreg).mp hstat t₂ ht₂
  have hmax : ∀ᶠ s in 𝓝 t₂, dist (γ s) hypNorthPole ≤ dist (γ t₂) hypNorthPole :=
    Filter.eventually_of_mem (hI_open.mem_nhds ht₂) hmax_all
  have hle := hyp_alpha_le_of_localMax_dist (hγ t₂ ht₂) (hreg t₂ ht₂) (hN t₂ ht₂) hw hmax
  have hr₂ : 0 < dist (γ t₂) hypNorthPole := dist_pos.mpr (hN t₂ ht₂)
  have h1 : 1 < dist (γ t₂) hypNorthPole * Real.coth (dist (γ t₂) hypNorthPole) := by
    rw [← Real.mulCoth_of_ne_zero hr₂.ne']; exact Real.one_lt_mulCoth_of_ne_zero hr₂.ne'
  linarith

/-- If `-1 ≤ α`, then any `α`-stationary curve `γ` on a nonempty open convex interval `I` whose
image `γ '' I` is closed in `HypPlane` is unbounded. -/
theorem hyperbolic_stationary_unbounded_of_isClosed_image {α : ℝ} (hα : -1 ≤ α)
    {γ : ℝ → HypPlane} {I : Set ℝ} (hI_open : IsOpen I) (hI_ne : I.Nonempty) (hI_conv : Convex ℝ I)
    (hstat : IsHyperbolicStationary α γ I) (hclosed : IsClosed (γ '' I)) :
    ¬ Bornology.IsBounded (γ '' I) := by
  intro hbdd
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall hypNorthPole
  have hcomp : IsCompact (γ '' I) :=
    (isCompact_closedBall_hypNorthPole R).of_isClosed_subset hclosed hR
  obtain ⟨p₂, ⟨t₂, ht₂, rfl⟩, hp₂_max⟩ :=
    hcomp.exists_isMaxOn (hI_ne.image γ) (continuous_id.dist continuous_const).continuousOn
  exact hyp_false_of_isMax_dist_on_open hα hI_open hI_conv hstat ht₂
    fun s hs ↦ hp₂_max (show γ s ∈ γ '' I from ⟨s, hs, rfl⟩)

/-- If `-1 ≤ α`, then any `α`-stationary curve `γ` on a nonempty open convex interval `I` that is
proper into the punctured hyperbolic plane `{p : HypPlane // p ≠ hypNorthPole}` is unbounded. -/
theorem hyperbolic_stationary_unbounded_of_proper_punctured {α : ℝ} (hα : -1 ≤ α)
    {γ : ℝ → HypPlane} {I : Set ℝ} (hI_open : IsOpen I) (hI_ne : I.Nonempty) (hI_conv : Convex ℝ I)
    (hstat : IsHyperbolicStationary α γ I)
    (hproper : IsProperMap
      (fun t : I ↦ (⟨γ t.1, hstat.1 t.1 t.2⟩ : {p : HypPlane // p ≠ hypNorthPole}))) :
    ¬ Bornology.IsBounded (γ '' I) := by
  intro hbdd; obtain ⟨hN, _, _, _⟩ := (isHyperbolicStationary_def α γ I).mp hstat
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall hypNorthPole
  obtain ⟨t₁, ht₁⟩ := hI_ne
  set r₀ := dist (γ t₁) hypNorthPole; have hr₀ : 0 < r₀ := dist_pos.mpr (hN t₁ ht₁)
  let K : Set {q : HypPlane // q ≠ hypNorthPole} :=
    {p | r₀ ≤ dist p.1 hypNorthPole ∧ dist p.1 hypNorthPole ≤ R}
  let f : I → {q : HypPlane // q ≠ hypNorthPole} := fun t ↦ ⟨γ t.1, hstat.1 t.1 t.2⟩
  have hS_comp : IsCompact (f ⁻¹' K) := hproper.isCompact_preimage (isCompact_annulus_punctured hr₀)
  have hS_ne : (f ⁻¹' K).Nonempty :=
    ⟨⟨t₁, ht₁⟩, le_rfl, Metric.mem_closedBall.mp (hR ⟨t₁, ht₁, rfl⟩)⟩
  have hf_cont : Continuous (fun t : I ↦ dist (γ t.1) hypNorthPole) :=
    (continuous_subtype_val.comp hproper.continuous).dist continuous_const
  obtain ⟨⟨t₂, ht₂⟩, ht₂_mem, ht₂_max⟩ := hS_comp.exists_isMaxOn hS_ne hf_cont.continuousOn
  refine hyp_false_of_isMax_dist_on_open hα hI_open hI_conv hstat ht₂ fun s hs ↦ ?_
  by_cases hlt : dist (γ s) hypNorthPole < r₀
  · exact hlt.le.trans ht₂_mem.1
  · push Not at hlt
    exact ht₂_max (show (⟨s, hs⟩ : I) ∈ f ⁻¹' K from
      ⟨hlt, Metric.mem_closedBall.mp (hR ⟨s, hs, rfl⟩)⟩)

/-- If `-1 ≤ α`, then any `α`-stationary curve `γ` on a nonempty open convex interval `I` that is
proper into `HypPlane` is unbounded. -/
theorem hyperbolic_stationary_unbounded_of_proper {α : ℝ} (hα : -1 ≤ α)
    {γ : ℝ → HypPlane} {I : Set ℝ} (hI_open : IsOpen I) (hI_ne : I.Nonempty)
    (hI_conv : Convex ℝ I) (hstat : IsHyperbolicStationary α γ I)
    (hproper : IsProperMap (fun t : I ↦ γ t.1)) : ¬ Bornology.IsBounded (γ '' I) := by
  intro hbdd; obtain ⟨t₀, ht₀⟩ := hI_ne
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall hypNorthPole
  have hpre : (fun t : I ↦ γ t.1) ⁻¹' Metric.closedBall hypNorthPole R = univ :=
    Set.eq_univ_of_forall fun t ↦ hR ⟨t.1, t.2, rfl⟩
  have hcomp : IsCompact (univ : Set I) :=
    hpre ▸ hproper.isCompact_preimage (isCompact_closedBall_hypNorthPole R)
  have hcont : Continuous (fun t : I ↦ dist (γ t.1) hypNorthPole) :=
    hproper.continuous.dist continuous_const
  obtain ⟨⟨t₂, ht₂⟩, -, ht₂_max⟩ :=
    hcomp.exists_isMaxOn ⟨⟨t₀, ht₀⟩, mem_univ _⟩ hcont.continuousOn
  exact hyp_false_of_isMax_dist_on_open hα hI_open hI_conv hstat ht₂ fun s hs ↦
    ht₂_max (mem_univ ⟨s, hs⟩)

end Papers.arxiv_2510_00544
