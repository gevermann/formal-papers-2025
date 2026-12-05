module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eyal Neuman, Sturmius Tuschmann,
   "Stochastic Graphon Games with Interventions", arXiv:2507.00561,
   https://arxiv.org/abs/2507.00561. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00561.Defs_LQ

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Basic

/-!
# Linear-Quadratic Graphon Game and Optimal Targeted Interventions

Formalizes Section 4.2 (`The Infinite-Player Game` of `sec:LQ`) and Section 7 (`sec:LQ-proofs`)
from Neuman and Tuschmann, *Stochastic Graphon Games with Interventions* (`arXiv:2507.00561`),
under standard Lean axioms without `sorry`: vector-valued Parseval expansion and spectral
multipliers, `HasAttainedMaxAmplification`, explicit continuum Nash equilibrium and welfare
(Remark 4.9, `rem:property-graphon`), Lagrange multiplier and optimal targeted intervention
(Theorem 4.11, `thm:LQ-graphon`; Corollary 4.13, `corollary:similarity-ratio-graphon`), and a
concrete non-vacuity witness. Unconditional $\beta \ge 0$ and $w < 0$ corollaries and the
unattained-amplification counterexample live in `LQGraphonCounterexamples`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_00561

open MeasureTheory ProbabilityTheory TauCeti.DenseGraphLimits TauCeti.unitInterval
open InnerProductSpace Set
open scoped ENNReal NNReal InnerProductSpace unitInterval

private abbrev L2I := Lp ℝ 2 (volume : Measure unitInterval)
private abbrev L2H (H : Type*) [NormedAddCommGroup H] := Lp H 2 (volume : Measure unitInterval)
private abbrev TotalEigenIdx (W : GraphonSpace) : Type := Σ lam : ℝ, GraphonEigenIndex W lam
private abbrev specW (W : GraphonSpace) : Set ℝ := spectrum ℝ (graphonOp W.toSymmKernel)

private def totalEigenFun (W : GraphonSpace) (p : TotalEigenIdx W) : L2I :=
  (graphonEigenBasis W p.1 p.2 : L2I)

/-! ### 1. Mode profiles, total eigenbasis, Parseval identity, and spectral multipliers -/

section ModeProfile

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Rank-one mode profile $x \mapsto e(x) \cdot c \in L^2([0, 1]; H)$. -/
def modeProfile (c : H) (e : Lp ℝ 2 (volume : Measure unitInterval)) :
    Lp H 2 (volume : Measure unitInterval) :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight c).compLp e

/-- Definitional formula for `modeProfile`. -/
theorem modeProfile_def (c : H) (e : Lp ℝ 2 (volume : Measure unitInterval)) :
    modeProfile c e = ((ContinuousLinearMap.id ℝ ℝ).smulRight c).compLp e := by rfl

private theorem coeFn_modeProfile (c : H) (e : L2I) :
    ⇑(modeProfile c e) =ᵐ[volume] fun x : unitInterval ↦ e x • c :=
  ContinuousLinearMap.coeFn_compLp' ((ContinuousLinearMap.id ℝ ℝ).smulRight c) e

/-- Inner product of two rank-one mode profiles factors into scalar and vector inner products. -/
theorem inner_modeProfile (c₁ c₂ : H) (e₁ e₂ : Lp ℝ 2 (volume : Measure unitInterval)) :
    ⟪modeProfile c₁ e₁, modeProfile c₂ e₂⟫_ℝ = ⟪e₁, e₂⟫_ℝ * ⟪c₁, c₂⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  have hae : (fun x : unitInterval ↦ ⟪(modeProfile c₁ e₁) x, (modeProfile c₂ e₂) x⟫_ℝ) =ᵐ[volume]
      fun x : unitInterval ↦ ⟪e₁ x, e₂ x⟫_ℝ * ⟪c₁, c₂⟫_ℝ := by
    filter_upwards [coeFn_modeProfile c₁ e₁, coeFn_modeProfile c₂ e₂] with x h1 h2
    rw [h1, h2, real_inner_smul_left, real_inner_smul_right, RCLike.inner_apply, conj_trivial]; ring
  rw [integral_congr_ae hae, integral_mul_const]

/-- Squared $L^2$-norm of a rank-one mode profile equals `‖c‖ ^ 2 * ‖e‖ ^ 2`. -/
theorem norm_sq_modeProfile (c : H) (e : Lp ℝ 2 (volume : Measure unitInterval)) :
    ‖modeProfile c e‖ ^ 2 = ‖c‖ ^ 2 * ‖e‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_modeProfile, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, mul_comm]

/-- Pairing `modeProfile c e` with `a` recovers `⟪c, graphonModeCoeff a e⟫_ℝ`. -/
theorem inner_modeProfile_right [CompleteSpace H] (c : H)
    (e : Lp ℝ 2 (volume : Measure unitInterval)) (a : Lp H 2 (volume : Measure unitInterval)) :
    ⟪modeProfile c e, a⟫_ℝ = ⟪c, graphonModeCoeff a e⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def, graphonModeCoeff_def]
  have hae : (fun x : unitInterval ↦ ⟪(modeProfile c e) x, a x⟫_ℝ) =ᵐ[volume]
      fun x : unitInterval ↦ ⟪c, e x • a x⟫_ℝ :=
    (coeFn_modeProfile c e).mono fun _ hx ↦ by
      dsimp only; rw [hx, real_inner_smul_left, real_inner_smul_right]
  rw [integral_congr_ae hae]
  simpa only [innerSL_apply_apply] using (innerSL ℝ c).integral_comp_comm (integrable_smul_lp a e)

private theorem graphonModeCoeff_sub_left (θ₁ θ₂ : L2H H) (e : L2I) :
    graphonModeCoeff (θ₁ - θ₂) e = graphonModeCoeff θ₁ e - graphonModeCoeff θ₂ e := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ θ₂, graphonModeCoeff_add_left, graphonModeCoeff_smul_left,
    neg_one_smul, ← sub_eq_add_neg]

private theorem graphonModeCoeff_modeProfile [CompleteSpace H] (c : H) (e₁ e₂ : L2I) :
    graphonModeCoeff (modeProfile c e₁) e₂ = ⟪e₂, e₁⟫_ℝ • c :=
  ext_inner_left ℝ fun _ ↦ by
    rw [← inner_modeProfile_right, inner_modeProfile, real_inner_smul_right]

end ModeProfile

private theorem orthonormal_totalEigenFun (W : GraphonSpace) : Orthonormal ℝ (totalEigenFun W) := by
  refine ⟨fun p ↦ (orthonormal_graphonEigenBasis W p.1).1 p.2, fun p q hpq ↦ ?_⟩
  by_cases hlam : p.1 = q.1
  · rcases p with ⟨lam, j⟩; rcases q with ⟨lam', k⟩; dsimp only at hlam; subst hlam
    exact (orthonormal_graphonEigenBasis W lam).2 (fun hjk ↦ hpq (congrArg (Sigma.mk lam) hjk))
  · exact inner_graphonEigenBasis_eq_zero_of_ne hlam p.2 q.2
private theorem orthogonal_span_range_totalEigenFun_eq_bot (W : GraphonSpace) :
    (Submodule.span ℝ (Set.range (totalEigenFun W)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro f hf
  have hbot : (⨆ lam : ℝ, graphonEigenspace W lam)ᗮ = ⊥ := by
    simp_rw [graphonEigenspace_def, graphonOp_def]
    exact ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
      (isCompactOperator_kernelIntegralCLM W.toSymmKernel)
      (isSelfAdjoint_kernelIntegralCLM W.toSymmKernel).isSymmetric
  have hle : ⨆ lam : ℝ, graphonEigenspace W lam ≤ LinearMap.ker (innerSL ℝ f).toLinearMap :=
    iSup_le fun lam u hu ↦ by
      let L : graphonEigenspace W lam →L[ℝ] ℝ :=
        (innerSL ℝ f).comp (graphonEigenspace W lam).subtypeL
      have hsum := ((graphonEigenBasis W lam).hasSum_repr ⟨u, hu⟩).map L L.continuous
      simp only [Function.comp_def] at hsum
      have hzero : (fun j : GraphonEigenIndex W lam ↦
          L ((graphonEigenBasis W lam).repr ⟨u, hu⟩ j • graphonEigenBasis W lam j)) = fun _ ↦ 0 :=
        funext fun j ↦ by
          have hfj : ⟪(graphonEigenBasis W lam j : L2I), f⟫_ℝ = 0 :=
            (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨⟨lam, j⟩, rfl⟩)
          rw [map_smul]
          change (graphonEigenBasis W lam).repr ⟨u, hu⟩ j •
            ⟪f, (graphonEigenBasis W lam j : L2I)⟫_ℝ = 0
          rw [real_inner_comm, hfj, smul_zero]
      rw [hzero] at hsum
      simpa only [L, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
        LinearMap.mem_ker, ContinuousLinearMap.coe_coe] using hsum.unique hasSum_zero
  have hmem : f ∈ (⨆ lam : ℝ, graphonEigenspace W lam)ᗮ :=
    (Submodule.mem_orthogonal _ _).mpr fun u hu ↦ by
      rw [real_inner_comm]; exact LinearMap.mem_ker.mp (hle hu)
  rw [hbot] at hmem; exact (Submodule.mem_bot ℝ).mp hmem
private def graphonTotalBasis (W : GraphonSpace) : HilbertBasis (TotalEigenIdx W) ℝ L2I :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_totalEigenFun W)
    (orthogonal_span_range_totalEigenFun_eq_bot W)
private theorem graphonTotalBasis_apply (W : GraphonSpace) (p : TotalEigenIdx W) :
    graphonTotalBasis W p = totalEigenFun W p :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot (orthonormal_totalEigenFun W)
    (orthogonal_span_range_totalEigenFun_eq_bot W)) p
private theorem countable_totalEigenIdx (W : GraphonSpace) : Countable (TotalEigenIdx W) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  exact (orthonormal_totalEigenFun W).countable_of_separableSpace
private theorem norm_sq_finset_sum_orthogonal {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : ι → E} (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℝ = 0)
    (s : Finset ι) : ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i (fun _ _ hji ↦ horth hji.symm) (fun h ↦ (h hi).elim),
    real_inner_self_eq_norm_sq]
private theorem summable_of_orthogonal {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {v : ι → E}
    (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℝ = 0) (hsq : Summable fun i ↦ ‖v i‖ ^ 2) :
    Summable v := by
  rw [summable_iff_cauchySeq_finset, cauchySeq_finset_iff_vanishing_norm]; intro ε hε
  obtain ⟨s, hs⟩ := (cauchySeq_finset_iff_vanishing_norm.mp
    (summable_iff_cauchySeq_finset.mp hsq)) (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨s, fun t ht ↦ ?_⟩; have hnorm : ‖∑ i ∈ t, ‖v i‖ ^ 2‖ < ε ^ 2 := hs t ht
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    ← norm_sq_finset_sum_orthogonal horth t] at hnorm
  by_contra hge; linarith [pow_le_pow_left₀ hε.le (not_lt.mp hge) 2]
private theorem norm_sq_tsum_of_orthogonal {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {v : ι → E}
    (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℝ = 0) (hsq : Summable fun i ↦ ‖v i‖ ^ 2) :
    ‖∑' i : ι, v i‖ ^ 2 = ∑' i : ι, ‖v i‖ ^ 2 := by
  have h1 := ((continuous_norm.pow 2).tendsto (∑' i, v i)).comp
    (summable_of_orthogonal horth hsq).hasSum
  exact (show HasSum (fun i : ι ↦ ‖v i‖ ^ 2) (‖∑' i : ι, v i‖ ^ 2) by
    change Filter.Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, ‖v i‖ ^ 2) _ _
    rwa [← funext (norm_sq_finset_sum_orthogonal horth)]).tsum_eq.symm

section ParsevalAndSpectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Bounded spectral multiplier `m(W) a = ∑_{λ, j} m(λ) ⟨e_{λ, j}, a⟩ e_{λ, j}`. -/
def graphonSpectralMult (W : GraphonSpace) (m : ℝ → ℝ)
    (a : Lp H 2 (volume : Measure unitInterval)) : Lp H 2 (volume : Measure unitInterval) :=
  ∑' p : Σ lam : ℝ, GraphonEigenIndex W lam,
    modeProfile (m p.1 • graphonModeCoeff a (graphonEigenBasis W p.1 p.2 : L2I))
      (graphonEigenBasis W p.1 p.2 : L2I)

/-- Definitional formula for `graphonSpectralMult`. -/
theorem graphonSpectralMult_def (W : GraphonSpace) (m : ℝ → ℝ)
    (a : Lp H 2 (volume : Measure unitInterval)) :
    graphonSpectralMult W m a =
      ∑' p : Σ lam : ℝ, GraphonEigenIndex W lam,
        modeProfile
          (m p.1 • graphonModeCoeff a
            (graphonEigenBasis W p.1 p.2 : Lp ℝ 2 (volume : Measure unitInterval)))
          (graphonEigenBasis W p.1 p.2 : Lp ℝ 2 (volume : Measure unitInterval)) := by rfl

private theorem orthogonal_modeProfile_totalEigenFun (W : GraphonSpace) (c : TotalEigenIdx W → H) :
    Pairwise fun p q : TotalEigenIdx W ↦
      ⟪modeProfile (c p) (totalEigenFun W p), modeProfile (c q) (totalEigenFun W q)⟫_ℝ = 0 :=
  fun _ _ hpq ↦ by dsimp only; rw [inner_modeProfile, (orthonormal_totalEigenFun W).2 hpq, zero_mul]

variable [CompleteSpace H]

private theorem graphonModeCoeff_of_hasSum_modeProfile (W : GraphonSpace) {c : TotalEigenIdx W → H}
    {a : L2H H} (hhas : HasSum (fun p ↦ modeProfile (c p) (totalEigenFun W p)) a)
    (p : TotalEigenIdx W) : graphonModeCoeff a (totalEigenFun W p) = c p := by
  have hmap : HasSum (fun q ↦ graphonModeCoeff (modeProfile (c q) (totalEigenFun W q))
      (totalEigenFun W p)) (graphonModeCoeff a (totalEigenFun W p)) := by
    simpa only [Function.comp_def, graphonModeCoeffCLM_apply] using
      hhas.map (graphonModeCoeffCLM H (totalEigenFun W p))
        (graphonModeCoeffCLM H (totalEigenFun W p)).continuous
  have hself : graphonModeCoeff (modeProfile (c p) (totalEigenFun W p)) (totalEigenFun W p) =
      c p := by
    simp only [graphonModeCoeff_modeProfile, real_inner_self_eq_norm_sq,
      (orthonormal_totalEigenFun W).1 p, one_pow, one_smul]
  exact hmap.unique (hself ▸ hasSum_single p fun q hqp ↦ by
    simp only [graphonModeCoeff_modeProfile, (orthonormal_totalEigenFun W).2 hqp.symm, zero_smul])
private theorem summable_norm_sq_graphonModeCoeff (W : GraphonSpace) (a : L2H H) :
    Summable (fun p : TotalEigenIdx W ↦ ‖graphonModeCoeff a (totalEigenFun W p)‖ ^ 2) := by
  refine summable_of_sum_le (fun _ ↦ sq_nonneg _) (c := ‖a‖ ^ 2) fun s ↦ ?_
  set v : TotalEigenIdx W → L2H H :=
    fun p ↦ modeProfile (graphonModeCoeff a (totalEigenFun W p)) (totalEigenFun W p)
  have hS_norm : ‖∑ p ∈ s, v p‖ ^ 2 = ∑ p ∈ s, ‖graphonModeCoeff a (totalEigenFun W p)‖ ^ 2 := by
    rw [norm_sq_finset_sum_orthogonal (orthogonal_modeProfile_totalEigenFun W _) s]
    exact Finset.sum_congr rfl fun p _ ↦ by
      simp only [v, norm_sq_modeProfile, (orthonormal_totalEigenFun W).1 p, one_pow, mul_one]
  have hS_inner : ⟪a, ∑ p ∈ s, v p⟫_ℝ = ∑ p ∈ s, ‖graphonModeCoeff a (totalEigenFun W p)‖ ^ 2 := by
    rw [real_inner_comm, sum_inner]
    exact Finset.sum_congr rfl fun p _ ↦ by
      simp only [v, inner_modeProfile_right, real_inner_self_eq_norm_sq]
  have hsub : 0 ≤ ‖a - ∑ p ∈ s, v p‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, hS_inner, hS_norm] at hsub; linarith
private theorem eq_zero_of_graphonModeCoeff_eq_zero (W : GraphonSpace) {d : L2H H}
    (hd : ∀ p : TotalEigenIdx W, graphonModeCoeff d (totalEigenFun W p) = 0) : d = 0 := by
  have hscalar : ∀ c : H, ∀ᵐ x : unitInterval ∂volume, ⟪c, d x⟫_ℝ = 0 := fun c ↦ by
    set g : L2I := (innerSL ℝ c).compLp d
    have hg_ae := ContinuousLinearMap.coeFn_compLp (innerSL ℝ c) d
    have hg_zero : g = 0 := (graphonTotalBasis W).repr.injective <| by
      ext p
      rw [map_zero, lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply,
        graphonTotalBasis_apply, ← graphonModeCoeff_real_eq_inner g (totalEigenFun W p),
        graphonModeCoeff_def]
      have hae : (fun x : unitInterval ↦ totalEigenFun W p x • g x) =ᵐ[volume]
          fun x : unitInterval ↦ ⟪c, totalEigenFun W p x • d x⟫_ℝ :=
        hg_ae.mono fun _ hx ↦ by
          dsimp only; rw [hx, smul_eq_mul, real_inner_smul_right, innerSL_apply_apply]
      have hcomm := (innerSL ℝ c).integral_comp_comm (integrable_smul_lp d (totalEigenFun W p))
      simp only [innerSL_apply_apply] at hcomm
      rw [integral_congr_ae hae, hcomm, ← graphonModeCoeff_def, hd p, inner_zero_right]
    filter_upwards [hg_ae, Lp.coeFn_zero ℝ 2 (volume : Measure unitInterval)] with x hx h0
    rw [← innerSL_apply_apply (𝕜 := ℝ) c (d x), ← hx]
    change (g : unitInterval → ℝ) x = 0
    rw [hg_zero, h0, Pi.zero_apply]
  obtain ⟨D, hD_count, hD_sub⟩ :=
    (Lp.aestronglyMeasurable d).stronglyMeasurable_mk.isSeparable_range
  have : Countable D := hD_count.to_subtype; refine Lp.ext ?_
  filter_upwards [(Lp.aestronglyMeasurable d).ae_eq_mk, ae_all_iff.mpr fun c : D ↦ hscalar c,
    Lp.coeFn_zero H 2 (volume : Measure unitInterval)] with x hfx hx h0
  rw [h0, Pi.zero_apply]; refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_; by_contra hne
  have hpos : 0 < ‖d x‖ := norm_pos_iff.mpr fun hz ↦ hne (by simp [hz])
  obtain ⟨y, hyD, hy⟩ :=
    Metric.mem_closure_iff.mp (hfx ▸ hD_sub ⟨x, rfl⟩) (‖d x‖ / 2) (half_pos hpos)
  have hcs := abs_real_inner_le_norm (d x - y) (d x)
  rw [inner_sub_left, hx ⟨y, hyD⟩, sub_zero, real_inner_self_eq_norm_sq,
    abs_of_nonneg (sq_nonneg _), ← dist_eq_norm] at hcs
  nlinarith [mul_lt_mul_of_pos_right hy hpos]
private theorem graphonModeCoeff_injective (W : GraphonSpace) {a b : L2H H}
    (h : ∀ p : TotalEigenIdx W,
      graphonModeCoeff a (totalEigenFun W p) = graphonModeCoeff b (totalEigenFun W p)) : a = b :=
  sub_eq_zero.mp (eq_zero_of_graphonModeCoeff_eq_zero W fun p ↦ by
    rw [graphonModeCoeff_sub_left, h p, sub_self])
private theorem summable_norm_sq_modeProfile_coeff (W : GraphonSpace) (a : L2H H) :
    Summable fun p : TotalEigenIdx W ↦
      ‖modeProfile (graphonModeCoeff a (totalEigenFun W p)) (totalEigenFun W p)‖ ^ 2 :=
  (summable_norm_sq_graphonModeCoeff W a).congr fun p ↦ by
    simp only [norm_sq_modeProfile, (orthonormal_totalEigenFun W).1 p, one_pow, mul_one]
private theorem hasSum_modeProfile_graphonModeCoeff (W : GraphonSpace) (a : L2H H) :
    HasSum (fun p : TotalEigenIdx W ↦
      modeProfile (graphonModeCoeff a (totalEigenFun W p)) (totalEigenFun W p)) a := by
  have hsum := (summable_of_orthogonal (orthogonal_modeProfile_totalEigenFun W _)
    (summable_norm_sq_modeProfile_coeff W a)).hasSum
  simpa only [graphonModeCoeff_injective W fun p ↦
    graphonModeCoeff_of_hasSum_modeProfile W hsum p] using hsum
private theorem tsum_norm_sq_graphonModeCoeff (W : GraphonSpace) (a : L2H H) :
    ∑' p : TotalEigenIdx W, ‖graphonModeCoeff a (totalEigenFun W p)‖ ^ 2 = ‖a‖ ^ 2 := by
  have hnorm := norm_sq_tsum_of_orthogonal (orthogonal_modeProfile_totalEigenFun W _)
    (summable_norm_sq_modeProfile_coeff W a)
  rw [(hasSum_modeProfile_graphonModeCoeff W a).tsum_eq] at hnorm; rw [hnorm]
  exact tsum_congr fun p ↦ by
    simp only [norm_sq_modeProfile, (orthonormal_totalEigenFun W).1 p, one_pow, mul_one]
private theorem summable_sigma_modeCoeff (W : GraphonSpace) (a : L2H H) :
    (∀ lam : ℝ, Summable fun j : GraphonEigenIndex W lam ↦
      ‖graphonModeCoeff a (graphonEigenBasis W lam j : L2I)‖ ^ 2) ∧
    Summable fun lam : ℝ ↦ ∑' j : GraphonEigenIndex W lam,
      ‖graphonModeCoeff a (graphonEigenBasis W lam j : L2I)‖ ^ 2 :=
  (summable_sigma_of_nonneg (f := fun p : TotalEigenIdx W ↦
    ‖graphonModeCoeff a (totalEigenFun W p)‖ ^ 2) (fun _ ↦ sq_nonneg _)).mp
    (summable_norm_sq_graphonModeCoeff W a)

/-- Vector-valued Parseval identity: `∑' lam, graphonEigenspaceEnergy W a lam = ‖a‖ ^ 2`. -/
theorem tsum_graphonEigenspaceEnergy_eq_norm_sq (W : GraphonSpace)
    (a : Lp H 2 (volume : Measure unitInterval)) :
    ∑' lam : ℝ, graphonEigenspaceEnergy W a lam = ‖a‖ ^ 2 := by
  rw [← tsum_norm_sq_graphonModeCoeff W a,
    Summable.tsum_sigma' (summable_sigma_modeCoeff W a).1 (summable_norm_sq_graphonModeCoeff W a)]
  exact tsum_congr fun _ ↦ by rw [graphonEigenspaceEnergy_def]; rfl

private theorem summable_graphonEigenspaceEnergy (W : GraphonSpace) (a : L2H H) :
    Summable (fun lam : ℝ ↦ graphonEigenspaceEnergy W a lam) :=
  (summable_sigma_modeCoeff W a).2.congr fun _ ↦ by rw [graphonEigenspaceEnergy_def]

/-- `graphonActionOp W.toSymmKernel` scales the `(lam, j)`-th mode coefficient by `lam`. -/
theorem graphonModeCoeff_graphonActionOp (W : GraphonSpace)
    (a : Lp H 2 (volume : Measure unitInterval)) (lam : ℝ) (j : GraphonEigenIndex W lam) :
    graphonModeCoeff (graphonActionOp W.toSymmKernel a)
        (graphonEigenBasis W lam j : Lp ℝ 2 (volume : Measure unitInterval)) =
      lam • graphonModeCoeff a
        (graphonEigenBasis W lam j : Lp ℝ 2 (volume : Measure unitInterval)) := by
  set e : L2I := (graphonEigenBasis W lam j : L2I)
  have hcomm_op : graphonModeCoeff (graphonActionOp W.toSymmKernel a) e =
      graphonModeCoeff a (graphonOp W.toSymmKernel e) := ext_inner_left ℝ fun c ↦ by
    set g : L2I := (innerSL ℝ c).compLp a
    have hg_ae : (g : unitInterval → ℝ) =ᵐ[volume] fun x ↦ ⟪c, a x⟫_ℝ :=
      ContinuousLinearMap.coeFn_compLp (innerSL ℝ c) a
    have hTg_ae : (graphonOp W.toSymmKernel g : unitInterval → ℝ) =ᵐ[volume]
        fun x ↦ ⟪c, (graphonActionOp W.toSymmKernel a) x⟫_ℝ := by
      filter_upwards [coeFn_kernelIntegralCLM W.toSymmKernel g,
        coeFn_kernelVectorL2CLM W.toSymmKernel a] with x hTx hTa
      rw [hTx, hTa]; obtain ⟨C, hC⟩ := W.toSymmKernel.exists_bound
      have hint : Integrable (fun y : unitInterval ↦ W.toSymmKernel x y • a y) volume :=
        memLp_one_iff_integrable.1 ((MemLp.of_bound (p := (2 : ℝ≥0∞))
          (W.toSymmKernel.measurable.comp
            (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          C (.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hC x y)).smul (Lp.memLp a))
      have hc := (innerSL ℝ c).integral_comp_comm hint
      simp only [innerSL_apply_apply] at hc; rw [← hc]
      exact integral_congr_ae (hg_ae.mono fun _ hy ↦ by dsimp only; rw [hy, real_inner_smul_right])
    have hpair : ∀ (u : L2H H) (f k : L2I), (k : unitInterval → ℝ) =ᵐ[volume]
        (fun x ↦ ⟪c, u x⟫_ℝ) → ⟪c, graphonModeCoeff u f⟫_ℝ = ⟪f, k⟫_ℝ := fun u f k hk ↦ by
      rw [graphonModeCoeff_def, MeasureTheory.L2.inner_def]
      have hc := (innerSL ℝ c).integral_comp_comm (integrable_smul_lp u f)
      simp only [innerSL_apply_apply] at hc; rw [← hc]
      exact integral_congr_ae (hk.mono fun _ hx ↦ by
        dsimp only; rw [real_inner_smul_right, hx, RCLike.inner_apply, conj_trivial, mul_comm])
    rw [hpair _ e (graphonOp W.toSymmKernel g) hTg_ae,
      hpair a (graphonOp W.toSymmKernel e) g hg_ae]
    exact ((isSelfAdjoint_kernelIntegralCLM W.toSymmKernel).isSymmetric e g).symm
  rw [hcomm_op, graphonOp_graphonEigenBasis W lam j, graphonModeCoeff_smul_right]

private theorem mem_spectrum_of_totalEigenIdx (W : GraphonSpace) (p : TotalEigenIdx W) :
    p.1 ∈ specW W := by
  rw [spectrum.mem_iff]; rintro ⟨U, hU⟩; let L := L2I →L[ℝ] L2I
  have hzero : (algebraMap ℝ L p.1 - graphonOp W.toSymmKernel) (totalEigenFun W p) = 0 := by
    simp [Algebra.algebraMap_eq_smul_one, totalEigenFun, graphonOp_graphonEigenBasis W p.1 p.2]
  have hinv := congrArg (fun A : L ↦ A (totalEigenFun W p)) (Units.inv_mul U)
  change ((U⁻¹ : Lˣ) : L) ((U : L) (totalEigenFun W p)) = totalEigenFun W p at hinv
  rw [hU, hzero, map_zero] at hinv
  have hnorm := (orthonormal_totalEigenFun W).1 p
  rw [← hinv, norm_zero] at hnorm; norm_num at hnorm
private theorem hasSum_graphonSpectralMult (W : GraphonSpace) {m : ℝ → ℝ}
    (hm : ∃ M : ℝ, ∀ lam ∈ specW W, |m lam| ≤ M) (a : L2H H) :
    HasSum (fun p : TotalEigenIdx W ↦
      modeProfile (m p.1 • graphonModeCoeff a (totalEigenFun W p)) (totalEigenFun W p))
      (graphonSpectralMult W m a) := by
  rcases hm with ⟨M, hM⟩
  refine (summable_of_orthogonal (orthogonal_modeProfile_totalEigenFun W _)
    (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun p ↦ by
      rw [norm_sq_modeProfile, (orthonormal_totalEigenFun W).1 p, one_pow, mul_one, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs (m p.1)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM p.1 (mem_spectrum_of_totalEigenIdx W p)) 2)
      ((summable_norm_sq_graphonModeCoeff W a).mul_left (M ^ 2)))).hasSum

/-- A bounded spectral multiplier `graphonSpectralMult W m` acts diagonally on eigenmode
`(lam, j)` by scalar multiplication with `m lam`. -/
theorem graphonModeCoeff_graphonSpectralMult (W : GraphonSpace) {m : ℝ → ℝ}
    (hm : ∃ M : ℝ, ∀ lam ∈ spectrum ℝ (graphonOp W.toSymmKernel), |m lam| ≤ M)
    (a : Lp H 2 (volume : Measure unitInterval)) (lam : ℝ) (j : GraphonEigenIndex W lam) :
    graphonModeCoeff (graphonSpectralMult W m a)
        (graphonEigenBasis W lam j : Lp ℝ 2 (volume : Measure unitInterval)) =
      m lam • graphonModeCoeff a
        (graphonEigenBasis W lam j : Lp ℝ 2 (volume : Measure unitInterval)) :=
  graphonModeCoeff_of_hasSum_modeProfile W (hasSum_graphonSpectralMult W hm a) ⟨lam, j⟩

/-- The identity spectral multiplier `fun _ ↦ 1` is the identity on `Lp H 2 volume`. -/
theorem graphonSpectralMult_id (W : GraphonSpace) (a : Lp H 2 (volume : Measure unitInterval)) :
    graphonSpectralMult W (fun _ ↦ 1) a = a :=
  graphonModeCoeff_injective W fun p ↦ by
    rw [totalEigenFun, graphonModeCoeff_graphonSpectralMult W ⟨1, fun _ _ ↦ by norm_num⟩ a p.1 p.2,
      one_smul]

private theorem norm_sq_graphonSpectralMult (W : GraphonSpace) {m : ℝ → ℝ}
    (hm : ∃ M : ℝ, ∀ lam ∈ specW W, |m lam| ≤ M) (a : L2H H) :
    ‖graphonSpectralMult W m a‖ ^ 2 = ∑' lam : ℝ, m lam ^ 2 * graphonEigenspaceEnergy W a lam := by
  rw [← tsum_graphonEigenspaceEnergy_eq_norm_sq W (graphonSpectralMult W m a)]
  refine tsum_congr fun lam ↦ ?_
  rw [graphonEigenspaceEnergy_def, graphonEigenspaceEnergy_def, ← tsum_mul_left]
  exact tsum_congr fun j ↦ by
    rw [graphonModeCoeff_graphonSpectralMult W hm a lam j, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]

end ParsevalAndSpectral

/-! ### 2. Spectrum compactness and `HasAttainedMaxAmplification` -/

private theorem norm_lp_const_one : ‖Lp.const 2 (volume : Measure unitInterval) (1 : ℝ)‖ = 1 := by
  rw [Lp.norm_const' 2 (volume : Measure unitInterval) (1 : ℝ) two_ne_zero ENNReal.ofNat_ne_top]
  simp [Measure.real]
private theorem nontrivial_lp_unitInterval : Nontrivial L2I :=
  ⟨⟨0, Lp.const 2 (volume : Measure unitInterval) (1 : ℝ), fun h ↦ by
    have h1 := norm_lp_const_one; rw [← h, norm_zero] at h1; norm_num at h1⟩⟩
private theorem nonempty_totalEigenIdx (W : GraphonSpace) : Nonempty (TotalEigenIdx W) := by
  by_contra hempty; rw [not_nonempty_iff] at hempty
  have h0 : Lp.const 2 (volume : Measure unitInterval) (1 : ℝ) = 0 :=
    ((show (fun p ↦ (graphonTotalBasis W).repr (Lp.const 2 volume (1 : ℝ)) p •
        graphonTotalBasis W p) = fun _ ↦ 0 from funext fun p ↦ False.elim (hempty.false p)) ▸
      (graphonTotalBasis W).hasSum_repr _).unique hasSum_zero
  have h1 := norm_lp_const_one; rw [h0, norm_zero] at h1; norm_num at h1
private theorem isCompact_spectrum_graphon (W : GraphonSpace) : IsCompact (specW W) := by
  have : Nontrivial L2I := nontrivial_lp_unitInterval
  have : NormOneClass (L2I →L[ℝ] L2I) := ⟨ContinuousLinearMap.norm_id⟩
  refine Metric.isCompact_of_isClosed_isBounded (spectrum.isClosed _)
    ((Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1, fun _ hlam ↦ ?_⟩)
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (spectrum.norm_le_norm_of_mem hlam).trans (norm_kernelIntegralCLM_graphon_le_one W)
private theorem one_sub_mul_pos_of_spec {β : ℝ} {W : GraphonSpace}
    (hSpec : AssumptionSpectralRadiusGraphon β W) {lam : ℝ} (hlam : lam ∈ specW W) :
    0 < 1 - β * lam := sub_pos.mpr ((assumptionSpectralRadiusGraphon_iff β W).mp hSpec lam hlam)
private theorem graphonAmplification_pos {β : ℝ} {W : GraphonSpace}
    (hSpec : AssumptionSpectralRadiusGraphon β W) {lam : ℝ} (hlam : lam ∈ specW W) :
    0 < graphonAmplification β lam := by
  rw [graphonAmplification_def]
  exact sq_pos_of_pos (inv_pos.mpr (one_sub_mul_pos_of_spec hSpec hlam))
private theorem continuousOn_inv_one_sub_mul {β : ℝ} {W : GraphonSpace}
    (hSpec : AssumptionSpectralRadiusGraphon β W) :
    ContinuousOn (fun lam : ℝ ↦ (1 - β * lam)⁻¹) (specW W) :=
  (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).inv₀ fun _ hlam ↦
    (one_sub_mul_pos_of_spec hSpec hlam).ne'
private theorem continuousOn_mul_amp {β : ℝ} (w : ℝ) {W : GraphonSpace}
    (hSpec : AssumptionSpectralRadiusGraphon β W) :
    ContinuousOn (fun lam ↦ w * graphonAmplification β lam) (specW W) := by
  rw [show (fun lam ↦ w * graphonAmplification β lam) =
      fun lam ↦ w * ((1 - β * lam)⁻¹) ^ 2 from funext fun _ ↦ by rw [graphonAmplification_def]]
  exact continuousOn_const.mul ((continuousOn_inv_one_sub_mul hSpec).pow 2)
private theorem exists_bound_mul_graphonAmplification {β : ℝ} (w : ℝ) {W : GraphonSpace}
    (hSpec : AssumptionSpectralRadiusGraphon β W) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ lam ∈ specW W, |w * graphonAmplification β lam| ≤ M :=
  let ⟨p⟩ := nonempty_totalEigenIdx W
  let ⟨lamM, _, hlamM⟩ := (isCompact_spectrum_graphon W).exists_isMaxOn
    ⟨p.1, mem_spectrum_of_totalEigenIdx W p⟩ (continuousOn_mul_amp w hSpec).abs
  ⟨|w * graphonAmplification β lamM|, abs_nonneg _, fun _ hlam ↦ hlamM hlam⟩
private theorem exists_max_weighted_amp {β : ℝ} (w : ℝ) {W : GraphonSpace}
    (hSpec : AssumptionSpectralRadiusGraphon β W) :
    ∃ lamMax ∈ specW W, ∀ lam ∈ specW W,
      w * graphonAmplification β lam ≤ w * graphonAmplification β lamMax :=
  let ⟨p⟩ := nonempty_totalEigenIdx W
  let ⟨lamMax, hmem, hmax⟩ := (isCompact_spectrum_graphon W).exists_isMaxOn
    ⟨p.1, mem_spectrum_of_totalEigenIdx W p⟩ (continuousOn_mul_amp w hSpec)
  ⟨lamMax, hmem, fun _ hlam ↦ hmax hlam⟩
private theorem graphonEigenspaceEnergy_eq_zero_of_notMem_spectrum {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (W : GraphonSpace) (θ : L2H H) {lam : ℝ}
    (hlam : lam ∉ specW W) : graphonEigenspaceEnergy W θ lam = 0 := by
  have : IsEmpty (GraphonEigenIndex W lam) :=
    ⟨fun j ↦ hlam (mem_spectrum_of_totalEigenIdx W ⟨lam, j⟩)⟩
  rw [graphonEigenspaceEnergy_def]; exact tsum_empty
private theorem nonempty_graphonEigenIndex_of_eigenspace_ne_bot {W : GraphonSpace} {lam : ℝ}
    (hne : graphonEigenspace W lam ≠ ⊥) : Nonempty (GraphonEigenIndex W lam) := by
  by_contra hempty; rw [not_nonempty_iff] at hempty
  refine hne ((Submodule.eq_bot_iff _).mpr fun f hf ↦ congrArg Subtype.val
    (((show (fun j : GraphonEigenIndex W lam ↦ ((graphonEigenBasis W lam).repr ⟨f, hf⟩ j) •
      graphonEigenBasis W lam j) = fun _ ↦ 0 from funext fun j ↦ False.elim (hempty.false j)) ▸
      (graphonEigenBasis W lam).hasSum_repr ⟨f, hf⟩).unique hasSum_zero))

/-- Attainment condition for the maximum weighted spectral amplification on the graphon spectrum:
some `lamStar ∈ σ(W)` maximizes `lam ↦ w * α_lam`, and when `w > 0` it is a genuine eigenvalue. -/
def HasAttainedMaxAmplification (β w : ℝ) (W : GraphonSpace) : Prop :=
  ∃ lamStar ∈ spectrum ℝ (graphonOp W.toSymmKernel),
    (∀ lam ∈ spectrum ℝ (graphonOp W.toSymmKernel),
      w * graphonAmplification β lam ≤ w * graphonAmplification β lamStar) ∧
    (0 < w → graphonEigenspace W lamStar ≠ ⊥)

/-- Definitional formula for `HasAttainedMaxAmplification`. -/
theorem hasAttainedMaxAmplification_def (β w : ℝ) (W : GraphonSpace) :
    HasAttainedMaxAmplification β w W =
      (∃ lamStar ∈ spectrum ℝ (graphonOp W.toSymmKernel),
        (∀ lam ∈ spectrum ℝ (graphonOp W.toSymmKernel),
          w * graphonAmplification β lam ≤ w * graphonAmplification β lamStar) ∧
        (0 < w → graphonEigenspace W lamStar ≠ ⊥)) := by rfl

/-- Characterization of `HasAttainedMaxAmplification`. -/
@[simp]
theorem hasAttainedMaxAmplification_iff (β w : ℝ) (W : GraphonSpace) :
    HasAttainedMaxAmplification β w W ↔
      ∃ lamStar ∈ spectrum ℝ (graphonOp W.toSymmKernel),
        (∀ lam ∈ spectrum ℝ (graphonOp W.toSymmKernel),
          w * graphonAmplification β lam ≤ w * graphonAmplification β lamStar) ∧
        (0 < w → graphonEigenspace W lamStar ≠ ⊥) := by rfl

/-- `HasAttainedMaxAmplification` holds automatically whenever `w < 0`. -/
theorem hasAttainedMaxAmplification_of_neg {β w : ℝ} {W : GraphonSpace}
    (hSpec : AssumptionSpectralRadiusGraphon β W) (hw : w < 0) :
    HasAttainedMaxAmplification β w W :=
  let ⟨lamStar, hmem, hmax⟩ := exists_max_weighted_amp w hSpec
  ⟨lamStar, hmem, hmax, fun hpos ↦ (not_lt_of_gt hw hpos).elim⟩

/-- `HasAttainedMaxAmplification` holds automatically whenever `0 ≤ β`. -/
theorem hasAttainedMaxAmplification_of_nonneg_beta {β w : ℝ} {W : GraphonSpace}
    (hSpec : AssumptionSpectralRadiusGraphon β W) (hβ : 0 ≤ β) :
    HasAttainedMaxAmplification β w W := by
  by_cases hw : 0 < w
  · have : Nontrivial L2I := nontrivial_lp_unitInterval
    have : NormOneClass (L2I →L[ℝ] L2I) := ⟨ContinuousLinearMap.norm_id⟩
    obtain ⟨p0⟩ := nonempty_totalEigenIdx W
    rcases eq_or_lt_of_le hβ with rfl | hβ_pos
    · refine ⟨p0.1, mem_spectrum_of_totalEigenIdx W p0,
        fun _ _ ↦ by simp [graphonAmplification_def], fun _ hbot ↦ ?_⟩
      have h0 : totalEigenFun W p0 = 0 :=
        (Submodule.mem_bot ℝ).mp (hbot ▸ (graphonEigenBasis W p0.1 p0.2).2)
      have h1 := (orthonormal_totalEigenFun W).1 p0; rw [h0, norm_zero] at h1; norm_num at h1
    · by_cases hT0 : graphonOp W.toSymmKernel = 0
      · have hp0 : p0.1 = 0 := by
          have heig := congrArg norm (graphonOp_graphonEigenBasis W p0.1 p0.2).symm
          rw [hT0, zero_apply, norm_smul, Real.norm_eq_abs,
            (orthonormal_graphonEigenBasis W p0.1).1 p0.2, mul_one, norm_zero, abs_eq_zero] at heig
          exact heig
        refine ⟨0, hp0 ▸ mem_spectrum_of_totalEigenIdx W p0, fun _ hlam ↦ ?_, fun _ hbot ↦ ?_⟩
        · have hle := spectrum.norm_le_norm_of_mem hlam
          rw [hT0, norm_zero, norm_le_zero_iff] at hle; rw [hle]
        · obtain ⟨u, hu⟩ := exists_ne (0 : L2I)
          exact hu ((Submodule.mem_bot ℝ).mp (hbot ▸ (mem_graphonEigenspace_iff W 0 u).mpr
            (by rw [hT0, zero_smul]; rfl)))
      · obtain ⟨lamStar, hmem, hmax⟩ := (isCompact_spectrum_graphon W).exists_isMaxOn
          ⟨p0.1, mem_spectrum_of_totalEigenIdx W p0⟩ continuousOn_id
        have hlam_pos : 0 < lamStar := by
          by_contra hle; have hnonpos : lamStar ≤ 0 := not_lt.mp hle
          have hray_le : ∀ f : L2I, ⟪f, graphonOp W.toSymmKernel f⟫_ℝ ≤ 0 := fun f ↦
            le_of_tendsto ((hasSum_modeProfile_graphonModeCoeff W f).map
              ((innerSL ℝ f).comp (graphonOp W.toSymmKernel))
              ((innerSL ℝ f).comp (graphonOp W.toSymmKernel)).continuous)
              (.of_forall fun _ ↦ Finset.sum_nonpos fun p _ ↦ by
                set cp := graphonModeCoeff f (totalEigenFun W p)
                have hmp : modeProfile cp (totalEigenFun W p) = cp • totalEigenFun W p :=
                  Lp.ext <| by filter_upwards [coeFn_modeProfile cp (totalEigenFun W p),
                    Lp.coeFn_smul cp (totalEigenFun W p)] with x h1 h2; simp [h1, h2, mul_comm]
                dsimp only [Function.comp_def, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
                rw [hmp, map_smul, totalEigenFun, graphonOp_graphonEigenBasis W p.1 p.2,
                  real_inner_smul_right, real_inner_smul_right,
                  real_inner_comm (graphonEigenBasis W p.1 p.2 : L2I) f,
                  ← graphonModeCoeff_real_eq_inner f]
                have hp_le : p.1 ≤ 0 := le_trans (hmax (mem_spectrum_of_totalEigenIdx W p)) hnonpos
                dsimp only [cp, totalEigenFun]; nlinarith [mul_self_nonneg
                  (graphonModeCoeff f (graphonEigenBasis W p.1 p.2 : L2I))])
          have hkl : kernelLargestEigenvalue W.toSymmKernel ≤ 0 := by
            rw [kernelLargestEigenvalue_def]
            exact csSup_le ⟨_, Lp.const 2 volume (1 : ℝ), norm_lp_const_one, rfl⟩
              (by rintro _ ⟨f, _, rfl⟩; exact hray_le f)
          rw [kernelLargestEigenvalue_graphon_eq_norm W] at hkl; linarith [norm_pos_iff.mpr hT0]
        refine ⟨lamStar, hmem, fun lam hlam ↦ mul_le_mul_of_nonneg_left (by
          rw [graphonAmplification_def, graphonAmplification_def]
          have hle_lam : lam ≤ lamStar := hmax hlam
          exact pow_le_pow_left₀ (inv_nonneg.mpr (one_sub_mul_pos_of_spec hSpec hlam).le)
            (inv_anti₀ (one_sub_mul_pos_of_spec hSpec hmem) (by nlinarith)) 2) hw.le, fun _ ↦
          graphonEigenspace_def W lamStar ▸
            ((isCompactOperator_kernelIntegralCLM W.toSymmKernel).hasEigenvalue_iff_mem_spectrum
              hlam_pos.ne').mpr hmem⟩
  · exact let ⟨lamStar, hmem, hmax⟩ := exists_max_weighted_amp w hSpec
      ⟨lamStar, hmem, hmax, fun hpos ↦ (hw hpos).elim⟩

/-- `HasAttainedMaxAmplification` holds whenever `β < 0` and the minimum of `σ(W)` is an
eigenvalue (`graphonEigenspace W lam_s ≠ ⊥`). -/
theorem hasAttainedMaxAmplification_of_min_eigenvalue {β w : ℝ} {W : GraphonSpace}
    (hSpec : AssumptionSpectralRadiusGraphon β W) (hβ : β < 0)
    {lam_s : ℝ} (hmem : lam_s ∈ spectrum ℝ (graphonOp W.toSymmKernel))
    (hmin : ∀ lam ∈ spectrum ℝ (graphonOp W.toSymmKernel), lam_s ≤ lam)
    (heig : graphonEigenspace W lam_s ≠ ⊥) : HasAttainedMaxAmplification β w W := by
  by_cases hw : 0 < w
  · refine ⟨lam_s, hmem, fun lam hlam ↦ mul_le_mul_of_nonneg_left ?_ hw.le, fun _ ↦ heig⟩
    rw [graphonAmplification_def, graphonAmplification_def]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (one_sub_mul_pos_of_spec hSpec hlam).le)
      (inv_anti₀ (one_sub_mul_pos_of_spec hSpec hmem) (by nlinarith [hmin lam hlam])) 2
  · exact let ⟨lamStar, hmem', hmax⟩ := exists_max_weighted_amp w hSpec
      ⟨lamStar, hmem', hmax, fun hpos ↦ (hw hpos).elim⟩

/-! ### 3. Explicit continuum Nash equilibrium and equilibrium welfare (`rem:property-graphon`) -/

section Equilibrium

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Explicit Nash equilibrium $\bar a = (I - \beta \boldsymbol{W})^{-1} \theta$ of the
linear-quadratic continuum graphon game (`eq-LQ:graphon-Nash-equilibrium`). -/
def lqGraphonEquilibrium (β : ℝ) (W : GraphonSpace)
    (θ : Lp H 2 (volume : Measure unitInterval)) : Lp H 2 (volume : Measure unitInterval) :=
  graphonSpectralMult W (fun lam ↦ (1 - β * lam)⁻¹) θ

/-- Definitional formula for `lqGraphonEquilibrium`. -/
theorem lqGraphonEquilibrium_def (β : ℝ) (W : GraphonSpace)
    (θ : Lp H 2 (volume : Measure unitInterval)) :
    lqGraphonEquilibrium β W θ = graphonSpectralMult W (fun lam ↦ (1 - β * lam)⁻¹) θ := by rfl

/-- Principal-component mode formula for the continuum Nash equilibrium. -/
theorem graphonModeCoeff_lqGraphonEquilibrium [CompleteSpace H] {β : ℝ} {W : GraphonSpace}
    (hSpec : AssumptionSpectralRadiusGraphon β W)
    (θ : Lp H 2 (volume : Measure unitInterval)) (lam : ℝ) (j : GraphonEigenIndex W lam) :
    graphonModeCoeff (lqGraphonEquilibrium β W θ)
        (graphonEigenBasis W lam j : Lp ℝ 2 (volume : Measure unitInterval)) =
      (1 - β * lam)⁻¹ • graphonModeCoeff θ
        (graphonEigenBasis W lam j : Lp ℝ 2 (volume : Measure unitInterval)) := by
  obtain ⟨p⟩ := nonempty_totalEigenIdx W
  obtain ⟨lamM, _, hlamM⟩ := (isCompact_spectrum_graphon W).exists_isMaxOn
    ⟨p.1, mem_spectrum_of_totalEigenIdx W p⟩ (continuousOn_inv_one_sub_mul hSpec).abs
  exact graphonModeCoeff_graphonSpectralMult W ⟨|(1 - β * lamM)⁻¹|, fun _ h ↦ hlamM h⟩ θ lam j

private theorem lqGraphonEquilibrium_eq_add_smul [CompleteSpace H] {β : ℝ} {W : GraphonSpace}
    (hSpec : AssumptionSpectralRadiusGraphon β W) (θ : L2H H) :
    lqGraphonEquilibrium β W θ =
      θ + β • graphonActionOp W.toSymmKernel (lqGraphonEquilibrium β W θ) := by
  refine graphonModeCoeff_injective W fun p ↦ ?_
  rw [graphonModeCoeff_add_left, graphonModeCoeff_smul_left]
  change graphonModeCoeff (lqGraphonEquilibrium β W θ) (graphonEigenBasis W p.1 p.2 : L2I) =
    graphonModeCoeff θ (graphonEigenBasis W p.1 p.2 : L2I) +
      β • graphonModeCoeff (graphonActionOp W.toSymmKernel (lqGraphonEquilibrium β W θ))
        (graphonEigenBasis W p.1 p.2 : L2I)
  rw [graphonModeCoeff_graphonActionOp, graphonModeCoeff_lqGraphonEquilibrium hSpec, smul_smul,
    smul_smul]
  have hne := (one_sub_mul_pos_of_spec hSpec (mem_spectrum_of_totalEigenIdx W p)).ne'
  have hcoeff : (1 - β * p.1)⁻¹ = 1 + β * p.1 * (1 - β * p.1)⁻¹ := by field_simp [hne]; ring
  conv_lhs => rw [hcoeff, add_smul, one_smul]

/-- First-order characterization of continuum Nash equilibria for `lqUtility`. -/
theorem isGraphonNashEquilibrium_lqUtility_iff (β : ℝ) (P : H → H → ℝ) (W : GraphonSpace)
    (θ a : Lp H 2 (volume : Measure unitInterval)) :
    IsGraphonNashEquilibrium (fun _ ↦ Set.univ) (lqUtility β P) θ W.toSymmKernel a ↔
      a = θ + β • graphonActionOp W.toSymmKernel a := by
  rw [isGraphonNashEquilibrium_iff]
  have hpoint : ∀ x : unitInterval,
      IsMaxOn (fun b ↦ lqUtility β P b (graphonActionOp W.toSymmKernel a x) (θ x)) Set.univ (a x) ↔
        a x = θ x + β • graphonActionOp W.toSymmKernel a x := fun x ↦ by
    set v : H := θ x + β • graphonActionOp W.toSymmKernel a x
    have hsq : ∀ b : H, lqUtility β P b (graphonActionOp W.toSymmKernel a x) (θ x) =
        (1 / 2 : ℝ) * ‖v‖ ^ 2 - (1 / 2 : ℝ) * ‖b - v‖ ^ 2 +
          P (graphonActionOp W.toSymmKernel a x) (θ x) := fun b ↦ by
      rw [lqUtility_apply, norm_sub_sq_real]; ring
    refine ⟨fun hmax ↦ ?_, fun heq b _ ↦ ?_⟩
    · have hge : lqUtility β P v _ _ ≤ lqUtility β P (a x) _ _ := hmax (Set.mem_univ v)
      rw [hsq v, hsq (a x), sub_self, norm_zero] at hge
      exact sub_eq_zero.mp (norm_eq_zero.mp
        (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖a x - v‖])))
    · change lqUtility β P b _ _ ≤ lqUtility β P (a x) _ _
      rw [hsq b, hsq (a x), heq, sub_self, norm_zero]; nlinarith [sq_nonneg ‖b - v‖]
  have hae_iff : (∀ᵐ x ∂volume, a x = θ x + β • graphonActionOp W.toSymmKernel a x) ↔
      a = θ + β • graphonActionOp W.toSymmKernel a := by
    rw [Lp.ext_iff]; refine Filter.eventually_congr ?_
    filter_upwards [Lp.coeFn_add θ (β • graphonActionOp W.toSymmKernel a),
      Lp.coeFn_smul β (graphonActionOp W.toSymmKernel a)] with x hadd hsmul
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply]
  rw [Filter.eventually_congr (.of_forall hpoint), hae_iff]
  simp only [Set.mem_univ, Filter.eventually_true, true_and]

private theorem eq_lqGraphonEquilibrium_of_isGraphonNashEquilibrium [CompleteSpace H]
    (β : ℝ) (P : H → H → ℝ) (W : GraphonSpace) (hSpec : AssumptionSpectralRadiusGraphon β W)
    (θ a : L2H H)
    (ha : IsGraphonNashEquilibrium (fun _ ↦ Set.univ) (lqUtility β P) θ W.toSymmKernel a) :
    a = lqGraphonEquilibrium β W θ := by
  refine graphonModeCoeff_injective W fun p ↦ ?_
  have hpc := congrArg (fun u ↦ graphonModeCoeff u (totalEigenFun W p))
    ((isGraphonNashEquilibrium_lqUtility_iff β P W θ a).mp ha)
  rw [graphonModeCoeff_add_left, graphonModeCoeff_smul_left] at hpc
  change graphonModeCoeff a (graphonEigenBasis W p.1 p.2 : L2I) =
    graphonModeCoeff θ (graphonEigenBasis W p.1 p.2 : L2I) +
      β • graphonModeCoeff (graphonActionOp W.toSymmKernel a) (graphonEigenBasis W p.1 p.2 : L2I)
    at hpc
  rw [graphonModeCoeff_graphonActionOp, smul_smul] at hpc
  have hsub : (1 - β * p.1) • graphonModeCoeff a (graphonEigenBasis W p.1 p.2 : L2I) =
      graphonModeCoeff θ (graphonEigenBasis W p.1 p.2 : L2I) := by
    rw [sub_smul, one_smul]; exact (eq_sub_of_add_eq hpc.symm).symm
  rw [totalEigenFun, graphonModeCoeff_lqGraphonEquilibrium hSpec, ← hsub, smul_smul,
    inv_mul_cancel₀ (one_sub_mul_pos_of_spec hSpec (mem_spectrum_of_totalEigenIdx W p)).ne',
    one_smul]

/-- Existence and uniqueness of the continuum Nash equilibrium under
`AssumptionSpectralRadiusGraphon`. -/
theorem existsUnique_isGraphonNashEquilibrium_lq [CompleteSpace H]
    (β : ℝ) (P : H → H → ℝ) (W : GraphonSpace) (hSpec : AssumptionSpectralRadiusGraphon β W)
    (θ : Lp H 2 (volume : Measure unitInterval)) :
    ∃! a : Lp H 2 (volume : Measure unitInterval),
      IsGraphonNashEquilibrium (fun _ ↦ Set.univ) (lqUtility β P) θ W.toSymmKernel a :=
  ⟨lqGraphonEquilibrium β W θ,
    (isGraphonNashEquilibrium_lqUtility_iff β P W θ _).mpr
      (lqGraphonEquilibrium_eq_add_smul hSpec θ),
    fun a ha ↦ eq_lqGraphonEquilibrium_of_isGraphonNashEquilibrium β P W hSpec θ a ha⟩

/-- Equilibrium social welfare proportionality (`rem:property-graphon`). -/
theorem graphonWelfare_lq_eq_mul_normSq [CompleteSpace H]
    (β : ℝ) (P : H → H → ℝ) (W : GraphonSpace) (hSpec : AssumptionSpectralRadiusGraphon β W)
    (θ : Lp H 2 (volume : Measure unitInterval)) (w_tilde : ℝ)
    (hP : AssumptionExternalityGraphonEq β P W w_tilde)
    (θHat : Lp H 2 (volume : Measure unitInterval)) :
    graphonWelfare (lqUtility β P) W.toSymmKernel (θ + θHat)
        (lqGraphonEquilibrium β W (θ + θHat)) =
      (w_tilde + 1 / 2) * ‖lqGraphonEquilibrium β W (θ + θHat)‖ ^ 2 := by
  set a := lqGraphonEquilibrium β W (θ + θHat)
  have hfix := lqGraphonEquilibrium_eq_add_smul hSpec (θ + θHat)
  have hae : (fun x : unitInterval ↦
      lqUtility β P (a x) (graphonActionOp W.toSymmKernel a x) ((θ + θHat) x)) =ᵐ[volume]
      fun x : unitInterval ↦
        (1 / 2 : ℝ) * ‖a x‖ ^ 2 + P (graphonActionOp W.toSymmKernel a x) ((θ + θHat) x) := by
    filter_upwards [Lp.ext_iff.mp hfix,
      Lp.coeFn_add (θ + θHat) (β • graphonActionOp W.toSymmKernel a),
      Lp.coeFn_smul β (graphonActionOp W.toSymmKernel a)] with x hx hadd hsmul
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply] at hx
    rw [lqUtility_apply, ← hx, real_inner_self_eq_norm_sq]; ring
  have hint_norm : Integrable (fun x : unitInterval ↦ (1 / 2 : ℝ) * ‖a x‖ ^ 2) volume :=
    (((Lp.memLp a).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
      (.of_forall fun _ ↦ by simp only [ENNReal.toReal_ofNat, Real.rpow_two])).const_mul _
  have hint_sq : ∫ x : unitInterval, ‖a x‖ ^ 2 ∂volume = ‖a‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    exact integral_congr_ae (.of_forall fun x ↦ (real_inner_self_eq_norm_sq (a x)).symm)
  obtain ⟨hPInt, hPeq⟩ := (assumptionExternalityGraphonEq_iff β P W w_tilde).mp hP (θ + θHat) a hfix
  rw [graphonWelfare_def, integral_congr_ae hae, integral_add hint_norm hPInt,
    integral_const_mul, hint_sq, hPeq]; ring

end Equilibrium

/-! ### 4. Spectral budget equation and Lagrange multiplier existence/uniqueness -/

section BudgetAndMultiplier

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Spectral budget function appearing in `eqshadow-price-graphon-LQ`. -/
def lqGraphonBudgetFn (β w : ℝ) (W : GraphonSpace)
    (θ : Lp H 2 (volume : Measure unitInterval)) (μ : ℝ) : ℝ :=
  ∑' lam : ℝ,
    (w * graphonAmplification β lam / (μ - w * graphonAmplification β lam)) ^ 2 *
      graphonEigenspaceEnergy W θ lam

/-- Unapplied definitional formula for `lqGraphonBudgetFn`. -/
theorem lqGraphonBudgetFn_def (β w : ℝ) (W : GraphonSpace)
    (θ : Lp H 2 (volume : Measure unitInterval)) :
    lqGraphonBudgetFn β w W θ = fun μ ↦
      ∑' lam : ℝ,
        (w * graphonAmplification β lam / (μ - w * graphonAmplification β lam)) ^ 2 *
          graphonEigenspaceEnergy W θ lam := by rfl

/-- Evaluation formula for `lqGraphonBudgetFn`. -/
@[simp]
theorem lqGraphonBudgetFn_apply (β w : ℝ) (W : GraphonSpace)
    (θ : Lp H 2 (volume : Measure unitInterval)) (μ : ℝ) :
    lqGraphonBudgetFn β w W θ μ =
      ∑' lam : ℝ,
        (w * graphonAmplification β lam / (μ - w * graphonAmplification β lam)) ^ 2 *
          graphonEigenspaceEnergy W θ lam := by rfl

private theorem hw_ne_of_ext {β : ℝ} {P : H → H → ℝ} {W : GraphonSpace} {θ : L2H H}
    {C_B w_tilde : ℝ} (hExt : AssumptionExternalityGraphon β P W θ C_B w_tilde) :
    w_tilde + 1 / 2 ≠ 0 := by
  rcases ((assumptionExternalityGraphon_iff β P W θ C_B w_tilde).mp hExt).2 with ⟨_, _⟩ | _ <;>
    linarith

variable [CompleteSpace H]

private theorem abs_optimal_mult_le {β w : ℝ} {W : GraphonSpace}
    (hSpec : AssumptionSpectralRadiusGraphon β W) {a : ℝ}
    (ha : ∀ lam ∈ specW W, w * graphonAmplification β lam < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam ∈ specW W, ∀ μ : ℝ, a ≤ μ →
      |w * graphonAmplification β lam / (μ - w * graphonAmplification β lam)| ≤ C := by
  obtain ⟨M, hM_nn, hM⟩ := exists_bound_mul_graphonAmplification w hSpec
  obtain ⟨lamMax, hlamMax_mem, hlamMax⟩ := exists_max_weighted_amp w hSpec
  set δ := a - w * graphonAmplification β lamMax
  have hδ : 0 < δ := sub_pos.mpr (ha lamMax hlamMax_mem)
  refine ⟨M / δ, div_nonneg hM_nn hδ.le, fun lam hlam μ hμ ↦ ?_⟩
  have hden : δ ≤ μ - w * graphonAmplification β lam := by linarith [hlamMax lam hlam]
  rw [abs_div, abs_of_pos (lt_of_lt_of_le hδ hden)]
  exact (div_le_div_of_nonneg_right (hM lam hlam) (lt_of_lt_of_le hδ hden).le).trans
    (div_le_div_of_nonneg_left hM_nn hδ hden)
private theorem summable_lqGraphonBudgetFn_terms {β w : ℝ} {W : GraphonSpace}
    (hSpec : AssumptionSpectralRadiusGraphon β W) (θ : L2H H) {μ : ℝ}
    (hμ : ∀ lam ∈ specW W, w * graphonAmplification β lam < μ) :
    Summable fun lam : ℝ ↦ (w * graphonAmplification β lam /
      (μ - w * graphonAmplification β lam)) ^ 2 * graphonEigenspaceEnergy W θ lam := by
  obtain ⟨C, _, hC⟩ := abs_optimal_mult_le hSpec hμ
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _)
    (graphonEigenspaceEnergy_nonneg W θ _)) (fun lam ↦ ?_)
    ((summable_graphonEigenspaceEnergy W θ).mul_left (C ^ 2))
  by_cases hlam : lam ∈ specW W
  · refine mul_le_mul_of_nonneg_right ?_ (graphonEigenspaceEnergy_nonneg W θ lam)
    rw [← sq_abs (w * graphonAmplification β lam / _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC lam hlam μ le_rfl) 2
  · rw [graphonEigenspaceEnergy_eq_zero_of_notMem_spectrum W θ hlam, mul_zero, mul_zero]
private theorem lqGraphonBudgetFn_strictAnti {β w : ℝ} {W : GraphonSpace}
    (hSpec : AssumptionSpectralRadiusGraphon β W) (hw : w ≠ 0) {θ : L2H H}
    (hθ_pos : ∃ lam₀ ∈ specW W, 0 < graphonEigenspaceEnergy W θ lam₀) {μ₁ μ₂ : ℝ}
    (hμ₁ : ∀ lam ∈ specW W, w * graphonAmplification β lam < μ₁) (hlt : μ₁ < μ₂) :
    lqGraphonBudgetFn β w W θ μ₂ < lqGraphonBudgetFn β w W θ μ₁ := by
  obtain ⟨lam₀, hlam₀_mem, hlam₀_pos⟩ := hθ_pos
  rw [lqGraphonBudgetFn_apply, lqGraphonBudgetFn_apply]
  refine Summable.tsum_lt_tsum (i := lam₀) (fun lam ↦ ?_) ?_
    (summable_lqGraphonBudgetFn_terms hSpec θ fun l hl ↦ lt_trans (hμ₁ l hl) hlt)
    (summable_lqGraphonBudgetFn_terms hSpec θ hμ₁)
  · by_cases hlam : lam ∈ specW W
    · refine mul_le_mul_of_nonneg_right ?_ (graphonEigenspaceEnergy_nonneg W θ lam)
      rw [div_pow, div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos (sub_pos.mpr (hμ₁ lam hlam)))
        (by nlinarith [sub_pos.mpr (hμ₁ lam hlam)])
    · rw [graphonEigenspaceEnergy_eq_zero_of_notMem_spectrum W θ hlam, mul_zero, mul_zero]
  · refine mul_lt_mul_of_pos_right ?_ hlam₀_pos; rw [div_pow, div_pow]
    exact div_lt_div_of_pos_left
      (sq_pos_of_ne_zero (mul_ne_zero hw (graphonAmplification_pos hSpec hlam₀_mem).ne'))
      (sq_pos_of_pos (sub_pos.mpr (hμ₁ lam₀ hlam₀_mem)))
      (by nlinarith [sub_pos.mpr (hμ₁ lam₀ hlam₀_mem)])
private theorem lqGraphonBudgetFn_zero {β w : ℝ} {W : GraphonSpace}
    (hSpec : AssumptionSpectralRadiusGraphon β W) (hw : w ≠ 0) (θ : L2H H) :
    lqGraphonBudgetFn β w W θ 0 = ‖θ‖ ^ 2 := by
  rw [lqGraphonBudgetFn_apply, ← tsum_graphonEigenspaceEnergy_eq_norm_sq W θ]
  refine tsum_congr fun lam ↦ ?_
  by_cases hlam : lam ∈ specW W
  · rw [zero_sub, div_neg,
    div_self (mul_ne_zero hw (graphonAmplification_pos hSpec hlam).ne')]; ring
  · rw [graphonEigenspaceEnergy_eq_zero_of_notMem_spectrum W θ hlam, mul_zero]
private theorem continuousOn_lqGraphonBudgetFn {β w : ℝ} {W : GraphonSpace}
    (hSpec : AssumptionSpectralRadiusGraphon β W) (θ : L2H H) {a b : ℝ}
    (ha : ∀ lam ∈ specW W, w * graphonAmplification β lam < a) :
    ContinuousOn (lqGraphonBudgetFn β w W θ) (Set.Icc a b) := by
  obtain ⟨C, _, hC⟩ := abs_optimal_mult_le hSpec ha; rw [lqGraphonBudgetFn_def]
  refine continuousOn_tsum (u := fun lam : ℝ ↦ C ^ 2 * graphonEigenspaceEnergy W θ lam)
    (fun lam ↦ ?_) ((summable_graphonEigenspaceEnergy W θ).mul_left (C ^ 2)) (fun lam x hx ↦ ?_)
  · by_cases hlam : lam ∈ specW W
    · exact ((continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun (x : ℝ)
        (hx : x ∈ Set.Icc a b) ↦ (sub_pos.mpr (lt_of_lt_of_le (ha lam hlam) hx.1)).ne').pow 2).mul
        continuousOn_const
    · simpa [graphonEigenspaceEnergy_eq_zero_of_notMem_spectrum W θ hlam] using
        (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc a b))
  · by_cases hlam : lam ∈ specW W
    · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (graphonEigenspaceEnergy_nonneg W θ lam))]
      refine mul_le_mul_of_nonneg_right ?_ (graphonEigenspaceEnergy_nonneg W θ lam)
      rw [← sq_abs (w * graphonAmplification β lam / _)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC lam hlam x hx.1) 2
    · rw [graphonEigenspaceEnergy_eq_zero_of_notMem_spectrum W θ hlam, mul_zero, mul_zero,
        norm_zero]
private theorem exists_pos_graphonEigenspaceEnergy {W : GraphonSpace} {θ : L2H H}
    (hθ : ∀ (lam : ℝ) (j : GraphonEigenIndex W lam),
      graphonModeCoeff θ (graphonEigenBasis W lam j : L2I) ≠ 0) :
    ∃ lam₀ ∈ specW W, 0 < graphonEigenspaceEnergy W θ lam₀ := by
  obtain ⟨p⟩ := nonempty_totalEigenIdx W
  refine ⟨p.1, mem_spectrum_of_totalEigenIdx W p, ?_⟩; rw [graphonEigenspaceEnergy_def]
  exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr (hθ p.1 p.2)))
    (((summable_sigma_modeCoeff W θ).1 p.1).le_tsum p.2 fun _ _ ↦ sq_nonneg _)

/-- Any Lagrange multiplier solving the graphon spectral budget equation strictly above all
`w * α_lam` is strictly positive under `AssumptionExternalityGraphon`. -/
theorem lqGraphonMultiplier_pos (β : ℝ) (P : H → H → ℝ) (W : GraphonSpace)
    (θ : Lp H 2 (volume : Measure unitInterval)) (C_B w_tilde μ : ℝ)
    (hSpec : AssumptionSpectralRadiusGraphon β W)
    (hExt : AssumptionExternalityGraphon β P W θ C_B w_tilde)
    (hθ : ∀ (lam : ℝ) (j : GraphonEigenIndex W lam),
      graphonModeCoeff θ (graphonEigenBasis W lam j : Lp ℝ 2 (volume : Measure unitInterval)) ≠ 0)
    (hμ_gt : ∀ lam ∈ spectrum ℝ (graphonOp W.toSymmKernel),
      (w_tilde + 1 / 2) * graphonAmplification β lam < μ)
    (hμ_eq : lqGraphonBudgetFn β (w_tilde + 1 / 2) W θ μ = C_B) : 0 < μ := by
  set w := w_tilde + 1 / 2
  rcases ((assumptionExternalityGraphon_iff β P W θ C_B w_tilde).mp hExt).2 with
    ⟨hw_lt, hnorm_gt⟩ | hw_gt
  · have hw_neg : w < 0 := by simp only [w]; linarith
    by_contra hle; have hf0 := lqGraphonBudgetFn_zero hSpec hw_neg.ne θ
    rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hμ_lt
    · linarith
    · linarith [lqGraphonBudgetFn_strictAnti hSpec hw_neg.ne
        (exists_pos_graphonEigenspaceEnergy hθ) hμ_gt hμ_lt]
  · obtain ⟨p⟩ := nonempty_totalEigenIdx W
    exact lt_trans (mul_pos (by simp only [w]; linarith)
      (graphonAmplification_pos hSpec (mem_spectrum_of_totalEigenIdx W p)))
      (hμ_gt p.1 (mem_spectrum_of_totalEigenIdx W p))

/-- Existence and uniqueness of the Lagrange multiplier `μ` solving the graphon spectral budget
equation strictly above all `w * graphonAmplification β lam`, assuming only that some `μ_lo` above
the spectral threshold achieves budget at least `C_B` (no `HasAttainedMaxAmplification` needed). -/
theorem existsUnique_lqGraphonMultiplier_of_le_budget (β w : ℝ) (W : GraphonSpace)
    (θ : Lp H 2 (volume : Measure unitInterval)) (C_B μ_lo : ℝ)
    (hCB : 0 < C_B) (hw : w ≠ 0) (hSpec : AssumptionSpectralRadiusGraphon β W)
    (hθ : ∀ (lam : ℝ) (j : GraphonEigenIndex W lam),
      graphonModeCoeff θ (graphonEigenBasis W lam j : Lp ℝ 2 (volume : Measure unitInterval)) ≠ 0)
    (hμ_lo_gt : ∀ lam ∈ spectrum ℝ (graphonOp W.toSymmKernel),
      w * graphonAmplification β lam < μ_lo)
    (hC_le : C_B ≤ lqGraphonBudgetFn β w W θ μ_lo) :
    ∃! μ : ℝ,
      (∀ lam ∈ spectrum ℝ (graphonOp W.toSymmKernel), w * graphonAmplification β lam < μ) ∧
        lqGraphonBudgetFn β w W θ μ = C_B := by
  obtain ⟨lamMax, hlamMax_mem, hle_max⟩ := exists_max_weighted_amp w hSpec
  set μ_min := w * graphonAmplification β lamMax
  have hμ_lo_min : μ_min < μ_lo := hμ_lo_gt lamMax hlamMax_mem
  obtain ⟨M, _, hM⟩ := exists_bound_mul_graphonAmplification w hSpec
  set S := M ^ 2 * ‖θ‖ ^ 2; set R := max (μ_lo - μ_min + 1) (max (1 : ℝ) (S / C_B + 1))
  have hR1 : 1 ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hf_hi : lqGraphonBudgetFn β w W θ (μ_min + R) < C_B := by
    have htsum_le : lqGraphonBudgetFn β w W θ (μ_min + R) ≤ S / R ^ 2 := by
      rw [lqGraphonBudgetFn_apply]
      have hle := (summable_lqGraphonBudgetFn_terms (μ := μ_min + R) hSpec θ fun l hl ↦
        lt_of_le_of_lt (hle_max l hl) (by linarith)).tsum_le_tsum (fun lam ↦ by
        by_cases hlam : lam ∈ specW W
        · refine mul_le_mul_of_nonneg_right ?_ (graphonEigenspaceEnergy_nonneg W θ lam)
          rw [div_pow]
          have hden : R ≤ μ_min + R - w * graphonAmplification β lam := by
            linarith [hle_max lam hlam]
          have hnum : (w * graphonAmplification β lam) ^ 2 ≤ M ^ 2 :=
            sq_abs (w * graphonAmplification β lam) ▸ pow_le_pow_left₀ (abs_nonneg _)
              (hM lam hlam) 2
          exact (div_le_div_of_nonneg_right hnum (sq_nonneg _)).trans
            (div_le_div_of_nonneg_left (sq_nonneg M) (sq_pos_of_pos hR_pos) (by nlinarith))
        · rw [graphonEigenspaceEnergy_eq_zero_of_notMem_spectrum W θ hlam, mul_zero, mul_zero])
        ((summable_graphonEigenspaceEnergy W θ).mul_left (M ^ 2 / R ^ 2))
      rw [tsum_mul_left, tsum_graphonEigenspaceEnergy_eq_norm_sq W θ] at hle
      linarith [show M ^ 2 / R ^ 2 * ‖θ‖ ^ 2 = S / R ^ 2 by simp only [S]; ring]
    have hR_gt : S / C_B < R :=
      lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hdiv_lt : S / R ^ 2 < C_B := (div_lt_iff₀ (sq_pos_of_pos hR_pos)).mpr
      (by nlinarith [(div_lt_iff₀ hCB).mp hR_gt, show R ≤ R ^ 2 by nlinarith])
    linarith
  obtain ⟨μ, hμ_mem, hμ_eq⟩ := intermediate_value_Icc'
    (by linarith [le_max_left (μ_lo - μ_min + 1) (max (1 : ℝ) (S / C_B + 1))])
    (continuousOn_lqGraphonBudgetFn hSpec θ fun lam hlam ↦
      lt_of_le_of_lt (hle_max lam hlam) hμ_lo_min) ⟨hf_hi.le, hC_le⟩
  have hμ_gt : ∀ lam ∈ specW W, w * graphonAmplification β lam < μ :=
    fun lam hlam ↦ lt_of_le_of_lt (hle_max lam hlam) (lt_of_lt_of_le hμ_lo_min hμ_mem.1)
  refine ⟨μ, ⟨hμ_gt, hμ_eq⟩, fun μ' ⟨hμ'_gt, hμ'_eq⟩ ↦ by_contra fun hne ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [lqGraphonBudgetFn_strictAnti hSpec hw (exists_pos_graphonEigenspaceEnergy hθ)
      hμ'_gt hlt]
  · linarith [lqGraphonBudgetFn_strictAnti hSpec hw (exists_pos_graphonEigenspaceEnergy hθ)
      hμ_gt hgt]

/-- Existence and uniqueness of the Lagrange multiplier `μ` solving the graphon spectral budget
equation strictly above `w * graphonAmplification β lam` for all `lam ∈ σ(W)`. -/
theorem existsUnique_lqGraphonMultiplier (β : ℝ) (P : H → H → ℝ) (W : GraphonSpace)
    (θ : Lp H 2 (volume : Measure unitInterval)) (C_B w_tilde : ℝ)
    (hCB : 0 < C_B) (hSpec : AssumptionSpectralRadiusGraphon β W)
    (hExt : AssumptionExternalityGraphon β P W θ C_B w_tilde)
    (hAtt : HasAttainedMaxAmplification β (w_tilde + 1 / 2) W)
    (hθ : ∀ (lam : ℝ) (j : GraphonEigenIndex W lam),
      graphonModeCoeff θ (graphonEigenBasis W lam j : Lp ℝ 2 (volume : Measure unitInterval)) ≠ 0) :
    let w := w_tilde + 1 / 2
    ∃! μ : ℝ,
      (∀ lam ∈ spectrum ℝ (graphonOp W.toSymmKernel), w * graphonAmplification β lam < μ) ∧
        lqGraphonBudgetFn β w W θ μ = C_B := by
  intro w; have hw_ne : w ≠ 0 := hw_ne_of_ext hExt
  rcases hAtt with ⟨lamStar, hlamStar_mem, hle_max, heig_star⟩
  set μ_min := w * graphonAmplification β lamStar
  change ∀ lam ∈ specW W, w * graphonAmplification β lam ≤ μ_min at hle_max
  have hex_lo : ∃ μ_lo : ℝ, μ_min < μ_lo ∧ C_B < lqGraphonBudgetFn β w W θ μ_lo := by
    rcases ((assumptionExternalityGraphon_iff β P W θ C_B w_tilde).mp hExt).2 with
      ⟨hw_lt, hnorm_gt⟩ | hw_gt
    · have hw_neg : w < 0 := by simp only [w]; linarith
      exact ⟨0, mul_neg_of_neg_of_pos hw_neg (graphonAmplification_pos hSpec hlamStar_mem),
        by rw [lqGraphonBudgetFn_zero hSpec hw_neg.ne θ]; exact hnorm_gt⟩
    · have hw_pos : 0 < w := by simp only [w]; linarith
      obtain ⟨j₀⟩ := nonempty_graphonEigenIndex_of_eigenspace_ne_bot (heig_star hw_pos)
      have hE : 0 < graphonEigenspaceEnergy W θ lamStar := graphonEigenspaceEnergy_def W θ lamStar ▸
        lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr (hθ lamStar j₀)))
          (((summable_sigma_modeCoeff W θ).1 lamStar).le_tsum j₀ fun _ _ ↦ sq_nonneg _)
      set A := μ_min ^ 2 * graphonEigenspaceEnergy W θ lamStar
      have hA : 0 < A := mul_pos (sq_pos_of_pos
        (mul_pos hw_pos (graphonAmplification_pos hSpec hlamStar_mem))) hE
      set δ := min (1 : ℝ) (A / (C_B + 1))
      have hδ : 0 < δ := lt_min zero_lt_one (div_pos hA (by linarith))
      refine ⟨μ_min + δ, by linarith, ?_⟩
      have hsingle : A / δ ^ 2 ≤ lqGraphonBudgetFn β w W θ (μ_min + δ) := by
        rw [lqGraphonBudgetFn_apply, show A / δ ^ 2 = (μ_min / δ) ^ 2 *
          graphonEigenspaceEnergy W θ lamStar by simp only [A]; rw [div_pow]; ring]
        simpa only [μ_min, add_sub_cancel_left] using (summable_lqGraphonBudgetFn_terms
          (μ := μ_min + δ) hSpec θ fun l hl ↦ lt_of_le_of_lt (hle_max l hl) (by linarith)).le_tsum
          lamStar fun _ _ ↦ mul_nonneg (sq_nonneg _) (graphonEigenspaceEnergy_nonneg W θ _)
      have h1 : A / δ ≤ A / δ ^ 2 := div_le_div_of_nonneg_left hA.le (sq_pos_of_pos hδ)
        (by nlinarith [min_le_left (1 : ℝ) (A / (C_B + 1))])
      have h2 : C_B + 1 ≤ A / δ := (le_div_iff₀ hδ).mpr (by
        linarith [(le_div_iff₀ (by linarith : (0 : ℝ) < C_B + 1)).mp
          (min_le_right (1 : ℝ) (A / (C_B + 1)))])
      linarith
  obtain ⟨μ_lo, hμ_lo_gt, hf_lo⟩ := hex_lo
  exact existsUnique_lqGraphonMultiplier_of_le_budget β w W θ C_B μ_lo hCB hw_ne hSpec hθ
    (fun lam hlam ↦ lt_of_le_of_lt (hle_max lam hlam) hμ_lo_gt) hf_lo.le

end BudgetAndMultiplier

/-! ### 5. Optimal targeted graphon intervention (`thm:LQ-graphon`) -/

section OptimalIntervention

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Explicit optimal targeted intervention (`eq:optimal-zeta-graphon-LQ`). -/
def lqGraphonOptimalIntervention (β w : ℝ) (W : GraphonSpace)
    (θ : Lp H 2 (volume : Measure unitInterval)) (μ : ℝ) : Lp H 2 (volume : Measure unitInterval) :=
  graphonSpectralMult W
    (fun lam ↦ w * graphonAmplification β lam / (μ - w * graphonAmplification β lam)) θ

/-- Definitional formula for `lqGraphonOptimalIntervention`. -/
theorem lqGraphonOptimalIntervention_def (β w : ℝ) (W : GraphonSpace)
    (θ : Lp H 2 (volume : Measure unitInterval)) (μ : ℝ) :
    lqGraphonOptimalIntervention β w W θ μ = graphonSpectralMult W
      (fun lam ↦ w * graphonAmplification β lam / (μ - w * graphonAmplification β lam)) θ := by rfl

variable [CompleteSpace H]

/-- Mode coefficient formula for `lqGraphonOptimalIntervention`. -/
theorem graphonModeCoeff_lqGraphonOptimalIntervention {β w : ℝ} {W : GraphonSpace}
    (hSpec : AssumptionSpectralRadiusGraphon β W) (θ : Lp H 2 (volume : Measure unitInterval))
    {μ : ℝ} (hμ_gt : ∀ lam ∈ spectrum ℝ (graphonOp W.toSymmKernel),
      w * graphonAmplification β lam < μ)
    (lam : ℝ) (j : GraphonEigenIndex W lam) :
    graphonModeCoeff (lqGraphonOptimalIntervention β w W θ μ)
        (graphonEigenBasis W lam j : Lp ℝ 2 (volume : Measure unitInterval)) =
      (w * graphonAmplification β lam / (μ - w * graphonAmplification β lam)) •
        graphonModeCoeff θ (graphonEigenBasis W lam j : Lp ℝ 2 (volume : Measure unitInterval)) :=
  let ⟨C, _, hC⟩ := abs_optimal_mult_le hSpec hμ_gt
  graphonModeCoeff_graphonSpectralMult W ⟨C, fun l hl ↦ hC l hl μ le_rfl⟩ θ lam j

/-- Squared $L^2$-norm of `lqGraphonOptimalIntervention` equals `lqGraphonBudgetFn`. -/
theorem norm_sq_lqGraphonOptimalIntervention {β w : ℝ} {W : GraphonSpace}
    (hSpec : AssumptionSpectralRadiusGraphon β W) (θ : Lp H 2 (volume : Measure unitInterval))
    {μ : ℝ} (hμ_gt : ∀ lam ∈ spectrum ℝ (graphonOp W.toSymmKernel),
      w * graphonAmplification β lam < μ) :
    ‖lqGraphonOptimalIntervention β w W θ μ‖ ^ 2 = lqGraphonBudgetFn β w W θ μ :=
  let ⟨C, _, hC⟩ := abs_optimal_mult_le hSpec hμ_gt
  by rw [lqGraphonOptimalIntervention_def,
    norm_sq_graphonSpectralMult W ⟨C, fun l hl ↦ hC l hl μ le_rfl⟩, lqGraphonBudgetFn_apply]

private theorem summable_lagrangian_diff {β w μ : ℝ} {W : GraphonSpace}
    (hSpec : AssumptionSpectralRadiusGraphon β W)
    (hμ_gt : ∀ lam ∈ specW W, w * graphonAmplification β lam < μ) (d : L2H H) :
    Summable fun p : TotalEigenIdx W ↦
      (μ - w * graphonAmplification β p.1) * ‖graphonModeCoeff d (totalEigenFun W p)‖ ^ 2 := by
  obtain ⟨M, _, hM⟩ := exists_bound_mul_graphonAmplification w hSpec
  refine Summable.of_nonneg_of_le (fun p ↦ mul_nonneg
    (sub_pos.mpr (hμ_gt p.1 (mem_spectrum_of_totalEigenIdx W p))).le (sq_nonneg _))
    (fun p ↦ mul_le_mul_of_nonneg_right
      (by linarith [(abs_le.mp (hM p.1 (mem_spectrum_of_totalEigenIdx W p))).1, le_abs_self μ])
      (sq_nonneg _)) ((summable_norm_sq_graphonModeCoeff W d).mul_left (|μ| + M))

private theorem lqGraphonLagrangian_sub_eq (β w : ℝ) (W : GraphonSpace)
    (hSpec : AssumptionSpectralRadiusGraphon β W) (θ θHat : L2H H) (C_B μ : ℝ)
    (hμ_gt : ∀ lam ∈ specW W, w * graphonAmplification β lam < μ)
    (hμ_eq : lqGraphonBudgetFn β w W θ μ = C_B) :
    w * ‖lqGraphonEquilibrium β W (θ + lqGraphonOptimalIntervention β w W θ μ)‖ ^ 2 -
        w * ‖lqGraphonEquilibrium β W (θ + θHat)‖ ^ 2 =
      (∑' p : TotalEigenIdx W, (μ - w * graphonAmplification β p.1) *
        ‖graphonModeCoeff (θHat - lqGraphonOptimalIntervention β w W θ μ)
          (totalEigenFun W p)‖ ^ 2) + μ * (C_B - ‖θHat‖ ^ 2) := by
  set θBar := lqGraphonOptimalIntervention β w W θ μ
  have hbar_sq : ‖θBar‖ ^ 2 = C_B := by
    rw [norm_sq_lqGraphonOptimalIntervention hSpec θ hμ_gt, hμ_eq]
  obtain ⟨M, _, hM⟩ := exists_bound_mul_graphonAmplification w hSpec
  have hsum_eq : ∀ u : L2H H, Summable (fun p : TotalEigenIdx W ↦ w * graphonAmplification β p.1 *
      ‖graphonModeCoeff u (totalEigenFun W p)‖ ^ 2) ∧ w * ‖lqGraphonEquilibrium β W u‖ ^ 2 =
      ∑' p : TotalEigenIdx W, w * graphonAmplification β p.1 *
        ‖graphonModeCoeff u (totalEigenFun W p)‖ ^ 2 := fun u ↦ by
    refine ⟨Summable.of_norm_bounded ((summable_norm_sq_graphonModeCoeff W u).mul_left M) fun p ↦ by
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (sq_nonneg ‖graphonModeCoeff u (totalEigenFun W p)‖)]
      exact mul_le_mul_of_nonneg_right (hM p.1 (mem_spectrum_of_totalEigenIdx W p)) (sq_nonneg _),
        ?_⟩
    rw [← tsum_norm_sq_graphonModeCoeff W (lqGraphonEquilibrium β W u), ← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    change w * ‖graphonModeCoeff (lqGraphonEquilibrium β W u)
      (graphonEigenBasis W p.1 p.2 : L2I)‖ ^ 2 = _
    rw [graphonModeCoeff_lqGraphonEquilibrium hSpec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      ← graphonAmplification_def, ← mul_assoc]; rfl
  obtain ⟨hs1, heq1⟩ := hsum_eq (θ + θBar); obtain ⟨hs2, heq2⟩ := hsum_eq (θ + θHat)
  have hsumm_diff := summable_lagrangian_diff hSpec hμ_gt (θHat - θBar)
  have hsumm_bar := (summable_norm_sq_graphonModeCoeff W θBar).mul_left μ
  have hsumm_hat := (summable_norm_sq_graphonModeCoeff W θHat).mul_left μ
  rw [heq1, heq2, ← hs1.tsum_sub hs2, ← hbar_sq, ← tsum_norm_sq_graphonModeCoeff W θBar,
    ← tsum_norm_sq_graphonModeCoeff W θHat, mul_sub, ← tsum_mul_left, ← tsum_mul_left,
    ← hsumm_bar.tsum_sub hsumm_hat, ← hsumm_diff.tsum_add (hsumm_bar.sub hsumm_hat)]
  refine tsum_congr fun p ↦ ?_
  set c := w * graphonAmplification β p.1; set θk := graphonModeCoeff θ (totalEigenFun W p)
  set bk := graphonModeCoeff θBar (totalEigenFun W p)
  set hk := graphonModeCoeff θHat (totalEigenFun W p)
  set δk := graphonModeCoeff (θHat - θBar) (totalEigenFun W p)
  have hden : μ - c ≠ 0 := (sub_pos.mpr (hμ_gt p.1 (mem_spectrum_of_totalEigenIdx W p))).ne'
  have hbk : bk = (c / (μ - c)) • θk :=
    graphonModeCoeff_lqGraphonOptimalIntervention hSpec θ hμ_gt p.1 p.2
  have hhk : hk = bk + δk := by
    rw [show δk = hk - bk from graphonModeCoeff_sub_left θHat θBar (totalEigenFun W p)]; abel
  have hlin : μ • bk - c • (θk + bk) = 0 := by
    have hcoeff : μ * (c / (μ - c)) - (c + c * (c / (μ - c))) = 0 := by field_simp [hden]; ring
    rw [hbk, smul_add, smul_smul, smul_smul, ← add_smul, ← sub_smul, hcoeff, zero_smul]
  have hinner0 : μ * ⟪bk, δk⟫_ℝ - c * ⟪θk + bk, δk⟫_ℝ = 0 := by
    simpa only [inner_sub_left, real_inner_smul_left] using
      (show ⟪μ • bk - c • (θk + bk), δk⟫_ℝ = 0 by rw [hlin, inner_zero_left])
  rw [graphonModeCoeff_add_left θ θBar, graphonModeCoeff_add_left θ θHat]
  change c * ‖θk + bk‖ ^ 2 - c * ‖θk + hk‖ ^ 2 = (μ - c) * ‖δk‖ ^ 2 + (μ * ‖bk‖ ^ 2 - μ * ‖hk‖ ^ 2)
  rw [hhk, ← add_assoc θk bk δk, norm_add_sq_real (θk + bk) δk, norm_add_sq_real bk δk]; linarith

/-- Global optimality of `lqGraphonOptimalIntervention`. -/
theorem isOptimalGraphonIntervention_lqGraphonOptimalIntervention
    (β : ℝ) (P : H → H → ℝ) (W : GraphonSpace)
    (θ : Lp H 2 (volume : Measure unitInterval)) (C_B w_tilde μ : ℝ)
    (hSpec : AssumptionSpectralRadiusGraphon β W)
    (hExt : AssumptionExternalityGraphon β P W θ C_B w_tilde)
    (hθ : ∀ (lam : ℝ) (j : GraphonEigenIndex W lam),
      graphonModeCoeff θ (graphonEigenBasis W lam j : Lp ℝ 2 (volume : Measure unitInterval)) ≠ 0)
    (hμ_gt : ∀ lam ∈ spectrum ℝ (graphonOp W.toSymmKernel),
      (w_tilde + 1 / 2) * graphonAmplification β lam < μ)
    (hμ_eq : lqGraphonBudgetFn β (w_tilde + 1 / 2) W θ μ = C_B) :
    IsOptimalGraphonIntervention (fun _ ↦ Set.univ) (lqUtility β P) θ W.toSymmKernel C_B
      (lqGraphonOptimalIntervention β (w_tilde + 1 / 2) W θ μ) := by
  set w := w_tilde + 1 / 2; set θBar := lqGraphonOptimalIntervention β w W θ μ
  have hP : AssumptionExternalityGraphonEq β P W w_tilde :=
    (assumptionExternalityGraphonEq_iff β P W w_tilde).mpr
      ((assumptionExternalityGraphon_iff β P W θ C_B w_tilde).mp hExt).1
  have hμ_pos := lqGraphonMultiplier_pos β P W θ C_B w_tilde μ hSpec hExt hθ hμ_gt hμ_eq
  rw [isOptimalGraphonIntervention_iff]
  refine ⟨by rw [norm_sq_lqGraphonOptimalIntervention hSpec θ hμ_gt, hμ_eq],
    lqGraphonEquilibrium β W (θ + θBar),
    (isGraphonNashEquilibrium_lqUtility_iff β P W (θ + θBar) _).mpr
      (lqGraphonEquilibrium_eq_add_smul hSpec (θ + θBar)), fun θHat hHat_bud aHat haHat ↦ ?_⟩
  rw [eq_lqGraphonEquilibrium_of_isGraphonNashEquilibrium β P W hSpec (θ + θHat) aHat haHat,
    graphonWelfare_lq_eq_mul_normSq β P W hSpec θ w_tilde hP θHat,
    graphonWelfare_lq_eq_mul_normSq β P W hSpec θ w_tilde hP θBar]
  have hdiff := lqGraphonLagrangian_sub_eq β w W hSpec θ θHat C_B μ hμ_gt hμ_eq
  have hsum_nn : 0 ≤ ∑' p : TotalEigenIdx W, (μ - w * graphonAmplification β p.1) *
      ‖graphonModeCoeff (θHat - θBar) (totalEigenFun W p)‖ ^ 2 := tsum_nonneg fun p ↦
    mul_nonneg (sub_pos.mpr (hμ_gt p.1 (mem_spectrum_of_totalEigenIdx W p))).le (sq_nonneg _)
  dsimp only [w, θBar] at hdiff hsum_nn ⊢; linarith [mul_nonneg hμ_pos.le (sub_nonneg.mpr hHat_bud)]

/-- Uniqueness of the optimal targeted intervention for the continuum LQ graphon game. -/
theorem eq_lqGraphonOptimalIntervention_of_isOptimal
    (β : ℝ) (P : H → H → ℝ) (W : GraphonSpace)
    (θ θHat : Lp H 2 (volume : Measure unitInterval)) (C_B w_tilde μ : ℝ)
    (hSpec : AssumptionSpectralRadiusGraphon β W)
    (hExt : AssumptionExternalityGraphon β P W θ C_B w_tilde)
    (hθ : ∀ (lam : ℝ) (j : GraphonEigenIndex W lam),
      graphonModeCoeff θ (graphonEigenBasis W lam j : Lp ℝ 2 (volume : Measure unitInterval)) ≠ 0)
    (hμ_gt : ∀ lam ∈ spectrum ℝ (graphonOp W.toSymmKernel),
      (w_tilde + 1 / 2) * graphonAmplification β lam < μ)
    (hμ_eq : lqGraphonBudgetFn β (w_tilde + 1 / 2) W θ μ = C_B)
    (hopt : IsOptimalGraphonIntervention (fun _ ↦ Set.univ) (lqUtility β P) θ W.toSymmKernel
      C_B θHat) : θHat = lqGraphonOptimalIntervention β (w_tilde + 1 / 2) W θ μ := by
  set w := w_tilde + 1 / 2; set θBar := lqGraphonOptimalIntervention β w W θ μ
  have hP : AssumptionExternalityGraphonEq β P W w_tilde :=
    (assumptionExternalityGraphonEq_iff β P W w_tilde).mpr
      ((assumptionExternalityGraphon_iff β P W θ C_B w_tilde).mp hExt).1
  have hμ_pos := lqGraphonMultiplier_pos β P W θ C_B w_tilde μ hSpec hExt hθ hμ_gt hμ_eq
  rcases (isOptimalGraphonIntervention_iff _ _ _ _ _ _).mp hopt with ⟨hHat_bud, aHat, haHat, hdom⟩
  have hge := hdom θBar (by rw [norm_sq_lqGraphonOptimalIntervention hSpec θ hμ_gt, hμ_eq])
    (lqGraphonEquilibrium β W (θ + θBar))
    ((isGraphonNashEquilibrium_lqUtility_iff β P W (θ + θBar) _).mpr
      (lqGraphonEquilibrium_eq_add_smul hSpec (θ + θBar)))
  rw [eq_lqGraphonEquilibrium_of_isGraphonNashEquilibrium β P W hSpec (θ + θHat) aHat haHat,
    graphonWelfare_lq_eq_mul_normSq β P W hSpec θ w_tilde hP θHat,
    graphonWelfare_lq_eq_mul_normSq β P W hSpec θ w_tilde hP θBar] at hge
  have hdiff := lqGraphonLagrangian_sub_eq β w W hSpec θ θHat C_B μ hμ_gt hμ_eq
  have hsum_zero : ∑' p : TotalEigenIdx W, (μ - w * graphonAmplification β p.1) *
      ‖graphonModeCoeff (θHat - θBar) (totalEigenFun W p)‖ ^ 2 = 0 := by
    have hsum_nn : 0 ≤ ∑' p : TotalEigenIdx W, (μ - w * graphonAmplification β p.1) *
        ‖graphonModeCoeff (θHat - θBar) (totalEigenFun W p)‖ ^ 2 := tsum_nonneg fun p ↦
      mul_nonneg (sub_pos.mpr (hμ_gt p.1 (mem_spectrum_of_totalEigenIdx W p))).le (sq_nonneg _)
    dsimp only [w, θBar] at hdiff hsum_nn hge ⊢
    linarith [mul_nonneg hμ_pos.le (sub_nonneg.mpr hHat_bud)]
  refine graphonModeCoeff_injective W fun p ↦ sub_eq_zero.mp <| by
    have hpos := sub_pos.mpr (hμ_gt p.1 (mem_spectrum_of_totalEigenIdx W p))
    have hle : (μ - w * graphonAmplification β p.1) *
        ‖graphonModeCoeff (θHat - θBar) (totalEigenFun W p)‖ ^ 2 ≤ 0 :=
      hsum_zero ▸ (summable_lagrangian_diff hSpec hμ_gt (θHat - θBar)).le_tsum p fun q _ ↦
        mul_nonneg (sub_pos.mpr (hμ_gt q.1 (mem_spectrum_of_totalEigenIdx W q))).le (sq_nonneg _)
    rw [← graphonModeCoeff_sub_left]; exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp
      (le_antisymm hle (mul_nonneg hpos.le (sq_nonneg _)))).resolve_left hpos.ne'))

end OptimalIntervention

/-! ### 6. Pointwise evaluation, `thm_lq_graphon`, and `corollary_similarity_ratio_graphon` -/

section MainTheorems

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Pointwise-in-`p = (t, ω)` spatial profile reconstructed from the countable eigenbasis
coordinates `(graphonModeCoeff θ e_{λ, j}) p`. -/
def evalGraphonAction {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    (W : GraphonSpace) (θ : ActionProfileSpace ℱ P T) (p : ProgDomain Ω ℱ T) :
    Lp ℝ 2 (volume : Measure unitInterval) :=
  let _ := Classical.propDecidable
  if h : Memℓp (fun k : TotalEigenIdx W ↦
      (graphonModeCoeff θ (totalEigenFun W k) : ActionSpace ℱ P T) p) 2 then
    (graphonTotalBasis W).repr.symm ⟨_, h⟩
  else 0

/-- Simultaneously for a.e. `p` and every eigenmode `(lam, j)`, the inner product of
`evalGraphonAction W θ p` with `graphonEigenBasis W lam j` equals
`(graphonModeCoeff θ (graphonEigenBasis W lam j)) p`. -/
theorem inner_evalGraphonAction_graphonEigenBasis_ae (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (T : ℝ≥0) (W : GraphonSpace) (θ : ActionProfileSpace ℱ P T) :
    ∀ᵐ p ∂progDomainMeasure ℱ P T, ∀ (lam : ℝ) (j : GraphonEigenIndex W lam),
      ⟪evalGraphonAction W θ p,
          (graphonEigenBasis W lam j : Lp ℝ 2 (volume : Measure unitInterval))⟫_ℝ =
        (graphonModeCoeff θ
          (graphonEigenBasis W lam j : Lp ℝ 2 (volume : Measure unitInterval)) :
          ActionSpace ℱ P T) p := by
  have : Countable (TotalEigenIdx W) := countable_totalEigenIdx W
  set μ := progDomainMeasure ℱ P T
  set g : TotalEigenIdx W → ActionSpace ℱ P T := fun k ↦ graphonModeCoeff θ (totalEigenFun W k)
  have hmeas : ∀ k, AEMeasurable (fun p : ProgDomain Ω ℱ T ↦ ‖g k p‖ₑ ^ 2) μ :=
    fun _ ↦ (Lp.aestronglyMeasurable _).eNorm.pow_const 2
  have htsum_meas : AEMeasurable (fun p : ProgDomain Ω ℱ T ↦ ∑' k, ‖g k p‖ₑ ^ 2) μ := by
    rw [show (fun p ↦ ∑' k, ‖g k p‖ₑ ^ 2) = fun p ↦ ⨆ s : Finset (TotalEigenIdx W),
      ∑ k ∈ s, ‖g k p‖ₑ ^ 2 from funext fun _ ↦ tsum_eq_iSup_sum]
    exact AEMeasurable.iSup fun s ↦ Finset.aemeasurable_fun_sum s fun k _ ↦ hmeas k
  have hlint : ∫⁻ p : ProgDomain Ω ℱ T, (∑' k, ‖g k p‖ₑ ^ 2) ∂μ ≠ ⊤ := by
    rw [lintegral_tsum hmeas]
    have hterm : ∀ k, ∫⁻ p, ‖g k p‖ₑ ^ 2 ∂μ = ENNReal.ofReal (‖g k‖ ^ 2) := fun k ↦ by
      have hsq : ‖g k‖ₑ ^ 2 = ∫⁻ x, ‖g k x‖ₑ ^ 2 ∂μ := by
        rw [← ofReal_norm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (g k)),
          eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
            (Lp.aestronglyMeasurable (g k))]
        simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two]
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat,
          inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
      rw [← hsq, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
      (summable_norm_sq_graphonModeCoeff W θ)]; exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' htsum_meas hlint] with p hp lam j
  have hmem : Memℓp (fun k ↦ g k p) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact (ENNReal.summable_toReal (by
      simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using hp.ne)).congr
      fun _ ↦ ENNReal.toReal_ofReal (sq_nonneg _)
  classical
  change ⟪(if h : Memℓp (fun k ↦ g k p) 2 then (graphonTotalBasis W).repr.symm ⟨_, h⟩ else 0),
    totalEigenFun W ⟨lam, j⟩⟫_ℝ = _
  simp only [hmem, ↓reduceDIte]
  rw [real_inner_comm, ← graphonTotalBasis_apply W ⟨lam, j⟩,
    ← HilbertBasis.repr_apply_apply (graphonTotalBasis W), LinearIsometryEquiv.apply_symm_apply]
  rfl

private theorem graphonModeCoeff_ne_zero_of_assumption {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {T : ℝ≥0} {W : GraphonSpace} {θ : ActionProfileSpace ℱ P T}
    (hpos : 0 < progDomainMeasure ℱ P T Set.univ) (hN : AssumptionGraphonNonzeroProj ℱ P T W θ)
    (lam : ℝ) (j : GraphonEigenIndex W lam) :
    graphonModeCoeff θ (graphonEigenBasis W lam j : L2I) ≠ 0 := fun h0 ↦
  hpos.ne' (by simpa [ae_iff] using (show ∀ᵐ _ ∂progDomainMeasure ℱ P T, False by
    filter_upwards [h0 ▸ Lp.coeFn_zero ℝ 2 (progDomainMeasure ℱ P T),
      ((assumptionGraphonNonzeroProj_def ℱ P T W θ) ▸ hN) lam
        (mem_spectrum_of_totalEigenIdx W ⟨lam, j⟩) j] with _ hp0 hpne; exact hpne hp0))

private theorem ae_smul_all_modes {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {W : GraphonSpace} {θ θBar : ActionProfileSpace ℱ P T} {c : ℝ → ℝ}
    (hmode : ∀ lam ∈ specW W, ∀ j : GraphonEigenIndex W lam,
      graphonModeCoeff θBar (graphonEigenBasis W lam j : L2I) =
        c lam • graphonModeCoeff θ (graphonEigenBasis W lam j : L2I)) :
    ∀ᵐ p ∂progDomainMeasure ℱ P T, ∀ k : TotalEigenIdx W,
      (graphonModeCoeff θBar (totalEigenFun W k) : ActionSpace ℱ P T) p =
        c k.1 * (graphonModeCoeff θ (totalEigenFun W k) : ActionSpace ℱ P T) p := by
  have : Countable (TotalEigenIdx W) := countable_totalEigenIdx W
  refine ae_all_iff.mpr fun k ↦ ?_
  change (⇑(graphonModeCoeff θBar (graphonEigenBasis W k.1 k.2 : L2I)) : ProgDomain Ω ℱ T → ℝ)
    =ᵐ[progDomainMeasure ℱ P T] _
  rw [hmode k.1 (mem_spectrum_of_totalEigenIdx W k) k.2]
  exact (Lp.coeFn_smul (c k.1) (graphonModeCoeff θ (totalEigenFun W k))).mono fun _ hp ↦ by
    simpa [smul_eq_mul, totalEigenFun] using hp

/-- Main characterization of the unique optimal targeted intervention in the continuum
linear-quadratic graphon game (`thm:LQ-graphon`). -/
theorem thm_lq_graphon (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (β : ℝ) (Pext : ActionSpace ℱ P T → ActionSpace ℱ P T → ℝ)
    (W : GraphonSpace) (θ : ActionProfileSpace ℱ P T) (C_B w_tilde : ℝ)
    (hpos : 0 < progDomainMeasure ℱ P T Set.univ) (hCB : 0 < C_B)
    (hSpec : AssumptionSpectralRadiusGraphon β W)
    (hExt : AssumptionExternalityGraphon β Pext W θ C_B w_tilde)
    (hAtt : HasAttainedMaxAmplification β (w_tilde + 1 / 2) W)
    (hNonzero : AssumptionGraphonNonzeroProj ℱ P T W θ) :
    let w := w_tilde + 1 / 2
    ∃ (θBar : ActionProfileSpace ℱ P T) (μ : ℝ),
      IsOptimalGraphonIntervention (fun _ ↦ Set.univ) (lqUtility β Pext) θ W.toSymmKernel
        C_B θBar ∧
      (∀ θ', IsOptimalGraphonIntervention (fun _ ↦ Set.univ) (lqUtility β Pext) θ W.toSymmKernel
        C_B θ' → θ' = θBar) ∧
      (∀ lam ∈ spectrum ℝ (graphonOp W.toSymmKernel), w * graphonAmplification β lam < μ) ∧
      lqGraphonBudgetFn β w W θ μ = C_B ∧
      (∀ μ' : ℝ,
        (∀ lam ∈ spectrum ℝ (graphonOp W.toSymmKernel), w * graphonAmplification β lam < μ') →
        lqGraphonBudgetFn β w W θ μ' = C_B → μ' = μ) ∧
      (∀ lam ∈ spectrum ℝ (graphonOp W.toSymmKernel), ∀ j : GraphonEigenIndex W lam,
        graphonModeCoeff θBar
            (graphonEigenBasis W lam j : Lp ℝ 2 (volume : Measure unitInterval)) =
          (w * graphonAmplification β lam / (μ - w * graphonAmplification β lam)) •
            graphonModeCoeff θ
              (graphonEigenBasis W lam j : Lp ℝ 2 (volume : Measure unitInterval))) ∧
      (∀ᵐ p ∂progDomainMeasure ℱ P T,
        ∀ lam ∈ spectrum ℝ (graphonOp W.toSymmKernel), ∀ j : GraphonEigenIndex W lam,
          cosineSimilarity (evalGraphonAction W θBar p)
              (graphonEigenBasis W lam j : Lp ℝ 2 (volume : Measure unitInterval)) =
            (‖evalGraphonAction W θ p‖ / ‖evalGraphonAction W θBar p‖) *
              cosineSimilarity (evalGraphonAction W θ p)
                (graphonEigenBasis W lam j : Lp ℝ 2 (volume : Measure unitInterval)) *
              (w * graphonAmplification β lam / (μ - w * graphonAmplification β lam))) := by
  intro w; have : Countable (TotalEigenIdx W) := countable_totalEigenIdx W
  have hθ_ne := graphonModeCoeff_ne_zero_of_assumption hpos hNonzero
  obtain ⟨μ, ⟨hμ_gt, hμ_eq⟩, hμ_uniq⟩ :=
    existsUnique_lqGraphonMultiplier β Pext W θ C_B w_tilde hCB hSpec hExt hAtt hθ_ne
  set θBar := lqGraphonOptimalIntervention β w W θ μ
  have hmode : ∀ lam ∈ specW W, ∀ j : GraphonEigenIndex W lam,
      graphonModeCoeff θBar (graphonEigenBasis W lam j : L2I) =
        (w * graphonAmplification β lam / (μ - w * graphonAmplification β lam)) •
          graphonModeCoeff θ (graphonEigenBasis W lam j : L2I) :=
    fun lam _ j ↦ graphonModeCoeff_lqGraphonOptimalIntervention hSpec θ hμ_gt lam j
  refine ⟨θBar, μ, isOptimalGraphonIntervention_lqGraphonOptimalIntervention β Pext W θ C_B w_tilde
    μ hSpec hExt hθ_ne hμ_gt hμ_eq,
    fun θ' hθ' ↦ eq_lqGraphonOptimalIntervention_of_isOptimal β Pext W θ θ' C_B w_tilde μ
      hSpec hExt hθ_ne hμ_gt hμ_eq hθ',
    hμ_gt, hμ_eq, fun μ' h1 h2 ↦ hμ_uniq μ' ⟨h1, h2⟩, hmode, ?_⟩
  filter_upwards [inner_evalGraphonAction_graphonEigenBasis_ae ℱ P T W θ,
    inner_evalGraphonAction_graphonEigenBasis_ae ℱ P T W θBar, ae_smul_all_modes hmode,
    ae_all_iff.mpr fun k : TotalEigenIdx W ↦ ((assumptionGraphonNonzeroProj_def ℱ P T W θ) ▸
      hNonzero) k.1 (mem_spectrum_of_totalEigenIdx W k) k.2] with p hpθ hpθBar hpsmul hpnz lam h j
  have hc_ne := div_ne_zero (mul_ne_zero (hw_ne_of_ext hExt)
    (graphonAmplification_pos hSpec h).ne') (sub_pos.mpr (hμ_gt lam h)).ne'
  have hθ_ne_p : ⟪evalGraphonAction W θ p, (graphonEigenBasis W lam j : L2I)⟫_ℝ ≠ 0 := by
    rw [hpθ lam j]; exact hpnz ⟨lam, j⟩
  have hinner_eq : ⟪evalGraphonAction W θBar p, (graphonEigenBasis W lam j : L2I)⟫_ℝ =
      (w * graphonAmplification β lam / (μ - w * graphonAmplification β lam)) *
        ⟪evalGraphonAction W θ p, (graphonEigenBasis W lam j : L2I)⟫_ℝ := by
    rw [hpθBar lam j, hpθ lam j]; exact hpsmul ⟨lam, j⟩
  exact InnerProductSpace.cosineSimilarity_ratio_of_inner_eq_mul
    ((orthonormal_graphonEigenBasis W lam).norm_eq_one j)
    (fun h0 ↦ hθ_ne_p (by rw [h0, inner_zero_left]))
    (fun h0 ↦ mul_ne_zero hc_ne hθ_ne_p (by rw [← hinner_eq, h0, inner_zero_left])) hinner_eq

/-- Monotonicity of the absolute cosine similarity ratio (`corollary:similarity-ratio-graphon`). -/
theorem corollary_similarity_ratio_graphon (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (β : ℝ) (Pext : ActionSpace ℱ P T → ActionSpace ℱ P T → ℝ)
    (W : GraphonSpace) (θ : ActionProfileSpace ℱ P T) (C_B w_tilde : ℝ)
    (hpos : 0 < progDomainMeasure ℱ P T Set.univ) (hCB : 0 < C_B)
    (hSpec : AssumptionSpectralRadiusGraphon β W)
    (hExt : AssumptionExternalityGraphon β Pext W θ C_B w_tilde)
    (hAtt : HasAttainedMaxAmplification β (w_tilde + 1 / 2) W)
    (hNonzero : AssumptionGraphonNonzeroProj ℱ P T W θ) :
    ∃ θBar : ActionProfileSpace ℱ P T,
      IsOptimalGraphonIntervention (fun _ ↦ Set.univ) (lqUtility β Pext) θ W.toSymmKernel
        C_B θBar ∧
      (∀ θ', IsOptimalGraphonIntervention (fun _ ↦ Set.univ) (lqUtility β Pext) θ W.toSymmKernel
        C_B θ' → θ' = θBar) ∧
      (0 < β → ∀ᵐ p ∂progDomainMeasure ℱ P T,
        ∀ lam₁ ∈ spectrum ℝ (graphonOp W.toSymmKernel),
        ∀ lam₂ ∈ spectrum ℝ (graphonOp W.toSymmKernel), lam₁ < lam₂ →
          ∀ (j₁ : GraphonEigenIndex W lam₁) (j₂ : GraphonEigenIndex W lam₂),
            |similarityRatio (evalGraphonAction W θBar p) (evalGraphonAction W θ p)
                (graphonEigenBasis W lam₁ j₁ : Lp ℝ 2 (volume : Measure unitInterval))| <
            |similarityRatio (evalGraphonAction W θBar p) (evalGraphonAction W θ p)
                (graphonEigenBasis W lam₂ j₂ : Lp ℝ 2 (volume : Measure unitInterval))|) ∧
      (β < 0 → ∀ᵐ p ∂progDomainMeasure ℱ P T,
        ∀ lam₁ ∈ spectrum ℝ (graphonOp W.toSymmKernel),
        ∀ lam₂ ∈ spectrum ℝ (graphonOp W.toSymmKernel), lam₁ < lam₂ →
          ∀ (j₁ : GraphonEigenIndex W lam₁) (j₂ : GraphonEigenIndex W lam₂),
            |similarityRatio (evalGraphonAction W θBar p) (evalGraphonAction W θ p)
                (graphonEigenBasis W lam₂ j₂ : Lp ℝ 2 (volume : Measure unitInterval))| <
            |similarityRatio (evalGraphonAction W θBar p) (evalGraphonAction W θ p)
                (graphonEigenBasis W lam₁ j₁ : Lp ℝ 2 (volume : Measure unitInterval))|) := by
  have : Countable (TotalEigenIdx W) := countable_totalEigenIdx W
  set w := w_tilde + 1 / 2; have hw_ne : w ≠ 0 := hw_ne_of_ext hExt
  obtain ⟨θBar, μ, hopt, huniq, hμ_gt, hμ_eq, _, hmode_eq, hcos⟩ :=
    thm_lq_graphon ℱ P T β Pext W θ C_B w_tilde hpos hCB hSpec hExt hAtt hNonzero
  have hμ_pos := lqGraphonMultiplier_pos β Pext W θ C_B w_tilde μ hSpec hExt
    (graphonModeCoeff_ne_zero_of_assumption hpos hNonzero) hμ_gt hμ_eq
  have hratio_ae : ∀ᵐ p ∂progDomainMeasure ℱ P T,
      (∀ lam ∈ specW W, ∀ j : GraphonEigenIndex W lam,
        |similarityRatio (evalGraphonAction W θBar p) (evalGraphonAction W θ p)
            (graphonEigenBasis W lam j : L2I)| =
          (‖evalGraphonAction W θ p‖ / ‖evalGraphonAction W θBar p‖) *
            (|w| * graphonAmplification β lam / (μ - w * graphonAmplification β lam))) ∧
      0 < ‖evalGraphonAction W θ p‖ / ‖evalGraphonAction W θBar p‖ := by
    filter_upwards [hcos, inner_evalGraphonAction_graphonEigenBasis_ae ℱ P T W θ,
      inner_evalGraphonAction_graphonEigenBasis_ae ℱ P T W θBar, ae_smul_all_modes hmode_eq,
      ae_all_iff.mpr fun k : TotalEigenIdx W ↦ ((assumptionGraphonNonzeroProj_def ℱ P T W θ) ▸
        hNonzero) k.1 (mem_spectrum_of_totalEigenIdx W k) k.2] with p hpcos hpθ hpθBar hpsmul hpnz
    obtain ⟨k⟩ := nonempty_totalEigenIdx W
    have hθ_pos : 0 < ‖evalGraphonAction W θ p‖ := norm_pos_iff.mpr fun h0 ↦ hpnz k
      (by have h1 := hpθ k.1 k.2; rw [h0, inner_zero_left] at h1; exact h1.symm)
    have hθBar_pos : 0 < ‖evalGraphonAction W θBar p‖ := norm_pos_iff.mpr fun h0 ↦ by
      have hk := mem_spectrum_of_totalEigenIdx W k
      have hc := div_ne_zero (mul_ne_zero hw_ne (graphonAmplification_pos hSpec hk).ne')
        (sub_pos.mpr (hμ_gt k.1 hk)).ne'
      have h1 := hpθBar k.1 k.2; rw [h0, inner_zero_left] at h1
      have h2 := hpsmul k; rw [totalEigenFun, ← h1] at h2; exact mul_ne_zero hc (hpnz k) h2.symm
    refine ⟨fun lam hlam j ↦ ?_, div_pos hθ_pos hθBar_pos⟩
    have hcos_ne :
        cosineSimilarity (evalGraphonAction W θ p) (graphonEigenBasis W lam j : L2I) ≠ 0 := by
      change InnerProductSpace.cosineSimilarity _ _ ≠ 0
      rw [InnerProductSpace.cosineSimilarity_def]
      exact div_ne_zero (by rw [hpθ lam j]; exact hpnz ⟨lam, j⟩) (mul_ne_zero hθ_pos.ne'
        (by rw [(orthonormal_graphonEigenBasis W lam).norm_eq_one j]; norm_num))
    rw [similarityRatio_def, hpcos lam hlam j, mul_right_comm, mul_div_cancel_right₀ _ hcos_ne,
      abs_mul, abs_of_pos (div_pos hθ_pos hθBar_pos), abs_div, abs_mul,
      abs_of_pos (graphonAmplification_pos hSpec hlam), abs_of_pos (sub_pos.mpr (hμ_gt lam hlam))]
  have hmono : ∀ {a₁ a₂ : ℝ}, a₁ ∈ specW W → a₂ ∈ specW W → β * a₁ < β * a₂ →
      |w| * graphonAmplification β a₁ / (μ - w * graphonAmplification β a₁) <
        |w| * graphonAmplification β a₂ / (μ - w * graphonAmplification β a₂) :=
    fun {a₁ a₂} ha₁ ha₂ hlt ↦ by
      have hamp : graphonAmplification β a₁ < graphonAmplification β a₂ := by
        rw [graphonAmplification_def, graphonAmplification_def]
        exact pow_lt_pow_left₀ (inv_strictAnti₀ (one_sub_mul_pos_of_spec hSpec ha₂) (by linarith))
          (inv_nonneg.mpr (one_sub_mul_pos_of_spec hSpec ha₁).le) two_ne_zero
      rw [div_lt_div_iff₀ (sub_pos.mpr (hμ_gt _ ha₁)) (sub_pos.mpr (hμ_gt _ ha₂))]
      nlinarith [mul_pos (mul_pos (abs_pos.mpr hw_ne) hμ_pos) (sub_pos.mpr hamp)]
  refine ⟨θBar, hopt, huniq, fun hβ ↦ ?_, fun hβ ↦ ?_⟩
  · filter_upwards [hratio_ae] with p ⟨hr, hs⟩ lam₁ h1 lam₂ h2 hlt j₁ j₂
    rw [hr lam₁ h1 j₁, hr lam₂ h2 j₂]; exact mul_lt_mul_of_pos_left (hmono h1 h2 (by nlinarith)) hs
  · filter_upwards [hratio_ae] with p ⟨hr, hs⟩ lam₁ h1 lam₂ h2 hlt j₁ j₂
    rw [hr lam₁ h1 j₁, hr lam₂ h2 j₂]; exact mul_lt_mul_of_pos_left (hmono h2 h1 (by nlinarith)) hs

end MainTheorems

/-! ### 7. Concrete non-vacuity witness -/

/-- Concrete non-vacuity witness instantiating every hypothesis of `thm_lq_graphon` and
`corollary_similarity_ratio_graphon` on `boolConstFiltration`, `boolUniformMeasure`, `T = 1`,
and `W = Graphon.const volume 1`. -/
theorem witness_thm_lq_graphon :
    let ℱ := boolConstFiltration; let P := boolUniformMeasure; let T : ℝ≥0 := 1
    let W : GraphonSpace := Graphon.const (volume : Measure unitInterval) 1
    let Pext : ActionSpace ℱ P T → ActionSpace ℱ P T → ℝ := fun _ _ ↦ 0
    ∃ θ : ActionProfileSpace ℱ P T,
      0 < progDomainMeasure ℱ P T Set.univ ∧ (0 : ℝ) < 1 ∧
      AssumptionSpectralRadiusGraphon (1 / 2) W ∧
      AssumptionExternalityGraphon (1 / 2) Pext W θ 1 0 ∧
      HasAttainedMaxAmplification (1 / 2) (0 + 1 / 2) W ∧
      AssumptionGraphonNonzeroProj ℱ P T W θ := by
  intro ℱ P T W Pext; have : Countable (TotalEigenIdx W) := countable_totalEigenIdx W
  let enc := Encodable.ofCountable (TotalEigenIdx W)
  set c : ActionSpace ℱ P T := Lp.const 2 (progDomainMeasure ℱ P T) (1 : ℝ)
  set coeff : TotalEigenIdx W → ℝ := fun p ↦ (2 : ℝ)⁻¹ ^ (enc.encode p + 1)
  set v := fun p : TotalEigenIdx W ↦ modeProfile (coeff p • c) (totalEigenFun W p)
  have hsq : Summable fun p : TotalEigenIdx W ↦ ‖v p‖ ^ 2 := by
    have hgeom : Summable (fun n : ℕ ↦ ((4 : ℝ)⁻¹) ^ (n + 1)) :=
      (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    refine ((hgeom.comp_injective enc.encode_injective).mul_right (‖c‖ ^ 2)).congr fun p ↦ ?_
    simp only [v, coeff, norm_sq_modeProfile, (orthonormal_totalEigenFun W).1 p, one_pow, mul_one,
      norm_smul, Real.norm_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) _), mul_pow]
    congr 1; rw [← pow_mul, mul_comm _ 2, pow_mul]; norm_num
  set θ : ActionProfileSpace ℱ P T := ∑' p : TotalEigenIdx W, v p
  have hhas : HasSum v θ :=
    (summable_of_orthogonal (orthogonal_modeProfile_totalEigenFun W _) hsq).hasSum
  have hw := witness_assumptionNetwork_spectral_externality (H := ActionSpace ℱ P T) (fun _ ↦ c) θ
  refine ⟨θ, progDomainMeasure_bool_univ_pos, zero_lt_one, hw.2.2.2.1, hw.2.2.2.2.1,
    hasAttainedMaxAmplification_of_nonneg_beta hw.2.2.2.1 (by norm_num), ?_⟩
  rw [assumptionGraphonNonzeroProj_def]; intro lam _ j; set p : TotalEigenIdx W := ⟨lam, j⟩
  change ∀ᵐ x ∂progDomainMeasure ℱ P T,
    (graphonModeCoeff θ (totalEigenFun W p) : ActionSpace ℱ P T) x ≠ 0
  rw [graphonModeCoeff_of_hasSum_modeProfile W hhas p]
  filter_upwards [Lp.coeFn_smul (coeff p) c,
    Lp.coeFn_const 2 (progDomainMeasure ℱ P T) (1 : ℝ)] with x hx1 hx2
  rw [hx1, Pi.smul_apply, hx2, Function.const_apply, smul_eq_mul, mul_one]
  exact pow_ne_zero _ (by norm_num)

end Papers.arxiv_2507_00561

end
