module

public import PaperLib.Optimization.FirstOrder.WeightedProjection.Basic
public import PaperLib.Probability.Control.WeightedBellman
public import Papers.arxiv_2512_08601.ValueBoundsAndNorms
public import TauCeti.Analysis.Matrix.CovariancePseudoInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orit Davidovich, Shimrit Shtern, Segev
   Wasserkrug, Nimrod Megiddo, "Heuristics for Combinatorial Optimization via Value-based
   Reinforcement Learning: A Unified Framework and Analysis", arXiv:2512.08601 (v1),
   https://arxiv.org/abs/2512.08601v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Approximation Schemes, Weighted Projection, PVI, and Estimation Convergence

Formalization of Sections 4.2–4.5 and Appendix A.2 (`L1793–1917`) of
Davidovich–Shtern–Wasserkrug–Megiddo (`arXiv:2512.08601v1`), built on `ValueBoundsAndNorms`,
`Optimization.weightedProj`, `ProbabilityTheory.closedContractingFixedPoint`,
`ProbabilityTheory.tendsto_norm_sub_fixedPoint_of_inexactVI`, and `Matrix.covariancePseudoInverse`:

## Main declarations

- **Approximation schemes (§4.2)**: `ApproxScheme`, `ApproxScheme.val`, `ApproxScheme.valSet`,
  `ApproxScheme.isCompact_valSet`, `tauClosedBall`, `vStarBoundRadius`,
  `ApproxScheme.isSufficientlyExpressive`, `ApproxScheme.isFullyExpressive`,
  `dist_val_le_two_rho`.
- **Weighted projection & stationarity (§4.3, App. A.2)**: `exists_sigmaProj_mem`, `sigmaProj`,
  `sigmaProj_mem`, `sigmaNorm_sigmaProj_sub_le`, `sigmaProj_eq_weightedProj`,
  `eq_sigmaProj_of_isMinOn`, `lem_projection_stationarity_condition`,
  `sigmaInner_sub_sigmaProj_le_zero`, `sigmaNorm_sigmaProj_sub_sigmaProj_le`,
  `continuous_sigmaProj`.
- **Projected Value Iteration (§4.3, App. A.2)**: `pviOp`, `pviIter`, `IsContractivePVI`,
  `pviLimit`, `prop_pvi`, `rem_weaker_assumption_6`.
- **Estimation convergence (§4.5, App. A.2)**: `prop_estimation_convergence`,
  `norm_sub_pviLimit_le_of_inexact_sum`, `norm_sub_pviLimit_le_of_inexact_bound`,
  `norm_sub_pviLimit_le_of_inexact`.
- **Affine approximation & weighted pseudoinverse (§4.4)**: `featureMatrix`, `affineVal`,
  `weightedPseudoInv`, `weightedPseudoInv_eq_inv_of_posDef`, `convex_affineVal_image`,
  `posDef_gram_of_injective_mulVec`, `isMinOn_univ_affine_weightedPseudoInv`,
  `isMinOn_biasOne_affine_weightedPseudoInv`.

## Formalization Notes

- In `sec:pvi_experiments` (`L1009–1013`), `ArXivMain.tex` states the unconstrained weighted
  least-squares formula `θ* = Φ†_σ V` while simultaneously restricting `Θ` to the bias-1 affine
  hyperplane `{θ | θ 0 = 1}`. `isMinOn_univ_affine_weightedPseudoInv` formalizes the
  unconstrained `Θ = Fin (K' + 1) → ℝ` minimizer, and `isMinOn_biasOne_affine_weightedPseudoInv`
  proves the repaired bias-1 formula `Fin.cons 1 (weightedPseudoInv σ Φ_tail *ᵥ (V - φ_0))`.
-/

@[expose] public section

open Filter Matrix MeasureTheory PaperLib.Optimization ProbabilityTheory Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2512_08601

/-! ### Private Helpers for Imported Definitions and Norm Continuity -/

private lemma sigmaInner_eq {S : Type*} [Fintype S] (σ : S → ℝ) (U V : S → ℝ) :
    sigmaInner σ U V = ∑ s : S, σ s * U s * V s := rfl

private lemma sigmaNorm_eq {S : Type*} [Fintype S] (σ : S → ℝ) (V : S → ℝ) :
    sigmaNorm σ V = Real.sqrt (∑ s : S, σ s * (V s) ^ 2) := rfl

private lemma continuous_sigmaNorm {S : Type*} [Fintype S] (σ : S → ℝ) :
    Continuous (sigmaNorm σ : (S → ℝ) → ℝ) := by
  have hfun : (sigmaNorm σ : (S → ℝ) → ℝ) =
      fun V ↦ Real.sqrt (∑ s : S, σ s * (V s) ^ 2) :=
    funext fun V ↦ sigmaNorm_eq σ V
  rw [hfun]
  fun_prop

private lemma tauNorm_sub_tauNorm_le {S : Type*} [Fintype S] {τ : S → ℝ}
    (hτ : ∀ s, 0 < τ s) (U V : S → ℝ) :
    |tauNorm τ U - tauNorm τ V| ≤ tauNorm τ (U - V) := by
  have h1 : tauNorm τ U ≤ tauNorm τ V + tauNorm τ (U - V) := by
    have heq : U = V + (U - V) := by ext s; simp
    conv_lhs => rw [heq]
    exact tauNorm_add_le hτ V (U - V)
  have h2 : tauNorm τ V ≤ tauNorm τ U + tauNorm τ (U - V) := by
    have heq : V = U + (V - U) := by ext s; simp
    conv_lhs => rw [heq]
    calc
      tauNorm τ (U + (V - U)) ≤ tauNorm τ U + tauNorm τ (V - U) := tauNorm_add_le hτ U (V - U)
      _ = tauNorm τ U + tauNorm τ (U - V) := by rw [tauNorm_sub_comm]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma continuous_tauNorm {S : Type*} [Fintype S] {τ : S → ℝ} (hτ : ∀ s, 0 < τ s) :
    Continuous (tauNorm τ : (S → ℝ) → ℝ) := by
  rw [continuous_iff_continuousAt]
  intro U
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hev : ∀ᶠ V in 𝓝 U, ∀ s : S, |V s - U s| < (ε / 2) * τ s := by
    refine Filter.eventually_all.mpr fun s ↦ ?_
    have hcont : ContinuousAt (fun V : S → ℝ ↦ V s) U := (continuous_apply s).continuousAt
    exact (Metric.tendsto_nhds.mp hcont) ((ε / 2) * τ s) (mul_pos (half_pos hε) (hτ s))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ_pos, fun V hV ↦ ?_⟩
  have hVs := hδ hV
  have hnorm : tauNorm τ (V - U) ≤ ε / 2 := by
    refine (tauNorm_le_iff τ (V - U) (half_pos hε).le).mpr fun s ↦ ?_
    rw [Pi.sub_apply, div_le_iff₀ (hτ s)]
    exact (hVs s).le
  rw [Real.dist_eq]
  exact (tauNorm_sub_tauNorm_le hτ V U).trans_lt (hnorm.trans_lt (half_lt_self hε))

private lemma tendsto_pi_of_tendsto_tauNorm {S : Type*} [Fintype S] {τ : S → ℝ}
    (hτ : ∀ s, 0 < τ s) {u : ℕ → S → ℝ} {V : S → ℝ}
    (h : Tendsto (fun t ↦ tauNorm τ (u t - V)) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 V) := by
  rw [tendsto_pi_nhds]
  intro s
  have h0 : Tendsto (fun t ↦ tauNorm τ (u t - V) * τ s) atTop (𝓝 0) := by
    simpa [zero_mul] using h.mul_const (τ s)
  have hdiff : Tendsto (fun t ↦ u t s - V s) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun t ↦ ?_) h0
    simpa [Pi.sub_apply] using abs_apply_le_tauNorm_mul hτ (u t - V) s
  simpa [sub_add_cancel] using hdiff.add_const (V s)

/-! ### 1. Approximation Schemes (§4.2, L879–906) -/

section ApproxSchemes

/-- Value-function approximation scheme `V_Θ` (`§4.2`, L882–896), determined by a state feature
embedding `φ : S → Fin K → ℝ`, a nonempty compact parameter set `Θ ⊆ P`, and a continuous
evaluator `v : (Fin K → ℝ) × P → ℝ`, normalized to `0` at `s_∞`. -/
structure ApproxScheme (S : Type*) (s_infty : S) (P : Type*) [TopologicalSpace P] (K : ℕ) where
  /-- State feature embedding `φ(s) ∈ ℝ^K` (`L882–884`). -/
  features : S → (Fin K → ℝ)
  /-- Parameter set `Θ ⊆ P` (`L887`). -/
  paramSet : Set P
  /-- Nonemptiness of the parameter set `Θ`. -/
  paramSet_nonempty : paramSet.Nonempty
  /-- Compactness of the parameter set `Θ` (`L887`). -/
  isCompact_paramSet : IsCompact paramSet
  /-- Continuous value evaluator `v(φ(s), θ)` (`L888–890`). -/
  eval : (Fin K → ℝ) → P → ℝ
  /-- Joint continuity of `eval` on `(Fin K → ℝ) × P`. -/
  continuous_eval : Continuous (fun p : (Fin K → ℝ) × P ↦ eval p.1 p.2)

namespace ApproxScheme

variable {S : Type*} {s_infty : S} {P : Type*} [TopologicalSpace P] {K : ℕ}

/-- Approximated value function `V_θ : S → ℝ` (`L892`), with `V_θ(s_∞) = 0` and
`V_θ(s) = v(φ(s), θ)` for `s ≠ s_∞`. -/
def val [DecidableEq S] (scheme : ApproxScheme S s_infty P K) (θ : P) (s : S) : ℝ :=
  if s = s_infty then 0 else scheme.eval (scheme.features s) θ

theorem val_def [DecidableEq S] (scheme : ApproxScheme S s_infty P K) (θ : P) (s : S) :
    scheme.val θ s = if s = s_infty then 0 else scheme.eval (scheme.features s) θ :=
  rfl

@[simp, grind =]
theorem val_apply_self [DecidableEq S] (scheme : ApproxScheme S s_infty P K) (θ : P) :
    scheme.val θ s_infty = 0 := by
  simp [val]

theorem val_apply_ne [DecidableEq S] (scheme : ApproxScheme S s_infty P K) (θ : P) {s : S}
    (hs : s ≠ s_infty) : scheme.val θ s = scheme.eval (scheme.features s) θ := by
  simp [val, hs]

theorem val_mem_V0Space [DecidableEq S] (scheme : ApproxScheme S s_infty P K) (θ : P) :
    scheme.val θ ∈ V0Space S s_infty := by
  rw [mem_V0Space_iff, val_apply_self]

/-- The parametrized family `V_Θ = {V_θ | θ ∈ Θ} ⊆ V_S^0` (`L891`). -/
def valSet [DecidableEq S] (scheme : ApproxScheme S s_infty P K) : Set (S → ℝ) :=
  scheme.val '' scheme.paramSet

@[simp, grind =]
theorem mem_valSet_iff [DecidableEq S] (scheme : ApproxScheme S s_infty P K) (V : S → ℝ) :
    V ∈ scheme.valSet ↔ ∃ θ ∈ scheme.paramSet, scheme.val θ = V :=
  Iff.rfl

theorem valSet_nonempty [DecidableEq S] (scheme : ApproxScheme S s_infty P K) :
    scheme.valSet.Nonempty :=
  scheme.paramSet_nonempty.image scheme.val

theorem valSet_subset_V0Space [DecidableEq S] (scheme : ApproxScheme S s_infty P K) :
    scheme.valSet ⊆ V0Space S s_infty := by
  rintro _ ⟨θ, _, rfl⟩
  exact scheme.val_mem_V0Space θ

theorem continuous_val [DecidableEq S] (scheme : ApproxScheme S s_infty P K) :
    Continuous (fun θ : P ↦ scheme.val θ) := by
  refine continuous_pi fun s ↦ ?_
  by_cases hs : s = s_infty
  · simp only [val, hs, ↓reduceIte]
    exact continuous_const
  · simp only [val, hs, ↓reduceIte]
    exact scheme.continuous_eval.comp (continuous_const.prodMk continuous_id)

theorem isCompact_valSet [DecidableEq S] (scheme : ApproxScheme S s_infty P K) :
    IsCompact scheme.valSet :=
  scheme.isCompact_paramSet.image scheme.continuous_val

end ApproxScheme

/-- Closed `‖·‖_{τ, ∞}` ball `B_ρ^τ(V₀) = {V | ‖V - V₀‖_{τ, ∞} ≤ ρ}`. -/
def tauClosedBall {S : Type*} [Fintype S] (τ : S → ℝ) (V₀ : S → ℝ) (ρ : ℝ) : Set (S → ℝ) :=
  {V | tauNorm τ (V - V₀) ≤ ρ}

@[simp, grind =]
theorem mem_tauClosedBall_iff {S : Type*} [Fintype S] (τ : S → ℝ) (V₀ : S → ℝ) (ρ : ℝ)
    (V : S → ℝ) : V ∈ tauClosedBall τ V₀ ρ ↔ tauNorm τ (V - V₀) ≤ ρ :=
  Iff.rfl

/-- Bound radius `ρ = (R_abs √W γ^τ / (1 - γ^τ)) (1/τ_∞ - 1/τ_0)` from `prop_VStar_bound`
(`L833`, `L902`). -/
noncomputable def vStarBoundRadius {S A : Type*} [Fintype S] [Fintype A] (r : S → A → ℝ)
    {P_mdp : S → A → PMF S} {s_infty : S} {d : ℕ} (L : LayeredStructure P_mdp s_infty d)
    (τ_seq : Fin (d + 2) → ℝ) : ℝ :=
  (maxAbsReward r * Real.sqrt (layerGirth L.layer) * modulusTau τ_seq /
      (1 - modulusTau τ_seq)) *
    (1 / τ_seq (Fin.last (d + 1)) - 1 / τ_seq 0)

theorem vStarBoundRadius_def {S A : Type*} [Fintype S] [Fintype A] (r : S → A → ℝ)
    {P_mdp : S → A → PMF S} {s_infty : S} {d : ℕ} (L : LayeredStructure P_mdp s_infty d)
    (τ_seq : Fin (d + 2) → ℝ) :
    vStarBoundRadius r L τ_seq =
      (maxAbsReward r * Real.sqrt (layerGirth L.layer) * modulusTau τ_seq /
          (1 - modulusTau τ_seq)) *
        (1 / τ_seq (Fin.last (d + 1)) - 1 / τ_seq 0) :=
  rfl

/-- Sufficient expressivity of `scheme` w.r.t. `(τ, ρ)`: `B_ρ^τ(0) ∩ V_Θ ≠ ∅`. -/
def ApproxScheme.isSufficientlyExpressiveOn {S P : Type*} [Fintype S] [DecidableEq S]
    [TopologicalSpace P] {s_infty : S} {K : ℕ} (scheme : ApproxScheme S s_infty P K)
    (τ : S → ℝ) (ρ : ℝ) : Prop :=
  (tauClosedBall τ 0 ρ ∩ scheme.valSet).Nonempty

/-- **Definition `def:sufficiently_expressive` (`L900–903`)**: `B_ρ^τ(0) ∩ V_Θ ≠ ∅` for
`ρ = vStarBoundRadius r L τ_seq`. -/
def ApproxScheme.isSufficientlyExpressive {S A P : Type*} [Fintype S] [DecidableEq S]
    [Fintype A] [TopologicalSpace P] {s_infty : S} {P_mdp : S → A → PMF S} {d K : ℕ}
    (scheme : ApproxScheme S s_infty P K) (L : LayeredStructure P_mdp s_infty d)
    (τ_seq : Fin (d + 2) → ℝ) (r : S → A → ℝ) : Prop :=
  scheme.isSufficientlyExpressiveOn (tauFn L.layer τ_seq) (vStarBoundRadius r L τ_seq)

/-- Full expressivity (`L905`): `V* ∈ V_Θ`. -/
def ApproxScheme.isFullyExpressive {S P : Type*} [DecidableEq S] [TopologicalSpace P]
    {s_infty : S} {K : ℕ} (scheme : ApproxScheme S s_infty P K) (VStar : S → ℝ) : Prop :=
  VStar ∈ scheme.valSet

/-- **2ρ Approximation Bound (`L905`)**: if `scheme` is sufficiently expressive and `s₀ ≠ s_∞`,
then `∃ V ∈ V_Θ, ‖V - V*‖_{τ, ∞} ≤ 2 ρ`. -/
theorem dist_val_le_two_rho {S A P : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    [TopologicalSpace P] {s_infty s₀ : S} {P_mdp : S → A → PMF S} {r : S → A → ℝ} {d K : ℕ}
    (habs : IsAbsorbingState P_mdp r s_infty) (L : LayeredStructure P_mdp s_infty d)
    {τ_seq : Fin (d + 2) → ℝ} (hτ : IsValidWeightSeq τ_seq) (hanti : StrictAnti τ_seq)
    (hs₀ : s₀ ≠ s_infty) {scheme : ApproxScheme S s_infty P K}
    (hse : scheme.isSufficientlyExpressive L τ_seq r) :
    ∃ V ∈ scheme.valSet,
      tauNorm (tauFn L.layer τ_seq) (V - undiscOptValue habs L hτ hanti) ≤
        2 * vStarBoundRadius r L τ_seq := by
  let τ := tauFn L.layer τ_seq
  have hτ_pos : ∀ s, 0 < τ s := tauFn_pos L.layer hτ
  obtain ⟨V, hV_ball, hV_set⟩ := hse
  have hV_norm : tauNorm τ V ≤ vStarBoundRadius r L τ_seq := by
    simpa [tauClosedBall] using hV_ball
  have hVStar_norm :
      tauNorm τ (undiscOptValue habs L hτ hanti) ≤ vStarBoundRadius r L τ_seq := by
    rw [vStarBoundRadius_def]
    exact prop_VStar_bound habs L hτ hanti hs₀
  refine ⟨V, hV_set, ?_⟩
  have hsub : V - undiscOptValue habs L hτ hanti =
      V + (-1 : ℝ) • undiscOptValue habs L hτ hanti := by
    ext s; simp [sub_eq_add_neg]
  calc
    tauNorm τ (V - undiscOptValue habs L hτ hanti)
        = tauNorm τ (V + (-1 : ℝ) • undiscOptValue habs L hτ hanti) := by rw [hsub]
    _ ≤ tauNorm τ V + tauNorm τ ((-1 : ℝ) • undiscOptValue habs L hτ hanti) :=
        tauNorm_add_le hτ_pos _ _
    _ = tauNorm τ V + tauNorm τ (undiscOptValue habs L hτ hanti) := by
        rw [tauNorm_smul hτ_pos, abs_neg, abs_one, one_mul]
    _ ≤ vStarBoundRadius r L τ_seq + vStarBoundRadius r L τ_seq := add_le_add hV_norm hVStar_norm
    _ = 2 * vStarBoundRadius r L τ_seq := by ring

end ApproxSchemes

/-! ### 2. Weighted Projection, Stationarity, and PVI (§4.3, App. A.2) -/

section WeightedProjectionAndPVI

section EuclBridge

variable {S : Type*}

/-- Canonical restriction from `S → ℝ` to `EuclideanSpace ℝ {s : S // s ≠ s_infty}`. -/
noncomputable def toNonInftyEucl (s_infty : S) (V : S → ℝ) :
    EuclideanSpace ℝ {s : S // s ≠ s_infty} :=
  WithLp.toLp 2 (fun s : {s : S // s ≠ s_infty} ↦ V s.1)

@[simp, grind =]
theorem toNonInftyEucl_apply (s_infty : S) (V : S → ℝ) (s : {s : S // s ≠ s_infty}) :
    toNonInftyEucl s_infty V s = V s.1 :=
  rfl

/-- Canonical zero-extension from `EuclideanSpace ℝ {s : S // s ≠ s_infty}` back to `V_S^0`. -/
noncomputable def ofNonInftyEucl [DecidableEq S] (s_infty : S)
    (x : EuclideanSpace ℝ {s : S // s ≠ s_infty}) (s : S) : ℝ :=
  if h : s = s_infty then 0 else x ⟨s, h⟩

@[simp, grind =]
theorem ofNonInftyEucl_self [DecidableEq S] (s_infty : S)
    (x : EuclideanSpace ℝ {s : S // s ≠ s_infty}) : ofNonInftyEucl s_infty x s_infty = 0 := by
  simp [ofNonInftyEucl]

theorem ofNonInftyEucl_ne [DecidableEq S] (s_infty : S)
    (x : EuclideanSpace ℝ {s : S // s ≠ s_infty}) {s : S} (hs : s ≠ s_infty) :
    ofNonInftyEucl s_infty x s = x ⟨s, hs⟩ := by
  simp [ofNonInftyEucl, hs]

theorem ofNonInftyEucl_toNonInftyEucl [DecidableEq S] {s_infty : S} {V : S → ℝ}
    (hV : V ∈ V0Space S s_infty) : ofNonInftyEucl s_infty (toNonInftyEucl s_infty V) = V := by
  ext s
  by_cases hs : s = s_infty
  · rw [hs, ofNonInftyEucl_self, (mem_V0Space_iff s_infty V).mp hV]
  · rw [ofNonInftyEucl_ne s_infty _ hs, toNonInftyEucl_apply]

theorem toNonInftyEucl_ofNonInftyEucl [DecidableEq S] (s_infty : S)
    (x : EuclideanSpace ℝ {s : S // s ≠ s_infty}) :
    toNonInftyEucl s_infty (ofNonInftyEucl s_infty x) = x := by
  ext s
  rw [toNonInftyEucl_apply, ofNonInftyEucl_ne s_infty _ s.2]

private noncomputable def toNonInftyEuclLinear (s_infty : S) :
    (S → ℝ) →ₗ[ℝ] EuclideanSpace ℝ {s : S // s ≠ s_infty} where
  toFun := toNonInftyEucl s_infty
  map_add' U V := by ext s; simp
  map_smul' c V := by ext s; simp

private lemma continuous_toNonInftyEucl (s_infty : S) :
    Continuous (toNonInftyEucl s_infty : (S → ℝ) → EuclideanSpace ℝ {s : S // s ≠ s_infty}) := by
  have hpi : Continuous (fun V : S → ℝ ↦ fun s : {s : S // s ≠ s_infty} ↦ V s.1) :=
    continuous_pi fun s ↦ continuous_apply s.1
  exact (PiLp.continuous_toLp 2 (fun _ : {s : S // s ≠ s_infty} ↦ ℝ)).comp hpi

end EuclBridge

section Projection

variable {S : Type*} [Fintype S]

/-- Existence of a `σ`-weighted `ℓ₂` projection onto any nonempty compact set `C ⊆ S → ℝ`
(`eq:projection_min`, L920–924). -/
theorem exists_sigmaProj_mem {C : Set (S → ℝ)} (hC_ne : C.Nonempty) (hC_comp : IsCompact C)
    (σ : S → ℝ) (U : S → ℝ) :
    ∃ V_proj ∈ C, ∀ V ∈ C, sigmaNorm σ (V_proj - U) ≤ sigmaNorm σ (V - U) := by
  have hcont : ContinuousOn (fun V : S → ℝ ↦ sigmaNorm σ (V - U)) C :=
    ((continuous_sigmaNorm σ).comp (continuous_id.sub continuous_const)).continuousOn
  obtain ⟨V_proj, hV_mem, hmin⟩ := hC_comp.exists_isMinOn hC_ne hcont
  exact ⟨V_proj, hV_mem, fun V hV ↦ hmin hV⟩

/-- `σ`-weighted projection `Π^σ_C(U)` (`eq:proj`, L925–930), fixing points already in `C` and
choosing a minimizer of `V ↦ ‖V - U‖_σ` when `C` is nonempty and compact. -/
noncomputable def sigmaProj (σ : S → ℝ) (C : Set (S → ℝ)) (U : S → ℝ) : S → ℝ :=
  @ite (S → ℝ) (U ∈ C) (Classical.propDecidable _) U
    (@dite (S → ℝ) (C.Nonempty ∧ IsCompact C) (Classical.propDecidable _)
      (fun h ↦ (exists_sigmaProj_mem h.1 h.2 σ U).choose) (fun _ ↦ U))

theorem sigmaProj_def (σ : S → ℝ) (C : Set (S → ℝ)) (U : S → ℝ) :
    sigmaProj σ C U =
      @ite (S → ℝ) (U ∈ C) (Classical.propDecidable _) U
        (@dite (S → ℝ) (C.Nonempty ∧ IsCompact C) (Classical.propDecidable _)
          (fun h ↦ (exists_sigmaProj_mem h.1 h.2 σ U).choose) (fun _ ↦ U)) :=
  rfl

@[simp]
theorem sigmaProj_eq_self (σ : S → ℝ) {C : Set (S → ℝ)} {U : S → ℝ} (hU : U ∈ C) :
    sigmaProj σ C U = U := by
  classical
  simp [sigmaProj_def, hU]

theorem sigmaProj_mem {C : Set (S → ℝ)} (hC_ne : C.Nonempty) (hC_comp : IsCompact C)
    (σ : S → ℝ) (U : S → ℝ) : sigmaProj σ C U ∈ C := by
  classical
  rw [sigmaProj_def]
  by_cases hU : U ∈ C
  · simp [hU]
  · have h : C.Nonempty ∧ IsCompact C := ⟨hC_ne, hC_comp⟩
    simp only [hU, ↓reduceIte]
    rw [dite_eq_left h]
    exact (exists_sigmaProj_mem hC_ne hC_comp σ U).choose_spec.1

theorem sigmaNorm_sigmaProj_sub_le {C : Set (S → ℝ)} (hC_ne : C.Nonempty) (hC_comp : IsCompact C)
    (σ : S → ℝ) (U : S → ℝ) {V : S → ℝ} (hV : V ∈ C) :
    sigmaNorm σ (sigmaProj σ C U - U) ≤ sigmaNorm σ (V - U) := by
  classical
  rw [sigmaProj_def]
  by_cases hU : U ∈ C
  · simp only [hU, ↓reduceIte, sub_self]
    have h0 : sigmaNorm σ 0 = 0 := by rw [sigmaNorm_eq]; simp
    rw [h0]
    exact sigmaNorm_nonneg σ (V - U)
  · have h : C.Nonempty ∧ IsCompact C := ⟨hC_ne, hC_comp⟩
    simp only [hU, ↓reduceIte]
    rw [dite_eq_left h]
    exact (exists_sigmaProj_mem hC_ne hC_comp σ U).choose_spec.2 V hV

private lemma sigmaNorm_sub_sq_eq_weightedNormSq [DecidableEq S]
    {s_infty : S} {σ : S → ℝ} (hσ : ∀ s, 0 ≤ σ s) {V : S → ℝ} (hV : V ∈ V0Space S s_infty)
    (U : S → ℝ) :
    sigmaNorm σ (V - U) ^ 2 =
      σ s_infty * (U s_infty) ^ 2 +
        weightedNormSq (Matrix.diagonal fun s : {s : S // s ≠ s_infty} ↦ σ s.1)
          (toNonInftyEucl s_infty U - toNonInftyEucl s_infty V) := by
  rw [sigmaNorm_sq hσ, weightedNormSq_diagonal]
  have hsplit := Finset.add_sum_erase Finset.univ (fun s : S ↦ σ s * ((V - U) s) ^ 2)
    (Finset.mem_univ s_infty)
  rw [← hsplit]
  have hinf : σ s_infty * ((V - U) s_infty) ^ 2 = σ s_infty * (U s_infty) ^ 2 := by
    rw [Pi.sub_apply, (mem_V0Space_iff s_infty V).mp hV, zero_sub, neg_sq]
  rw [hinf]
  congr 1
  refine Finset.sum_bij (fun s hs ↦ (⟨s, (Finset.mem_erase.mp hs).1⟩ : {x : S // x ≠ s_infty}))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun b _ ↦ ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
    (fun s _ ↦ ?_)
  simp only [Pi.sub_apply, PiLp.sub_apply, toNonInftyEucl_apply]
  ring

/-- Identification of `sigmaProj` with `Optimization.weightedProj` on
`EuclideanSpace ℝ {s : S // s ≠ s_infty}` when `supp(σ) ⊇ S \ {s_∞}` and `C ⊆ V_S^0` is
nonempty, compact, and convex (`§4.3`, L931). -/
theorem toNonInftyEucl_sigmaProj_eq_weightedProj [DecidableEq S] {s_infty : S}
    {σ : S → ℝ} (hσ_nn : ∀ s, 0 ≤ σ s) (hσ_pos : ∀ s ≠ s_infty, 0 < σ s)
    {C : Set (S → ℝ)} (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    (hC_sub : C ⊆ V0Space S s_infty) (U : S → ℝ) :
    toNonInftyEucl s_infty (sigmaProj σ C U) =
      weightedProj (toNonInftyEucl s_infty '' C)
        (Matrix.diagonal fun s : {s : S // s ≠ s_infty} ↦ σ s.1)
        (toNonInftyEucl s_infty U) := by
  let ι := {s : S // s ≠ s_infty}
  let A : Matrix ι ι ℝ := Matrix.diagonal fun s : ι ↦ σ s.1
  let C' : Set (EuclideanSpace ℝ ι) := toNonInftyEucl s_infty '' C
  have hC'_ne : C'.Nonempty := hC_ne.image _
  have hC'_closed : IsClosed C' := (hC_comp.image (continuous_toNonInftyEucl s_infty)).isClosed
  have hC'_conv : Convex ℝ C' := hC_conv.linear_image (toNonInftyEuclLinear s_infty)
  have hA : A.PosDef := Matrix.PosDef.diagonal fun s ↦ hσ_pos s.1 s.2
  let w := sigmaProj σ C U
  have hw_mem : w ∈ C := sigmaProj_mem hC_ne hC_comp σ U
  have hw'_mem : toNonInftyEucl s_infty w ∈ C' := ⟨w, hw_mem, rfl⟩
  have hmin : IsMinOn (fun x ↦ weightedNormSq A (toNonInftyEucl s_infty U - x)) C'
      (toNonInftyEucl s_infty w) := by
    rintro x ⟨V, hV, rfl⟩
    have hle : sigmaNorm σ (w - U) ≤ sigmaNorm σ (V - U) :=
      sigmaNorm_sigmaProj_sub_le hC_ne hC_comp σ U hV
    have hsq : sigmaNorm σ (w - U) ^ 2 ≤ sigmaNorm σ (V - U) ^ 2 :=
      pow_le_pow_left₀ (sigmaNorm_nonneg σ _) hle 2
    rw [sigmaNorm_sub_sq_eq_weightedNormSq hσ_nn (hC_sub hw_mem) U,
      sigmaNorm_sub_sq_eq_weightedNormSq hσ_nn (hC_sub hV) U] at hsq
    exact le_of_add_le_add_left hsq
  exact eq_weightedProj_of_isMinOn hC'_ne hC'_closed hC'_conv hA hw'_mem hmin

/-- Function-space recovery of `sigmaProj` from `Optimization.weightedProj` on
`EuclideanSpace ℝ {s : S // s ≠ s_infty}`. -/
theorem sigmaProj_eq_weightedProj [DecidableEq S] {s_infty : S}
    {σ : S → ℝ} (hσ_nn : ∀ s, 0 ≤ σ s) (hσ_pos : ∀ s ≠ s_infty, 0 < σ s)
    {C : Set (S → ℝ)} (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    (hC_sub : C ⊆ V0Space S s_infty) (U : S → ℝ) :
    sigmaProj σ C U =
      ofNonInftyEucl s_infty
        (weightedProj (toNonInftyEucl s_infty '' C)
          (Matrix.diagonal fun s : {s : S // s ≠ s_infty} ↦ σ s.1)
          (toNonInftyEucl s_infty U)) := by
  have hw_V0 : sigmaProj σ C U ∈ V0Space S s_infty :=
    hC_sub (sigmaProj_mem hC_ne hC_comp σ U)
  rw [← ofNonInftyEucl_toNonInftyEucl hw_V0,
    toNonInftyEucl_sigmaProj_eq_weightedProj hσ_nn hσ_pos hC_ne hC_comp hC_conv hC_sub U]

/-- Uniqueness of the `σ`-weighted projection onto a nonempty compact convex subset
`C ⊆ V_S^0` when `supp(σ) ⊇ S \ {s_∞}` (`§4.3`, L931). -/
theorem eq_sigmaProj_of_isMinOn {s_infty : S} {σ : S → ℝ}
    (hσ_nn : ∀ s, 0 ≤ σ s) (hσ_pos : ∀ s ≠ s_infty, 0 < σ s) {C : Set (S → ℝ)}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    (hC_sub : C ⊆ V0Space S s_infty) {U V_proj : S → ℝ} (hV_mem : V_proj ∈ C)
    (hmin : IsMinOn (fun V ↦ sigmaNorm σ (V - U)) C V_proj) :
    V_proj = sigmaProj σ C U := by
  classical
  let ι := {s : S // s ≠ s_infty}
  let A : Matrix ι ι ℝ := Matrix.diagonal fun s : ι ↦ σ s.1
  let C' : Set (EuclideanSpace ℝ ι) := toNonInftyEucl s_infty '' C
  have hC'_ne : C'.Nonempty := hC_ne.image _
  have hC'_closed : IsClosed C' := (hC_comp.image (continuous_toNonInftyEucl s_infty)).isClosed
  have hC'_conv : Convex ℝ C' := hC_conv.linear_image (toNonInftyEuclLinear s_infty)
  have hA : A.PosDef := Matrix.PosDef.diagonal fun s ↦ hσ_pos s.1 s.2
  have hmin' : IsMinOn (fun x ↦ weightedNormSq A (toNonInftyEucl s_infty U - x)) C'
      (toNonInftyEucl s_infty V_proj) := by
    rintro x ⟨V, hV, rfl⟩
    have hsq : sigmaNorm σ (V_proj - U) ^ 2 ≤ sigmaNorm σ (V - U) ^ 2 :=
      pow_le_pow_left₀ (sigmaNorm_nonneg σ _) (hmin hV) 2
    rw [sigmaNorm_sub_sq_eq_weightedNormSq hσ_nn (hC_sub hV_mem) U,
      sigmaNorm_sub_sq_eq_weightedNormSq hσ_nn (hC_sub hV) U] at hsq
    exact le_of_add_le_add_left hsq
  have heq : toNonInftyEucl s_infty V_proj =
      weightedProj C' A (toNonInftyEucl s_infty U) :=
    eq_weightedProj_of_isMinOn hC'_ne hC'_closed hC'_conv hA ⟨V_proj, hV_mem, rfl⟩ hmin'
  rw [sigmaProj_eq_weightedProj hσ_nn hσ_pos hC_ne hC_comp hC_conv hC_sub U, ← heq,
    ofNonInftyEucl_toNonInftyEucl (hC_sub hV_mem)]

/-- **Lemma `lem:projection_stationarity_condition` (Appendix A.2, L1793–1813)**:
for any convex `C ⊆ S → ℝ`, `σ` with `0 ≤ σ s`, and `V_proj ∈ C`, `V_proj` minimizes
`V ↦ ‖V - V_tilde‖_σ` over `C` iff `(V_tilde - V_proj)ᵀ diag(σ) (V - V_proj) ≤ 0` for all
`V ∈ C`. -/
theorem lem_projection_stationarity_condition {σ : S → ℝ} (hσ : ∀ s, 0 ≤ σ s)
    {C : Set (S → ℝ)} (hC : Convex ℝ C) {V_tilde V_proj : S → ℝ} (hproj : V_proj ∈ C) :
    IsMinOn (fun V ↦ sigmaNorm σ (V - V_tilde)) C V_proj ↔
      ∀ V ∈ C, sigmaInner σ (V_tilde - V_proj) (V - V_proj) ≤ 0 := by
  constructor
  · intro hmin V hV
    let D : ℝ := sigmaNorm σ (V - V_proj) ^ 2
    have hD_nn : 0 ≤ D := sq_nonneg _
    have hstep : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        2 * sigmaInner σ (V_tilde - V_proj) (V - V_proj) ≤ t * D := by
      intro t ht
      let Vt : S → ℝ := (1 - t) • V_proj + t • V
      have hVt : Vt ∈ C := hC hproj hV (by linarith [ht.2]) ht.1.le (by ring)
      have hsq : sigmaNorm σ (V_proj - V_tilde) ^ 2 ≤ sigmaNorm σ (Vt - V_tilde) ^ 2 :=
        pow_le_pow_left₀ (sigmaNorm_nonneg σ _) (hmin hVt) 2
      have hVt_sub : Vt - V_tilde = t • (V - V_proj) - (V_tilde - V_proj) := by
        ext s; simp only [Vt, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hexp : sigmaNorm σ (Vt - V_tilde) ^ 2 =
          t ^ 2 * D - 2 * t * sigmaInner σ (V_tilde - V_proj) (V - V_proj) +
            sigmaNorm σ (V_proj - V_tilde) ^ 2 := by
        rw [hVt_sub, sigmaNorm_sub_sq_eq σ hσ]
        have h1 : sigmaNorm σ (t • (V - V_proj)) ^ 2 = t ^ 2 * D := by
          dsimp only [D]
          rw [sigmaNorm_sq hσ, sigmaNorm_sq hσ, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
        have h2 : sigmaInner σ (t • (V - V_proj)) (V_tilde - V_proj) =
            t * sigmaInner σ (V_tilde - V_proj) (V - V_proj) := by
          rw [sigmaInner_eq, sigmaInner_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
        have h3 : sigmaNorm σ (V_tilde - V_proj) ^ 2 = sigmaNorm σ (V_proj - V_tilde) ^ 2 := by
          rw [sigmaNorm_sq hσ, sigmaNorm_sq hσ]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp only [Pi.sub_apply]
          ring
        rw [h1, h2, h3]
        ring
      rw [hexp] at hsq
      have hmul' : t * (2 * sigmaInner σ (V_tilde - V_proj) (V - V_proj)) ≤ t * (t * D) := by
        linarith
      exact le_of_mul_le_mul_left hmul' ht.1
    by_contra hgt
    push Not at hgt
    let t0 : ℝ := min (1 / 2) (sigmaInner σ (V_tilde - V_proj) (V - V_proj) / (D + 1))
    have ht0_pos : 0 < t0 := lt_min (by norm_num) (div_pos hgt (by positivity))
    have ht0_lt1 : t0 < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hbound := hstep t0 ⟨ht0_pos, ht0_lt1⟩
    have hmul_D : t0 * D ≤ sigmaInner σ (V_tilde - V_proj) (V - V_proj) * (D / (D + 1)) := by
      calc
        t0 * D ≤ (sigmaInner σ (V_tilde - V_proj) (V - V_proj) / (D + 1)) * D :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hD_nn
        _ = sigmaInner σ (V_tilde - V_proj) (V - V_proj) * (D / (D + 1)) := by ring
    have hfrac : D / (D + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hlt_in := mul_lt_mul_of_pos_left hfrac hgt
    linarith
  · intro hinn V hV
    have hneg : sigmaInner σ (V_tilde - V_proj) (V - V_proj) ≤ 0 := hinn V hV
    have hsym : sigmaNorm σ (V - V_tilde) ^ 2 = sigmaNorm σ (V_tilde - V) ^ 2 := by
      rw [sigmaNorm_sq hσ, sigmaNorm_sq hσ]
      exact Finset.sum_congr rfl fun s _ ↦ by simp only [Pi.sub_apply]; ring
    have hsym_proj : sigmaNorm σ (V_proj - V_tilde) ^ 2 = sigmaNorm σ (V_tilde - V_proj) ^ 2 := by
      rw [sigmaNorm_sq hσ, sigmaNorm_sq hσ]
      exact Finset.sum_congr rfl fun s _ ↦ by simp only [Pi.sub_apply]; ring
    have hvec : V_tilde - V = (V_tilde - V_proj) - (V - V_proj) := by ext s; simp
    have hid : sigmaNorm σ (V - V_tilde) ^ 2 =
        sigmaNorm σ (V_tilde - V_proj) ^ 2 -
          2 * sigmaInner σ (V_tilde - V_proj) (V - V_proj) +
          sigmaNorm σ (V - V_proj) ^ 2 := by
      rw [hsym, hvec, sigmaNorm_sub_sq_eq σ hσ]
    have hsq : sigmaNorm σ (V_proj - V_tilde) ^ 2 ≤ sigmaNorm σ (V - V_tilde) ^ 2 := by
      have hnn := sq_nonneg (sigmaNorm σ (V - V_proj))
      linarith
    exact (sq_le_sq₀ (sigmaNorm_nonneg _ _) (sigmaNorm_nonneg _ _)).mp hsq

theorem sigmaInner_sub_sigmaProj_le_zero {σ : S → ℝ} (hσ : ∀ s, 0 ≤ σ s)
    {C : Set (S → ℝ)} (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    (V_tilde : S → ℝ) {V : S → ℝ} (hV : V ∈ C) :
    sigmaInner σ (V_tilde - sigmaProj σ C V_tilde) (V - sigmaProj σ C V_tilde) ≤ 0 :=
  ((lem_projection_stationarity_condition hσ hC_conv
    (sigmaProj_mem hC_ne hC_comp σ V_tilde)).mp
    (fun _ hW ↦ sigmaNorm_sigmaProj_sub_le hC_ne hC_comp σ V_tilde hW)) V hV

/-- Non-expansiveness of `Π^σ_C` in `‖·‖_σ` on nonempty compact convex sets `C ⊆ S → ℝ` (`§4.3`). -/
theorem sigmaNorm_sigmaProj_sub_sigmaProj_le {σ : S → ℝ} (hσ : ∀ s, 0 ≤ σ s)
    {C : Set (S → ℝ)} (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    (U W : S → ℝ) :
    sigmaNorm σ (sigmaProj σ C U - sigmaProj σ C W) ≤ sigmaNorm σ (U - W) := by
  let p := sigmaProj σ C U
  let q := sigmaProj σ C W
  have hp : p ∈ C := sigmaProj_mem hC_ne hC_comp σ U
  have hq : q ∈ C := sigmaProj_mem hC_ne hC_comp σ W
  have h1 : sigmaInner σ (U - p) (q - p) ≤ 0 :=
    sigmaInner_sub_sigmaProj_le_zero hσ hC_ne hC_comp hC_conv U hq
  have h2 : sigmaInner σ (W - q) (p - q) ≤ 0 :=
    sigmaInner_sub_sigmaProj_le_zero hσ hC_ne hC_comp hC_conv W hp
  have hdiff : sigmaNorm σ (p - q) ^ 2 ≤ sigmaInner σ (U - W) (p - q) := by
    rw [sigmaNorm_sq hσ, sigmaInner_eq] at *
    have hcomb : ∑ s : S, σ s * (U s - p s) * (q s - p s) +
        ∑ s : S, σ s * (W s - q s) * (p s - q s) ≤ 0 := by
      simp only [Pi.sub_apply] at h1 h2
      linarith
    have hid : ∑ s : S, σ s * (p s - q s) ^ 2 - ∑ s : S, σ s * (U s - W s) * (p s - q s) =
        ∑ s : S, σ s * (U s - p s) * (q s - p s) +
          ∑ s : S, σ s * (W s - q s) * (p s - q s) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      ring
    simp only [Pi.sub_apply]
    linarith
  rcases eq_or_lt_of_le (sigmaNorm_nonneg σ (p - q)) with h0 | hpos
  · rw [← h0]; exact sigmaNorm_nonneg σ (U - W)
  · have hcs : sigmaInner σ (U - W) (p - q) ^ 2 ≤
        sigmaNorm σ (U - W) ^ 2 * sigmaNorm σ (p - q) ^ 2 := by
      rw [sigmaInner_eq, sigmaNorm_sq hσ, sigmaNorm_sq hσ]
      have hsum : ∑ s : S, σ s * (U - W) s * (p - q) s =
          ∑ s : S, (Real.sqrt (σ s) * (U - W) s) * (Real.sqrt (σ s) * (p - q) s) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        calc
          σ s * (U - W) s * (p - q) s
              = (Real.sqrt (σ s) * Real.sqrt (σ s)) * (U - W) s * (p - q) s := by
                rw [Real.mul_self_sqrt (hσ s)]
          _ = (Real.sqrt (σ s) * (U - W) s) * (Real.sqrt (σ s) * (p - q) s) := by ring
      rw [hsum]
      have hle := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset S)
        (fun s ↦ Real.sqrt (σ s) * (U - W) s) (fun s ↦ Real.sqrt (σ s) * (p - q) s)
      have hl : ∑ s : S, (Real.sqrt (σ s) * (U - W) s) ^ 2 = ∑ s : S, σ s * (U - W) s ^ 2 :=
        Finset.sum_congr rfl fun s _ ↦ by rw [mul_pow, Real.sq_sqrt (hσ s)]
      have hr : ∑ s : S, (Real.sqrt (σ s) * (p - q) s) ^ 2 = ∑ s : S, σ s * (p - q) s ^ 2 :=
        Finset.sum_congr rfl fun s _ ↦ by rw [mul_pow, Real.sq_sqrt (hσ s)]
      rw [hl, hr] at hle
      exact hle
    have hsq_nn : 0 ≤ sigmaNorm σ (p - q) ^ 2 := sq_nonneg _
    have hsq2 : (sigmaNorm σ (p - q) ^ 2) ^ 2 ≤ sigmaInner σ (U - W) (p - q) ^ 2 :=
      pow_le_pow_left₀ hsq_nn hdiff 2
    have hmul : sigmaNorm σ (p - q) ^ 2 * sigmaNorm σ (p - q) ^ 2 ≤
        sigmaNorm σ (U - W) ^ 2 * sigmaNorm σ (p - q) ^ 2 := by
      calc
        sigmaNorm σ (p - q) ^ 2 * sigmaNorm σ (p - q) ^ 2
            = (sigmaNorm σ (p - q) ^ 2) ^ 2 := (sq _).symm
        _ ≤ sigmaInner σ (U - W) (p - q) ^ 2 := hsq2
        _ ≤ sigmaNorm σ (U - W) ^ 2 * sigmaNorm σ (p - q) ^ 2 := hcs
    have hsq_le : sigmaNorm σ (p - q) ^ 2 ≤ sigmaNorm σ (U - W) ^ 2 :=
      le_of_mul_le_mul_right hmul (sq_pos_of_pos hpos)
    exact (sq_le_sq₀ (sigmaNorm_nonneg _ _) (sigmaNorm_nonneg _ _)).mp hsq_le

/-- Continuity of `Π^σ_C` when `C ⊆ V_S^0` is nonempty, compact, and convex and
`supp(σ) ⊇ S \ {s_∞}` (`§4.3`, L931). -/
theorem continuous_sigmaProj {s_infty : S} {σ : S → ℝ} (hσ_nn : ∀ s, 0 ≤ σ s)
    (hσ_pos : ∀ s ≠ s_infty, 0 < σ s) {C : Set (S → ℝ)} (hC_ne : C.Nonempty)
    (hC_comp : IsCompact C) (hC_conv : Convex ℝ C) (hC_sub : C ⊆ V0Space S s_infty) :
    Continuous (sigmaProj σ C) := by
  rw [continuous_pi_iff]
  intro s
  by_cases hs : s = s_infty
  · have hconst : (fun U ↦ sigmaProj σ C U s) = fun _ ↦ (0 : ℝ) :=
      funext fun U ↦ by
        rw [hs]
        exact (mem_V0Space_iff s_infty _).mp (hC_sub (sigmaProj_mem hC_ne hC_comp σ U))
    rw [hconst]
    exact continuous_const
  · have hsqrt_pos : 0 < Real.sqrt (σ s) := Real.sqrt_pos.mpr (hσ_pos s hs)
    rw [continuous_iff_continuousAt]
    intro U
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hcont : ContinuousAt (fun W : S → ℝ ↦ sigmaNorm σ (W - U)) U :=
      ((continuous_sigmaNorm σ).comp (continuous_id.sub continuous_const)).continuousAt
    have hball := (Metric.continuousAt_iff.mp hcont) (ε * Real.sqrt (σ s)) (mul_pos hε hsqrt_pos)
    obtain ⟨δ, hδ_pos, hδ⟩ := hball
    refine ⟨δ, hδ_pos, fun W hW ↦ ?_⟩
    have hW' := hδ hW
    have h0' : sigmaNorm σ (U - U) = 0 := by rw [sub_self, sigmaNorm_eq]; simp
    rw [h0', Real.dist_eq, sub_zero, abs_of_nonneg (sigmaNorm_nonneg σ _)] at hW'
    have hnonexp := sigmaNorm_sigmaProj_sub_sigmaProj_le hσ_nn hC_ne hC_comp hC_conv W U
    have hcoord_sq : (Real.sqrt (σ s) * |sigmaProj σ C W s - sigmaProj σ C U s|) ^ 2 ≤
        sigmaNorm σ (sigmaProj σ C W - sigmaProj σ C U) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (hσ_nn s), sq_abs, sigmaNorm_sq hσ_nn]
      simpa only [Pi.sub_apply] using Finset.single_le_sum
        (fun u _ ↦ mul_nonneg (hσ_nn u) (sq_nonneg ((sigmaProj σ C W - sigmaProj σ C U) u)))
        (Finset.mem_univ s)
    have hcoord : Real.sqrt (σ s) * |sigmaProj σ C W s - sigmaProj σ C U s| ≤
        sigmaNorm σ (sigmaProj σ C W - sigmaProj σ C U) :=
      (sq_le_sq₀ (mul_nonneg hsqrt_pos.le (abs_nonneg _)) (sigmaNorm_nonneg _ _)).mp hcoord_sq
    have hlt : Real.sqrt (σ s) * |sigmaProj σ C W s - sigmaProj σ C U s| <
        Real.sqrt (σ s) * ε :=
      (hcoord.trans hnonexp).trans_lt (hW'.trans_eq (mul_comm ε _))
    rw [Real.dist_eq]
    exact lt_of_mul_lt_mul_left hlt hsqrt_pos.le

end Projection

section PVI

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

/-- `σ`-projected Bellman operator `Π^σ_C B` (`§4.3`, L938). -/
noncomputable def pviOp (σ : S → ℝ) (C : Set (S → ℝ)) (P : S → A → PMF S)
    (r : S → A → ℝ) : (S → ℝ) → (S → ℝ) :=
  (sigmaProj σ C) ∘ (undiscBellman P r)

theorem pviOp_apply (σ : S → ℝ) (C : Set (S → ℝ)) (P : S → A → PMF S) (r : S → A → ℝ)
    (V : S → ℝ) : pviOp σ C P r V = sigmaProj σ C (undiscBellman P r V) :=
  rfl

theorem pviOp_mem {σ : S → ℝ} {C : Set (S → ℝ)} (hC_ne : C.Nonempty) (hC_comp : IsCompact C)
    (P : S → A → PMF S) (r : S → A → ℝ) (V : S → ℝ) :
    pviOp σ C P r V ∈ C :=
  sigmaProj_mem hC_ne hC_comp σ (undiscBellman P r V)

/-- `σ`-projected value iteration sequence `V_t = (Π^σ_C B)^t V_0` (`eq:pvi`, L943). -/
noncomputable def pviIter (σ : S → ℝ) (C : Set (S → ℝ)) (P : S → A → PMF S) (r : S → A → ℝ)
    (V0 : S → ℝ) (t : ℕ) : S → ℝ :=
  (pviOp σ C P r)^[t] V0

@[simp, grind =]
theorem pviIter_zero (σ : S → ℝ) (C : Set (S → ℝ)) (P : S → A → PMF S) (r : S → A → ℝ)
    (V0 : S → ℝ) : pviIter σ C P r V0 0 = V0 :=
  rfl

@[simp, grind =]
theorem pviIter_succ (σ : S → ℝ) (C : Set (S → ℝ)) (P : S → A → PMF S) (r : S → A → ℝ)
    (V0 : S → ℝ) (t : ℕ) :
    pviIter σ C P r V0 (t + 1) = pviOp σ C P r (pviIter σ C P r V0 t) :=
  Function.iterate_succ_apply' _ t V0

/-- **Assumption 6 (`assum:contraction`, L955–958)**: `Π^σ_C B` maps `V_S^0` into itself and is a
contraction of modulus `γ < 1` w.r.t. `‖·‖_{τ, ∞}` for positive weights `τ : S → (0, ∞)`. -/
structure IsContractivePVI (σ : S → ℝ) (C : Set (S → ℝ)) (P : S → A → PMF S) (r : S → A → ℝ)
    (s_infty : S) (τ : S → ℝ) (γ : ℝ) : Prop where
  /-- Positivity of the state weights `τ s > 0`. -/
  τ_pos : ∀ s, 0 < τ s
  /-- Nonnegativity of the contraction modulus `γ`. -/
  γ_nonneg : 0 ≤ γ
  /-- Strict contraction condition `γ < 1`. -/
  γ_lt_one : γ < 1
  /-- Invariance of `V_S^0` under `Π^σ_C B`. -/
  mapsTo_V0Space : MapsTo (pviOp σ C P r) (V0Space S s_infty) (V0Space S s_infty)
  /-- Contraction bound on `V_S^0` w.r.t. `tauNorm τ`. -/
  contractive : ∀ V₁ ∈ V0Space S s_infty, ∀ V₂ ∈ V0Space S s_infty,
    tauNorm τ (pviOp σ C P r V₁ - pviOp σ C P r V₂) ≤ γ * tauNorm τ (V₁ - V₂)

theorem IsContractivePVI.of_subset_V0Space {σ : S → ℝ} {C : Set (S → ℝ)} {P : S → A → PMF S}
    {r : S → A → ℝ} {s_infty : S} {τ : S → ℝ} {γ : ℝ}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_sub : C ⊆ V0Space S s_infty)
    (hτ_pos : ∀ s, 0 < τ s) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hcontr : ∀ V₁ ∈ V0Space S s_infty, ∀ V₂ ∈ V0Space S s_infty,
      tauNorm τ (pviOp σ C P r V₁ - pviOp σ C P r V₂) ≤ γ * tauNorm τ (V₁ - V₂)) :
    IsContractivePVI σ C P r s_infty τ γ where
  τ_pos := hτ_pos
  γ_nonneg := hγ0
  γ_lt_one := hγ1
  mapsTo_V0Space := fun V _ ↦ hC_sub (pviOp_mem hC_ne hC_comp P r V)
  contractive := hcontr

theorem pviOpWeighted_norm_contractive {σ : S → ℝ} {C : Set (S → ℝ)} {P : S → A → PMF S}
    {r : S → A → ℝ} {s_infty : S} {τ : S → ℝ} {γ : ℝ}
    (hcontr : IsContractivePVI σ C P r s_infty τ γ) :
    let _ : IsPosWeight τ := ⟨hcontr.τ_pos⟩
    let F : WeightedSupFun S τ → WeightedSupFun S τ :=
      fun V ↦ toWeightedSupFun hcontr.τ_pos (pviOp σ C P r V)
    ∀ V₁ ∈ V0WeightedSet S s_infty τ, ∀ V₂ ∈ V0WeightedSet S s_infty τ,
      ‖F V₁ - F V₂‖ ≤ γ * ‖V₁ - V₂‖ := by
  intro _ F V₁ hV₁ V₂ hV₂
  have h1 : F V₁ - F V₂ = toWeightedSupFun hcontr.τ_pos (pviOp σ C P r V₁ - pviOp σ C P r V₂) := by
    ext s; rfl
  have h2 : V₁ - V₂ = toWeightedSupFun hcontr.τ_pos ((V₁ : S → ℝ) - (V₂ : S → ℝ)) := by
    ext s; rfl
  rw [h1, h2, norm_toWeightedSupFun, norm_toWeightedSupFun]
  exact hcontr.contractive V₁ hV₁ V₂ hV₂

theorem pviOpWeighted_dist_contractive {σ : S → ℝ} {C : Set (S → ℝ)} {P : S → A → PMF S}
    {r : S → A → ℝ} {s_infty : S} {τ : S → ℝ} {γ : ℝ}
    (hcontr : IsContractivePVI σ C P r s_infty τ γ) :
    let _ : IsPosWeight τ := ⟨hcontr.τ_pos⟩
    let F : WeightedSupFun S τ → WeightedSupFun S τ :=
      fun V ↦ toWeightedSupFun hcontr.τ_pos (pviOp σ C P r V)
    ∀ V₁ ∈ V0WeightedSet S s_infty τ, ∀ V₂ ∈ V0WeightedSet S s_infty τ,
      dist (F V₁) (F V₂) ≤ γ * dist V₁ V₂ :=
  let _ : IsPosWeight τ := ⟨hcontr.τ_pos⟩
  dist_le_of_norm_sub_le (pviOpWeighted_norm_contractive hcontr)

/-- Unique fixed point `Ṽ* ∈ V_S^0` of `Π^σ_C B` under Assumption 6 (`eq:pvi_limit`, L951). -/
noncomputable def pviLimit {σ : S → ℝ} {C : Set (S → ℝ)} {P : S → A → PMF S}
    {r : S → A → ℝ} {s_infty : S} {τ : S → ℝ} {γ : ℝ}
    (hcontr : IsContractivePVI σ C P r s_infty τ γ) : S → ℝ :=
  let _ : IsPosWeight τ := ⟨hcontr.τ_pos⟩
  (closedContractingFixedPoint (Z := WeightedSupFun S τ)
    (S := V0WeightedSet S s_infty τ)
    (F := fun V ↦ toWeightedSupFun hcontr.τ_pos (pviOp σ C P r V))
    ⟨0, zero_mem_V0WeightedSet s_infty τ⟩
    (isClosed_V0WeightedSet s_infty τ)
    (fun _ hV ↦ hcontr.mapsTo_V0Space hV)
    hcontr.γ_nonneg
    hcontr.γ_lt_one
    (pviOpWeighted_dist_contractive hcontr) : WeightedSupFun S τ)

private lemma pviLimit_props {σ : S → ℝ} {C : Set (S → ℝ)} {P : S → A → PMF S}
    {r : S → A → ℝ} {s_infty : S} {τ : S → ℝ} {γ : ℝ}
    (hcontr : IsContractivePVI σ C P r s_infty τ γ) :
    pviLimit hcontr ∈ V0Space S s_infty ∧
      pviOp σ C P r (pviLimit hcontr) = pviLimit hcontr ∧
      (∀ V ∈ V0Space S s_infty, pviOp σ C P r V = V → V = pviLimit hcontr) ∧
      (∀ V0 ∈ V0Space S s_infty, ∀ t : ℕ,
        tauNorm τ (pviIter σ C P r V0 t - pviLimit hcontr) ≤
          γ ^ t * tauNorm τ (V0 - pviLimit hcontr)) := by
  let _ : IsPosWeight τ := ⟨hcontr.τ_pos⟩
  let S0 := V0WeightedSet S s_infty τ
  let F : WeightedSupFun S τ → WeightedSupFun S τ :=
    fun V ↦ toWeightedSupFun hcontr.τ_pos (pviOp σ C P r V)
  have hmaps : MapsTo F S0 S0 := fun _ hV ↦ hcontr.mapsTo_V0Space hV
  have hF_contr := pviOpWeighted_dist_contractive hcontr
  let zStar := closedContractingFixedPoint (Z := WeightedSupFun S τ)
    (S := S0) (F := F) ⟨0, zero_mem_V0WeightedSet s_infty τ⟩
    (isClosed_V0WeightedSet s_infty τ) hmaps hcontr.γ_nonneg hcontr.γ_lt_one hF_contr
  have hz_eq : (zStar : S → ℝ) = pviLimit hcontr := rfl
  have hmem : zStar ∈ S0 := closedContractingFixedPoint_mem _ _ hmaps _ _ hF_contr
  have hfix : F zStar = zStar := closedContractingFixedPoint_isFixedPt _ _ hmaps _ _ hF_contr
  refine ⟨hz_eq ▸ hmem, ?_, ?_, ?_⟩
  · ext s
    exact congrArg (fun f : WeightedSupFun S τ ↦ f s) hfix
  · intro V hV hPV
    let Vw := toWeightedSupFun hcontr.τ_pos V
    have hVw_fix : F Vw = Vw := by ext s; exact congrFun hPV s
    exact funext fun s ↦ congrArg (fun f : WeightedSupFun S τ ↦ f s)
      (closedContractingFixedPoint_unique _ _ hmaps _ _ hF_contr hV hVw_fix)
  · intro V0 hV0 t
    let V0w := toWeightedSupFun hcontr.τ_pos V0
    have hV0w : V0w ∈ S0 := hV0
    have hiter : ∀ k : ℕ, (F^[k] V0w : S → ℝ) = pviIter σ C P r V0 k := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', pviIter_succ]
        ext s
        change pviOp σ C P r (F^[k] V0w) s = _
        rw [ih]
    have hdist := dist_iterate_closedContractingFixedPoint_le
      ⟨0, zero_mem_V0WeightedSet s_infty τ⟩
      (isClosed_V0WeightedSet s_infty τ) hmaps hcontr.γ_nonneg hcontr.γ_lt_one hF_contr hV0w t
    rw [dist_eq_norm, dist_eq_norm] at hdist
    have hsub1 : F^[t] V0w - zStar =
        toWeightedSupFun hcontr.τ_pos (pviIter σ C P r V0 t - pviLimit hcontr) := by
      ext s
      simp only [WeightedSupFun.coe_sub, toWeightedSupFun_apply, Pi.sub_apply]
      rw [← hiter t, ← hz_eq]
    have hsub2 : V0w - zStar = toWeightedSupFun hcontr.τ_pos (V0 - pviLimit hcontr) := by
      ext s; rfl
    change ‖F^[t] V0w - zStar‖ ≤ γ ^ t * ‖V0w - zStar‖ at hdist
    rw [hsub1, hsub2, norm_toWeightedSupFun, norm_toWeightedSupFun] at hdist
    exact hdist

theorem pviLimit_mem_V0Space {σ : S → ℝ} {C : Set (S → ℝ)} {P : S → A → PMF S}
    {r : S → A → ℝ} {s_infty : S} {τ : S → ℝ} {γ : ℝ}
    (hcontr : IsContractivePVI σ C P r s_infty τ γ) :
    pviLimit hcontr ∈ V0Space S s_infty :=
  (pviLimit_props hcontr).1

theorem pviOp_pviLimit {σ : S → ℝ} {C : Set (S → ℝ)} {P : S → A → PMF S}
    {r : S → A → ℝ} {s_infty : S} {τ : S → ℝ} {γ : ℝ}
    (hcontr : IsContractivePVI σ C P r s_infty τ γ) :
    pviOp σ C P r (pviLimit hcontr) = pviLimit hcontr :=
  (pviLimit_props hcontr).2.1

theorem pviLimit_mem {σ : S → ℝ} {C : Set (S → ℝ)} (hC_ne : C.Nonempty) (hC_comp : IsCompact C)
    {P : S → A → PMF S} {r : S → A → ℝ} {s_infty : S} {τ : S → ℝ} {γ : ℝ}
    (hcontr : IsContractivePVI σ C P r s_infty τ γ) :
    pviLimit hcontr ∈ C := by
  rw [← pviOp_pviLimit hcontr]
  exact pviOp_mem hC_ne hC_comp P r (pviLimit hcontr)

theorem pviLimit_unique {σ : S → ℝ} {C : Set (S → ℝ)} {P : S → A → PMF S}
    {r : S → A → ℝ} {s_infty : S} {τ : S → ℝ} {γ : ℝ}
    (hcontr : IsContractivePVI σ C P r s_infty τ γ) {V : S → ℝ} (hV : V ∈ V0Space S s_infty)
    (hfix : pviOp σ C P r V = V) : V = pviLimit hcontr :=
  (pviLimit_props hcontr).2.2.1 V hV hfix

theorem tauNorm_pviIter_sub_pviLimit_le {σ : S → ℝ} {C : Set (S → ℝ)} {P : S → A → PMF S}
    {r : S → A → ℝ} {s_infty : S} {τ : S → ℝ} {γ : ℝ}
    (hcontr : IsContractivePVI σ C P r s_infty τ γ) {V0 : S → ℝ} (hV0 : V0 ∈ V0Space S s_infty)
    (t : ℕ) :
    tauNorm τ (pviIter σ C P r V0 t - pviLimit hcontr) ≤
      γ ^ t * tauNorm τ (V0 - pviLimit hcontr) :=
  (pviLimit_props hcontr).2.2.2 V0 hV0 t

theorem tendsto_tauNorm_pviIter {σ : S → ℝ} {C : Set (S → ℝ)} {P : S → A → PMF S}
    {r : S → A → ℝ} {s_infty : S} {τ : S → ℝ} {γ : ℝ}
    (hcontr : IsContractivePVI σ C P r s_infty τ γ) {V0 : S → ℝ} (hV0 : V0 ∈ V0Space S s_infty) :
    Tendsto (fun t ↦ tauNorm τ (pviIter σ C P r V0 t - pviLimit hcontr)) atTop (𝓝 0) := by
  have hpow : Tendsto (fun t : ℕ ↦ γ ^ t * tauNorm τ (V0 - pviLimit hcontr)) atTop (𝓝 0) := by
    simpa [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hcontr.γ_nonneg hcontr.γ_lt_one).mul_const _
  exact squeeze_zero (fun t ↦ tauNorm_nonneg hcontr.τ_pos _)
    (tauNorm_pviIter_sub_pviLimit_le hcontr hV0) hpow

theorem tendsto_pviIter {σ : S → ℝ} {C : Set (S → ℝ)} {P : S → A → PMF S}
    {r : S → A → ℝ} {s_infty : S} {τ : S → ℝ} {γ : ℝ}
    (hcontr : IsContractivePVI σ C P r s_infty τ γ) {V0 : S → ℝ} (hV0 : V0 ∈ V0Space S s_infty) :
    Tendsto (fun t ↦ pviIter σ C P r V0 t) atTop (𝓝 (pviLimit hcontr)) :=
  tendsto_pi_of_tendsto_tauNorm hcontr.τ_pos (tendsto_tauNorm_pviIter hcontr hV0)

/-- **Proposition `prop:pvi` (`L962–970`, Appendix A.2 `L1815–1836`)**:
Under Assumption 6 (`IsContractivePVI`), `σ`-PVI converges from any `V0 ∈ V_S^0` to the unique
fixed point `Ṽ* ∈ C` of `Π^σ_C B`, with
`‖Ṽ* - Π^σ_C V*‖_{τ, ∞} ≤ (γ/(1-γ)) ‖V* - Π^σ_C V*‖_{τ, ∞}` and `V* ∈ C ↔ Ṽ* = V*`. -/
theorem prop_pvi_of_fixedPt {σ : S → ℝ} {C : Set (S → ℝ)} (hC_ne : C.Nonempty)
    (hC_comp : IsCompact C) {P : S → A → PMF S} {r : S → A → ℝ} {s_infty : S} {τ : S → ℝ} {γ : ℝ}
    (hcontr : IsContractivePVI σ C P r s_infty τ γ) {VStar : S → ℝ}
    (hVStar_mem : VStar ∈ V0Space S s_infty) (hBVStar : undiscBellman P r VStar = VStar) :
    pviLimit hcontr ∈ C ∧
      pviOp σ C P r (pviLimit hcontr) = pviLimit hcontr ∧
      (∀ V0 ∈ V0Space S s_infty,
        Tendsto (fun t ↦ pviIter σ C P r V0 t) atTop (𝓝 (pviLimit hcontr))) ∧
      tauNorm τ (pviLimit hcontr - sigmaProj σ C VStar) ≤
        (γ / (1 - γ)) * tauNorm τ (VStar - sigmaProj σ C VStar) ∧
      (VStar ∈ C ↔ pviLimit hcontr = VStar) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hcontr.γ_lt_one
  have hbound : tauNorm τ (pviLimit hcontr - sigmaProj σ C VStar) ≤
      (γ / (1 - γ)) * tauNorm τ (VStar - sigmaProj σ C VStar) := by
    have hstep : tauNorm τ (pviLimit hcontr - sigmaProj σ C VStar) ≤
        γ * tauNorm τ (pviLimit hcontr - VStar) := by
      calc
        tauNorm τ (pviLimit hcontr - sigmaProj σ C VStar)
            = tauNorm τ (pviOp σ C P r (pviLimit hcontr) - pviOp σ C P r VStar) := by
              rw [pviOp_pviLimit hcontr, pviOp_apply, hBVStar]
        _ ≤ γ * tauNorm τ (pviLimit hcontr - VStar) :=
            hcontr.contractive (pviLimit hcontr) (pviLimit_mem_V0Space hcontr) VStar hVStar_mem
    have htri : tauNorm τ (pviLimit hcontr - VStar) ≤
        tauNorm τ (pviLimit hcontr - sigmaProj σ C VStar) +
          tauNorm τ (VStar - sigmaProj σ C VStar) := by
      have heq : pviLimit hcontr - VStar =
          (pviLimit hcontr - sigmaProj σ C VStar) + (sigmaProj σ C VStar - VStar) := by
        ext s; simp
      calc
        tauNorm τ (pviLimit hcontr - VStar)
            = tauNorm τ ((pviLimit hcontr - sigmaProj σ C VStar) +
                (sigmaProj σ C VStar - VStar)) := by rw [heq]
        _ ≤ tauNorm τ (pviLimit hcontr - sigmaProj σ C VStar) +
              tauNorm τ (sigmaProj σ C VStar - VStar) := tauNorm_add_le hcontr.τ_pos _ _
        _ = tauNorm τ (pviLimit hcontr - sigmaProj σ C VStar) +
              tauNorm τ (VStar - sigmaProj σ C VStar) := by
            rw [tauNorm_sub_comm τ (sigmaProj σ C VStar) VStar]
    have hmul : (1 - γ) * tauNorm τ (pviLimit hcontr - sigmaProj σ C VStar) ≤
        γ * tauNorm τ (VStar - sigmaProj σ C VStar) := by
      have hγ0 : 0 ≤ γ := hcontr.γ_nonneg
      nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀' h1γ]
    exact hmul
  refine ⟨pviLimit_mem hC_ne hC_comp hcontr, pviOp_pviLimit hcontr,
    fun V0 hV0 ↦ tendsto_pviIter hcontr hV0, hbound, ?_⟩
  constructor
  · intro hVStarC
    have hproj : sigmaProj σ C VStar = VStar := sigmaProj_eq_self σ hVStarC
    have h0 : tauNorm τ (pviLimit hcontr - VStar) ≤ 0 := by
      have hb := hbound
      rw [hproj, sub_self, (tauNorm_eq_zero_iff hcontr.τ_pos 0).mpr rfl, mul_zero] at hb
      exact hb
    have hle0 := le_antisymm h0 (tauNorm_nonneg hcontr.τ_pos _)
    exact sub_eq_zero.mp ((tauNorm_eq_zero_iff hcontr.τ_pos _).mp hle0)
  · intro heq
    rw [← heq]
    exact pviLimit_mem hC_ne hC_comp hcontr

/-- Canonical specialization of `prop:pvi` to the optimal value function `V*` (`undiscOptValue`)
from `UndiscountedMDP`. -/
theorem prop_pvi {σ : S → ℝ} {C : Set (S → ℝ)} (hC_ne : C.Nonempty) (hC_comp : IsCompact C)
    {P : S → A → PMF S} {r : S → A → ℝ} {s_infty : S} {d : ℕ}
    (habs : IsAbsorbingState P r s_infty) (L : LayeredStructure P s_infty d)
    {τ_seq : Fin (d + 2) → ℝ} (hτ_seq : IsValidWeightSeq τ_seq) (hanti : StrictAnti τ_seq)
    {τ : S → ℝ} {γ : ℝ} (hcontr : IsContractivePVI σ C P r s_infty τ γ) :
    pviLimit hcontr ∈ C ∧
      pviOp σ C P r (pviLimit hcontr) = pviLimit hcontr ∧
      (∀ V0 ∈ V0Space S s_infty,
        Tendsto (fun t ↦ pviIter σ C P r V0 t) atTop (𝓝 (pviLimit hcontr))) ∧
      tauNorm τ (pviLimit hcontr - sigmaProj σ C (undiscOptValue habs L hτ_seq hanti)) ≤
        (γ / (1 - γ)) *
          tauNorm τ (undiscOptValue habs L hτ_seq hanti -
            sigmaProj σ C (undiscOptValue habs L hτ_seq hanti)) ∧
      (undiscOptValue habs L hτ_seq hanti ∈ C ↔
        pviLimit hcontr = undiscOptValue habs L hτ_seq hanti) :=
  prop_pvi_of_fixedPt hC_ne hC_comp hcontr (undiscOptValue_mem_V0Space habs L hτ_seq hanti)
    (undiscBellman_undiscOptValue habs L hτ_seq hanti)

/-- **Remark `rem:weaker_assumption_6` (`L979–986`)**: if `(Π^σ_C B)^t V₀ → Ṽ*` and the
iterates satisfy `‖V_{t+1} - Π^σ_C V*‖_{τ, ∞} ≤ γ ‖V_t - V*‖_{τ, ∞}` with `0 ≤ γ < 1`, then
`‖Ṽ* - Π^σ_C V*‖_{τ, ∞} ≤ (γ/(1-γ)) ‖V* - Π^σ_C V*‖_{τ, ∞}` without global contractivity. -/
theorem rem_weaker_assumption_6 {σ : S → ℝ} {C : Set (S → ℝ)} {P : S → A → PMF S}
    {r : S → A → ℝ} {τ : S → ℝ} (hτ_pos : ∀ s, 0 < τ s) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {V0 V_lim VStar : S → ℝ}
    (hlim : Tendsto (fun t ↦ pviIter σ C P r V0 t) atTop (𝓝 V_lim))
    (hstep : ∀ t : ℕ,
      tauNorm τ (pviIter σ C P r V0 (t + 1) - sigmaProj σ C VStar) ≤
        γ * tauNorm τ (pviIter σ C P r V0 t - VStar)) :
    tauNorm τ (V_lim - sigmaProj σ C VStar) ≤
      (γ / (1 - γ)) * tauNorm τ (VStar - sigmaProj σ C VStar) := by
  have hlhs : Tendsto (fun t ↦ tauNorm τ (pviIter σ C P r V0 (t + 1) - sigmaProj σ C VStar))
      atTop (𝓝 (tauNorm τ (V_lim - sigmaProj σ C VStar))) := by
    have hcont : Continuous (fun W : S → ℝ ↦ tauNorm τ (W - sigmaProj σ C VStar)) :=
      (continuous_tauNorm hτ_pos).comp (continuous_id.sub continuous_const)
    exact (hcont.tendsto V_lim).comp (hlim.comp (tendsto_add_atTop_nat 1))
  have hrhs : Tendsto (fun t ↦ γ * tauNorm τ (pviIter σ C P r V0 t - VStar))
      atTop (𝓝 (γ * tauNorm τ (V_lim - VStar))) := by
    have hcont : Continuous (fun W : S → ℝ ↦ γ * tauNorm τ (W - VStar)) :=
      continuous_const.mul ((continuous_tauNorm hτ_pos).comp (continuous_id.sub continuous_const))
    exact (hcont.tendsto V_lim).comp hlim
  have hlim_ineq : tauNorm τ (V_lim - sigmaProj σ C VStar) ≤ γ * tauNorm τ (V_lim - VStar) :=
    le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hstep)
  have htri : tauNorm τ (V_lim - VStar) ≤
      tauNorm τ (V_lim - sigmaProj σ C VStar) + tauNorm τ (VStar - sigmaProj σ C VStar) := by
    have heq : V_lim - VStar =
        (V_lim - sigmaProj σ C VStar) + (sigmaProj σ C VStar - VStar) := by
      ext s; simp
    calc
      tauNorm τ (V_lim - VStar)
          = tauNorm τ ((V_lim - sigmaProj σ C VStar) + (sigmaProj σ C VStar - VStar)) := by
            rw [heq]
      _ ≤ tauNorm τ (V_lim - sigmaProj σ C VStar) + tauNorm τ (sigmaProj σ C VStar - VStar) :=
          tauNorm_add_le hτ_pos _ _
      _ = tauNorm τ (V_lim - sigmaProj σ C VStar) + tauNorm τ (VStar - sigmaProj σ C VStar) := by
          rw [tauNorm_sub_comm τ (sigmaProj σ C VStar) VStar]
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hmul : (1 - γ) * tauNorm τ (V_lim - sigmaProj σ C VStar) ≤
      γ * tauNorm τ (VStar - sigmaProj σ C VStar) := by nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀' h1γ]
  exact hmul

end PVI

end WeightedProjectionAndPVI

/-! ### 3. Estimation Convergence (§4.5, App. A.2 L1879–1917) -/

section EstimationConvergence

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

/-- **Proposition `prop:estimation_convergence` (`L1104–1108`, App. A.2 `L1879–1917`)**:
under Assumption 6, if the revolving estimation errors `ε_t := ‖Ṽ_{t+1} - Π^σ_C B Ṽ_t‖_{τ, ∞}`
converge to `0` for an inexact sequence `Ṽ_t ∈ V_S^0`, then `‖Ṽ_t - Ṽ*‖_{τ, ∞} → 0` and
`Ṽ_t → Ṽ*`. Proved directly via `ProbabilityTheory.tendsto_norm_sub_fixedPoint_of_inexactVI`. -/
theorem prop_estimation_convergence {σ : S → ℝ} {C : Set (S → ℝ)} {P : S → A → PMF S}
    {r : S → A → ℝ} {s_infty : S} {τ : S → ℝ} {γ : ℝ}
    (hcontr : IsContractivePVI σ C P r s_infty τ γ) {Vtilde : ℕ → S → ℝ}
    (hVtilde : ∀ t, Vtilde t ∈ V0Space S s_infty)
    (hε : Tendsto (fun t ↦ tauNorm τ (Vtilde (t + 1) - pviOp σ C P r (Vtilde t))) atTop (𝓝 0)) :
    Tendsto (fun t ↦ tauNorm τ (Vtilde t - pviLimit hcontr)) atTop (𝓝 0) ∧
      Tendsto Vtilde atTop (𝓝 (pviLimit hcontr)) := by
  have instPos : IsPosWeight τ := ⟨hcontr.τ_pos⟩
  let S0 := V0WeightedSet S s_infty τ
  let F : WeightedSupFun S τ → WeightedSupFun S τ :=
    fun V ↦ toWeightedSupFun hcontr.τ_pos (pviOp σ C P r V)
  let Jstar := toWeightedSupFun hcontr.τ_pos (pviLimit hcontr)
  let J : ℕ → WeightedSupFun S τ := fun t ↦ toWeightedSupFun hcontr.τ_pos (Vtilde t)
  let ε : ℕ → ℝ := fun t ↦ tauNorm τ (Vtilde (t + 1) - pviOp σ C P r (Vtilde t))
  have hJstar_mem : Jstar ∈ S0 := pviLimit_mem_V0Space hcontr
  have hJstar_fix : F Jstar = Jstar := by
    ext s; exact congrFun (pviOp_pviLimit hcontr) s
  have hstep : ∀ t, ‖J (t + 1) - F (J t)‖ ≤ ε t := fun t ↦ by
    have h1 : J (t + 1) - F (J t) =
        toWeightedSupFun hcontr.τ_pos (Vtilde (t + 1) - pviOp σ C P r (Vtilde t)) := by
      ext s; rfl
    rw [h1, norm_toWeightedSupFun]
  have htend := ProbabilityTheory.tendsto_norm_sub_fixedPoint_of_inexactVI hcontr.γ_nonneg
    hcontr.γ_lt_one (pviOpWeighted_norm_contractive hcontr) hJstar_mem hJstar_fix hVtilde hstep hε
  have htend_tau : Tendsto (fun t ↦ tauNorm τ (Vtilde t - pviLimit hcontr)) atTop (𝓝 0) := by
    refine htend.congr fun t ↦ ?_
    have h1 : J t - Jstar = toWeightedSupFun hcontr.τ_pos (Vtilde t - pviLimit hcontr) := by
      ext s; rfl
    rw [h1, norm_toWeightedSupFun]
  exact ⟨htend_tau, tendsto_pi_of_tendsto_tauNorm hcontr.τ_pos htend_tau⟩

/-- Finite-step convolution error bound for inexact PVI starting at step `t' ≤ T`
(`App. A.2`, L1905). -/
theorem norm_sub_pviLimit_le_of_inexact_sum {σ : S → ℝ} {C : Set (S → ℝ)} {P : S → A → PMF S}
    {r : S → A → ℝ} {s_infty : S} {τ : S → ℝ} {γ : ℝ}
    (hcontr : IsContractivePVI σ C P r s_infty τ γ) {Vtilde : ℕ → S → ℝ}
    (hVtilde : ∀ t, Vtilde t ∈ V0Space S s_infty) {t' T : ℕ} (ht'T : t' ≤ T) :
    tauNorm τ (Vtilde T - pviLimit hcontr) ≤
      γ ^ (T - t') * tauNorm τ (Vtilde t' - pviLimit hcontr) +
        ∑ j ∈ Finset.range (T - t'),
          γ ^ (T - t' - 1 - j) *
            tauNorm τ (Vtilde (t' + j + 1) - pviOp σ C P r (Vtilde (t' + j))) := by
  have instPos : IsPosWeight τ := ⟨hcontr.τ_pos⟩
  let S0 := V0WeightedSet S s_infty τ
  let F : WeightedSupFun S τ → WeightedSupFun S τ :=
    fun V ↦ toWeightedSupFun hcontr.τ_pos (pviOp σ C P r V)
  let Jstar := toWeightedSupFun hcontr.τ_pos (pviLimit hcontr)
  let J : ℕ → WeightedSupFun S τ := fun k ↦ toWeightedSupFun hcontr.τ_pos (Vtilde (t' + k))
  let ε : ℕ → ℝ := fun k ↦
    tauNorm τ (Vtilde (t' + k + 1) - pviOp σ C P r (Vtilde (t' + k)))
  have hJstar_mem : Jstar ∈ S0 := pviLimit_mem_V0Space hcontr
  have hJstar_fix : F Jstar = Jstar := by
    ext s; exact congrFun (pviOp_pviLimit hcontr) s
  have hJ_mem : ∀ k, J k ∈ S0 := fun k ↦ hVtilde (t' + k)
  have hstep : ∀ k, ‖J (k + 1) - F (J k)‖ ≤ ε k := fun k ↦ by
    have h1 : J (k + 1) - F (J k) =
        toWeightedSupFun hcontr.τ_pos
          (Vtilde (t' + k + 1) - pviOp σ C P r (Vtilde (t' + k))) := by
      ext s; simp only [WeightedSupFun.coe_sub, toWeightedSupFun_apply, Pi.sub_apply, J, F]
      rw [Nat.add_assoc]
      rfl
    rw [h1, norm_toWeightedSupFun]
  have hbound := ProbabilityTheory.norm_sub_fixedPoint_le_of_inexactVI hcontr.γ_nonneg
    (pviOpWeighted_norm_contractive hcontr) hJstar_mem hJstar_fix hJ_mem hstep (T - t')
  have hLHS : ‖J (T - t') - Jstar‖ = tauNorm τ (Vtilde T - pviLimit hcontr) := by
    have h1 : J (T - t') - Jstar = toWeightedSupFun hcontr.τ_pos (Vtilde T - pviLimit hcontr) := by
      ext s
      simp only [WeightedSupFun.coe_sub, toWeightedSupFun_apply, Pi.sub_apply, J, Jstar]
      rw [Nat.add_sub_cancel' ht'T]
    rw [h1, norm_toWeightedSupFun]
  have h0 : ‖J 0 - Jstar‖ = tauNorm τ (Vtilde t' - pviLimit hcontr) := by
    have h1 : J 0 - Jstar = toWeightedSupFun hcontr.τ_pos (Vtilde t' - pviLimit hcontr) := by
      ext s; simp [J, Jstar]
    rw [h1, norm_toWeightedSupFun]
  rw [hLHS, h0] at hbound
  exact hbound

/-- Finite-step bound for inexact PVI with uniform tail error bound `δ ≥ 0` on steps `t ≥ t'`. -/
theorem norm_sub_pviLimit_le_of_inexact_bound {σ : S → ℝ} {C : Set (S → ℝ)} {P : S → A → PMF S}
    {r : S → A → ℝ} {s_infty : S} {τ : S → ℝ} {γ : ℝ}
    (hcontr : IsContractivePVI σ C P r s_infty τ γ) {Vtilde : ℕ → S → ℝ}
    (hVtilde : ∀ t, Vtilde t ∈ V0Space S s_infty) {t' T : ℕ} (ht'T : t' ≤ T) {ρ' δ : ℝ}
    (hρ' : tauNorm τ (Vtilde t' - pviLimit hcontr) ≤ ρ')
    (hδ0 : 0 ≤ δ)
    (hδ : ∀ t ≥ t', tauNorm τ (Vtilde (t + 1) - pviOp σ C P r (Vtilde t)) ≤ δ) :
    tauNorm τ (Vtilde T - pviLimit hcontr) ≤ γ ^ (T - t') * ρ' + δ / (1 - γ) := by
  have hsum := norm_sub_pviLimit_le_of_inexact_sum hcontr hVtilde ht'T
  have h1γ : 0 < 1 - γ := sub_pos.mpr hcontr.γ_lt_one
  have hgeom : ∑ j ∈ Finset.range (T - t'), γ ^ (T - t' - 1 - j) *
      tauNorm τ (Vtilde (t' + j + 1) - pviOp σ C P r (Vtilde (t' + j))) ≤ δ / (1 - γ) := by
    calc
      ∑ j ∈ Finset.range (T - t'), γ ^ (T - t' - 1 - j) *
          tauNorm τ (Vtilde (t' + j + 1) - pviOp σ C P r (Vtilde (t' + j)))
        ≤ ∑ j ∈ Finset.range (T - t'), γ ^ (T - t' - 1 - j) * δ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hδ (t' + j) (Nat.le_add_right t' j))
            (pow_nonneg hcontr.γ_nonneg _)
      _ = δ * ∑ j ∈ Finset.range (T - t'), γ ^ (T - t' - 1 - j) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = δ * ∑ i ∈ Finset.range (T - t'), γ ^ i := by
          congr 1
          exact Finset.sum_range_reflect (fun i ↦ γ ^ i) (T - t')
      _ ≤ δ * (1 - γ)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ hδ0
          rw [geom_sum_eq hcontr.γ_lt_one.ne]
          have hnum : 1 - γ ^ (T - t') ≤ 1 := by linarith [pow_nonneg hcontr.γ_nonneg (T - t')]
          rw [show (γ ^ (T - t') - 1) / (γ - 1) = (1 - γ ^ (T - t')) / (1 - γ) by
            rw [← neg_div_neg_eq, neg_sub, neg_sub], div_eq_mul_inv]
          exact (mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr h1γ.le)).trans_eq (one_mul _)
      _ = δ / (1 - γ) := by rw [div_eq_mul_inv]
  have hinit : γ ^ (T - t') * tauNorm τ (Vtilde t' - pviLimit hcontr) ≤ γ ^ (T - t') * ρ' :=
    mul_le_mul_of_nonneg_left hρ' (pow_nonneg hcontr.γ_nonneg _)
  linarith

/-- Finite-step bound for inexact PVI with supremum tail error (`L1905–1911`, `L2095–2096`):
`‖Ṽ_T - Ṽ*‖_{τ, ∞} ≤ γ^(T - t') ρ' + (⨆ j, ‖Ṽ_{t'+j+1} - Π^σ_C B Ṽ_{t'+j}‖_{τ, ∞}) / (1 - γ)`.
-/
theorem norm_sub_pviLimit_le_of_inexact {σ : S → ℝ} {C : Set (S → ℝ)} {P : S → A → PMF S}
    {r : S → A → ℝ} {s_infty : S} {τ : S → ℝ} {γ : ℝ}
    (hcontr : IsContractivePVI σ C P r s_infty τ γ) {Vtilde : ℕ → S → ℝ}
    (hVtilde : ∀ t, Vtilde t ∈ V0Space S s_infty) {t' T : ℕ} (ht'T : t' ≤ T) {ρ' : ℝ}
    (hρ' : tauNorm τ (Vtilde t' - pviLimit hcontr) ≤ ρ')
    (hbdd : BddAbove (Set.range fun j : ℕ ↦
      tauNorm τ (Vtilde (t' + j + 1) - pviOp σ C P r (Vtilde (t' + j))))) :
    tauNorm τ (Vtilde T - pviLimit hcontr) ≤
      γ ^ (T - t') * ρ' +
        (⨆ j : ℕ, tauNorm τ (Vtilde (t' + j + 1) - pviOp σ C P r (Vtilde (t' + j)))) /
          (1 - γ) := by
  refine norm_sub_pviLimit_le_of_inexact_bound hcontr hVtilde ht'T hρ'
    (Real.iSup_nonneg fun j ↦ tauNorm_nonneg hcontr.τ_pos _) (fun t ht ↦ ?_)
  have heq : Vtilde (t + 1) - pviOp σ C P r (Vtilde t) =
      Vtilde (t' + (t - t') + 1) - pviOp σ C P r (Vtilde (t' + (t - t'))) := by
    rw [Nat.add_sub_cancel' ht]
  rw [heq]
  exact le_ciSup hbdd (t - t')

end EstimationConvergence

/-! ### 4. Affine Approximation and Repaired Weighted Pseudoinverse (§4.4, L991–1014) -/

section AffineApproximation

/-- Feature matrix `Φ ∈ ℝ^{|S| × K}` (`eq:Phi`, L997–1004), with row `s_∞` set to `0` and row
`s ≠ s_∞` equal to `φ(s)`. -/
def featureMatrix {S : Type*} [DecidableEq S] {K : ℕ} (s_infty : S) (φ : S → Fin K → ℝ) :
    Matrix S (Fin K) ℝ :=
  Matrix.of fun s i ↦ if s = s_infty then 0 else φ s i

@[simp, grind =]
theorem featureMatrix_apply_self {S : Type*} [DecidableEq S] {K : ℕ} (s_infty : S)
    (φ : S → Fin K → ℝ) (i : Fin K) : featureMatrix s_infty φ s_infty i = 0 := by
  simp [featureMatrix]

theorem featureMatrix_apply_ne {S : Type*} [DecidableEq S] {K : ℕ} (s_infty : S)
    (φ : S → Fin K → ℝ) {s : S} (hs : s ≠ s_infty) (i : Fin K) :
    featureMatrix s_infty φ s i = φ s i := by
  simp [featureMatrix, hs]

/-- Affine value function `V_θ(s) = ∑ i, Φ s i * θ i` (`L996`). -/
def affineVal {S : Type*} {K : ℕ} (Φ : Matrix S (Fin K) ℝ) (θ : Fin K → ℝ) (s : S) : ℝ :=
  ∑ i : Fin K, Φ s i * θ i

@[simp, grind =]
theorem affineVal_apply {S : Type*} {K : ℕ} (Φ : Matrix S (Fin K) ℝ) (θ : Fin K → ℝ) (s : S) :
    affineVal Φ θ s = ∑ i : Fin K, Φ s i * θ i :=
  rfl

theorem affineVal_eq_mulVec {S : Type*} {K : ℕ} (Φ : Matrix S (Fin K) ℝ) (θ : Fin K → ℝ) :
    affineVal Φ θ = Φ.mulVec θ :=
  rfl

theorem affineVal_featureMatrix_mem_V0Space {S : Type*} [DecidableEq S] {K : ℕ} (s_infty : S)
    (φ : S → Fin K → ℝ) (θ : Fin K → ℝ) :
    affineVal (featureMatrix s_infty φ) θ ∈ V0Space S s_infty := by
  rw [mem_V0Space_iff, affineVal_apply]
  simp

/-- `σ`-weighted pseudoinverse `Φ†_σ = (Φᵀ diag(σ) Φ)† Φᵀ diag(σ)` (`eq:weigted_pseudoinverse`,
L1012), expressed via `Matrix.covariancePseudoInverse`. -/
noncomputable def weightedPseudoInv {S : Type*} [Fintype S] [DecidableEq S] {K : ℕ}
    (σ : S → ℝ) (Φ : Matrix S (Fin K) ℝ) : Matrix (Fin K) S ℝ :=
  (Φᵀ * Matrix.diagonal σ * Φ).covariancePseudoInverse * Φᵀ * Matrix.diagonal σ

theorem weightedPseudoInv_def {S : Type*} [Fintype S] [DecidableEq S] {K : ℕ}
    (σ : S → ℝ) (Φ : Matrix S (Fin K) ℝ) :
    weightedPseudoInv σ Φ =
      (Φᵀ * Matrix.diagonal σ * Φ).covariancePseudoInverse * Φᵀ * Matrix.diagonal σ :=
  rfl

/-- At positive-definite Gram matrix `Φᵀ diag(σ) Φ`, `weightedPseudoInv` equals the classical
weighted normal-equations inverse `(Φᵀ diag(σ) Φ)⁻¹ Φᵀ diag(σ)` (`eq:weigted_pseudoinverse`). -/
theorem weightedPseudoInv_eq_inv_of_posDef {S : Type*} [Fintype S] [DecidableEq S] {K : ℕ}
    {σ : S → ℝ} {Φ : Matrix S (Fin K) ℝ}
    (hpos : (Φᵀ * Matrix.diagonal σ * Φ).PosDef) :
    weightedPseudoInv σ Φ = (Φᵀ * Matrix.diagonal σ * Φ)⁻¹ * Φᵀ * Matrix.diagonal σ := by
  rw [weightedPseudoInv_def, Matrix.covariancePseudoInverse_of_posDef hpos]

theorem posSemidef_gram_weighted {S : Type*} [Fintype S] [DecidableEq S] {K : ℕ}
    {σ : S → ℝ} (hσ : ∀ s, 0 ≤ σ s) (Φ : Matrix S (Fin K) ℝ) :
    (Φᵀ * Matrix.diagonal σ * Φ).PosSemidef := by
  have hdiag : (Matrix.diagonal σ).PosSemidef := Matrix.PosSemidef.diagonal hσ
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
    hdiag.conjTranspose_mul_mul_same Φ

private lemma dotProduct_mulVec_gram_eq_sigmaNorm_sq {S : Type*} [Fintype S] [DecidableEq S]
    {K : ℕ} {σ : S → ℝ} (hσ : ∀ s, 0 ≤ σ s) (Φ : Matrix S (Fin K) ℝ) (δ : Fin K → ℝ) :
    δ ⬝ᵥ (Φᵀ * Matrix.diagonal σ * Φ).mulVec δ = sigmaNorm σ (affineVal Φ δ) ^ 2 := by
  rw [sigmaNorm_sq hσ, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, ← affineVal_eq_mulVec, dotProduct]
  simp only [Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- Convexity of the affine approximation family `V_Θ = affineVal Φ '' Θ` (`§4.4`, L1009). -/
theorem convex_affineVal_image {S : Type*} {K : ℕ} (Φ : Matrix S (Fin K) ℝ)
    {Θ : Set (Fin K → ℝ)} (hΘ : Convex ℝ Θ) : Convex ℝ (affineVal Φ '' Θ) := by
  let L : (Fin K → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := affineVal Φ
      map_add' := fun θ₁ θ₂ ↦ by ext s; simp [affineVal, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c θ ↦ by
        ext s
        simp only [affineVal_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring }
  exact hΘ.linear_image L

/-- Full column rank (`Φ.mulVec` injective), `Φ s_∞ = 0`, and `supp(σ) ⊇ S \ {s_∞}` imply
positive definiteness (and invertibility) of `Φᵀ diag(σ) Φ` (`§4.4`, L1009). -/
theorem posDef_gram_of_injective_mulVec {S : Type*} [Fintype S] [DecidableEq S] {K : ℕ}
    {s_infty : S} {σ : S → ℝ} (hσ_nn : ∀ s, 0 ≤ σ s) (hσ_pos : ∀ s ≠ s_infty, 0 < σ s)
    {Φ : Matrix S (Fin K) ℝ} (hrow : ∀ i, Φ s_infty i = 0) (hinj : Function.Injective Φ.mulVec) :
    (Φᵀ * Matrix.diagonal σ * Φ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(posSemidef_gram_weighted hσ_nn Φ).isHermitian, fun θ hθ ↦ ?_⟩
  have hmul_ne : Φ.mulVec θ ≠ 0 := fun h0 ↦ hθ (hinj (h0.trans (Matrix.mulVec_zero Φ).symm))
  obtain ⟨s, hs_ne⟩ : ∃ s : S, affineVal Φ θ s ≠ 0 := by
    by_contra hall; push Not at hall; exact hmul_ne (funext hall)
  have hs_neq : s ≠ s_infty := fun h ↦ hs_ne (by rw [h]; simp [affineVal_apply, hrow])
  have hterm : 0 < σ s * (affineVal Φ θ s) ^ 2 :=
    mul_pos (hσ_pos s hs_neq) (sq_pos_of_ne_zero hs_ne)
  have hsum_ge : σ s * (affineVal Φ θ s) ^ 2 ≤ sigmaNorm σ (affineVal Φ θ) ^ 2 := by
    rw [sigmaNorm_sq hσ_nn]
    exact Finset.single_le_sum (fun u _ ↦ mul_nonneg (hσ_nn u) (sq_nonneg _)) (Finset.mem_univ s)
  have hdot := dotProduct_mulVec_gram_eq_sigmaNorm_sq hσ_nn Φ θ
  simpa [star_trivial] using hterm.trans_le (hsum_ge.trans_eq hdot.symm)

private lemma sigmaInner_affine_mulVec_weightedPseudoInv {S : Type*} [Fintype S] [DecidableEq S]
    {K : ℕ} (σ : S → ℝ) (Φ : Matrix S (Fin K) ℝ)
    (hpos : (Φᵀ * Matrix.diagonal σ * Φ).PosDef) (V : S → ℝ) (δ : Fin K → ℝ) :
    sigmaInner σ (affineVal Φ ((weightedPseudoInv σ Φ).mulVec V) - V) (affineVal Φ δ) = 0 := by
  let G : Matrix (Fin K) (Fin K) ℝ := Φᵀ * Matrix.diagonal σ * Φ
  let θStar : Fin K → ℝ := (weightedPseudoInv σ Φ).mulVec V
  have hG_inv : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hpos.det_pos.ne')
  have hnormal : G.mulVec θStar = (Φᵀ * Matrix.diagonal σ).mulVec V := by
    change G.mulVec ((weightedPseudoInv σ Φ).mulVec V) = _
    rw [weightedPseudoInv_eq_inv_of_posDef hpos]
    calc
      G.mulVec ((G⁻¹ * Φᵀ * Matrix.diagonal σ).mulVec V)
          = (G * (G⁻¹ * (Φᵀ * Matrix.diagonal σ))).mulVec V := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = ((G * G⁻¹) * (Φᵀ * Matrix.diagonal σ)).mulVec V := by
            rw [Matrix.mul_assoc G G⁻¹]
      _ = (Φᵀ * Matrix.diagonal σ).mulVec V := by rw [hG_inv, Matrix.one_mul]
  have hcoord : ∀ i : Fin K,
      ∑ s : S, Φ s i * (σ s * (affineVal Φ θStar s - V s)) = 0 := by
    intro i
    have hi := congrFun hnormal i
    have h1 : G.mulVec θStar i = ∑ s : S, Φ s i * (σ s * affineVal Φ θStar s) := by
      dsimp only [G]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ← affineVal_eq_mulVec, Matrix.mulVec, dotProduct]
      simp only [Matrix.transpose_apply, Matrix.mulVec_diagonal]
    have h2 : (Φᵀ * Matrix.diagonal σ).mulVec V i = ∑ s : S, Φ s i * (σ s * V s) := by
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
      simp only [Matrix.transpose_apply, Matrix.mulVec_diagonal]
    rw [h1, h2] at hi
    calc
      ∑ s : S, Φ s i * (σ s * (affineVal Φ θStar s - V s))
          = (∑ s : S, Φ s i * (σ s * affineVal Φ θStar s)) -
              ∑ s : S, Φ s i * (σ s * V s) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun s _ ↦ by ring
      _ = 0 := sub_eq_zero.mpr hi
  calc
    sigmaInner σ (affineVal Φ θStar - V) (affineVal Φ δ)
        = ∑ s : S, σ s * (affineVal Φ θStar s - V s) * (∑ i : Fin K, Φ s i * δ i) := by
          rw [sigmaInner_eq]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp only [Pi.sub_apply, affineVal_apply]
    _ = ∑ i : Fin K, δ i * ∑ s : S, Φ s i * (σ s * (affineVal Φ θStar s - V s)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
          ring
    _ = 0 := by simp only [hcoord, mul_zero, Finset.sum_const_zero]

/-- **Unconstrained affine projection via `weightedPseudoInv` (`L1009–1013`)**:
when `∀ s, 0 ≤ σ s` and `Φᵀ diag(σ) Φ` is positive definite, `θ* = Φ†_σ V` is the unique
global minimizer of `θ ↦ ‖Φ θ - V‖_σ` over `ℝ^K`. -/
theorem isMinOn_univ_affine_weightedPseudoInv {S : Type*} [Fintype S] [DecidableEq S] {K : ℕ}
    {σ : S → ℝ} (hσ : ∀ s, 0 ≤ σ s) {Φ : Matrix S (Fin K) ℝ}
    (hpos : (Φᵀ * Matrix.diagonal σ * Φ).PosDef) (V : S → ℝ) (θ : Fin K → ℝ) :
    IsMinOn (fun η : Fin K → ℝ ↦ sigmaNorm σ (affineVal Φ η - V)) Set.univ θ ↔
      θ = (weightedPseudoInv σ Φ).mulVec V := by
  let θStar : Fin K → ℝ := (weightedPseudoInv σ Φ).mulVec V
  have hpyth : ∀ η : Fin K → ℝ,
      sigmaNorm σ (affineVal Φ η - V) ^ 2 =
        sigmaNorm σ (affineVal Φ θStar - V) ^ 2 +
          sigmaNorm σ (affineVal Φ (η - θStar)) ^ 2 := by
    intro η
    have hvec : affineVal Φ η - V =
        (affineVal Φ θStar - V) - (-(affineVal Φ (η - θStar))) := by
      ext s
      simp only [Pi.sub_apply, Pi.neg_apply, affineVal_apply]
      have hs : ∑ i : Fin K, Φ s i * (η i - θStar i) =
          (∑ i : Fin K, Φ s i * η i) - ∑ i : Fin K, Φ s i * θStar i := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    have horth : sigmaInner σ (affineVal Φ θStar - V) (-(affineVal Φ (η - θStar))) = 0 := by
      have h0 := sigmaInner_affine_mulVec_weightedPseudoInv σ Φ hpos V (η - θStar)
      have hneg : sigmaInner σ (affineVal Φ θStar - V) (-(affineVal Φ (η - θStar))) =
          -sigmaInner σ (affineVal Φ θStar - V) (affineVal Φ (η - θStar)) := by
        rw [sigmaInner_eq, sigmaInner_eq, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [Pi.neg_apply]
        ring
      rw [hneg, h0, neg_zero]
    have hneg_norm : sigmaNorm σ (-(affineVal Φ (η - θStar))) ^ 2 =
        sigmaNorm σ (affineVal Φ (η - θStar)) ^ 2 := by
      rw [sigmaNorm_sq hσ, sigmaNorm_sq hσ]
      exact Finset.sum_congr rfl fun s _ ↦ by simp only [Pi.neg_apply, neg_sq]
    rw [hvec, sigmaNorm_sub_sq_eq σ hσ, horth, hneg_norm]
    ring
  constructor
  · intro hmin
    have hle : sigmaNorm σ (affineVal Φ θ - V) ^ 2 ≤
        sigmaNorm σ (affineVal Φ θStar - V) ^ 2 :=
      pow_le_pow_left₀ (sigmaNorm_nonneg σ _) (hmin (Set.mem_univ θStar)) 2
    rw [hpyth θ] at hle
    have hsq0 : sigmaNorm σ (affineVal Φ (θ - θStar)) ^ 2 ≤ 0 := by linarith
    have hdot : (θ - θStar) ⬝ᵥ (Φᵀ * Matrix.diagonal σ * Φ).mulVec (θ - θStar) ≤ 0 := by
      rwa [dotProduct_mulVec_gram_eq_sigmaNorm_sq hσ]
    by_contra hne
    have hpos_v : 0 < (θ - θStar) ⬝ᵥ (Φᵀ * Matrix.diagonal σ * Φ).mulVec (θ - θStar) := by
      simpa [star_trivial] using hpos.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    linarith
  · rintro rfl η _
    have hle : sigmaNorm σ (affineVal Φ θStar - V) ^ 2 ≤
        sigmaNorm σ (affineVal Φ η - V) ^ 2 := by
      rw [hpyth η]
      linarith [sq_nonneg (sigmaNorm σ (affineVal Φ (η - θStar)))]
    exact (sq_le_sq₀ (sigmaNorm_nonneg _ _) (sigmaNorm_nonneg _ _)).mp hle

/-- Bias-1 affine parameter set `Θ_aff = {θ ∈ ℝ^{K' + 1} | θ 0 = 1}` (`§4.4`, L996). -/
def biasOneSet (K' : ℕ) : Set (Fin (K' + 1) → ℝ) :=
  {θ | θ 0 = 1}

@[simp, grind =]
theorem mem_biasOneSet_iff {K' : ℕ} (θ : Fin (K' + 1) → ℝ) :
    θ ∈ biasOneSet K' ↔ θ 0 = 1 :=
  Iff.rfl

private lemma affineVal_biasOne_sub_eq {S : Type*} {K' : ℕ} (Φ : Matrix S (Fin (K' + 1)) ℝ)
    (V : S → ℝ) {θ : Fin (K' + 1) → ℝ} (hθ : θ 0 = 1) :
    affineVal Φ θ - V =
      affineVal (Matrix.of fun s (i : Fin K') ↦ Φ s i.succ) (Fin.tail θ) -
        (V - fun s ↦ Φ s 0) := by
  ext s
  simp only [Pi.sub_apply, affineVal_apply, Matrix.of_apply, Fin.sum_univ_succ, Fin.tail, hθ,
    mul_one]
  ring

/-- **Repaired bias-1 affine projection formula (`L996`/`L1009`, Erratum 4)**:
splitting `Φ = [φ_0 | Φ_tail]` into its bias column `φ_0 s = Φ s 0` and tail columns `Φ_tail`,
when `∀ s, 0 ≤ σ s` and `Φ_tailᵀ diag(σ) Φ_tail` is positive definite, `θ ∈ Θ_aff` minimizes
`‖Φ θ - V‖_σ` over `Θ_aff = {θ | θ 0 = 1}` iff
`θ = Fin.cons 1 (weightedPseudoInv σ Φ_tail *ᵥ (V - φ_0))`. -/
theorem isMinOn_biasOne_affine_weightedPseudoInv {S : Type*} [Fintype S] [DecidableEq S]
    {K' : ℕ} {σ : S → ℝ} (hσ : ∀ s, 0 ≤ σ s) (Φ : Matrix S (Fin (K' + 1)) ℝ)
    (hpos : ((Matrix.of fun s (i : Fin K') ↦ Φ s i.succ)ᵀ * Matrix.diagonal σ *
      (Matrix.of fun s (i : Fin K') ↦ Φ s i.succ)).PosDef)
    (V : S → ℝ) {θ : Fin (K' + 1) → ℝ} (hθ : θ ∈ biasOneSet K') :
    IsMinOn (fun η : Fin (K' + 1) → ℝ ↦ sigmaNorm σ (affineVal Φ η - V)) (biasOneSet K') θ ↔
      θ = Fin.cons 1
        ((weightedPseudoInv σ (Matrix.of fun s (i : Fin K') ↦ Φ s i.succ)).mulVec
          (V - fun s ↦ Φ s 0)) := by
  let Φ_tail : Matrix S (Fin K') ℝ := Matrix.of fun s (i : Fin K') ↦ Φ s i.succ
  let V_res : S → ℝ := V - fun s ↦ Φ s 0
  have huniv := isMinOn_univ_affine_weightedPseudoInv hσ hpos V_res (Fin.tail θ)
  have hmin_iff :
      IsMinOn (fun η : Fin (K' + 1) → ℝ ↦ sigmaNorm σ (affineVal Φ η - V)) (biasOneSet K') θ ↔
        IsMinOn (fun ξ : Fin K' → ℝ ↦ sigmaNorm σ (affineVal Φ_tail ξ - V_res)) Set.univ
          (Fin.tail θ) := by
    constructor
    · intro hmin ξ _
      have hle := hmin (by simp [biasOneSet] : Fin.cons (1 : ℝ) ξ ∈ biasOneSet K')
      change sigmaNorm σ (affineVal Φ θ - V) ≤
        sigmaNorm σ (affineVal Φ (Fin.cons (1 : ℝ) ξ) - V) at hle
      rw [affineVal_biasOne_sub_eq Φ V hθ,
        affineVal_biasOne_sub_eq Φ V (by simp : Fin.cons (1 : ℝ) ξ 0 = 1),
        Fin.tail_cons] at hle
      exact hle
    · intro hmin η hη
      have hle := hmin (Set.mem_univ (Fin.tail η))
      change sigmaNorm σ (affineVal Φ_tail (Fin.tail θ) - V_res) ≤
        sigmaNorm σ (affineVal Φ_tail (Fin.tail η) - V_res) at hle
      rw [← affineVal_biasOne_sub_eq Φ V hθ, ← affineVal_biasOne_sub_eq Φ V hη] at hle
      exact hle
  rw [hmin_iff, huniv]
  constructor
  · intro htail
    rw [← htail]
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa [mem_biasOneSet_iff] using hθ
    · simp [Fin.tail]
  · intro hcons
    have := congrArg Fin.tail hcons
    simpa [Fin.tail_cons] using this

end AffineApproximation

end Papers.arxiv_2512_08601
