module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edmund Ross, Claudia Drygala, Leonhard
   Schwarz, Samir Kaiser, Francesca di Mare, Tobias Breiten, Hanno Gottschalk, "When do World
   Models Successfully Learn Dynamical Systems?", arXiv:2507.04898,
   https://arxiv.org/abs/2507.04898. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.ODE.GlobalSolution
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall

/-!
# Dynamical Systems, Tokenization, and Autoregressive Latent Dynamics

Formalization of Section 3.1 of
Edmund Ross, Claudia Drygala, Leonhard Schwarz, Samir Kaiser, Francesca di Mare, Tobias Breiten,
and Hanno Gottschalk, *When do World Models Successfully Learn Dynamical Systems?*
(`Content/Theoretical_Foundations.tex`, lines 1–60).

## Main declarations

- **Domains & global flows**: `Papers.arxiv_2507_04898.IsCompactSmoothDomain`,
  `Papers.arxiv_2507_04898.isCompactSmoothDomain_closedBall`,
  `Papers.arxiv_2507_04898.instIsCompactSmoothDomainClosedBallFinTwo`,
  `Papers.arxiv_2507_04898.instIsCompactSmoothDomainAbsLeOneFinOne`,
  `Papers.arxiv_2507_04898.flow`,
  `Papers.arxiv_2507_04898.globalSolution_mem_of_tangential`,
  `Papers.arxiv_2507_04898.flow_mem_of_tangential`.
- **Tokenized dynamics & histories**: `Papers.arxiv_2507_04898.timeStepFlow`,
  `Papers.arxiv_2507_04898.latentSpace`,
  `Papers.arxiv_2507_04898.tokenizedOutput`,
  `Papers.arxiv_2507_04898.measurementSeq`, `Papers.arxiv_2507_04898.pastSeq`,
  `Papers.arxiv_2507_04898.pastInitSeq`, `Papers.arxiv_2507_04898.trajHistoryMap`.
- **Observability & autoregressive latent dynamics**:
  `Papers.arxiv_2507_04898.observabilityGrid`,
  `Papers.arxiv_2507_04898.IsIndistinguishableOn`,
  `Papers.arxiv_2507_04898.indistinguishableSet`,
  `Papers.arxiv_2507_04898.IsObservable`,
  `Papers.arxiv_2507_04898.IsAutoregressiveDynamics`.
- **Counterexample & repaired reconstruction**:
  `Papers.arxiv_2507_04898.lemmaRecon_counterexample`,
  `Papers.arxiv_2507_04898.exists_continuous_autoregressiveDynamics_of_reconstruct`,
  `Papers.arxiv_2507_04898.trajHistoryMapHomeomorph`,
  `Papers.arxiv_2507_04898.exists_autoregressiveDynamics_of_uniformObservable`,
  `Papers.arxiv_2507_04898.exists_globalContinuous_autoregressive_of_uniformObservable`.

## Source correspondence

- `\label{eq:dynsys}`: `Papers.arxiv_2507_04898.flow`,
  `Papers.arxiv_2507_04898.globalSolution_mem_of_tangential`.
- `\label{eq:yseq}`: `Papers.arxiv_2507_04898.timeStepFlow`,
  `Papers.arxiv_2507_04898.latentSpace`,
  `Papers.arxiv_2507_04898.tokenizedOutput`,
  `Papers.arxiv_2507_04898.measurementSeq`.
- `\label{def:Observability}`: `Papers.arxiv_2507_04898.observabilityGrid`,
  `Papers.arxiv_2507_04898.IsIndistinguishableOn`,
  `Papers.arxiv_2507_04898.indistinguishableSet`,
  `Papers.arxiv_2507_04898.IsObservable`,
  `Papers.arxiv_2507_04898.IsAutoregressiveDynamics`.
- `\label{lemma:recon}`: `Papers.arxiv_2507_04898.lemmaRecon_counterexample`,
  `Papers.arxiv_2507_04898.exists_continuous_autoregressiveDynamics_of_reconstruct`,
  `Papers.arxiv_2507_04898.trajHistoryMapHomeomorph`,
  `Papers.arxiv_2507_04898.exists_autoregressiveDynamics_of_uniformObservable`,
  `Papers.arxiv_2507_04898.exists_globalContinuous_autoregressive_of_uniformObservable`.

## Formalization Notes

In `Content/Theoretical_Foundations.tex` (`\label{lemma:recon}`,
lines 50–59), Lemma 2 asserts that pointwise observability in Definition 1(i) (where `Δ` and `T`
may depend on `x₀`) implies the existence of an autoregressive dynamics in Definition 1(ii) (with
uniform `k` and `Δ`). `Papers.arxiv_2507_04898.lemmaRecon_counterexample` constructs a
counterexample, while the repaired theorems derive autoregressive dynamics from a continuous
reconstruction map `G` or uniform `(k, Δ)` observability.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2507_04898

/-! ### Compact smooth domains, global flows, and tangential invariance -/

section Domain

/-- A compact subset `X` of `EuclideanSpace ℝ (Fin n)` with outward normal field `ν`, defined
locally near each boundary point `p ∈ frontier X` by a defining function `φ` with `φ p = 0`,
Fréchet derivative `innerSL ℝ (ν p)` at `p`, `ν p ≠ 0`, and sublevel inclusion
`{z ∈ U | φ z ≤ 0} ⊆ X` on an open neighborhood `U` of `p`. -/
class IsCompactSmoothDomain {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop where
  /-- The state space `X` is compact. -/
  isCompact : IsCompact X
  /-- Near every `p ∈ frontier X`, `X` contains a sublevel set `{φ ≤ 0} ∩ U` where `φ` has
  Fréchet derivative `⟪ν p, ·⟫` and `ν p ≠ 0`. -/
  exists_local_defining : ∀ p ∈ frontier X,
    ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen U ∧ p ∈ U ∧ φ p = 0 ∧ HasFDerivAt φ (innerSL ℝ (ν p)) p ∧
      ν p ≠ 0 ∧ {z ∈ U | φ z ≤ 0} ⊆ X

theorem IsCompactSmoothDomain.isClosed {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    [hX : IsCompactSmoothDomain X ν] : IsClosed X :=
  hX.isCompact.isClosed

/-- Every closed ball `Metric.closedBall c r` of radius `r > 0` in `EuclideanSpace ℝ (Fin n)` is
a compact smooth domain with outward normal `x ↦ x - c`. -/
theorem isCompactSmoothDomain_closedBall {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 < r) : IsCompactSmoothDomain (Metric.closedBall c r) (fun x ↦ x - c) where
  isCompact := isCompact_closedBall c r
  exists_local_defining p hp := by
    refine ⟨Set.univ, fun z ↦ (2⁻¹ : ℝ) * (‖z - c‖ ^ 2 - r ^ 2), isOpen_univ, trivial,
      ?_, ?_, ?_, ?_⟩
    · have hps : p ∈ Metric.sphere c r := by rwa [frontier_closedBall c hr.ne'] at hp
      rw [Metric.mem_sphere, dist_eq_norm] at hps; simp [hps]
    · have hsub : HasFDerivAt (fun z ↦ z - c) (ContinuousLinearMap.id ℝ _) p :=
        (hasFDerivAt_id p).sub_const c
      have hsq : HasFDerivAt (fun z ↦ ‖z - c‖ ^ 2) (2 • innerSL ℝ (p - c)) p := by
        convert (hasStrictFDerivAt_norm_sq (p - c)).hasFDerivAt.comp p hsub
        · rfl
        · simp [ContinuousLinearMap.comp_id]
      convert (hsq.sub_const (r ^ 2)).const_mul (2⁻¹ : ℝ) using 1
      ext y; simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; ring
    · have hps : p ∈ Metric.sphere c r := by rwa [frontier_closedBall c hr.ne'] at hp
      rw [Metric.mem_sphere, dist_eq_norm] at hps
      exact sub_ne_zero.mpr (by intro hpc; subst hpc; simp at hps; linarith)
    · intro z hz; rw [Set.mem_ofPred_eq] at hz
      have hle : ‖z - c‖ ^ 2 ≤ r ^ 2 := by linarith [hz.2]
      rw [Metric.mem_closedBall, dist_eq_norm]; nlinarith [norm_nonneg (z - c), hr]

/-- The planar closed unit disk `Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1` is a compact
smooth domain with outward normal `id`. -/
instance instIsCompactSmoothDomainClosedBallFinTwo :
    IsCompactSmoothDomain (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) id := by
  have h := isCompactSmoothDomain_closedBall (0 : EuclideanSpace ℝ (Fin 2)) one_pos
  simp only [sub_zero] at h; exact h

private lemma closedBall_finOne_eq_abs_le_one :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 =
      {x : EuclideanSpace ℝ (Fin 1) | |x.ofLp 0| ≤ 1} := by
  ext x; rw [Metric.mem_closedBall, dist_zero_right, Set.mem_ofPred_eq]
  have hsq : ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]; simp
  rw [← Real.sqrt_sq (norm_nonneg x), hsq, Real.sqrt_sq_eq_abs]

/-- The closed interval `{x : EuclideanSpace ℝ (Fin 1) | |x.ofLp 0| ≤ 1}` is a compact smooth
domain with outward normal `id`. -/
instance instIsCompactSmoothDomainAbsLeOneFinOne :
    IsCompactSmoothDomain {x : EuclideanSpace ℝ (Fin 1) | |x.ofLp 0| ≤ 1} id := by
  rw [← closedBall_finOne_eq_abs_le_one]
  have h := isCompactSmoothDomain_closedBall (0 : EuclideanSpace ℝ (Fin 1)) one_pos
  simp only [sub_zero] at h; exact h

end Domain

section Flow

variable {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  {L : ℝ≥0} (hf : LipschitzWith L f)

/-- Global flow `flow f hf t x₀` associated with a globally Lipschitz vector field `f` on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def flow (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ODE.globalSolution f hf x₀ t

theorem flow_def (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    flow f hf t x₀ = ODE.globalSolution f hf x₀ t := rfl

@[simp]
theorem flow_zero (x₀ : EuclideanSpace ℝ (Fin n)) : flow f hf 0 x₀ = x₀ :=
  ODE.globalSolution_zero f hf x₀

theorem flow_add (t s : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    flow f hf (t + s) x₀ = flow f hf s (flow f hf t x₀) :=
  ODE.globalSolution_add f hf x₀ t s

@[simp]
theorem flow_neg_flow (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    flow f hf (-t) (flow f hf t x₀) = x₀ := by rw [← flow_add, add_neg_cancel, flow_zero]

@[simp]
theorem flow_flow_neg (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    flow f hf t (flow f hf (-t) x₀) = x₀ := by rw [← flow_add, neg_add_cancel, flow_zero]

theorem continuous_flow :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ flow f hf p.1 p.2) :=
  ODE.continuous_globalSolution f hf

theorem continuous_flow_apply (t : ℝ) : Continuous (flow f hf t) :=
  (continuous_flow f hf).comp (continuous_const.prodMk continuous_id)

theorem hasDerivAt_flow (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s ↦ flow f hf s x₀) (f (flow f hf t x₀)) t :=
  ODE.hasDerivAt_globalSolution f hf x₀ t

/-- Grönwall continuous dependence on initial data for the global flow. -/
theorem dist_flow_le (x₀ x₁ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    dist (flow f hf t x₀) (flow f hf t x₁) ≤ dist x₀ x₁ * Real.exp ((L : ℝ) * |t|) :=
  ODE.dist_globalSolution_le f hf x₀ x₁ t

end Flow

section Invariance

private lemma mem_frontier_of_infDist_eq_dist_notMem {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {x p : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ X) (hp : p ∈ X) (hdist : Metric.infDist x X = dist x p) : p ∈ frontier X := by
  refine ⟨subset_closure hp, fun hpint ↦ ?_⟩
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hpint) with ⟨r, hr, hball⟩
  have hxp_pos : 0 < dist x p := dist_pos.mpr fun h ↦ hx (h ▸ hp)
  set θ : ℝ := min (1 / 2) (r / (2 * dist x p))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hr (by positivity))
  have hθ_lt : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  set q : EuclideanSpace ℝ (Fin n) := p + θ • (x - p)
  have hq_ball : q ∈ Metric.ball p r := by
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [q, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hθ_pos]
    calc θ * ‖x - p‖ ≤ (r / (2 * dist x p)) * dist x p := by
          gcongr
          · exact min_le_right _ _
          · rw [dist_eq_norm]
      _ = r / 2 := by field_simp
      _ < r := half_lt_self hr
  have hdist_q : dist x q < dist x p := by
    have hsub : x - q = (1 - θ) • (x - p) := by simp only [q, sub_smul, one_smul]; abel
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hθ_lt),
      ← dist_eq_norm]
    nlinarith
  have hinf_le := Metric.infDist_le_dist_of_mem (x := x) (hball hq_ball)
  linarith

private lemma inner_sub_nearest_le_zero {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    [hX : IsCompactSmoothDomain X ν] {x p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ frontier X) (hmin : ∀ q ∈ X, dist x p ≤ dist x q)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ⟪ν p, v⟫_ℝ < 0) : ⟪x - p, v⟫_ℝ ≤ 0 := by
  rcases hX.exists_local_defining p hp with ⟨U, φ, hUo, hpU, hφp, hφd, _, hsub⟩
  have hderiv : HasDerivAt (fun s : ℝ ↦ φ (p + s • v)) ⟪ν p, v⟫_ℝ 0 := by
    have hline : HasDerivAt (fun s : ℝ ↦ p + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
    have hφd0 : HasFDerivAt φ (innerSL ℝ (ν p)) (p + (0 : ℝ) • v) := by simpa using hφd
    convert hφd0.comp_hasDerivAt 0 hline <;> rfl
  have hlt : ∀ᶠ s in 𝓝[>] (0 : ℝ), φ (p + s • v) < 0 := by
    have hslope_gt : Tendsto (fun s : ℝ ↦ s⁻¹ * φ (p + s • v)) (𝓝[>] 0) (𝓝 ⟪ν p, v⟫_ℝ) := by
      refine ((hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
        (nhdsWithin_mono 0 fun _ h ↦ ne_of_gt h)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s _
      simp [slope_def_field, hφp, div_eq_inv_mul]
    filter_upwards [hslope_gt.eventually (Iio_mem_nhds hv), self_mem_nhdsWithin] with s hs hs0
    have hs_pos : 0 < s := hs0
    have hmul := mul_lt_mul_of_pos_left hs hs_pos
    rwa [mul_zero, ← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul] at hmul
  have hUev : ∀ᶠ s in 𝓝[>] (0 : ℝ), p + s • v ∈ U := by
    have hcont : ContinuousAt (fun s : ℝ ↦ p + s • v) 0 := by fun_prop
    exact (hcont.tendsto.mono_left nhdsWithin_le_nhds) (hUo.mem_nhds (by simpa using hpU))
  have hquad : ∀ᶠ s in 𝓝[>] (0 : ℝ), 2 * ⟪x - p, v⟫_ℝ ≤ s * ‖v‖ ^ 2 := by
    filter_upwards [hlt, hUev, self_mem_nhdsWithin] with s hφs hpU_s hs0
    have hs_pos : 0 < s := hs0
    have hdist_sq : ‖x - p‖ ^ 2 ≤ ‖x - (p + s • v)‖ ^ 2 := by
      simpa only [dist_eq_norm] using pow_le_pow_left₀ dist_nonneg (hmin _ (hsub ⟨hpU_s, hφs.le⟩)) 2
    have hexpand : ‖x - (p + s • v)‖ ^ 2 =
        ‖x - p‖ ^ 2 - 2 * s * ⟪x - p, v⟫_ℝ + s ^ 2 * ‖v‖ ^ 2 := by
      rw [show x - (p + s • v) = (x - p) - s • v by abel,
        norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]; ring
    rw [hexpand] at hdist_sq
    nlinarith [mul_le_mul_of_nonneg_left (show 2 * s * ⟪x - p, v⟫_ℝ ≤ s ^ 2 * ‖v‖ ^ 2 by linarith)
      (inv_nonneg.mpr hs_pos.le), mul_inv_cancel₀ hs_pos.ne']
  have hlim : Tendsto (fun s : ℝ ↦ s * ‖v‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun s : ℝ ↦ s * ‖v‖ ^ 2) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  linarith [le_of_tendsto_of_tendsto tendsto_const_nhds hlim hquad]

private lemma inner_sub_nearest_eq_c_smul {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    [hX : IsCompactSmoothDomain X ν] {x p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ frontier X) (hmin : ∀ q ∈ X, dist x p ≤ dist x q) :
    ∃ c : ℝ, 0 ≤ c ∧ x - p = c • ν p := by
  rcases hX.exists_local_defining p hp with ⟨_, _, _, _, _, _, hνne, _⟩
  have hnonpos : ∀ w : EuclideanSpace ℝ (Fin n), ⟪ν p, w⟫_ℝ ≤ 0 → ⟪x - p, w⟫_ℝ ≤ 0 := by
    intro w hw
    have hε : ∀ ε : ℝ, 0 < ε → ⟪x - p, w - ε • ν p⟫_ℝ ≤ 0 := fun ε hε ↦ by
      refine inner_sub_nearest_le_zero (ν := ν) hp hmin ?_
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hνne)]
    have hlim : Tendsto (fun ε : ℝ ↦ ⟪x - p, w - ε • ν p⟫_ℝ) (𝓝[>] 0) (𝓝 ⟪x - p, w⟫_ℝ) := by
      have hc : Continuous fun ε : ℝ ↦ ⟪x - p, w - ε • ν p⟫_ℝ := by fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    exact le_of_tendsto hlim
      (eventually_nhdsWithin_of_forall fun ε hε_mem ↦ hε ε (Set.mem_Ioi.mp hε_mem))
  have hc_nonneg : 0 ≤ ⟪x - p, ν p⟫_ℝ := by
    have h1 := hnonpos (-ν p) (by
      rw [inner_neg_right, real_inner_self_eq_norm_sq]; exact neg_nonpos.mpr (sq_nonneg _))
    rw [inner_neg_right] at h1; linarith
  set c : ℝ := ⟪x - p, ν p⟫_ℝ / ‖ν p‖ ^ 2
  set u : EuclideanSpace ℝ (Fin n) := (x - p) - c • ν p
  have hνu : ⟪ν p, u⟫_ℝ = 0 := by
    dsimp only [u, c]
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hνne)), real_inner_comm, sub_self]
  have hu1 : ⟪x - p, u⟫_ℝ ≤ 0 := hnonpos u hνu.le
  have hu2 : ⟪x - p, -u⟫_ℝ ≤ 0 := hnonpos (-u) (by rw [inner_neg_right, hνu, neg_zero])
  have hxu : ⟪x - p, u⟫_ℝ = 0 := by rw [inner_neg_right] at hu2; linarith
  have hu_sq : ‖u‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    calc ⟪u, u⟫_ℝ = ⟪(x - p) - c • ν p, u⟫_ℝ := rfl
      _ = ⟪x - p, u⟫_ℝ - c * ⟪ν p, u⟫_ℝ := by rw [inner_sub_left, real_inner_smul_left]
      _ = 0 := by rw [hxu, hνu, mul_zero, sub_zero]
  exact ⟨c, div_nonneg hc_nonneg (sq_nonneg _),
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hu_sq))⟩

private theorem globalSolution_mem_of_tangential_nonneg {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    [hX : IsCompactSmoothDomain X ν]
    {L : ℝ≥0} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : LipschitzWith L f) (htan : ∀ x ∈ frontier X, ⟪f x, ν x⟫_ℝ = 0)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ X) {t : ℝ} (ht : 0 ≤ t) :
    ODE.globalSolution f hf x₀ t ∈ X := by
  have hSne : X.Nonempty := ⟨x₀, hx₀⟩
  set γ : ℝ → EuclideanSpace ℝ (Fin n) := ODE.globalSolution f hf x₀
  set d : ℝ → ℝ := fun s ↦ Metric.infDist (γ s) X ^ 2
  have hd_cont : ContinuousOn d (Set.Icc 0 t) :=
    ((Metric.continuous_infDist_pt X).comp
      (ODE.continuous_globalSolution_apply f hf x₀)).pow 2 |>.continuousOn
  have hd0 : d 0 ≤ 0 := by simp [d, γ, Metric.infDist_zero_of_mem hx₀]
  have hdini : ∀ s ∈ Set.Ico 0 t, ∀ r : ℝ, 2 * (L : ℝ) * d s < r →
      ∃ᶠ z in 𝓝[>] s, (z - s)⁻¹ * (d z - d s) < r := by
    intro s _ r hr
    rcases hX.isClosed.exists_infDist_eq_dist hSne (γ s) with ⟨p, hpX, hp_dist⟩
    have htan_sub : ⟪γ s - p, f p⟫_ℝ = 0 := by
      by_cases hsX : γ s ∈ X
      · have hzero : dist (γ s) p = 0 := by rw [← hp_dist, Metric.infDist_zero_of_mem hsX]
        rw [dist_eq_norm, norm_eq_zero] at hzero; rw [hzero, inner_zero_left]
      · have hpfr : p ∈ frontier X := mem_frontier_of_infDist_eq_dist_notMem hsX hpX hp_dist
        have hmin : ∀ q ∈ X, dist (γ s) p ≤ dist (γ s) q := fun q hq ↦ by
          rw [← hp_dist]; exact Metric.infDist_le_dist_of_mem hq
        rcases inner_sub_nearest_eq_c_smul (ν := ν) hpfr hmin with ⟨c, _, hc⟩
        rw [hc, real_inner_smul_left, real_inner_comm, htan p hpfr, mul_zero]
    set ψ : ℝ → ℝ := fun z ↦ ‖γ z - p‖ ^ 2
    have hψ_deriv : HasDerivAt ψ (2 * ⟪γ s - p, f (γ s)⟫_ℝ) s := by
      simpa using ((ODE.hasDerivAt_globalSolution f hf x₀ s).sub_const p).norm_sq
    have hψ_bound : 2 * ⟪γ s - p, f (γ s)⟫_ℝ ≤ 2 * (L : ℝ) * d s := by
      rw [show ⟪γ s - p, f (γ s)⟫_ℝ = ⟪γ s - p, f (γ s) - f p⟫_ℝ by
        rw [inner_sub_right, htan_sub, sub_zero]]
      have hcs := real_inner_le_norm (γ s - p) (f (γ s) - f p)
      have hlip : ‖f (γ s) - f p‖ ≤ (L : ℝ) * ‖γ s - p‖ := by
        simpa only [dist_eq_norm] using hf.dist_le_mul (γ s) p
      have hds_eq : d s = ‖γ s - p‖ ^ 2 := by simp only [d, hp_dist, dist_eq_norm]
      rw [hds_eq]; nlinarith [norm_nonneg (γ s - p)]
    have hψ_lt : ∀ᶠ z in 𝓝[>] s, (z - s)⁻¹ * (ψ z - ψ s) < r := by
      have hslope_r : Tendsto (fun z : ℝ ↦ (z - s)⁻¹ * (ψ z - ψ s)) (𝓝[>] s)
          (𝓝 (2 * ⟪γ s - p, f (γ s)⟫_ℝ)) := by
        refine ((hasDerivAt_iff_tendsto_slope.mp hψ_deriv).mono_left
          (nhdsWithin_mono s fun _ h ↦ ne_of_gt h)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z _; rw [slope_def_field, div_eq_inv_mul]
      exact hslope_r.eventually (Iio_mem_nhds (hψ_bound.trans_lt hr))
    refine (hψ_lt.and self_mem_nhdsWithin).frequently.mono fun z ⟨hz_lt, hz_gt⟩ ↦ ?_
    have hz_pos : 0 < z - s := sub_pos.mpr hz_gt
    have hdz_le : d z ≤ ψ z := pow_le_pow_left₀ Metric.infDist_nonneg
      (by simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := γ z) hpX) 2
    have hds_eq : d s = ψ s := by simp only [d, ψ, hp_dist, dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hz_pos.le)).trans_lt hz_lt
  have hgr := le_gronwallBound_of_liminf_deriv_right_le (f := d) (f' := fun s ↦ 2 * (L : ℝ) * d s)
    (δ := 0) (K := 2 * (L : ℝ)) (ε := 0) (a := 0) (b := t) hd_cont hdini hd0
    (fun s _ ↦ by linarith) t ⟨ht, le_rfl⟩
  rw [gronwallBound_ε0_δ0] at hgr
  exact (hX.isClosed.mem_iff_infDist_zero hSne).mpr
    (sq_eq_zero_iff.mp (le_antisymm hgr (sq_nonneg _)))

/-- **State-space invariance (forward and backward in time)**: for a compact smooth domain
`X` with outward normal `ν` and a globally Lipschitz vector field `f` tangent to `frontier X`,
every global solution starting in `X` remains in `X` for all `t : ℝ`. -/
theorem globalSolution_mem_of_tangential {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    [IsCompactSmoothDomain X ν]
    {L : ℝ≥0} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : LipschitzWith L f) (htan : ∀ x ∈ frontier X, ⟪f x, ν x⟫_ℝ = 0)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ X) (t : ℝ) :
    ODE.globalSolution f hf x₀ t ∈ X := by
  rcases le_total 0 t with ht | ht
  · exact globalSolution_mem_of_tangential_nonneg hf htan hx₀ ht
  · have htan_neg : ∀ x ∈ frontier X, ⟪(fun z ↦ -f z) x, ν x⟫_ℝ = 0 := fun x hx ↦ by
      rw [inner_neg_left, htan x hx, neg_zero]
    have hmem := globalSolution_mem_of_tangential_nonneg (f := fun z ↦ -f z)
      hf.neg htan_neg hx₀ (neg_nonneg.mpr ht)
    rwa [← ODE.globalSolution_neg, neg_neg] at hmem

/-- Flow form of state-space invariance `globalSolution_mem_of_tangential`. -/
theorem flow_mem_of_tangential {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    [IsCompactSmoothDomain X ν]
    {L : ℝ≥0} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : LipschitzWith L f) (htan : ∀ x ∈ frontier X, ⟪f x, ν x⟫_ℝ = 0)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ X) (t : ℝ) :
    flow f hf t x₀ ∈ X :=
  globalSolution_mem_of_tangential hf htan hx₀ t

end Invariance

/-! ### Tokenized dynamics, propagators, and measurement histories -/

section TimeStepFlow

variable {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  {L : ℝ≥0} (hf : LipschitzWith L f)

/-- Time-`Δ` flow (propagator) `S_Δ(x) = x(Δ)` with `x(0) = x`. -/
noncomputable def timeStepFlow (Δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  flow f hf Δ x

theorem timeStepFlow_def (Δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    timeStepFlow f hf Δ x = flow f hf Δ x := rfl

@[simp]
theorem timeStepFlow_zero (x : EuclideanSpace ℝ (Fin n)) : timeStepFlow f hf 0 x = x :=
  flow_zero f hf x

theorem iterate_timeStepFlow (Δ : ℝ) (j : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (timeStepFlow f hf Δ)^[j] x = flow f hf ((j : ℝ) * Δ) x := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [Function.iterate_succ_apply', ih, timeStepFlow_def, ← flow_add]
      congr 1; push_cast; ring

theorem continuous_timeStepFlow (Δ : ℝ) : Continuous (timeStepFlow f hf Δ) :=
  continuous_flow_apply f hf Δ

end TimeStepFlow

theorem timeStepFlow_mem_of_tangential {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    [IsCompactSmoothDomain X ν]
    {L : ℝ≥0} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : LipschitzWith L f) (htan : ∀ x ∈ frontier X, ⟪f x, ν x⟫_ℝ = 0)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ X) (Δ : ℝ) :
    timeStepFlow f hf Δ x₀ ∈ X :=
  flow_mem_of_tangential hf htan hx₀ Δ

section LatentSpace

variable {n m : ℕ}

/-- Latent representation space `Y = h(X)`. -/
def latentSpace (X : Set (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  h '' X

theorem latentSpace_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    latentSpace X h = h '' X := rfl

@[simp]
theorem mem_latentSpace_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin m)} :
    y ∈ latentSpace X h ↔ ∃ x ∈ X, h x = y := Iff.rfl

theorem isCompact_latentSpace {X : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hXc : IsCompact X) (hh : ContinuousOn h X) : IsCompact (latentSpace X h) :=
  hXc.image_of_continuousOn hh

theorem isClosed_latentSpace {X : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hXc : IsCompact X) (hh : ContinuousOn h X) : IsClosed (latentSpace X h) :=
  (isCompact_latentSpace hXc hh).isClosed

theorem isCompact_pi_latentSpace {X : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hXc : IsCompact X) (hh : ContinuousOn h X) (k : ℕ) :
    IsCompact (Set.univ.pi fun _ : Fin k ↦ latentSpace X h) :=
  isCompact_univ_pi fun _ ↦ isCompact_latentSpace hXc hh

end LatentSpace

section HistoriesAlgebra

variable {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  {L : ℝ≥0} (hf : LipschitzWith L f) (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))

/-- Tokenized output `y(t; x₀) = h(x(t; x₀))` at time `t` from initial state `x₀`. -/
noncomputable def tokenizedOutput (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  h (flow f hf t x₀)

theorem tokenizedOutput_def (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    tokenizedOutput f hf h t x₀ = h (flow f hf t x₀) := rfl

@[simp]
theorem tokenizedOutput_zero (x₀ : EuclideanSpace ℝ (Fin n)) :
    tokenizedOutput f hf h 0 x₀ = h x₀ := by simp [tokenizedOutput_def]

theorem tokenizedOutput_add (t s : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    tokenizedOutput f hf h (t + s) x₀ = tokenizedOutput f hf h s (flow f hf t x₀) := by
  simp [tokenizedOutput_def, flow_add]

theorem continuous_tokenizedOutput {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hh : Continuous h) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ tokenizedOutput f hf h p.1 p.2) :=
  hh.comp (continuous_flow f hf)

/-- Measurement sequence `y_seq(t) = (y(t - (k - 1)Δ), ..., y(t))` of length `k`. -/
noncomputable def measurementSeq (k : ℕ) (Δ t : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Fin k → EuclideanSpace ℝ (Fin m) :=
  fun j ↦ tokenizedOutput f hf h (t - (((k : ℝ) - 1 - (j.1 : ℝ)) * Δ)) x₀

theorem measurementSeq_def (k : ℕ) (Δ t : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    measurementSeq f hf h k Δ t x₀ =
      fun j ↦ tokenizedOutput f hf h (t - (((k : ℝ) - 1 - (j.1 : ℝ)) * Δ)) x₀ := rfl

@[simp]
theorem measurementSeq_apply (k : ℕ) (Δ t : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (j : Fin k) :
    measurementSeq f hf h k Δ t x₀ j =
      tokenizedOutput f hf h (t - (((k : ℝ) - 1 - (j.1 : ℝ)) * Δ)) x₀ := rfl

/-- Past measurement sequence `y_past(x₀) = y_seq(0; x₀)` of length `k`. -/
noncomputable def pastSeq (k : ℕ) (Δ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Fin k → EuclideanSpace ℝ (Fin m) :=
  measurementSeq f hf h k Δ 0 x₀

theorem pastSeq_def (k : ℕ) (Δ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    pastSeq f hf h k Δ x₀ = measurementSeq f hf h k Δ 0 x₀ := rfl

@[simp]
theorem pastSeq_apply (k : ℕ) (Δ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (j : Fin k) :
    pastSeq f hf h k Δ x₀ j =
      tokenizedOutput f hf h (-(((k : ℝ) - 1 - (j.1 : ℝ)) * Δ)) x₀ := by simp [pastSeq_def]

theorem measurementSeq_eq_pastSeq_flow (k : ℕ) (Δ t : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    measurementSeq f hf h k Δ t x₀ = pastSeq f hf h k Δ (flow f hf t x₀) := by
  funext j; rw [measurementSeq_apply, pastSeq_apply, ← tokenizedOutput_add, sub_eq_add_neg]

/-- Initial `(k - 1)`-prefix `y_past-(x₀)` obtained by dropping the oldest entry of
`y_seq(Δ; x₀)`, i.e. `(y(-(k - 2)Δ; x₀), ..., y(0; x₀))`. -/
noncomputable def pastInitSeq (k : ℕ) (Δ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Fin (k - 1) → EuclideanSpace ℝ (Fin m) :=
  fun j ↦ tokenizedOutput f hf h (-(((k : ℝ) - 2 - (j.1 : ℝ)) * Δ)) x₀

theorem pastInitSeq_def (k : ℕ) (Δ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    pastInitSeq f hf h k Δ x₀ =
      fun j ↦ tokenizedOutput f hf h (-(((k : ℝ) - 2 - (j.1 : ℝ)) * Δ)) x₀ := rfl

@[simp]
theorem pastInitSeq_apply (k : ℕ) (Δ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (j : Fin (k - 1)) :
    pastInitSeq f hf h k Δ x₀ j =
      tokenizedOutput f hf h (-(((k : ℝ) - 2 - (j.1 : ℝ)) * Δ)) x₀ := rfl

theorem pastInitSeq_eq_tail_pastSeq {k : ℕ} (hk : 1 ≤ k) (Δ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (j : Fin (k - 1)) :
    pastInitSeq f hf h k Δ x₀ j = pastSeq f hf h k Δ x₀ ⟨j.1 + 1, by omega⟩ := by
  rw [pastInitSeq_apply, pastSeq_apply]; congr 2; simp only [Nat.cast_add, Nat.cast_one]; ring

theorem snoc_pastInitSeq_eq_measurementSeq {k : ℕ} (hk : 1 ≤ k) (Δ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (i : Fin k) :
    Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin m))
        (pastInitSeq f hf h k Δ x₀) (tokenizedOutput f hf h Δ x₀)
        (Fin.cast (Nat.sub_add_cancel hk).symm i) =
      measurementSeq f hf h k Δ Δ x₀ i := by
  by_cases hi : i.1 < k - 1
  · have hcast : Fin.cast (Nat.sub_add_cancel hk).symm i = Fin.castSucc ⟨i.1, hi⟩ := by ext; rfl
    rw [hcast, Fin.snoc_castSucc, pastInitSeq_apply, measurementSeq_apply]; congr 2; ring
  · have hilast : i.1 = k - 1 := by omega
    have hcast : Fin.cast (Nat.sub_add_cancel hk).symm i = Fin.last (k - 1) := by
      ext; simp [hilast]
    rw [hcast, Fin.snoc_last, measurementSeq_apply]; congr 2
    have hcast_eq : ((i.1 + 1 : ℕ) : ℝ) = (k : ℝ) := congrArg Nat.cast (by omega : i.1 + 1 = k)
    push_cast at hcast_eq
    have hik : (i.1 : ℝ) = (k : ℝ) - 1 := by linarith
    rw [hik]; ring

/-- Forward trajectory history map `Φ(x₀) = (y(0; x₀), y(Δ; x₀), ..., y((k - 1)Δ; x₀))`. -/
noncomputable def trajHistoryMap (k : ℕ) (Δ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Fin k → EuclideanSpace ℝ (Fin m) :=
  fun j ↦ tokenizedOutput f hf h ((j.1 : ℝ) * Δ) x₀

theorem trajHistoryMap_def (k : ℕ) (Δ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    trajHistoryMap f hf h k Δ x₀ =
      fun j ↦ tokenizedOutput f hf h ((j.1 : ℝ) * Δ) x₀ := rfl

@[simp]
theorem trajHistoryMap_apply (k : ℕ) (Δ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (j : Fin k) :
    trajHistoryMap f hf h k Δ x₀ j = tokenizedOutput f hf h ((j.1 : ℝ) * Δ) x₀ := rfl

theorem measurementSeq_eq_trajHistoryMap (k : ℕ) (Δ t : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    measurementSeq f hf h k Δ t x₀ =
      trajHistoryMap f hf h k Δ (flow f hf (t - ((k : ℝ) - 1) * Δ) x₀) := by
  funext j; rw [measurementSeq_apply, trajHistoryMap_apply, ← tokenizedOutput_add]; congr 1; ring

theorem trajHistoryMap_eq_measurementSeq (k : ℕ) (Δ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    trajHistoryMap f hf h k Δ x₀ = measurementSeq f hf h k Δ (((k : ℝ) - 1) * Δ) x₀ := by
  rw [measurementSeq_eq_trajHistoryMap, sub_self, flow_zero]

theorem pastSeq_eq_trajHistoryMap (k : ℕ) (Δ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    pastSeq f hf h k Δ x₀ = trajHistoryMap f hf h k Δ (flow f hf (-(((k : ℝ) - 1) * Δ)) x₀) := by
  rw [pastSeq_def, measurementSeq_eq_trajHistoryMap, zero_sub]

theorem continuous_trajHistoryMap {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hh : Continuous h) (k : ℕ) (Δ : ℝ) : Continuous (trajHistoryMap f hf h k Δ) :=
  continuous_pi fun j ↦ hh.comp (continuous_flow_apply f hf ((j.1 : ℝ) * Δ))

end HistoriesAlgebra

section HistoriesDomain

variable {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
  {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} [hX : IsCompactSmoothDomain X ν]
  {L : ℝ≥0} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  (hf : LipschitzWith L f) (htan : ∀ x ∈ frontier X, ⟪f x, ν x⟫_ℝ = 0)

include hX hf htan in
theorem tokenizedOutput_mem_latentSpace (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ X) (t : ℝ) :
    tokenizedOutput f hf h t x₀ ∈ latentSpace X h :=
  ⟨flow f hf t x₀, flow_mem_of_tangential hf htan hx₀ t, rfl⟩

include hX hf htan in
theorem continuousOn_tokenizedOutput {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hh : ContinuousOn h X) (t : ℝ) : ContinuousOn (tokenizedOutput f hf h t) X :=
  hh.comp (continuous_flow_apply f hf t).continuousOn fun _ hx ↦
    flow_mem_of_tangential hf htan hx t

include hX hf htan in
theorem measurementSeq_mem_pi_latentSpace
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (k : ℕ) (Δ t : ℝ) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ X) :
    measurementSeq f hf h k Δ t x₀ ∈ Set.univ.pi (fun _ : Fin k ↦ latentSpace X h) :=
  fun _ _ ↦ tokenizedOutput_mem_latentSpace hf htan h hx₀ _

include hX hf htan in
theorem continuousOn_measurementSeq {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hh : ContinuousOn h X) (k : ℕ) (Δ t : ℝ) : ContinuousOn (measurementSeq f hf h k Δ t) X :=
  continuousOn_pi.mpr fun _ ↦ continuousOn_tokenizedOutput hf htan hh _

include hX hf htan in
theorem continuousOn_pastSeq {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hh : ContinuousOn h X) (k : ℕ) (Δ : ℝ) : ContinuousOn (pastSeq f hf h k Δ) X :=
  continuousOn_measurementSeq hf htan hh k Δ 0

include hX hf htan in
theorem continuousOn_pastInitSeq {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hh : ContinuousOn h X) (k : ℕ) (Δ : ℝ) : ContinuousOn (pastInitSeq f hf h k Δ) X :=
  continuousOn_pi.mpr fun _ ↦ continuousOn_tokenizedOutput hf htan hh _

include hX hf htan in
theorem continuousOn_trajHistoryMap {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hh : ContinuousOn h X) (k : ℕ) (Δ : ℝ) : ContinuousOn (trajHistoryMap f hf h k Δ) X :=
  continuousOn_pi.mpr fun j ↦ continuousOn_tokenizedOutput hf htan hh ((j.1 : ℝ) * Δ)

include hX hf htan in
theorem isCompact_trajHistoryMap_image {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hh : ContinuousOn h X) (k : ℕ) (Δ : ℝ) : IsCompact (trajHistoryMap f hf h k Δ '' X) :=
  hX.isCompact.image_of_continuousOn (continuousOn_trajHistoryMap hf htan hh k Δ)

include hX hf htan in
theorem isClosed_trajHistoryMap_image {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hh : ContinuousOn h X) (k : ℕ) (Δ : ℝ) : IsClosed (trajHistoryMap f hf h k Δ '' X) :=
  (isCompact_trajHistoryMap_image hf htan hh k Δ).isClosed

include hX hf htan in
theorem measurementSeq_mem_trajHistoryMap_image
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (k : ℕ) (Δ t : ℝ) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ X) :
    measurementSeq f hf h k Δ t x₀ ∈ trajHistoryMap f hf h k Δ '' X := by
  rw [measurementSeq_eq_trajHistoryMap]
  exact ⟨flow f hf (t - ((k : ℝ) - 1) * Δ) x₀, flow_mem_of_tangential hf htan hx₀ _, rfl⟩

include hX hf htan in
theorem trajHistoryMap_image_subset_pi_latentSpace
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k : ℕ) (Δ : ℝ) :
    trajHistoryMap f hf h k Δ '' X ⊆ Set.univ.pi (fun _ : Fin k ↦ latentSpace X h) := by
  rintro _ ⟨x, hx, rfl⟩ j _
  exact tokenizedOutput_mem_latentSpace hf htan h hx ((j.1 : ℝ) * Δ)

end HistoriesDomain

/-! ### Observability and autoregressive latent dynamics (Definition 1) -/

section Observability

/-- Discrete observation time grid `Γ_T = {j * Δ | j : ℕ, j * Δ ≤ T}`. -/
def observabilityGrid (Δ T : ℝ) : Set ℝ :=
  {t : ℝ | ∃ j : ℕ, (j : ℝ) * Δ ≤ T ∧ t = (j : ℝ) * Δ}

theorem observabilityGrid_def (Δ T : ℝ) :
    observabilityGrid Δ T = {t : ℝ | ∃ j : ℕ, (j : ℝ) * Δ ≤ T ∧ t = (j : ℝ) * Δ} := rfl

@[simp]
theorem mem_observabilityGrid_iff {Δ T t : ℝ} :
    t ∈ observabilityGrid Δ T ↔ ∃ j : ℕ, (j : ℝ) * Δ ≤ T ∧ t = (j : ℝ) * Δ := Iff.rfl

theorem mem_observabilityGrid_mul_iff {Δ : ℝ} (hΔ : 0 < Δ) (M : ℕ) {t : ℝ} :
    t ∈ observabilityGrid Δ ((M : ℝ) * Δ) ↔ ∃ j : ℕ, j ≤ M ∧ t = (j : ℝ) * Δ := by
  simp only [mem_observabilityGrid_iff, mul_le_mul_iff_left₀ hΔ, Nat.cast_le]

theorem mem_observabilityGrid_pred_mul_iff {k : ℕ} (hk : 1 ≤ k) {Δ : ℝ} (hΔ : 0 < Δ) {t : ℝ} :
    t ∈ observabilityGrid Δ (((k : ℝ) - 1) * Δ) ↔ ∃ j : Fin k, t = (j.1 : ℝ) * Δ := by
  have hkcast : (((k - 1 : ℕ) : ℝ)) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  rw [← hkcast, mem_observabilityGrid_mul_iff hΔ (k - 1)]
  exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨⟨j, by omega⟩, h⟩, fun ⟨j, h⟩ ↦ ⟨j.1, by omega, h⟩⟩

variable {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  {L : ℝ≥0} (hf : LipschitzWith L f) (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))

/-- Two initial states `x₀` and `x₁` are indistinguishable on `observabilityGrid Δ T` if their
tokenized outputs agree at every grid time `t ∈ observabilityGrid Δ T`. -/
def IsIndistinguishableOn (Δ T : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ t ∈ observabilityGrid Δ T, tokenizedOutput f hf h t x₀ = tokenizedOutput f hf h t x₁

theorem isIndistinguishableOn_def (Δ T : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin n)) :
    IsIndistinguishableOn f hf h Δ T x₀ x₁ =
      ∀ t ∈ observabilityGrid Δ T,
        tokenizedOutput f hf h t x₀ = tokenizedOutput f hf h t x₁ := rfl

theorem isIndistinguishableOn_iff {Δ T : ℝ} {x₀ x₁ : EuclideanSpace ℝ (Fin n)} :
    IsIndistinguishableOn f hf h Δ T x₀ x₁ ↔
      ∀ t ∈ observabilityGrid Δ T,
        tokenizedOutput f hf h t x₀ = tokenizedOutput f hf h t x₁ := Iff.rfl

theorem isIndistinguishableOn_refl (Δ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsIndistinguishableOn f hf h Δ T x₀ x₀ := fun _ _ ↦ rfl

theorem isIndistinguishableOn_symm {Δ T : ℝ} {x₀ x₁ : EuclideanSpace ℝ (Fin n)}
    (H : IsIndistinguishableOn f hf h Δ T x₀ x₁) :
    IsIndistinguishableOn f hf h Δ T x₁ x₀ := fun t ht ↦ (H t ht).symm

/-- Indistinguishable set `I(x₀)` of states in `X` producing the same outputs as `x₀` on
`observabilityGrid Δ T`. -/
def indistinguishableSet (X : Set (EuclideanSpace ℝ (Fin n))) (Δ T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x₁ ∈ X | IsIndistinguishableOn f hf h Δ T x₀ x₁}

theorem indistinguishableSet_def (X : Set (EuclideanSpace ℝ (Fin n))) (Δ T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    indistinguishableSet f hf h X Δ T x₀ =
      {x₁ ∈ X | IsIndistinguishableOn f hf h Δ T x₀ x₁} := rfl

@[simp]
theorem mem_indistinguishableSet_iff {X : Set (EuclideanSpace ℝ (Fin n))} {Δ T : ℝ}
    {x₀ x₁ : EuclideanSpace ℝ (Fin n)} :
    x₁ ∈ indistinguishableSet f hf h X Δ T x₀ ↔
      x₁ ∈ X ∧ IsIndistinguishableOn f hf h Δ T x₀ x₁ := Iff.rfl

theorem self_mem_indistinguishableSet {X : Set (EuclideanSpace ℝ (Fin n))} {Δ T : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ X) :
    x₀ ∈ indistinguishableSet f hf h X Δ T x₀ :=
  ⟨hx₀, isIndistinguishableOn_refl f hf h Δ T x₀⟩

theorem indistinguishableSet_eq_singleton_iff {X : Set (EuclideanSpace ℝ (Fin n))} {Δ T : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ X) :
    indistinguishableSet f hf h X Δ T x₀ = {x₀} ↔
      ∀ x₁ ∈ X, IsIndistinguishableOn f hf h Δ T x₀ x₁ → x₁ = x₀ := by
  constructor
  · intro heq x₁ hx₁ hind
    have hmem : x₁ ∈ indistinguishableSet f hf h X Δ T x₀ := ⟨hx₁, hind⟩
    rwa [heq, Set.mem_singleton_iff] at hmem
  · intro hunique; ext x₁; simp only [mem_indistinguishableSet_iff, Set.mem_singleton_iff]
    refine ⟨fun h1 ↦ hunique x₁ h1.1 h1.2, ?_⟩
    intro hx1; rw [hx1]; exact ⟨hx₀, isIndistinguishableOn_refl f hf h Δ T x₀⟩

theorem indistinguishableSet_eq_singleton_trajHistoryMap_iff
    {X : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ} (hk : 1 ≤ k) {Δ : ℝ} (hΔ : 0 < Δ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ X) :
    indistinguishableSet f hf h X Δ (((k : ℝ) - 1) * Δ) x₀ = {x₀} ↔
      ∀ x₁ ∈ X, trajHistoryMap f hf h k Δ x₁ = trajHistoryMap f hf h k Δ x₀ → x₁ = x₀ := by
  rw [indistinguishableSet_eq_singleton_iff f hf h hx₀]
  refine forall₂_congr fun x₁ _ ↦ ?_
  have hgrid : IsIndistinguishableOn f hf h Δ (((k : ℝ) - 1) * Δ) x₀ x₁ ↔
      trajHistoryMap f hf h k Δ x₁ = trajHistoryMap f hf h k Δ x₀ := by
    rw [isIndistinguishableOn_iff]
    constructor
    · intro hind; funext j
      exact (hind ((j.1 : ℝ) * Δ) ((mem_observabilityGrid_pred_mul_iff hk hΔ).mpr ⟨j, rfl⟩)).symm
    · intro heq t ht
      rcases (mem_observabilityGrid_pred_mul_iff hk hΔ).mp ht with ⟨j, rfl⟩
      exact (congrFun heq j).symm
  rw [hgrid]

/-- Pointwise observability (Definition 1(i)): for every initial state `x₀ ∈ X`, there exist
`Δ > 0` and `M : ℕ` with `0 < M` (`T = M * Δ > 0`) such that `I(x₀) = {x₀}`. -/
def IsObservable (X : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x₀ ∈ X, ∃ (Δ : ℝ) (M : ℕ), 0 < Δ ∧ 0 < M ∧
    indistinguishableSet f hf h X Δ ((M : ℝ) * Δ) x₀ = {x₀}

theorem isObservable_def (X : Set (EuclideanSpace ℝ (Fin n))) :
    IsObservable f hf h X =
      (∀ x₀ ∈ X, ∃ (Δ : ℝ) (M : ℕ), 0 < Δ ∧ 0 < M ∧
        indistinguishableSet f hf h X Δ ((M : ℝ) * Δ) x₀ = {x₀}) := rfl

theorem isObservable_iff {X : Set (EuclideanSpace ℝ (Fin n))} :
    IsObservable f hf h X ↔
      ∀ x₀ ∈ X, ∃ (Δ T : ℝ) (M : ℕ), 0 < Δ ∧ 0 < T ∧ 0 < M ∧ T = (M : ℝ) * Δ ∧
        indistinguishableSet f hf h X Δ T x₀ = {x₀} := by
  refine forall₂_congr fun x₀ _ ↦ ⟨?_, ?_⟩
  · rintro ⟨Δ, M, hΔ, hM, hind⟩
    exact ⟨Δ, (M : ℝ) * Δ, M, hΔ, mul_pos (Nat.cast_pos.mpr hM) hΔ, hM, rfl, hind⟩
  · rintro ⟨Δ, _, M, hΔ, _, hM, rfl, hind⟩; exact ⟨Δ, M, hΔ, hM, hind⟩

/-- Autoregressive latent dynamics (Definition 1(ii)) with history length `k ≥ 1` and time step
`Δ > 0`: a map `g` carrying `Y^k` into `Y = latentSpace X h` such that `g(y_seq(t)) = y(t + Δ)`
along every trajectory starting in `X`. -/
def IsAutoregressiveDynamics (X : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) (Δ : ℝ)
    (g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)) : Prop :=
  1 ≤ k ∧ 0 < Δ ∧
    Set.MapsTo g (Set.univ.pi fun _ : Fin k ↦ latentSpace X h) (latentSpace X h) ∧
    ∀ x₀ ∈ X, ∀ t : ℝ,
      g (measurementSeq f hf h k Δ t x₀) = tokenizedOutput f hf h (t + Δ) x₀

theorem isAutoregressiveDynamics_def (X : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) (Δ : ℝ)
    (g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)) :
    IsAutoregressiveDynamics f hf h X k Δ g =
      (1 ≤ k ∧ 0 < Δ ∧
        Set.MapsTo g (Set.univ.pi fun _ : Fin k ↦ latentSpace X h) (latentSpace X h) ∧
        ∀ x₀ ∈ X, ∀ t : ℝ,
          g (measurementSeq f hf h k Δ t x₀) = tokenizedOutput f hf h (t + Δ) x₀) := rfl

theorem isAutoregressiveDynamics_iff {X : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ} {Δ : ℝ}
    {g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)} :
    IsAutoregressiveDynamics f hf h X k Δ g ↔
      1 ≤ k ∧ 0 < Δ ∧
        Set.MapsTo g (Set.univ.pi fun _ : Fin k ↦ latentSpace X h) (latentSpace X h) ∧
        ∀ x₀ ∈ X, ∀ t : ℝ,
          g (measurementSeq f hf h k Δ t x₀) = tokenizedOutput f hf h (t + Δ) x₀ := Iff.rfl

end Observability

/-! ### Counterexample to Definition 1(i) implying Definition 1(ii) -/

section Counterexample

/-- Counterexample state space `closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1`. -/
noncomputable def counterexampleDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall 0 1

/-- Planar quarter-turn rotation `(-x₂, x₁)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def counterexampleRot : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![-x.ofLp 1, x.ofLp 0]
      map_add' := fun x y ↦ by
        ext i; fin_cases i
        · simp; ring
        · simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }

@[simp]
theorem counterexampleRot_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    (counterexampleRot x).ofLp 0 = -x.ofLp 1 := rfl

@[simp]
theorem counterexampleRot_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    (counterexampleRot x).ofLp 1 = x.ofLp 0 := rfl

private lemma norm_counterexampleRot (x : EuclideanSpace ℝ (Fin 2)) :
    ‖counterexampleRot x‖ = ‖x‖ := by
  have hsq : ‖counterexampleRot x‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
      counterexampleRot_apply_zero, counterexampleRot_apply_one, neg_sq]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma inner_counterexampleRot_self (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪counterexampleRot x, x⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Fin.sum_univ_two, star_trivial,
    counterexampleRot_apply_zero, counterexampleRot_apply_one]; ring

/-- Counterexample vector field `f(x₁, x₂) = (‖x‖² / (1 + ‖x‖²)) • (-x₂, x₁)`. -/
noncomputable def counterexampleField (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (‖x‖ ^ 2 / (1 + ‖x‖ ^ 2)) • counterexampleRot x

theorem counterexampleField_def (x : EuclideanSpace ℝ (Fin 2)) :
    counterexampleField x = (‖x‖ ^ 2 / (1 + ‖x‖ ^ 2)) • counterexampleRot x := rfl

/-- The counterexample vector field is globally `3`-Lipschitz on `EuclideanSpace ℝ (Fin 2)`. -/
theorem lipschitzWith_counterexampleField : LipschitzWith 3 counterexampleField := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  set a : ℝ := ‖x‖; set b : ℝ := ‖y‖
  set wx : ℝ := a ^ 2 / (1 + a ^ 2); set wy : ℝ := b ^ 2 / (1 + b ^ 2)
  have hsplit : counterexampleField x - counterexampleField y =
      wx • counterexampleRot (x - y) + (wx - wy) • counterexampleRot y := by
    simp only [counterexampleField_def, map_sub, smul_sub, sub_smul]; abel
  have hterm1 : ‖wx • counterexampleRot (x - y)‖ ≤ 1 * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg a) (by positivity)),
      norm_counterexampleRot]
    exact mul_le_mul_of_nonneg_right
      ((div_le_one (by positivity : 0 < 1 + a ^ 2)).mpr (by linarith)) (norm_nonneg _)
  have hdiff : (wx - wy) * b = (a - b) * ((a * b + b ^ 2) / ((1 + a ^ 2) * (1 + b ^ 2))) := by
    have ha1 : (1 + a ^ 2) ≠ 0 := by positivity
    have hb1 : (1 + b ^ 2) ≠ 0 := by positivity
    dsimp only [wx, wy]; field_simp; ring
  have hfrac_nn : 0 ≤ (a * b + b ^ 2) / ((1 + a ^ 2) * (1 + b ^ 2)) :=
    div_nonneg (add_nonneg (mul_nonneg (norm_nonneg x) (norm_nonneg y)) (sq_nonneg b))
      (by positivity)
  have hfrac_le : (a * b + b ^ 2) / ((1 + a ^ 2) * (1 + b ^ 2)) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]
  have hterm2 : ‖(wx - wy) • counterexampleRot y‖ ≤ 2 * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, norm_counterexampleRot, ← abs_of_nonneg (norm_nonneg y),
      ← abs_mul, hdiff, abs_mul, abs_of_nonneg hfrac_nn]
    calc |a - b| * ((a * b + b ^ 2) / ((1 + a ^ 2) * (1 + b ^ 2))) ≤ |a - b| * 2 :=
          mul_le_mul_of_nonneg_left hfrac_le (abs_nonneg _)
      _ = 2 * |a - b| := mul_comm _ _
      _ ≤ 2 * ‖x - y‖ := mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (by norm_num)
  rw [dist_eq_norm, dist_eq_norm, hsplit]
  simpa only [NNReal.coe_ofNat] using ((norm_add_le _ _).trans (add_le_add hterm1 hterm2)).trans_eq
    (by ring)

theorem counterexampleField_tangential :
    ∀ x ∈ frontier counterexampleDomain, ⟪counterexampleField x, x⟫_ℝ = 0 := fun x _ ↦ by
  rw [counterexampleField_def, real_inner_smul_left, inner_counterexampleRot_self, mul_zero]

/-- Counterexample tokenizer `h(x₁, x₂) = (‖x‖, max 0 x₁)`. -/
noncomputable def counterexampleOutput (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![‖x‖, max 0 (x.ofLp 0)]

@[simp]
theorem counterexampleOutput_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    (counterexampleOutput x).ofLp 0 = ‖x‖ := rfl

@[simp]
theorem counterexampleOutput_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    (counterexampleOutput x).ofLp 1 = max 0 (x.ofLp 0) := rfl

theorem continuous_counterexampleOutput : Continuous counterexampleOutput := by
  let e : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap
  have hcoord0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0 :=
    (continuous_apply 0).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).continuous
  exact e.continuous.comp (continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_norm
    · exact continuous_const.max hcoord0)

private noncomputable def rotVec (r θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]

private lemma rotVec_apply_zero (r θ : ℝ) : (rotVec r θ).ofLp 0 = r * Real.cos θ := rfl
private lemma rotVec_apply_one (r θ : ℝ) : (rotVec r θ).ofLp 1 = r * Real.sin θ := rfl

private lemma norm_sq_rotVec (r θ : ℝ) : ‖rotVec r θ‖ ^ 2 = r ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
    rotVec_apply_zero, rotVec_apply_one]
  calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
      = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

private lemma norm_rotVec_of_nonneg {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖rotVec r θ‖ = r :=
  (sq_eq_sq₀ (norm_nonneg _) hr).mp (norm_sq_rotVec r θ)

private lemma rotVec_mem_counterexampleDomain {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (θ : ℝ) :
    rotVec r θ ∈ counterexampleDomain := by
  rwa [counterexampleDomain, Metric.mem_closedBall, dist_zero_right, norm_rotVec_of_nonneg hr0]

private lemma exists_rotVec_eq (x : EuclideanSpace ℝ (Fin 2)) : ∃ θ : ℝ, x = rotVec ‖x‖ θ := by
  set z : ℂ := ⟨x.ofLp 0, x.ofLp 1⟩
  have hz_norm : ‖z‖ = ‖x‖ := by
    have hsq : ‖z‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, z, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two,
        Real.norm_eq_abs, sq_abs]; ring
    exact (sq_eq_sq₀ (norm_nonneg z) (norm_nonneg x)).mp hsq
  refine ⟨Complex.arg z, ?_⟩; ext i; fin_cases i
  · simpa [rotVec_apply_zero, hz_norm, z] using (Complex.norm_mul_cos_arg z).symm
  · simpa [rotVec_apply_one, hz_norm, z] using (Complex.norm_mul_sin_arg z).symm

private lemma flow_counterexampleField_rotVec (r θ t : ℝ) :
    flow counterexampleField lipschitzWith_counterexampleField t (rotVec r θ) =
      rotVec r (θ + (r ^ 2 / (1 + r ^ 2)) * t) := by
  set ω : ℝ := r ^ 2 / (1 + r ^ 2)
  set γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ rotVec r (θ + ω * s)
  have heq := ODE.eq_globalSolution counterexampleField lipschitzWith_counterexampleField
    (γ := γ) fun s ↦ by
      let e : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap
      have harg : HasDerivAt (fun u : ℝ ↦ θ + ω * u) ω s := by
        simpa using ((hasDerivAt_id s).const_mul ω).const_add θ
      have h0 : HasDerivAt (fun u : ℝ ↦ r * Real.cos (θ + ω * u))
          (ω * (-(r * Real.sin (θ + ω * s)))) s := by
        simpa [Function.comp_def, mul_comm, mul_assoc, mul_left_comm] using
          ((Real.hasDerivAt_cos (θ + ω * s)).comp s harg).const_mul r
      have h1 : HasDerivAt (fun u : ℝ ↦ r * Real.sin (θ + ω * u))
          (ω * (r * Real.cos (θ + ω * s))) s := by
        simpa [Function.comp_def, mul_comm, mul_assoc, mul_left_comm] using
          ((Real.hasDerivAt_sin (θ + ω * s)).comp s harg).const_mul r
      have hpi : HasDerivAt (fun u : ℝ ↦ ![r * Real.cos (θ + ω * u), r * Real.sin (θ + ω * u)])
          ![ω * (-(r * Real.sin (θ + ω * s))), ω * (r * Real.cos (θ + ω * s))] s :=
        hasDerivAt_pi.mpr fun i ↦ by fin_cases i <;> assumption
      have hcomp := e.hasFDerivAt.comp_hasDerivAt s hpi
      refine hcomp.congr_deriv ?_; ext i; fin_cases i
      · simp [counterexampleField_def, γ, norm_sq_rotVec, ω, rotVec_apply_one, e]
      · simp [counterexampleField_def, γ, norm_sq_rotVec, ω, rotVec_apply_zero, e]
  have ht := congrFun heq t; rw [show γ 0 = rotVec r θ by simp [γ]] at ht; exact ht.symm

private lemma eq_of_max_zero_eq {a b : ℝ}
    (hpos : max 0 a = max 0 b) (hneg : max 0 (-a) = max 0 (-b)) : a = b := by
  have hdiff (u : ℝ) : max 0 u - max 0 (-u) = u := by
    rcases le_total 0 u with h | h
    · simp [max_eq_right h, max_eq_left (neg_nonpos.mpr h)]
    · simp [max_eq_left h, max_eq_right (neg_nonneg.mpr h)]
  linarith [hdiff a, hdiff b]

/-- The counterexample `(counterexampleField, counterexampleOutput)` is pointwise observable on
`counterexampleDomain` in the sense of Definition 1(i). -/
theorem isObservable_counterexample :
    IsObservable counterexampleField lipschitzWith_counterexampleField
      counterexampleOutput counterexampleDomain := by
  intro x₀ hx₀
  by_cases hx0 : x₀ = 0
  · subst hx0; refine ⟨1, 1, one_pos, Nat.one_pos, ?_⟩
    rw [indistinguishableSet_eq_singleton_iff _ _ _ hx₀]
    intro x₁ _ hind
    have h0 := hind 0 ((mem_observabilityGrid_mul_iff one_pos 1).mpr ⟨0, by norm_num, by simp⟩)
    have hnorm : ‖x₁‖ = ‖(0 : EuclideanSpace ℝ (Fin 2))‖ := by
      simpa [tokenizedOutput_zero, counterexampleOutput_apply_zero] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0.symm
    rwa [norm_zero, norm_eq_zero] at hnorm
  · set r : ℝ := ‖x₀‖
    have hr : 0 < r := norm_pos_iff.mpr hx0
    set ω₀ : ℝ := r ^ 2 / (1 + r ^ 2)
    have hω₀ : 0 < ω₀ := div_pos (sq_pos_of_pos hr) (by positivity)
    set Δ : ℝ := Real.pi / (2 * ω₀)
    have hΔ : 0 < Δ := div_pos Real.pi_pos (by positivity)
    refine ⟨Δ, 3, hΔ, by norm_num, ?_⟩
    rw [indistinguishableSet_eq_singleton_iff _ _ _ hx₀]
    intro x₁ _ hind
    rcases exists_rotVec_eq x₀ with ⟨θ₀, hθ₀⟩
    have h0 := hind 0 ((mem_observabilityGrid_mul_iff hΔ 3).mpr ⟨0, by norm_num, by simp⟩)
    have hnorm₁ : ‖x₁‖ = r := by
      simpa [tokenizedOutput_zero, counterexampleOutput_apply_zero] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0.symm
    rcases exists_rotVec_eq x₁ with ⟨θ₁, hθ₁⟩
    rw [hnorm₁] at hθ₁
    have hstep : ∀ j : ℕ, j ≤ 3 →
        max 0 (r * Real.cos (θ₀ + (j : ℝ) * (Real.pi / 2))) =
          max 0 (r * Real.cos (θ₁ + (j : ℝ) * (Real.pi / 2))) := fun j hj ↦ by
      have hj_eq := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1)
        (hind _ ((mem_observabilityGrid_mul_iff hΔ 3).mpr ⟨j, hj, rfl⟩))
      have hωΔ : ω₀ * ((j : ℝ) * Δ) = (j : ℝ) * (Real.pi / 2) := by dsimp only [Δ]; field_simp
      have hfl0 : flow counterexampleField lipschitzWith_counterexampleField ((j : ℝ) * Δ) x₀ =
          rotVec r (θ₀ + (j : ℝ) * (Real.pi / 2)) := by
        conv_lhs => rw [hθ₀]; rw [flow_counterexampleField_rotVec]; simp only [r, ω₀, hωΔ]
      have hfl1 : flow counterexampleField lipschitzWith_counterexampleField ((j : ℝ) * Δ) x₁ =
          rotVec r (θ₁ + (j : ℝ) * (Real.pi / 2)) := by
        conv_lhs => rw [hθ₁]; rw [flow_counterexampleField_rotVec]; simp only [r, ω₀, hωΔ]
      simpa only [tokenizedOutput_def, hfl0, hfl1, counterexampleOutput_apply_one,
        rotVec_apply_zero] using hj_eq
    have he0 := hstep 0 (by norm_num)
    have he1 := hstep 1 (by norm_num)
    have he2 := hstep 2 (by norm_num)
    have he3 := hstep 3 (by norm_num)
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul, Nat.cast_ofNat] at *
    have hc2 (α : ℝ) : Real.cos (α + 2 * (Real.pi / 2)) = -Real.cos α := by
      rw [show α + 2 * (Real.pi / 2) = α + Real.pi by ring, Real.cos_add_pi]
    have hc3 (α : ℝ) : Real.cos (α + 3 * (Real.pi / 2)) = Real.sin α := by
      rw [show α + 3 * (Real.pi / 2) = (α + Real.pi) + Real.pi / 2 by ring,
        Real.cos_add_pi_div_two, Real.sin_add_pi, neg_neg]
    rw [Real.cos_add_pi_div_two, Real.cos_add_pi_div_two] at he1
    rw [hc2, hc2] at he2; rw [hc3, hc3] at he3
    have hcos_eq := eq_of_max_zero_eq he0.symm (by simpa [mul_neg] using he2.symm)
    have hsin_eq := eq_of_max_zero_eq he3.symm (by simpa [mul_neg] using he1.symm)
    rw [hθ₁, hθ₀]; ext i; fin_cases i <;> [exact hcos_eq; exact hsin_eq]

private lemma counterexampleOutput_rotVec_of_angle_mem {r θ : ℝ} (hr : 0 ≤ r)
    (h1 : Real.pi / 2 ≤ θ) (h2 : θ ≤ 3 * Real.pi / 2) :
    counterexampleOutput (rotVec r θ) = WithLp.toLp 2 ![r, 0] := by
  have hcos : Real.cos θ ≤ 0 := by
    rw [← sub_add_cancel θ Real.pi, Real.cos_add_pi]
    exact neg_nonpos.mpr (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
  have hmul : r * Real.cos θ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr hcos
  ext i; fin_cases i
  · change (counterexampleOutput (rotVec r θ)).ofLp 0 = r
    rw [counterexampleOutput_apply_zero, norm_rotVec_of_nonneg hr]
  · change (counterexampleOutput (rotVec r θ)).ofLp 1 = 0
    rw [counterexampleOutput_apply_one, rotVec_apply_zero, max_eq_left hmul]

/-- No fixed-`(k, Δ)` autoregressive dynamics exists for the counterexample system. -/
theorem not_exists_autoregressive_counterexample :
    ¬ ∃ (k : ℕ) (Δ : ℝ)
        (g : (Fin k → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2)),
      IsAutoregressiveDynamics counterexampleField lipschitzWith_counterexampleField
        counterexampleOutput counterexampleDomain k Δ g := by
  rintro ⟨k, Δ, g, hk, hΔ, _, hg⟩
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  set r : ℝ := min 1 (Real.sqrt (Real.pi / (8 * (k : ℝ) * Δ)))
  have hrad_pos : 0 < Real.pi / (8 * (k : ℝ) * Δ) := div_pos Real.pi_pos (by positivity)
  have hr_pos : 0 < r := lt_min one_pos (Real.sqrt_pos.mpr hrad_pos)
  have hr_le_one : r ≤ 1 := min_le_left _ _
  have hr_sq_le : r ^ 2 ≤ Real.pi / (8 * (k : ℝ) * Δ) := by
    have hsq := pow_le_pow_left₀ hr_pos.le (min_le_right 1 _) 2
    rwa [Real.sq_sqrt hrad_pos.le] at hsq
  set ω : ℝ := r ^ 2 / (1 + r ^ 2)
  have hω_pos : 0 < ω := div_pos (sq_pos_of_pos hr_pos) (by positivity)
  have hω_le : ω ≤ r ^ 2 := div_le_self (sq_nonneg r) (by linarith [sq_nonneg r])
  set α : ℝ := ω * Δ
  have hα_pos : 0 < α := mul_pos hω_pos hΔ
  have hkα_le : (k : ℝ) * α ≤ Real.pi / 8 := by
    calc (k : ℝ) * α = (k : ℝ) * (ω * Δ) := rfl
      _ ≤ (k : ℝ) * (r ^ 2 * Δ) := by gcongr
      _ ≤ (k : ℝ) * (Real.pi / (8 * (k : ℝ) * Δ) * Δ) := by gcongr
      _ = Real.pi / 8 := by field_simp
  have hα_le : α ≤ Real.pi / 8 := by nlinarith [hk1, hα_pos, hkα_le]
  set x₁ : EuclideanSpace ℝ (Fin 2) := rotVec r (3 * Real.pi / 2 - α / 2)
  set x₂ : EuclideanSpace ℝ (Fin 2) := rotVec r Real.pi
  have hx₁ : x₁ ∈ counterexampleDomain := rotVec_mem_counterexampleDomain hr_pos.le hr_le_one _
  have hx₂ : x₂ ∈ counterexampleDomain := rotVec_mem_counterexampleDomain hr_pos.le hr_le_one _
  have hseq : measurementSeq counterexampleField lipschitzWith_counterexampleField
      counterexampleOutput k Δ 0 x₁ =
      measurementSeq counterexampleField lipschitzWith_counterexampleField
        counterexampleOutput k Δ 0 x₂ := by
    funext j
    have hm_nn : 0 ≤ (k : ℝ) - 1 - (j.1 : ℝ) := by
      have : (j.1 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast j.isLt
      linarith
    have hm_le : (k : ℝ) - 1 - (j.1 : ℝ) ≤ (k : ℝ) - 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) j.1]
    have hfl1 : flow counterexampleField lipschitzWith_counterexampleField
        (0 - (((k : ℝ) - 1 - (j.1 : ℝ)) * Δ)) x₁ =
        rotVec r (3 * Real.pi / 2 - α / 2 - ((k : ℝ) - 1 - (j.1 : ℝ)) * α) := by
      dsimp only [x₁]; rw [flow_counterexampleField_rotVec]; simp only [ω, α]; congr 1; ring
    have hfl2 : flow counterexampleField lipschitzWith_counterexampleField
        (0 - (((k : ℝ) - 1 - (j.1 : ℝ)) * Δ)) x₂ =
        rotVec r (Real.pi - ((k : ℝ) - 1 - (j.1 : ℝ)) * α) := by
      dsimp only [x₂]; rw [flow_counterexampleField_rotVec]; simp only [ω, α]; congr 1; ring
    have hu1_lo : Real.pi / 2 ≤ 3 * Real.pi / 2 - α / 2 - ((k : ℝ) - 1 - (j.1 : ℝ)) * α := by
      have : (((k : ℝ) - 1 - (j.1 : ℝ)) + 1 / 2) * α ≤ (k : ℝ) * α := by nlinarith [hα_pos]
      linarith [Real.pi_pos]
    have hu1_hi : 3 * Real.pi / 2 - α / 2 - ((k : ℝ) - 1 - (j.1 : ℝ)) * α ≤
        3 * Real.pi / 2 := by nlinarith [hα_pos]
    have hu2_lo : Real.pi / 2 ≤ Real.pi - ((k : ℝ) - 1 - (j.1 : ℝ)) * α := by
      have : ((k : ℝ) - 1 - (j.1 : ℝ)) * α ≤ (k : ℝ) * α := by nlinarith [hα_pos]
      linarith [Real.pi_pos]
    have hu2_hi : Real.pi - ((k : ℝ) - 1 - (j.1 : ℝ)) * α ≤ 3 * Real.pi / 2 := by
      have : 0 ≤ ((k : ℝ) - 1 - (j.1 : ℝ)) * α := mul_nonneg hm_nn hα_pos.le
      linarith [Real.pi_pos]
    rw [measurementSeq_apply, measurementSeq_apply, tokenizedOutput_def, tokenizedOutput_def,
      hfl1, hfl2, counterexampleOutput_rotVec_of_angle_mem hr_pos.le hu1_lo hu1_hi,
      counterexampleOutput_rotVec_of_angle_mem hr_pos.le hu2_lo hu2_hi]
  have hout_eq : tokenizedOutput counterexampleField lipschitzWith_counterexampleField
      counterexampleOutput (0 + Δ) x₁ =
      tokenizedOutput counterexampleField lipschitzWith_counterexampleField
        counterexampleOutput (0 + Δ) x₂ := by
    rw [← hg x₁ hx₁ 0, ← hg x₂ hx₂ 0, hseq]
  have hsin_pos : 0 < r * Real.sin (α / 2) :=
    mul_pos hr_pos (Real.sin_pos_of_pos_of_lt_pi (half_pos hα_pos) (by linarith [Real.pi_pos]))
  have hout1 : (tokenizedOutput counterexampleField lipschitzWith_counterexampleField
      counterexampleOutput (0 + Δ) x₁).ofLp 1 = r * Real.sin (α / 2) := by
    have hfl : flow counterexampleField lipschitzWith_counterexampleField (0 + Δ) x₁ =
        rotVec r (3 * Real.pi / 2 + α / 2) := by
      dsimp only [x₁]; rw [flow_counterexampleField_rotVec]; simp only [ω, α]; congr 1; ring
    rw [tokenizedOutput_def, hfl, counterexampleOutput_apply_one, rotVec_apply_zero,
      show 3 * Real.pi / 2 + α / 2 = (α / 2 + Real.pi) + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two, Real.sin_add_pi, neg_neg]
    exact max_eq_right hsin_pos.le
  have hout2 : (tokenizedOutput counterexampleField lipschitzWith_counterexampleField
      counterexampleOutput (0 + Δ) x₂).ofLp 1 = 0 := by
    have hfl : flow counterexampleField lipschitzWith_counterexampleField (0 + Δ) x₂ =
        rotVec r (Real.pi + α) := by
      dsimp only [x₂]; rw [flow_counterexampleField_rotVec]; simp only [ω, α]; congr 1; ring
    rw [tokenizedOutput_def, hfl, counterexampleOutput_apply_one, rotVec_apply_zero,
      add_comm Real.pi α, Real.cos_add_pi]
    have hcos_pos : 0 < Real.cos α :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
    exact max_eq_left (by nlinarith [hr_pos.le])
  have hcomp := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hout_eq
  rw [hout1, hout2] at hcomp; linarith

/-- **Counterexample showing Definition 1(i) does not imply Definition 1(ii)**: on
`counterexampleDomain`, `counterexampleField` is globally Lipschitz and boundary tangential,
`counterexampleOutput` is continuous, `(counterexampleField, counterexampleOutput)` is pointwise
observable in Definition 1(i), yet no autoregressive latent dynamics exists for any `(k, Δ)`. -/
theorem lemmaRecon_counterexample :
    IsCompactSmoothDomain counterexampleDomain id ∧
      LipschitzWith 3 counterexampleField ∧
      (∀ x ∈ frontier counterexampleDomain, ⟪counterexampleField x, id x⟫_ℝ = 0) ∧
      Continuous counterexampleOutput ∧
      IsObservable counterexampleField lipschitzWith_counterexampleField
        counterexampleOutput counterexampleDomain ∧
      ¬ ∃ (k : ℕ) (Δ : ℝ)
          (g : (Fin k → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2)),
        IsAutoregressiveDynamics counterexampleField lipschitzWith_counterexampleField
          counterexampleOutput counterexampleDomain k Δ g :=
  ⟨instIsCompactSmoothDomainClosedBallFinTwo, lipschitzWith_counterexampleField,
    counterexampleField_tangential, continuous_counterexampleOutput,
    isObservable_counterexample, not_exists_autoregressive_counterexample⟩

end Counterexample

/-! ### Repaired Lemma 2: continuous reconstruction and uniform observability -/

section RepairedLemma

variable {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
  {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} [hX : IsCompactSmoothDomain X ν]
  {L : ℝ≥0} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  (hf : LipschitzWith L f) (htan : ∀ x ∈ frontier X, ⟪f x, ν x⟫_ℝ = 0)
  {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hh : ContinuousOn h X)

include hX hf htan hh in
/-- **Repaired Lemma 2 (via continuous reconstruction map `G`)**: if `G` is continuous on
`(latentSpace X h)^k`, maps `(latentSpace X h)^k` into `X`, and reconstructs `G(y_seq(t)) = x(t)`
along every trajectory starting in `X`, then `g := h ∘ timeStepFlow f hf Δ ∘ G` is continuous on
`(latentSpace X h)^k` and defines an autoregressive latent dynamics. -/
theorem exists_continuous_autoregressiveDynamics_of_reconstruct
    {k : ℕ} (hk : 1 ≤ k) {Δ : ℝ} (hΔ : 0 < Δ)
    {G : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin n)}
    (hGc : ContinuousOn G (Set.univ.pi fun _ : Fin k ↦ latentSpace X h))
    (hGX : Set.MapsTo G (Set.univ.pi fun _ : Fin k ↦ latentSpace X h) X)
    (hG : ∀ x₀ ∈ X, ∀ t : ℝ, G (measurementSeq f hf h k Δ t x₀) = flow f hf t x₀) :
    ContinuousOn (h ∘ timeStepFlow f hf Δ ∘ G)
        (Set.univ.pi fun _ : Fin k ↦ latentSpace X h) ∧
      IsAutoregressiveDynamics f hf h X k Δ (h ∘ timeStepFlow f hf Δ ∘ G) := by
  refine ⟨?_, hk, hΔ, ?_, ?_⟩
  · exact hh.comp ((continuous_timeStepFlow f hf Δ).continuousOn.comp hGc hGX) fun y hy ↦
      timeStepFlow_mem_of_tangential hf htan (hGX hy) Δ
  · intro y hy
    exact ⟨timeStepFlow f hf Δ (G y), timeStepFlow_mem_of_tangential hf htan (hGX hy) Δ, rfl⟩
  · intro x₀ hx₀ t
    simp only [Function.comp_apply, hG x₀ hx₀ t, timeStepFlow_def, ← flow_add, tokenizedOutput_def]

/-- Under uniform `(k, Δ)` observability on a compact smooth domain `X`, `trajHistoryMap` induces
a homeomorphism `↥X ≃ₜ ↥(trajHistoryMap f hf h k Δ '' X)`. -/
noncomputable def trajHistoryMapHomeomorph
    {k : ℕ} (hk : 1 ≤ k) {Δ : ℝ} (hΔ : 0 < Δ)
    (hunif : ∀ x₀ ∈ X, indistinguishableSet f hf h X Δ (((k : ℝ) - 1) * Δ) x₀ = {x₀}) :
    ↥X ≃ₜ ↥(trajHistoryMap f hf h k Δ '' X) := by
  classical
  have hinj : Set.InjOn (trajHistoryMap f hf h k Δ) X := fun x₁ hx₁ x₀ hx₀ heq ↦
    (indistinguishableSet_eq_singleton_trajHistoryMap_iff f hf h hk hΔ hx₀).mp
      (hunif x₀ hx₀) x₁ hx₁ heq
  have : CompactSpace ↥X := isCompact_iff_compactSpace.mp hX.isCompact
  let φ : ↥X ≃ ↥(trajHistoryMap f hf h k Δ '' X) :=
    Equiv.ofBijective
      (fun x : ↥X ↦ ⟨trajHistoryMap f hf h k Δ x.1, x.1, x.2, rfl⟩)
      ⟨fun x₁ x₂ heq ↦ Subtype.ext (hinj x₁.2 x₂.2 (congrArg Subtype.val heq)),
        fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  have hcont : Continuous φ :=
    (continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_trajHistoryMap hf htan hh k Δ)).subtype_mk _
  exact hcont.homeoOfEquivCompactToT2

@[simp]
theorem trajHistoryMapHomeomorph_apply
    {k : ℕ} (hk : 1 ≤ k) {Δ : ℝ} (hΔ : 0 < Δ)
    (hunif : ∀ x₀ ∈ X, indistinguishableSet f hf h X Δ (((k : ℝ) - 1) * Δ) x₀ = {x₀})
    (x : ↥X) :
    (trajHistoryMapHomeomorph hf htan hh hk hΔ hunif x :
        Fin k → EuclideanSpace ℝ (Fin m)) = trajHistoryMap f hf h k Δ x.1 := rfl

@[simp]
theorem trajHistoryMapHomeomorph_symm_apply
    {k : ℕ} (hk : 1 ≤ k) {Δ : ℝ} (hΔ : 0 < Δ)
    (hunif : ∀ x₀ ∈ X, indistinguishableSet f hf h X Δ (((k : ℝ) - 1) * Δ) x₀ = {x₀})
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) :
    (trajHistoryMapHomeomorph hf htan hh hk hΔ hunif).symm
        ⟨trajHistoryMap f hf h k Δ x, x, hx, rfl⟩ = ⟨x, hx⟩ :=
  (trajHistoryMapHomeomorph hf htan hh hk hΔ hunif).symm_apply_apply ⟨x, hx⟩

include hX hf htan hh in
/-- **Repaired Lemma 2 (via uniform `(k, Δ)` observability)**: if `1 ≤ k`, `0 < Δ`, and every
`x₀ ∈ X` has singleton indistinguishable set on the `(k - 1)Δ` grid, then there exists an
autoregressive latent dynamics `g` that is continuous on `trajHistoryMap f hf h k Δ '' X`. -/
theorem exists_autoregressiveDynamics_of_uniformObservable
    {k : ℕ} (hk : 1 ≤ k) {Δ : ℝ} (hΔ : 0 < Δ)
    (hunif : ∀ x₀ ∈ X, indistinguishableSet f hf h X Δ (((k : ℝ) - 1) * Δ) x₀ = {x₀}) :
    ∃ g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m),
      ContinuousOn g (trajHistoryMap f hf h k Δ '' X) ∧
      IsAutoregressiveDynamics f hf h X k Δ g := by
  classical
  by_cases hXne : X.Nonempty
  · rcases hXne with ⟨x_base, hx_base⟩
    set K : Set (Fin k → EuclideanSpace ℝ (Fin m)) := trajHistoryMap f hf h k Δ '' X
    let e := trajHistoryMapHomeomorph hf htan hh hk hΔ hunif
    have he_symm (z : EuclideanSpace ℝ (Fin n)) (hz : z ∈ X) :
        e.symm ⟨trajHistoryMap f hf h k Δ z, z, hz, rfl⟩ = ⟨z, hz⟩ := e.symm_apply_apply ⟨z, hz⟩
    let g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m) :=
      fun y ↦ if hy : y ∈ K then h (flow f hf ((k : ℝ) * Δ) (e.symm ⟨y, hy⟩).1) else h x_base
    refine ⟨g, ?_, hk, hΔ, ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have hrest : K.domRestrict g = fun y : ↥K ↦ h (flow f hf ((k : ℝ) * Δ) (e.symm y).1) := by
        funext y; exact dite_eq_left_of_eq_true (eq_true y.2)
      rw [hrest]
      exact hh.comp_continuous ((continuous_flow_apply f hf ((k : ℝ) * Δ)).comp
        (continuous_subtype_val.comp e.symm.continuous))
        fun y ↦ flow_mem_of_tangential hf htan (e.symm y).2 _
    · intro y _
      by_cases hy : y ∈ K
      · rw [show g y = h (flow f hf ((k : ℝ) * Δ) (e.symm ⟨y, hy⟩).1) from
          dite_eq_left_of_eq_true (eq_true hy)]
        exact ⟨_, flow_mem_of_tangential hf htan (e.symm ⟨y, hy⟩).2 _, rfl⟩
      · rw [show g y = h x_base from dite_eq_right_of_eq_false (eq_false hy)]
        exact ⟨x_base, hx_base, rfl⟩
    · intro x₀ hx₀ t
      set z : EuclideanSpace ℝ (Fin n) := flow f hf (t - ((k : ℝ) - 1) * Δ) x₀
      have hz : z ∈ X := flow_mem_of_tangential hf htan hx₀ _
      have hmem : measurementSeq f hf h k Δ t x₀ ∈ K :=
        measurementSeq_mem_trajHistoryMap_image hf htan h k Δ t hx₀
      have hseq_eq : (⟨measurementSeq f hf h k Δ t x₀, hmem⟩ : ↥K) =
          ⟨trajHistoryMap f hf h k Δ z, z, hz, rfl⟩ := by
        ext1; exact measurementSeq_eq_trajHistoryMap f hf h k Δ t x₀
      have hgy : g (measurementSeq f hf h k Δ t x₀) =
          h (flow f hf ((k : ℝ) * Δ) (e.symm ⟨measurementSeq f hf h k Δ t x₀, hmem⟩).1) :=
        dite_eq_left_of_eq_true (eq_true hmem)
      rw [hgy, hseq_eq, he_symm z hz, ← flow_add, tokenizedOutput_def]; congr 2; ring
  · have hX_empty : X = ∅ := Set.not_nonempty_iff_eq_empty.mp hXne
    refine ⟨fun _ ↦ 0, ?_, hk, hΔ, ?_, ?_⟩
    · simp [hX_empty]
    · intro y hy; have hmem := hy ⟨0, hk⟩ trivial; simp [hX_empty] at hmem
    · intro x₀ hx₀; simp [hX_empty] at hx₀

include hX hf htan hh in
/-- **Global continuous extension of Repaired Lemma 2**: when `(f, h)` is uniformly
`(k, Δ)`-observable, the inverse-flow autoregressive dynamics on `trajHistoryMap '' X` extends
via Tietze extension (`ContinuousMap.exists_extension`) to a globally continuous map
`g : C(Fin k → EuclideanSpace ℝ (Fin m), EuclideanSpace ℝ (Fin m))`. -/
theorem exists_globalContinuous_autoregressive_of_uniformObservable
    {k : ℕ} (hk : 1 ≤ k) {Δ : ℝ} (hΔ : 0 < Δ)
    (hunif : ∀ x₀ ∈ X, indistinguishableSet f hf h X Δ (((k : ℝ) - 1) * Δ) x₀ = {x₀}) :
    ∃ g : C(Fin k → EuclideanSpace ℝ (Fin m), EuclideanSpace ℝ (Fin m)),
      Set.MapsTo g (trajHistoryMap f hf h k Δ '' X) (latentSpace X h) ∧
      ∀ x₀ ∈ X, ∀ t : ℝ,
        g (measurementSeq f hf h k Δ t x₀) = tokenizedOutput f hf h (t + Δ) x₀ := by
  set K : Set (Fin k → EuclideanSpace ℝ (Fin m)) := trajHistoryMap f hf h k Δ '' X
  let e := trajHistoryMapHomeomorph hf htan hh hk hΔ hunif
  have he_symm (z : EuclideanSpace ℝ (Fin n)) (hz : z ∈ X) :
      e.symm ⟨trajHistoryMap f hf h k Δ z, z, hz, rfl⟩ = ⟨z, hz⟩ := e.symm_apply_apply ⟨z, hz⟩
  have hKclosed : IsClosed K := isClosed_trajHistoryMap_image hf htan hh k Δ
  let g₀ : C(↥K, EuclideanSpace ℝ (Fin m)) :=
    ⟨fun y ↦ h (flow f hf ((k : ℝ) * Δ) (e.symm y).1),
      hh.comp_continuous ((continuous_flow_apply f hf ((k : ℝ) * Δ)).comp
        (continuous_subtype_val.comp e.symm.continuous))
        fun y ↦ flow_mem_of_tangential hf htan (e.symm y).2 _⟩
  obtain ⟨g, hg⟩ := g₀.exists_extension hKclosed.isClosedEmbedding_subtypeVal
  refine ⟨g, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hval := DFunLike.congr_fun hg ⟨trajHistoryMap f hf h k Δ x, x, hx, rfl⟩
    dsimp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, g₀] at hval
    rw [hval, he_symm x hx]
    exact ⟨flow f hf ((k : ℝ) * Δ) x, flow_mem_of_tangential hf htan hx _, rfl⟩
  · intro x₀ hx₀ t
    set z : EuclideanSpace ℝ (Fin n) := flow f hf (t - ((k : ℝ) - 1) * Δ) x₀
    have hz : z ∈ X := flow_mem_of_tangential hf htan hx₀ _
    have hmem : measurementSeq f hf h k Δ t x₀ ∈ K :=
      measurementSeq_mem_trajHistoryMap_image hf htan h k Δ t hx₀
    have hval := DFunLike.congr_fun hg ⟨measurementSeq f hf h k Δ t x₀, hmem⟩
    have hseq_eq : (⟨measurementSeq f hf h k Δ t x₀, hmem⟩ : ↥K) =
        ⟨trajHistoryMap f hf h k Δ z, z, hz, rfl⟩ := by
      ext1; exact measurementSeq_eq_trajHistoryMap f hf h k Δ t x₀
    dsimp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, g₀] at hval
    rw [hval, hseq_eq, he_symm z hz, ← flow_add, tokenizedOutput_def]; congr 2; ring

end RepairedLemma

end Papers.arxiv_2507_04898
