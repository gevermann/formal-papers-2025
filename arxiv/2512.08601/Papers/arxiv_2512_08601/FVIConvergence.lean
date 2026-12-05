module

public import PaperLib.Analysis.Variational.InfimalConvolution
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2512_08601.KSPExample
public import Papers.arxiv_2512_08601.SAACoveringBound
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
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
# PGD Convergence Bridge, Affine Smoothness, and Covering-Net Remarks

Formalization of the projected gradient descent (PGD) subroutine and covering-net geometry from
Section 4.7 (`L1291–1295`, `L1309–1314`, and Appendix A.2 `L2055–2061`) of
Davidovich–Shtern–Wasserkrug–Megiddo (`arXiv:2512.08601v1`), under standard Lean axioms (the
full `thm:fvi`, `coro:fvi`, Markov/`thm:approximation` bridge, and non-vacuity witness are proved
in `FVIMainTheorems`):

- **Section 1 (PGD & Proximal-Gradient Bridge)**: Projected gradient descent (`PGD.pgdStep`,
  `PGD.pgdIter`) bridged to `TauCeti.proxGradStep` / `TauCeti.proxGradIter` on
  `TauCeti.erealIndicator Θ`, yielding the `O(1/k)` PGD rate (`PGD.pgdIter_sub_le_half_eps`)
  and explicit gradient-Lipschitz smoothness for affine approximation schemes (`affineGradLip`,
  `hasLipschitzGrad_fviLossSample`, `hasLipschitzGrad_fviLossEmp`).
- **Section 2 (Covering-Net Remarks)**: Hyperrectangle `[a, b]^N` and closed ball covering nets
  with `ν = 2` (`exists_covering_net_hyperrectBox`, `exists_covering_net_closedBall`), `ℓ_∞` net
  with `ν = 2 / √N` (`exists_linf_covering_net_hyperrectBox`), and a volumetric counterexample
  showing `ν = 2 / √N` cannot cover `[0, 1]^100` in Euclidean `ℓ_2` norm at `δ = 1 / 2`.

## Formalization Notes

- In `thm:fvi` (`L1295`, `L2060`), the source paper bounds PGD stepsize by `1 / κ_t^*` (loss
  Lipschitz constant) instead of `1 / L_∇` (gradient Lipschitz constant); Section 1 uses
  `TauCeti.HasLipschitzGrad L_grad` explicitly.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2512_08601

/-! ### 1. PGD ↔ Proximal-Gradient Bridge, Convergence, and Affine Smoothness -/

namespace PGD

section ProxBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- One projected gradient descent step `Π_Θ(x - η g(x))` on `H`. -/
noncomputable def pgdStep (Θ : Set H) (g : H → H) (η : ℝ) (x : H) : H :=
  Optimization.metricProj Θ (x - η • g x)

/-- Definitional formula for `pgdStep`. -/
theorem pgdStep_def (Θ : Set H) (g : H → H) (η : ℝ) (x : H) :
    pgdStep Θ g η x = Optimization.metricProj Θ (x - η • g x) := rfl

/-- Multi-step projected gradient descent recursion starting from `x₀`. -/
noncomputable def pgdIter (Θ : Set H) (g : H → H) (η : ℝ) (x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 => pgdStep Θ g η (pgdIter Θ g η x₀ k)

/-- Initial iterate `pgdIter Θ g η x₀ 0 = x₀`. -/
@[simp, grind =]
theorem pgdIter_zero (Θ : Set H) (g : H → H) (η : ℝ) (x₀ : H) :
    pgdIter Θ g η x₀ 0 = x₀ := rfl

/-- Successor step `pgdIter Θ g η x₀ (k + 1) = pgdStep Θ g η (pgdIter Θ g η x₀ k)`. -/
@[simp, grind =]
theorem pgdIter_succ (Θ : Set H) (g : H → H) (η : ℝ) (x₀ : H) (k : ℕ) :
    pgdIter Θ g η x₀ (k + 1) = pgdStep Θ g η (pgdIter Θ g η x₀ k) := rfl

/-- Feasibility of `pgdStep` when `Θ` is nonempty, closed, and convex. -/
theorem pgdStep_mem {Θ : Set H} (hne : Θ.Nonempty) (hcl : IsClosed Θ) (hconv : Convex ℝ Θ)
    (g : H → H) (η : ℝ) (x : H) : pgdStep Θ g η x ∈ Θ :=
  Optimization.metricProj_mem hne hcl hconv (x - η • g x)

/-- Feasibility of every iterate `pgdIter` initialized inside `Θ`. -/
theorem pgdIter_mem {Θ : Set H} (hne : Θ.Nonempty) (hcl : IsClosed Θ) (hconv : Convex ℝ Θ)
    (g : H → H) (η : ℝ) {x₀ : H} (hx₀ : x₀ ∈ Θ) (k : ℕ) : pgdIter Θ g η x₀ k ∈ Θ := by
  induction k with
  | zero => exact hx₀
  | succ k _ => exact pgdStep_mem hne hcl hconv g η _

/-- Exact identification of `TauCeti.proxGradStep g (erealIndicator Θ)` with `pgdStep`. -/
theorem proxGradStep_erealIndicator_eq_metricProj {Θ : Set H} (hne : Θ.Nonempty)
    (hcl : IsClosed Θ) (hconv : Convex ℝ Θ) (g : H → H) {η : ℝ≥0} (hη : 0 < η) (x : H) :
    TauCeti.proxGradStep g (TauCeti.erealIndicator Θ) η x = pgdStep Θ g (η : ℝ) x := by
  rw [TauCeti.proxGradStep_def, pgdStep_def]
  set u := x - (η : ℝ) • g x
  set p := Optimization.metricProj Θ u
  have hprop : TauCeti.IsProper (TauCeti.erealIndicator Θ) :=
    TauCeti.isProper_erealIndicator_iff.mpr hne
  have hepi : Convex ℝ {q : H × ℝ | TauCeti.erealIndicator Θ q.1 ≤ q.2} :=
    TauCeti.convex_epigraph_erealIndicator_iff.mpr hconv
  have hlsc : LowerSemicontinuous (TauCeti.erealIndicator Θ) :=
    TauCeti.lowerSemicontinuous_erealIndicator_iff.mpr hcl
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hprop hepi hlsc hη,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hprop hepi hη,
    TauCeti.mem_subdifferential_iff]
  have hp_mem : p ∈ Θ := Optimization.metricProj_mem hne hcl hconv u
  refine ⟨TauCeti.erealIndicator_ne_bot Θ p, ?_, fun z ↦ ?_⟩
  · rw [TauCeti.erealIndicator_of_mem hp_mem]; exact EReal.coe_ne_top 0
  · rw [TauCeti.erealIndicator_of_mem hp_mem, zero_add]
    by_cases hz : z ∈ Θ
    · rw [TauCeti.erealIndicator_of_mem hz, innerₗ_apply_apply, real_inner_smul_right,
        ← EReal.coe_zero, EReal.coe_le_coe_iff]
      have hle0 : ⟪z - p, u - p⟫ ≤ 0 := by
        rw [real_inner_comm]
        exact Optimization.inner_sub_metricProj_le_zero hne hcl hconv u hz
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (NNReal.coe_nonneg η)) hle0
    · rw [TauCeti.erealIndicator_of_notMem hz]; exact le_top

/-- Identification of `pgdIter` with `TauCeti.proxGradIter` on `erealIndicator Θ`. -/
theorem pgdIter_eq_proxGradIter_erealIndicator {Θ : Set H} (hne : Θ.Nonempty) (hcl : IsClosed Θ)
    (hconv : Convex ℝ Θ) (g : H → H) {η : ℝ≥0} (hη : 0 < η) (x₀ : H) (k : ℕ) :
    pgdIter Θ g (η : ℝ) x₀ k =
      TauCeti.proxGradIter g (TauCeti.erealIndicator Θ) η x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pgdIter_succ, TauCeti.proxGradIter_succ, ih,
      proxGradStep_erealIndicator_eq_metricProj hne hcl hconv g hη]

/-- Sublinear `O(1 / k)` convergence of constrained PGD for convex `L_grad`-smooth objectives
(`Beck2023`, Theorem 9.16, `L2056`). -/
theorem pgdIter_sub_le {Θ : Set H} (hne : Θ.Nonempty) (hcomp : IsCompact Θ)
    (hconv : Convex ℝ Θ) {f : H → ℝ} {g : H → H} {L_grad η : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L_grad f g)
    (hη : 0 < η) (hηL : η * L_grad ≤ 1) {x₀ xStar : H} (hx₀ : x₀ ∈ Θ) (hxStar : xStar ∈ Θ)
    {k : ℕ} (hk : 1 ≤ k) :
    f (pgdIter Θ g η x₀ k) - f xStar ≤ (Metric.diam Θ) ^ 2 / (2 * η * k) := by
  let η_nn : ℝ≥0 := ⟨η, hη.le⟩
  have hη_pos : 0 < η_nn := NNReal.coe_pos.mp hη
  have hcl : IsClosed Θ := hcomp.isClosed
  have hprop : TauCeti.IsProper (TauCeti.erealIndicator Θ) :=
    TauCeti.isProper_erealIndicator_iff.mpr hne
  have hepi : Convex ℝ {q : H × ℝ | TauCeti.erealIndicator Θ q.1 ≤ q.2} :=
    TauCeti.convex_epigraph_erealIndicator_iff.mpr hconv
  have hlsc : LowerSemicontinuous (TauCeti.erealIndicator Θ) :=
    TauCeti.lowerSemicontinuous_erealIndicator_iff.mpr hcl
  have hz_top : TauCeti.erealIndicator Θ xStar ≠ ⊤ := by
    rw [TauCeti.erealIndicator_of_mem hxStar]; exact EReal.coe_ne_top 0
  have hrate := TauCeti.compositeObj_proxGradIter_sub_le hprop hlsc hepi hη_pos
    hsmooth.apply_le_add_inner_add_div_norm_sq
    (fun x z ↦ hf_conv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt x) z) hηL x₀ hz_top hk
  have hk_mem : pgdIter Θ g η x₀ k ∈ Θ := pgdIter_mem hne hcl hconv g η hx₀ k
  have hiter_eq : TauCeti.proxGradIter g (TauCeti.erealIndicator Θ) η_nn x₀ k =
      pgdIter Θ g η x₀ k :=
    (pgdIter_eq_proxGradIter_erealIndicator hne hcl hconv g hη_pos x₀ k).symm
  rw [hiter_eq, TauCeti.compositeObj_def, TauCeti.compositeObj_def,
    TauCeti.erealIndicator_of_mem hk_mem, TauCeti.erealIndicator_of_mem hxStar,
    EReal.toReal_zero, add_zero, add_zero] at hrate
  have hdist : ‖x₀ - xStar‖ ≤ Metric.diam Θ := by
    simpa only [dist_eq_norm] using Metric.dist_le_diam_of_mem hcomp.isBounded hx₀ hxStar
  have hsq : ‖x₀ - xStar‖ ^ 2 ≤ (Metric.diam Θ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hdist 2
  exact hrate.trans (div_le_div_of_nonneg_right hsq (by positivity))

/-- `ε / 2`-suboptimality of `pgdIter` after `k ≥ D_Θ^2 / (η ε)` steps (`L1293`, `L2058`). -/
theorem pgdIter_sub_le_half_eps {Θ : Set H} (hne : Θ.Nonempty) (hcomp : IsCompact Θ)
    (hconv : Convex ℝ Θ) {f : H → ℝ} {g : H → H} {L_grad η ε : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L_grad f g)
    (hη : 0 < η) (hηL : η * L_grad ≤ 1) (hε : 0 < ε) {x₀ xStar : H} (hx₀ : x₀ ∈ Θ)
    (hxStar : xStar ∈ Θ) {k : ℕ} (hk : (Metric.diam Θ) ^ 2 ≤ η * ε * (k : ℝ)) :
    f (pgdIter Θ g η x₀ k) - f xStar ≤ ε / 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [Nat.cast_zero, mul_zero] at hk
    have hdiam0 : Metric.diam Θ = 0 :=
      le_antisymm
        (by nlinarith [Metric.diam_nonneg (s := Θ), show (Metric.diam Θ) ^ 2 ≤ 0 by simpa using hk])
        Metric.diam_nonneg
    have hdist0 : dist x₀ xStar = 0 :=
      le_antisymm ((Metric.dist_le_diam_of_mem hcomp.isBounded hx₀ hxStar).trans hdiam0.le)
        dist_nonneg
    have heq : x₀ = xStar := dist_eq_zero.mp hdist0
    rw [pgdIter_zero, heq, sub_self]
    exact (half_pos hε).le
  · have hk_real : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
    have hsub := pgdIter_sub_le hne hcomp hconv hf_conv hsmooth hη hηL hx₀ hxStar hk_pos
    refine hsub.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [show η * ε * (k : ℝ) * 2 = ε * (2 * η * (k : ℝ)) by ring]

end ProxBridge

end PGD

section AffineSmoothness

open PGD

/-- Gradient `∇_θ f_t(θ, s) = 2 (V_θ(s) - Vtarget(s)) φ(s)` for an affine approximation scheme. -/
noncomputable def fviLossSampleGrad {S : Type*} [DecidableEq S] {s_infty : S} {N K : ℕ}
    (scheme : ApproxScheme S s_infty (EuclideanSpace ℝ (Fin N)) K)
    (φ : S → EuclideanSpace ℝ (Fin N)) (Vtarget : S → ℝ) (s : S)
    (θ : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  (2 * (scheme.val θ s - Vtarget s)) • φ s

/-- Empirical gradient `∇_θ f_{t,n}(θ) = (1/n) ∑_i ∇_θ f_t(θ, s_i)`. -/
noncomputable def fviLossEmpGrad {S : Type*} [DecidableEq S] {s_infty : S} {N K : ℕ}
    (scheme : ApproxScheme S s_infty (EuclideanSpace ℝ (Fin N)) K)
    (φ : S → EuclideanSpace ℝ (Fin N)) (Vtarget : S → ℝ) {n : ℕ} (samples : Fin n → S)
    (θ : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, fviLossSampleGrad scheme φ Vtarget (samples i) θ

/-- Uniform gradient Lipschitz constant `2 max_{s ∈ S} ‖φ(s)‖^2` for affine schemes. -/
noncomputable def affineGradLip {S : Type*} [Fintype S] {N : ℕ}
    (φ : S → EuclideanSpace ℝ (Fin N)) : ℝ := by
  classical
  exact if h : (Finset.univ : Finset S).Nonempty then
    2 * Finset.univ.sup' h (fun s ↦ ‖φ s‖ ^ 2)
  else 0

theorem affineGradLip_nonneg {S : Type*} [Fintype S] {N : ℕ}
    (φ : S → EuclideanSpace ℝ (Fin N)) : 0 ≤ affineGradLip φ := by
  classical
  by_cases h : (Finset.univ : Finset S).Nonempty
  · simp only [affineGradLip, h, ↓reduceDIte]
    obtain ⟨s₀, hs₀⟩ := h
    exact mul_nonneg (by norm_num) ((sq_nonneg ‖φ s₀‖).trans
      (Finset.le_sup' (fun s ↦ ‖φ s‖ ^ 2) hs₀))
  · simp [affineGradLip, h]

theorem two_mul_norm_sq_le_affineGradLip {S : Type*} [Fintype S] {N : ℕ}
    (φ : S → EuclideanSpace ℝ (Fin N)) (s : S) :
    2 * ‖φ s‖ ^ 2 ≤ affineGradLip φ := by
  classical
  have hne : (Finset.univ : Finset S).Nonempty := ⟨s, Finset.mem_univ s⟩
  simp only [affineGradLip, hne, ↓reduceDIte]
  exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun u ↦ ‖φ u‖ ^ 2) (Finset.mem_univ s))
    (by norm_num)

/-- Global convexity of `θ ↦ f_t(θ, s)` for any affine-in-`θ` scheme. -/
theorem convexOn_fviLossSample {S : Type*} [DecidableEq S] {s_infty : S} {N K : ℕ}
    (scheme : ApproxScheme S s_infty (EuclideanSpace ℝ (Fin N)) K)
    (b : S → ℝ) (φ : S → EuclideanSpace ℝ (Fin N))
    (haff : ∀ θ s, scheme.val θ s = b s + ⟪φ s, θ⟫) (Vtarget : S → ℝ) (s : S) :
    ConvexOn ℝ Set.univ (fun θ ↦ fviLossSample scheme Vtarget θ s) := by
  refine ⟨convex_univ, fun x _ y _ t u ht hu htu ↦ ?_⟩
  simp only [smul_eq_mul, fviLossSample_apply, haff, inner_add_right, real_inner_smul_right]
  have hid : t * (Vtarget s - (b s + ⟪φ s, x⟫)) ^ 2 +
      u * (Vtarget s - (b s + ⟪φ s, y⟫)) ^ 2 -
      (Vtarget s - (b s + (t * ⟪φ s, x⟫ + u * ⟪φ s, y⟫))) ^ 2 =
      t * u * (⟪φ s, x⟫ - ⟪φ s, y⟫) ^ 2 := by
    have hu' : u = 1 - t := by linarith
    subst hu'
    ring
  have hnn : 0 ≤ t * u * (⟪φ s, x⟫ - ⟪φ s, y⟫) ^ 2 := by positivity
  linarith

/-- Global convexity of the empirical loss `f_{t, n}` for an affine scheme. -/
theorem convexOn_fviLossEmp {S : Type*} [DecidableEq S] {s_infty : S} {N K : ℕ}
    (scheme : ApproxScheme S s_infty (EuclideanSpace ℝ (Fin N)) K)
    (b : S → ℝ) (φ : S → EuclideanSpace ℝ (Fin N))
    (haff : ∀ θ s, scheme.val θ s = b s + ⟪φ s, θ⟫) (Vtarget : S → ℝ) {n : ℕ}
    (samples : Fin n → S) :
    ConvexOn ℝ Set.univ (fviLossEmp scheme Vtarget samples) := by
  refine ⟨convex_univ, fun x _ y _ t u ht hu htu ↦ ?_⟩
  simp only [fviLossEmp_apply, smul_eq_mul]
  have hsum : ∑ i : Fin n, fviLossSample scheme Vtarget (t • x + u • y) (samples i) ≤
      ∑ i : Fin n, (t * fviLossSample scheme Vtarget x (samples i) +
        u * fviLossSample scheme Vtarget y (samples i)) :=
    Finset.sum_le_sum fun i _ ↦
      (convexOn_fviLossSample scheme b φ haff Vtarget (samples i)).2
        (Set.mem_univ x) (Set.mem_univ y) ht hu htu
  have hlin : (n : ℝ)⁻¹ * ∑ i : Fin n, (t * fviLossSample scheme Vtarget x (samples i) +
        u * fviLossSample scheme Vtarget y (samples i)) =
      t * ((n : ℝ)⁻¹ * ∑ i : Fin n, fviLossSample scheme Vtarget x (samples i)) +
        u * ((n : ℝ)⁻¹ * ∑ i : Fin n, fviLossSample scheme Vtarget y (samples i)) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  calc
    (n : ℝ)⁻¹ * ∑ i : Fin n, fviLossSample scheme Vtarget (t • x + u • y) (samples i)
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (t * fviLossSample scheme Vtarget x (samples i) +
            u * fviLossSample scheme Vtarget y (samples i)) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = _ := hlin

/-- Fréchet differentiability and gradient-Lipschitz smoothness (`HasLipschitzGrad`) of
`fviLossSample` for affine schemes. -/
theorem hasLipschitzGrad_fviLossSample {S : Type*} [Fintype S] [DecidableEq S] {s_infty : S}
    {N K : ℕ} (scheme : ApproxScheme S s_infty (EuclideanSpace ℝ (Fin N)) K)
    (b : S → ℝ) (φ : S → EuclideanSpace ℝ (Fin N))
    (haff : ∀ θ s, scheme.val θ s = b s + ⟪φ s, θ⟫) (Vtarget : S → ℝ) (s : S) :
    TauCeti.HasLipschitzGrad (affineGradLip φ)
      (fun θ ↦ fviLossSample scheme Vtarget θ s)
      (fviLossSampleGrad scheme φ Vtarget s) := by
  refine ⟨affineGradLip_nonneg φ, fun θ ↦ ?_, fun θ θ' ↦ ?_⟩
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hlin : ∀ h : EuclideanSpace ℝ (Fin N),
        fviLossSample scheme Vtarget (θ + h) s - fviLossSample scheme Vtarget θ s -
          (innerSL ℝ (fviLossSampleGrad scheme φ Vtarget s θ)) h =
          ⟪φ s, h⟫ ^ 2 := fun h ↦ by
      simp only [fviLossSample_apply, innerSL_apply_apply, fviLossSampleGrad,
        real_inner_smul_left]
      have hd : scheme.val (θ + h) s = scheme.val θ s + ⟪φ s, h⟫ := by
        rw [haff, haff, inner_add_right]; ring
      rw [hd]
      ring
    simp_rw [hlin]
    have hbig : (fun h : EuclideanSpace ℝ (Fin N) ↦ ⟪φ s, h⟫ ^ 2) =O[𝓝 0]
        (fun h ↦ ‖h‖ ^ 2) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨‖φ s‖ ^ 2, Eventually.of_forall fun h ↦ ?_⟩
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
      calc
        ⟪φ s, h⟫ ^ 2 ≤ (‖φ s‖ * ‖h‖) ^ 2 := by
          rw [← sq_abs ⟪φ s, h⟫]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (φ s) h) 2
        _ = ‖φ s‖ ^ 2 * ‖h‖ ^ 2 := by ring
    exact hbig.trans_isLittleO (Asymptotics.isLittleO_norm_pow_id (by norm_num : 1 < 2))
  · have hdiff : fviLossSampleGrad scheme φ Vtarget s θ -
        fviLossSampleGrad scheme φ Vtarget s θ' =
        (2 * ⟪φ s, θ - θ'⟫) • φ s := by
      simp only [fviLossSampleGrad, ← sub_smul]
      congr 1
      rw [haff, haff, inner_sub_right]
      ring
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num)]
    calc
      2 * |⟪φ s, θ - θ'⟫| * ‖φ s‖ ≤ 2 * (‖φ s‖ * ‖θ - θ'‖) * ‖φ s‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num))
          (norm_nonneg _)
      _ = (2 * ‖φ s‖ ^ 2) * ‖θ - θ'‖ := by ring
      _ ≤ affineGradLip φ * ‖θ - θ'‖ :=
        mul_le_mul_of_nonneg_right (two_mul_norm_sq_le_affineGradLip φ s) (norm_nonneg _)

/-- Fréchet differentiability and gradient-Lipschitz smoothness (`HasLipschitzGrad`) of the
empirical loss `fviLossEmp` for affine schemes. -/
theorem hasLipschitzGrad_fviLossEmp {S : Type*} [Fintype S] [DecidableEq S] {s_infty : S}
    {N K : ℕ} (scheme : ApproxScheme S s_infty (EuclideanSpace ℝ (Fin N)) K)
    (b : S → ℝ) (φ : S → EuclideanSpace ℝ (Fin N))
    (haff : ∀ θ s, scheme.val θ s = b s + ⟪φ s, θ⟫) (Vtarget : S → ℝ) {n : ℕ}
    (samples : Fin n → S) :
    TauCeti.HasLipschitzGrad (affineGradLip φ)
      (fviLossEmp scheme Vtarget samples)
      (fviLossEmpGrad scheme φ Vtarget samples) := by
  refine ⟨affineGradLip_nonneg φ, fun θ ↦ ?_, fun θ θ' ↦ ?_⟩
  · have hsum_fd : HasFDerivAt
        (fun η ↦ ∑ i : Fin n, fviLossSample scheme Vtarget η (samples i))
        (∑ i : Fin n, innerSL ℝ (fviLossSampleGrad scheme φ Vtarget (samples i) θ)) θ :=
      HasFDerivAt.fun_sum fun i _ ↦
        (hasLipschitzGrad_fviLossSample scheme b φ haff Vtarget (samples i)).hasFDerivAt θ
    have hsmul := hsum_fd.const_smul (n : ℝ)⁻¹
    have heq_f : fviLossEmp scheme Vtarget samples =
        fun η ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, fviLossSample scheme Vtarget η (samples i) :=
      funext fun η ↦ fviLossEmp_apply scheme Vtarget samples η
    rw [heq_f]
    refine hsmul.congr_fderiv ?_
    ext h
    simp only [smul_apply, sum_apply, innerSL_apply_apply, fviLossEmpGrad, smul_eq_mul,
      real_inner_smul_left, sum_inner]
  · have hsub : fviLossEmpGrad scheme φ Vtarget samples θ -
        fviLossEmpGrad scheme φ Vtarget samples θ' =
        (n : ℝ)⁻¹ • ∑ i : Fin n, (fviLossSampleGrad scheme φ Vtarget (samples i) θ -
          fviLossSampleGrad scheme φ Vtarget (samples i) θ') := by
      simp only [fviLossEmpGrad, ← smul_sub, ← Finset.sum_sub_distrib]
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp only [Nat.cast_zero, inv_zero, zero_mul]
      exact mul_nonneg (affineGradLip_nonneg φ) (norm_nonneg _)
    · calc
        (n : ℝ)⁻¹ * ‖∑ i : Fin n, (fviLossSampleGrad scheme φ Vtarget (samples i) θ -
              fviLossSampleGrad scheme φ Vtarget (samples i) θ')‖
            ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖fviLossSampleGrad scheme φ Vtarget (samples i) θ -
                fviLossSampleGrad scheme φ Vtarget (samples i) θ'‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg n))
        _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (affineGradLip φ * ‖θ - θ'‖) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
                (hasLipschitzGrad_fviLossSample scheme b φ haff Vtarget (samples i)).lipschitz θ θ')
                (inv_nonneg.mpr (Nat.cast_nonneg n))
        _ = affineGradLip φ * ‖θ - θ'‖ := by
              have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
                inv_mul_cancel₀ hn0, one_mul]

/-- Explicit PGD empirical-optimality guarantee for affine approximation schemes on compact
convex `Θ ⊆ EuclideanSpace ℝ (Fin N)` when `0 < η` and `η * affineGradLip φ ≤ 1`. -/
theorem pgdIter_fviLossEmp_sub_le_half_eps {S : Type*} [Fintype S] [DecidableEq S] {s_infty : S}
    {N K : ℕ} (scheme : ApproxScheme S s_infty (EuclideanSpace ℝ (Fin N)) K)
    (hconv : Convex ℝ scheme.paramSet) (b : S → ℝ) (φ : S → EuclideanSpace ℝ (Fin N))
    (haff : ∀ θ s, scheme.val θ s = b s + ⟪φ s, θ⟫) (Vtarget : S → ℝ) {n : ℕ}
    (samples : Fin n → S) {η ε : ℝ} (hη : 0 < η) (hηL : η * affineGradLip φ ≤ 1)
    (hε : 0 < ε) {θ₀ : EuclideanSpace ℝ (Fin N)} (hθ₀ : θ₀ ∈ scheme.paramSet) {c : ℕ}
    (hc : (Metric.diam scheme.paramSet) ^ 2 ≤ η * ε * (c : ℝ)) (θ : EuclideanSpace ℝ (Fin N))
    (hθ : θ ∈ scheme.paramSet) :
    fviLossEmp scheme Vtarget samples
        (pgdIter scheme.paramSet (fviLossEmpGrad scheme φ Vtarget samples) η θ₀ c) ≤
      fviLossEmp scheme Vtarget samples θ + ε / 2 := by
  have hsub := pgdIter_sub_le_half_eps scheme.paramSet_nonempty scheme.isCompact_paramSet hconv
    (convexOn_fviLossEmp scheme b φ haff Vtarget samples)
    (hasLipschitzGrad_fviLossEmp scheme b φ haff Vtarget samples)
    hη hηL hε hθ₀ hθ hc
  linarith

end AffineSmoothness

/-! ### 2. Covering-Net Bounds on Hyperrectangles and Euclidean Balls (`L1309–1314`) -/

section CoveringNets

/-- Axis-aligned hyperrectangle `[a, b]^N` inside `EuclideanSpace ℝ (Fin N)`. -/
def hyperrectBox (N : ℕ) (a b : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {θ | ∀ i : Fin N, θ i ∈ Set.Icc a b}

theorem hyperrectBox_nonempty {N : ℕ} {a b : ℝ} (hab : a ≤ b) :
    (hyperrectBox N a b).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ : Fin N ↦ a), fun _ ↦ ⟨le_rfl, hab⟩⟩

theorem hyperrectBox_convex (N : ℕ) (a b : ℝ) : Convex ℝ (hyperrectBox N a b) := by
  intro x hx y hy u v hu hv huv i
  have hxi : a ≤ x.ofLp i ∧ x.ofLp i ≤ b := hx i
  have hyi : a ≤ y.ofLp i ∧ y.ofLp i ≤ b := hy i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Set.mem_Icc]
  exact ⟨calc
      a = u * a + v * a := by rw [← add_mul, huv, one_mul]
      _ ≤ u * x.ofLp i + v * y.ofLp i :=
          add_le_add (mul_le_mul_of_nonneg_left hxi.1 hu) (mul_le_mul_of_nonneg_left hyi.1 hv),
    calc
      u * x.ofLp i + v * y.ofLp i ≤ u * b + v * b :=
          add_le_add (mul_le_mul_of_nonneg_left hxi.2 hu) (mul_le_mul_of_nonneg_left hyi.2 hv)
      _ = b := by rw [← add_mul, huv, one_mul]⟩

private lemma hyperrectBox_eq_image_Icc (N : ℕ) (a b : ℝ) :
    hyperrectBox N a b =
      WithLp.toLp 2 '' Set.Icc (fun _ : Fin N ↦ a) (fun _ : Fin N ↦ b) := by
  ext θ
  simp only [hyperrectBox, Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc, Pi.le_def]
  exact ⟨fun h ↦ ⟨WithLp.ofLp θ, ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, rfl⟩,
    fun ⟨v, hv, hv_eq⟩ i ↦ by rw [← hv_eq]; exact ⟨hv.1 i, hv.2 i⟩⟩

theorem hyperrectBox_isCompact (N : ℕ) (a b : ℝ) : IsCompact (hyperrectBox N a b) := by
  rw [hyperrectBox_eq_image_Icc]
  exact isCompact_Icc.image (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℝ))

theorem hyperrectBox_volume {N : ℕ} {a b : ℝ} (hab : a ≤ b) :
    volume (hyperrectBox N a b) = ENNReal.ofReal ((b - a) ^ N) := by
  rw [hyperrectBox_eq_image_Icc]
  have hpre : (WithLp.toLp 2 : (Fin N → ℝ) → EuclideanSpace ℝ (Fin N)) ⁻¹'
      (WithLp.toLp 2 '' Set.Icc (fun _ : Fin N ↦ a) (fun _ : Fin N ↦ b)) =
      Set.Icc (fun _ : Fin N ↦ a) (fun _ : Fin N ↦ b) :=
    (WithLp.toLp_injective 2).preimage_image _
  rw [← (PiLp.volume_preserving_toLp (Fin N)).measure_preimage
      ((isCompact_Icc.image (PiLp.continuous_toLp 2 _)).measurableSet.nullMeasurableSet),
    hpre, Real.volume_Icc_pi]
  simp [ENNReal.ofReal_pow (sub_nonneg.mpr hab)]

/-- Exact Euclidean diameter `diam([a, b]^N) = √N (b - a)` (`L1311`). -/
theorem hyperrectBox_diam {N : ℕ} {a b : ℝ} (hab : a ≤ b) :
    Metric.diam (hyperrectBox N a b) = Real.sqrt N * (b - a) := by
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hle : Metric.diam (hyperrectBox N a b) ≤ Real.sqrt N * (b - a) := by
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
    rw [EuclideanSpace.dist_eq]
    have hsum : ∑ i : Fin N, dist (x i) (y i) ^ 2 ≤ (N : ℝ) * (b - a) ^ 2 := by
      calc
        ∑ i : Fin N, dist (x i) (y i) ^ 2 ≤ ∑ _i : Fin N, (b - a) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hxi : a ≤ x.ofLp i ∧ x.ofLp i ≤ b := hx i
          have hyi : a ≤ y.ofLp i ∧ y.ofLp i ≤ b := hy i
          rw [Real.dist_eq]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          rw [abs_le]
          exact ⟨by linarith [hxi.1, hyi.2], by linarith [hxi.2, hyi.1]⟩
        _ = (N : ℝ) * (b - a) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    calc
      Real.sqrt (∑ i : Fin N, dist (x i) (y i) ^ 2)
          ≤ Real.sqrt ((N : ℝ) * (b - a) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt N * Real.sqrt ((b - a) ^ 2) := Real.sqrt_mul (Nat.cast_nonneg N) _
      _ = Real.sqrt N * (b - a) := by rw [Real.sqrt_sq hba]
  have hge : Real.sqrt N * (b - a) ≤ Metric.diam (hyperrectBox N a b) := by
    let xa : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun _ : Fin N ↦ a)
    let xb : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun _ : Fin N ↦ b)
    have hxa : xa ∈ hyperrectBox N a b := fun _ ↦ ⟨le_rfl, hab⟩
    have hxb : xb ∈ hyperrectBox N a b := fun _ ↦ ⟨hab, le_rfl⟩
    have hdist : dist xa xb = Real.sqrt N * (b - a) := by
      rw [EuclideanSpace.dist_eq]
      have hsum : ∑ i : Fin N, dist (xa i) (xb i) ^ 2 = (N : ℝ) * (b - a) ^ 2 := by
        have hterm : ∀ i : Fin N, dist (xa i) (xb i) ^ 2 = (b - a) ^ 2 := fun i ↦ by
          change dist a b ^ 2 = (b - a) ^ 2
          rw [Real.dist_eq, sq_abs, show (a - b) ^ 2 = (b - a) ^ 2 by ring]
        simp [hterm, Finset.sum_const, nsmul_eq_mul]
      rw [hsum, Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq hba]
    rw [← hdist]
    exact Metric.dist_le_diam_of_mem (hyperrectBox_isCompact N a b).isBounded hxa hxb
  exact le_antisymm hle hge

/-- Explicit Euclidean `δ`-covering net of `[a, b]^N` with `ν = 2` for `0 < δ < b - a`
(correcting `ν = 2 / √N` in `L1311`, which is an `ℓ_∞` covering factor rather than Euclidean `ℓ_2`).
-/
theorem exists_covering_net_hyperrectBox {N : ℕ} {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    (hδ_lt : δ < b - a) :
    ∃ Net : Finset (EuclideanSpace ℝ (Fin N)),
      (Net : Set (EuclideanSpace ℝ (Fin N))) ⊆ hyperrectBox N a b ∧
        Metric.IsCover (Real.toNNReal δ) (hyperrectBox N a b) Net ∧
        (Net.card : ℝ) ≤ (2 * Metric.diam (hyperrectBox N a b) / δ) ^ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨{0}, ?_, ?_, ?_⟩
    · intro θ hθ; simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hθ
      subst hθ; intro i; exact Fin.elim0 i
    · rw [Metric.isCover_iff_subset_iUnion_closedBall]
      intro θ _
      refine Set.mem_iUnion₂.mpr ⟨0, Finset.mem_singleton_self 0, Metric.mem_closedBall.mpr ?_⟩
      have h0 : dist θ 0 = 0 := by rw [Subsingleton.elim θ 0, dist_self]
      rw [Real.coe_toNNReal δ hδ.le, h0]; exact hδ.le
    · simp
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt N := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      simpa using Real.sqrt_le_sqrt h1
    let h : ℝ := δ / Real.sqrt N
    have hh_pos : 0 < h := div_pos hδ hsqrt_pos
    have hh_lt : h < b - a := (div_le_self hδ.le hsqrt_ge1).trans_lt hδ_lt
    let m : ℕ := Nat.floor ((b - a) / (2 * h)) + 1
    let coord : Fin m → ℝ := fun j ↦ min b (a + (2 * (j : ℝ) + 1) * h)
    have hcoord_mem : ∀ j : Fin m, coord j ∈ Set.Icc a b := fun j ↦ by
      have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j.1
      have ha_le : a ≤ a + (2 * (j : ℝ) + 1) * h := by
        linarith [mul_nonneg (by positivity : 0 ≤ 2 * (j : ℝ) + 1) hh_pos.le]
      exact ⟨le_min hab.le ha_le, min_le_left _ _⟩
    let grid : (Fin N → Fin m) → EuclideanSpace ℝ (Fin N) := fun f ↦
      WithLp.toLp 2 (fun i ↦ coord (f i))
    let Net : Finset (EuclideanSpace ℝ (Fin N)) := Finset.univ.image grid
    refine ⟨Net, ?_, ?_, ?_⟩
    · intro θ hθ
      simp only [Net, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hθ
      obtain ⟨f, rfl⟩ := hθ
      intro i
      simpa only [grid, PiLp.toLp_apply] using hcoord_mem (f i)
    · rw [Metric.isCover_iff_subset_iUnion_closedBall]
      intro θ hθ
      have hidx_lt : ∀ i : Fin N, Nat.floor ((θ i - a) / (2 * h)) < m := fun i ↦ by
        have hle_u : (θ i - a) / (2 * h) ≤ (b - a) / (2 * h) :=
          div_le_div_of_nonneg_right (by linarith [(hθ i).2]) (by positivity)
        have hfl_le : Nat.floor ((θ i - a) / (2 * h)) ≤ Nat.floor ((b - a) / (2 * h)) :=
          Nat.floor_mono hle_u
        omega
      let f : Fin N → Fin m := fun i ↦ ⟨Nat.floor ((θ i - a) / (2 * h)), hidx_lt i⟩
      refine Set.mem_iUnion₂.mpr ⟨grid f,
        Finset.mem_image_of_mem _ (Finset.mem_univ f), Metric.mem_closedBall.mpr ?_⟩
      have hcoord_err : ∀ i : Fin N, |θ i - coord (f i)| ≤ h := fun i ↦ by
        have hu_nn : 0 ≤ (θ i - a) / (2 * h) :=
          div_nonneg (sub_nonneg.mpr (hθ i).1) (by positivity)
        have hfl1 : ((f i : ℕ) : ℝ) ≤ (θ i - a) / (2 * h) := Nat.floor_le hu_nn
        have hfl2 : (θ i - a) / (2 * h) < ((f i : ℕ) : ℝ) + 1 :=
          Nat.lt_floor_add_one ((θ i - a) / (2 * h))
        have hx_lo : a + 2 * ((f i : ℕ) : ℝ) * h ≤ θ i := by
          have := (le_div_iff₀ (by positivity : 0 < 2 * h)).mp hfl1
          linarith
        have hx_hi : θ i ≤ a + 2 * (((f i : ℕ) : ℝ) + 1) * h := by
          have := (div_lt_iff₀ (by positivity : 0 < 2 * h)).mp hfl2
          linarith
        dsimp only [coord]
        by_cases hcap : a + (2 * ((f i : ℕ) : ℝ) + 1) * h ≤ b
        · rw [min_eq_right hcap, abs_le]
          constructor <;> linarith
        · rw [min_eq_left (le_of_not_ge hcap), abs_le]
          have hxb := (hθ i).2
          constructor <;> linarith
      rw [Real.coe_toNNReal δ hδ.le, EuclideanSpace.dist_eq]
      have hsum_sq : ∑ i : Fin N, dist (θ i) (grid f i) ^ 2 ≤ δ ^ 2 := by
        calc
          ∑ i : Fin N, dist (θ i) (grid f i) ^ 2
              ≤ ∑ _i : Fin N, h ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                rw [Real.dist_eq, ← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [grid] using hcoord_err i) 2
          _ = (N : ℝ) * (δ / Real.sqrt N) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul, h]
          _ = δ ^ 2 := by
              rw [div_pow, Real.sq_sqrt hN_pos.le]
              field_simp [hN_pos.ne']
      exact (Real.sqrt_le_sqrt hsum_sq).trans_eq (Real.sqrt_sq hδ.le)
    · have hcard : (Net.card : ℝ) ≤ (m : ℝ) ^ N := by
        have h1 : Net.card ≤ (Finset.univ : Finset (Fin N → Fin m)).card :=
          Finset.card_image_le
        have h2 : (Finset.univ : Finset (Fin N → Fin m)).card = m ^ N := by
          simp [Finset.card_univ, Fintype.card_fin]
        exact_mod_cast h1.trans_eq h2
      have hm_le : (m : ℝ) ≤ 2 * Metric.diam (hyperrectBox N a b) / δ := by
        have hfl : (Nat.floor ((b - a) / (2 * h)) : ℝ) ≤ (b - a) / (2 * h) :=
          Nat.floor_le (div_nonneg (sub_nonneg.mpr hab.le) (by positivity))
        have h1_lt : 1 < (b - a) / h := (one_lt_div hh_pos).mpr hh_lt
        have hdiam_eq : Metric.diam (hyperrectBox N a b) = Real.sqrt N * (b - a) :=
          hyperrectBox_diam hab.le
        have h2_eq : 2 * Metric.diam (hyperrectBox N a b) / δ = 2 * ((b - a) / h) := by
          rw [hdiam_eq]; dsimp only [h]; field_simp [hδ.ne', hsqrt_pos.ne']
        rw [h2_eq]
        have hcast : (m : ℝ) = (Nat.floor ((b - a) / (2 * h)) : ℝ) + 1 := by
          simp only [m, Nat.cast_add, Nat.cast_one]
        linarith [show (b - a) / (2 * h) = ((b - a) / h) / 2 by ring]
      exact hcard.trans (pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le N)

/-- `ℓ_∞` covering net of `[a, b]^N` realizing `ν = 2 / √N` (`L1311`) in sup-norm when
`1 ≤ N` and `0 < δ < b - a`. -/
theorem exists_linf_covering_net_hyperrectBox {N : ℕ} (hN : 1 ≤ N) {a b δ : ℝ} (hab : a < b)
    (hδ : 0 < δ) (hδ_lt : δ < b - a) :
    ∃ Net : Finset (EuclideanSpace ℝ (Fin N)),
      (Net : Set (EuclideanSpace ℝ (Fin N))) ⊆ hyperrectBox N a b ∧
        (∀ θ ∈ hyperrectBox N a b, ∃ η ∈ Net, ∀ i : Fin N, |θ i - η i| ≤ δ) ∧
        (Net.card : ℝ) ≤ ((2 / Real.sqrt N) * Metric.diam (hyperrectBox N a b) / δ) ^ N := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  let m : ℕ := Nat.floor ((b - a) / (2 * δ)) + 1
  let coord : Fin m → ℝ := fun j ↦ min b (a + (2 * (j : ℝ) + 1) * δ)
  let grid : (Fin N → Fin m) → EuclideanSpace ℝ (Fin N) := fun f ↦
    WithLp.toLp 2 (fun i ↦ coord (f i))
  let Net : Finset (EuclideanSpace ℝ (Fin N)) := Finset.univ.image grid
  refine ⟨Net, ?_, ?_, ?_⟩
  · intro θ hθ
    simp only [Net, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hθ
    obtain ⟨f, rfl⟩ := hθ
    intro i
    have hj : 0 ≤ ((f i : ℕ) : ℝ) := Nat.cast_nonneg _
    have ha_le : a ≤ a + (2 * ((f i : ℕ) : ℝ) + 1) * δ := by
      linarith [mul_nonneg (by positivity : 0 ≤ 2 * ((f i : ℕ) : ℝ) + 1) hδ.le]
    simpa only [grid, PiLp.toLp_apply] using ⟨le_min hab.le ha_le, min_le_left _ _⟩
  · intro θ hθ
    have hidx_lt : ∀ i : Fin N, Nat.floor ((θ i - a) / (2 * δ)) < m := fun i ↦ by
      have hfl_le : Nat.floor ((θ i - a) / (2 * δ)) ≤ Nat.floor ((b - a) / (2 * δ)) :=
        Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [(hθ i).2]) (by positivity))
      omega
    let f : Fin N → Fin m := fun i ↦ ⟨Nat.floor ((θ i - a) / (2 * δ)), hidx_lt i⟩
    refine ⟨grid f, Finset.mem_image_of_mem _ (Finset.mem_univ f), fun i ↦ ?_⟩
    have hu_nn : 0 ≤ (θ i - a) / (2 * δ) := div_nonneg (sub_nonneg.mpr (hθ i).1) (by positivity)
    have hx_lo : a + 2 * ((f i : ℕ) : ℝ) * δ ≤ θ i := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * δ)).mp (Nat.floor_le hu_nn)
      linarith
    have hx_hi : θ i ≤ a + 2 * (((f i : ℕ) : ℝ) + 1) * δ := by
      have := (div_lt_iff₀ (by positivity : 0 < 2 * δ)).mp
        (Nat.lt_floor_add_one ((θ i - a) / (2 * δ)))
      linarith
    dsimp only [grid, PiLp.toLp_apply, coord]
    by_cases hcap : a + (2 * ((f i : ℕ) : ℝ) + 1) * δ ≤ b
    · rw [min_eq_right hcap, abs_le]; constructor <;> linarith
    · rw [min_eq_left (le_of_not_ge hcap), abs_le]; have hxb := (hθ i).2; constructor <;> linarith
  · have hcard : (Net.card : ℝ) ≤ (m : ℝ) ^ N := by
      have h1 : Net.card ≤ (Finset.univ : Finset (Fin N → Fin m)).card := Finset.card_image_le
      have h2 : (Finset.univ : Finset (Fin N → Fin m)).card = m ^ N := by
        simp [Finset.card_univ, Fintype.card_fin]
      exact_mod_cast h1.trans_eq h2
    have hm_le : (m : ℝ) ≤ (2 / Real.sqrt N) * Metric.diam (hyperrectBox N a b) / δ := by
      have hfl : (Nat.floor ((b - a) / (2 * δ)) : ℝ) ≤ (b - a) / (2 * δ) :=
        Nat.floor_le (div_nonneg (sub_nonneg.mpr hab.le) (by positivity))
      have h1_lt : 1 < (b - a) / δ := (one_lt_div hδ).mpr hδ_lt
      have hdiam_eq : Metric.diam (hyperrectBox N a b) = Real.sqrt N * (b - a) :=
        hyperrectBox_diam hab.le
      have h2_eq :
          (2 / Real.sqrt N) * Metric.diam (hyperrectBox N a b) / δ = 2 * ((b - a) / δ) := by
        rw [hdiam_eq]; field_simp [hδ.ne', hsqrt_pos.ne']
      rw [h2_eq]
      have hcast : (m : ℝ) = (Nat.floor ((b - a) / (2 * δ)) : ℝ) + 1 := by
        simp only [m, Nat.cast_add, Nat.cast_one]
      linarith [show (b - a) / (2 * δ) = ((b - a) / δ) / 2 by ring]
    exact hcard.trans (pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le N)

/-- Volumetric counterexample showing `ν = 2 / √N` fails for Euclidean `ℓ_2` covering nets
on `[0, 1]^100` at `δ = 1 / 2` (`L1311`). -/
theorem not_exists_eucl_covering_net_hyperrectBox_two_div_sqrt :
    let Θ := hyperrectBox 100 0 1
    let δ : ℝ := 1 / 2
    ¬ ∃ Net : Finset (EuclideanSpace ℝ (Fin 100)),
        Metric.IsCover (Real.toNNReal δ) Θ Net ∧
          (Net.card : ℝ) ≤ ((2 / Real.sqrt 100) * Metric.diam Θ / δ) ^ 100 := by
  intro Θ δ ⟨Net, hcov, hcard⟩
  have hdiam : Metric.diam Θ = 10 := by
    dsimp only [Θ]
    rw [hyperrectBox_diam (by norm_num), sub_zero, mul_one,
      show ((100 : ℕ) : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt : Real.sqrt 100 = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcard_le : (Net.card : ℝ) ≤ 4 ^ 100 := by
    have h4 : (2 / Real.sqrt 100) * Metric.diam Θ / δ = 4 := by
      rw [hsqrt, hdiam]; norm_num [δ]
    rwa [h4] at hcard
  have hsub : Θ ⊆ ⋃ p ∈ Net, Metric.closedBall p δ := by
    intro θ hθ
    have hmem := hcov.subset_iUnion_closedBall hθ
    rwa [Real.coe_toNNReal δ (by norm_num [δ])] at hmem
  have hvol_box : volume Θ = 1 := by
    dsimp only [Θ]; rw [hyperrectBox_volume (by norm_num)]; norm_num
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 100)) = 2 * 50 := by
    rw [finrank_euclideanSpace_fin]
  have hvol_ball : ∀ p : EuclideanSpace ℝ (Fin 100),
      volume (Metric.closedBall p δ) =
        ENNReal.ofReal ((1 / 2 : ℝ) ^ 100 * (Real.pi ^ 50 / (Nat.factorial 50 : ℝ))) :=
    fun p ↦ by
      rw [InnerProductSpace.volume_closedBall_of_dim_even hfin p δ,
        finrank_euclideanSpace_fin, ← ENNReal.ofReal_pow (by norm_num [δ]),
        ← ENNReal.ofReal_mul (by norm_num [δ])]
  have hvol_le : (1 : ℝ≥0∞) ≤
      (Net.card : ℝ≥0∞) *
        ENNReal.ofReal ((1 / 2 : ℝ) ^ 100 * (Real.pi ^ 50 / (Nat.factorial 50 : ℝ))) := by
    calc
      (1 : ℝ≥0∞) = volume Θ := hvol_box.symm
      _ ≤ volume (⋃ p ∈ Net, Metric.closedBall p δ) := measure_mono hsub
      _ ≤ ∑ p ∈ Net, volume (Metric.closedBall p δ) := measure_biUnion_finset_le Net _
      _ = (Net.card : ℝ≥0∞) *
            ENNReal.ofReal ((1 / 2 : ℝ) ^ 100 * (Real.pi ^ 50 / (Nat.factorial 50 : ℝ))) := by
          simp_rw [hvol_ball]; simp [Finset.sum_const, nsmul_eq_mul]
  have hnet_enn : (Net.card : ℝ≥0∞) ≤ ENNReal.ofReal (4 ^ 100) := by
    rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hcard_le
  have hcomb : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 ^ 200 / (Nat.factorial 50 : ℝ)) := by
    refine hvol_le.trans ?_
    refine (mul_le_mul_of_nonneg_right hnet_enn zero_le).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpi : Real.pi ^ 50 ≤ 4 ^ 50 := pow_le_pow_left₀ Real.pi_nonneg Real.pi_lt_four.le 50
    have hnum :
        (4 : ℝ) ^ 100 * ((1 / 2 : ℝ) ^ 100 * (Real.pi ^ 50 / (Nat.factorial 50 : ℝ))) ≤
          (4 : ℝ) ^ 100 * ((1 / 2 : ℝ) ^ 100 * (4 ^ 50 / (Nat.factorial 50 : ℝ))) := by
      gcongr
    refine hnum.trans_eq ?_
    ring
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcomb
  have hfac : 2 ^ 200 < Nat.factorial 50 := by decide
  have hfac_real : (2 : ℝ) ^ 200 < (Nat.factorial 50 : ℝ) := by exact_mod_cast hfac
  have hlt1 : (2 : ℝ) ^ 200 / (Nat.factorial 50 : ℝ) < 1 :=
    (div_lt_one (by positivity)).mpr hfac_real
  linarith

/-- Exact diameter `diam(closedBall c ρ) = 2 ρ` when `1 ≤ N` and `0 ≤ ρ` (`L1312`). -/
theorem closedBall_diam_eq {N : ℕ} (hN : 1 ≤ N) (c : EuclideanSpace ℝ (Fin N)) {ρ : ℝ}
    (hρ : 0 ≤ ρ) : Metric.diam (Metric.closedBall c ρ) = 2 * ρ := by
  refine le_antisymm (Metric.diam_closedBall hρ) ?_
  let e0 : EuclideanSpace ℝ (Fin N) :=
    WithLp.toLp 2 (fun i : Fin N ↦ if i.1 = 0 then (1 : ℝ) else 0)
  have he0_norm : ‖e0‖ = 1 := by
    have hsq : ‖e0‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have : ∑ i : Fin N, ‖e0 i‖ ^ 2 = ∑ i : Fin N, if i = ⟨0, hN⟩ then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i = ⟨0, hN⟩
        · subst hi; simp [e0]
        · have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
          simp [e0, hi, hi0]
      rw [this]; simp
    nlinarith [norm_nonneg e0]
  have hx : c + ρ • e0 ∈ Metric.closedBall c ρ := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hρ, he0_norm, mul_one]
  have hy : c - ρ • e0 ∈ Metric.closedBall c ρ := by
    rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hρ, he0_norm, mul_one]
  have hdist : dist (c + ρ • e0) (c - ρ • e0) = 2 * ρ := by
    rw [dist_eq_norm, show (c + ρ • e0) - (c - ρ • e0) = (2 * ρ) • e0 by ext i; simp; ring,
      norm_smul, Real.norm_of_nonneg (by positivity), he0_norm, mul_one]
  rw [← hdist]
  exact Metric.dist_le_diam_of_mem Metric.isBounded_closedBall hx hy

theorem closedBall_subset_box {N : ℕ} (c : EuclideanSpace ℝ (Fin N)) (ρ : ℝ) :
    Metric.closedBall c ρ ⊆ {θ | ∀ i : Fin N, θ i ∈ Set.Icc (c i - ρ) (c i + ρ)} := by
  intro θ hθ i
  have hi : |θ i - c i| ≤ ρ := by
    have h1 := PiLp.norm_apply_le (θ - c) i
    rw [Real.norm_eq_abs, PiLp.sub_apply] at h1
    exact h1.trans (Metric.mem_closedBall.mp hθ)
  exact (abs_le.mp hi).imp (fun h ↦ by linarith) (fun h ↦ by linarith)

/-- Euclidean `δ`-covering net of `closedBall c ρ` with `ν = 2` whenever `1 ≤ N`, `0 < ρ`, and
`0 < δ ≤ 2 ρ` (`L1312`). -/
theorem exists_covering_net_closedBall {N : ℕ} (hN : 1 ≤ N) (c : EuclideanSpace ℝ (Fin N))
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hδ_le : δ ≤ 2 * ρ) :
    ∃ Net : Finset (EuclideanSpace ℝ (Fin N)),
      (Net : Set (EuclideanSpace ℝ (Fin N))) ⊆ Metric.closedBall c ρ ∧
        Metric.IsCover (Real.toNNReal δ) (Metric.closedBall c ρ) Net ∧
        (Net.card : ℝ) ≤ (2 * Metric.diam (Metric.closedBall c ρ) / δ) ^ N := by
  have hδ_ne : Real.toNNReal δ ≠ 0 := by
    intro h0; have := congrArg NNReal.toReal h0
    rw [Real.coe_toNNReal δ hδ.le, NNReal.coe_zero] at this; linarith
  have hsub : Metric.closedBall c ρ ⊆ Metric.closedBall c (Real.toNNReal ρ : ℝ) := by
    rw [Real.coe_toNNReal ρ hρ.le]
  obtain ⟨Net, hNet_sub, hNet_cov, hNet_card⟩ :=
    TauCeti.exists_finset_isCover_of_subset_closedBall hδ_ne hsub
  rw [finrank_euclideanSpace_fin, Real.coe_toNNReal ρ hρ.le, Real.coe_toNNReal δ hδ.le]
    at hNet_card
  have hdiam : Metric.diam (Metric.closedBall c ρ) = 2 * ρ := closedBall_diam_eq hN c hρ.le
  refine ⟨Net, hNet_sub, hNet_cov, hNet_card.trans (pow_le_pow_left₀ (by positivity) ?_ N)⟩
  rw [hdiam]
  have h1 : 1 ≤ 2 * ρ / δ := (one_le_div hδ).mpr hδ_le
  linarith [show (2 * (2 * ρ) / δ : ℝ) = 2 * ρ / δ + 2 * ρ / δ by ring]

end CoveringNets

end Papers.arxiv_2512_08601
