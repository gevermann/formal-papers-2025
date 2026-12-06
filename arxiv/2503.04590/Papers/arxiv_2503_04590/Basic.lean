module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam Van Tran, Le Thi Thanh Hai, "Global
   Finite-time and Global Fixed-time stable Dynamical Systems for solving Inverse Quasi-variational
   inequality problems", arXiv:2503.04590v1, https://arxiv.org/abs/2503.04590.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.FixedTimeLyapunov
public import PaperLib.Optimization.GameTheory.InverseVariationalInequality
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.InnerProductSpace.Convex
import PaperLib.Analysis.ODE.CompactExit
import PaperLib.Analysis.ODE.PeanoDissipative

/-!
# Preliminaries, IQVIP Fixed-Point Theory, and Operator Bounds (`arXiv:2503.04590`, Section 2)

Foundations for the inverse quasi-variational inequality problem (IQVIP), stability definitions for
autonomous dynamical systems, nominal projection dynamical systems, Assumption `(A)`, unique
solvability (Theorem 2.1), projection and inner-product inequalities (Lemma 2.2), unconditional
firm-nonexpansiveness lower bounds under `(A)` alone, and global Lipschitz continuity of the
projected residual operator `T` (Lemma 2.3).

## Source correspondence

Corresponds to `main.tex` (Section 1 intro equations and Section 2):
- Eq. (1.1), Eq. (1.2): `IsIQVIPSol`, `IsIVIPSol`, `isIQVIPSol_const_iff`,
  `isIVIPSol_iff_isVariationalInequalitySol_symm`.
- Section 2.1 Lemma (1)–(2): `hilbertProjection_eq_iff`, `norm_hilbertProjection_sub_le`.
- Definition 2.1 & `Zer(T)`: `zeroSet`, `IsEquilibrium`, `IsFiniteTimeStable`,
  `HasSettlingTimeBound`, `IsGloballyFiniteTimeStable`, `IsFixedTimeStable`.
- Eq. (2.2), Eq. (2.3), Remark 2.1 (lines 311–313): `iqviResidual`, `nominalField`,
  `nominalFieldTimeVar`, `isIQVIPSol_iff_iqviResidual_eq_zero`,
  `isIQVIPSol_iff_nominalField_eq_zero`.
- Assumption `(A)` (Eq. (2.4)): `IsMovingProjLip`, `IsAssumptionA`.
- Theorem 2.1 (lines 334–337): `existsUnique_isIQVIPSol`.
- Lemma 2.2 (lines 341–368): `norm_proj_iqvi_sub_le` (Part 1),
  `inner_iqviResidual_ge_of_beta` (Part 2 repaired), `norm_iqviResidual_le` (Part 3),
  `norm_iqviResidual_ge_of_beta` (Part 4 repaired), plus unconditional `(A)`-only lower bounds
  `inner_iqviResidual_ge_of_assumptionA` and `norm_iqviResidual_ge_of_assumptionA`.
- Lemma 2.3 (lines 412–418): `norm_iqviResidual_sub_le`, `lipschitzWith_iqviResidual`.

## Formalization notes

See `README.md#formalization-notes` and `Papers/arxiv_2503_04590/Examples.lean` for formal
counterexamples to Section 2.1 Lemma (1) (`v ∈ C` omitted and `w - u` instead of `w - v`) and
Lemma 2.2 Parts 2 and 4 (`√(L^2 + α^2 - 2αβ) + μ < β` omitted).
-/

public section

open Filter Function Metric Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2503_04590

/-! ### 1. IQVIP, IVIP, and Metric Projection Properties (Section 1 & Section 2.1) -/

section IQVIPAndProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A point `u* : H` solves the inverse quasi-variational inequality problem `IQVIP(Φ, f)`
(Eq. (1.1)) if `f u* ∈ Φ u*` and `⟪u*, y - f u*⟫_ℝ ≥ 0` for all `y ∈ Φ u*`. -/
@[expose] def IsIQVIPSol (Φ : H → Set H) (f : H → H) (uStar : H) : Prop :=
  GameTheory.IsInverseVariationalInequalitySol (Φ uStar) f uStar

/-- Definitional equality for `IsIQVIPSol`. -/
theorem isIQVIPSol_def (Φ : H → Set H) (f : H → H) (uStar : H) :
    IsIQVIPSol Φ f uStar = GameTheory.IsInverseVariationalInequalitySol (Φ uStar) f uStar := rfl

/-- Characterization of `IsIQVIPSol`. -/
@[simp, grind =]
theorem isIQVIPSol_iff {Φ : H → Set H} {f : H → H} {uStar : H} :
    IsIQVIPSol Φ f uStar ↔ f uStar ∈ Φ uStar ∧ ∀ y ∈ Φ uStar, 0 ≤ ⟪uStar, y - f uStar⟫_ℝ :=
  Iff.rfl

/-- For an IQVIP solution `u*`, `f u*` lies in the constraint set `Φ u*`. -/
theorem IsIQVIPSol.apply_mem {Φ : H → Set H} {f : H → H} {uStar : H} (h : IsIQVIPSol Φ f uStar) :
    f uStar ∈ Φ uStar := h.1

/-- For an IQVIP solution `u*`, `⟪u*, y - f u*⟫_ℝ ≥ 0` holds for every `y ∈ Φ u*`. -/
theorem IsIQVIPSol.inner_nonneg {Φ : H → Set H} {f : H → H} {uStar y : H}
    (h : IsIQVIPSol Φ f uStar) (hy : y ∈ Φ uStar) : 0 ≤ ⟪uStar, y - f uStar⟫_ℝ := h.2 y hy

/-- Special case of `IsIQVIPSol` for a fixed constraint set `Ω`: the inverse variational inequality
problem `IVIP(Ω, f)` (Eq. (1.2)). -/
@[expose] def IsIVIPSol (Ω : Set H) (f : H → H) (uStar : H) : Prop :=
  GameTheory.IsInverseVariationalInequalitySol Ω f uStar

/-- Definitional equality for `IsIVIPSol`. -/
theorem isIVIPSol_def (Ω : Set H) (f : H → H) (uStar : H) :
    IsIVIPSol Ω f uStar = GameTheory.IsInverseVariationalInequalitySol Ω f uStar := rfl

/-- When `Φ` is constant equal to `Ω`, `IQVIP(Φ, f)` reduces to `IVIP(Ω, f)`. -/
theorem isIQVIPSol_const_iff {Ω : Set H} {f : H → H} {uStar : H} :
    IsIQVIPSol (fun _ ↦ Ω) f uStar ↔ IsIVIPSol Ω f uStar := Iff.rfl

/-- When `f` is a bijection `e : H ≃ H`, `IVIP(Ω, e)` at `u*` reduces to the Stampacchia variational
inequality `VI(Ω, e.symm)` at `e u*` (Section 1, lines 140–146). -/
theorem isIVIPSol_iff_isVariationalInequalitySol_symm {Ω : Set H} (e : H ≃ H) {uStar : H} :
    IsIVIPSol Ω e uStar ↔ GameTheory.IsVariationalInequalitySol Ω e.symm (e uStar) :=
  GameTheory.isInverseVariationalInequalitySol_iff_isVariationalInequalitySol e

/-- Repaired Section 2.1 Lemma Item (1): for a nonempty complete convex set `C`, `v = P_C(u)` if
and only if `v ∈ C` and `⟪u - v, w - v⟫_ℝ ≤ 0` for all `w ∈ C`. -/
theorem hilbertProjection_eq_iff {C : Set H} (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) {u v : H} :
    v = GameTheory.hilbertProjection C hne hcomp hconv u ↔
      v ∈ C ∧ ∀ w ∈ C, ⟪u - v, w - v⟫_ℝ ≤ 0 :=
  GameTheory.eq_hilbertProjection_iff hne hcomp hconv

/-- Section 2.1 Lemma Item (2): the Hilbert metric projection onto a nonempty complete convex set
`C` is `1`-Lipschitz continuous on `H` (and hence on `C`). -/
theorem norm_hilbertProjection_sub_le {C : Set H} (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (u v : H) :
    ‖GameTheory.hilbertProjection C hne hcomp hconv u -
      GameTheory.hilbertProjection C hne hcomp hconv v‖ ≤ ‖u - v‖ := by
  have h := (GameTheory.lipschitzWith_one_hilbertProjection C hne hcomp hconv).dist_le_mul u v
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using h

end IQVIPAndProjection

/-! ### 2. Equilibrium Points and Stability Concepts (Definition 2.1) -/

section ZeroSetAndEquilibrium

variable {H : Type*} [Zero H]

/-- The zero set `Zer(T) = {u | T u = 0}` of a vector field `T : H → H` (line 294). -/
@[expose] def zeroSet (T : H → H) : Set H := {u : H | T u = 0}

/-- Characterization of membership in `zeroSet T`. -/
@[simp, grind =]
theorem mem_zeroSet_iff {T : H → H} {u : H} : u ∈ zeroSet T ↔ T u = 0 := Iff.rfl

/-- An equilibrium point of the autonomous dynamical system `\dot{u} = T(u)` (Definition 2.1). -/
@[expose] def IsEquilibrium (T : H → H) (uStar : H) : Prop := T uStar = 0

/-- Characterization of `IsEquilibrium`. -/
@[simp, grind =]
theorem isEquilibrium_iff {T : H → H} {uStar : H} : IsEquilibrium T uStar ↔ T uStar = 0 := Iff.rfl

end ZeroSetAndEquilibrium

/-- A function `V : H → ℝ` is radially unbounded if for every `R : ℝ`, there exists `r > 0`
such that `R ≤ V x` whenever `r ≤ ‖x‖`. -/
@[expose] def IsRadiallyUnbounded {H : Type*} [Norm H] (V : H → ℝ) : Prop :=
  ∀ R : ℝ, ∃ r > (0 : ℝ), ∀ x : H, r ≤ ‖x‖ → R ≤ V x

section StabilityDefs

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- An equilibrium `u*` is *finite-time stable* for `\dot{u} = T(u)` (Definition 2.1(a)) if it is
Lyapunov stable and there exists an open neighborhood `N` of `u*` such that every trajectory from
`u₀ ∈ N \ {u*}` exists globally, remains in `N \ {u*}` until a finite settling time `τ > 0` where
it converges to `u*`, and stays at `u*` thereafter. -/
@[expose] def IsFiniteTimeStable (T : H → H) (uStar : H) : Prop :=
  IsEquilibrium T uStar ∧ ODE.IsLyapunovStableOn T Set.univ uStar ∧
    ∃ N : Set H, IsOpen N ∧ uStar ∈ N ∧
      ∀ u₀ ∈ N \ {uStar},
        (∃ u : ℝ → H, ODE.IsGlobalForwardODESol T Set.univ u₀ u) ∧
        ∀ u : ℝ → H, ODE.IsGlobalForwardODESol T Set.univ u₀ u →
          ∃ τ > (0 : ℝ), (∀ t ∈ Set.Ico 0 τ, u t ∈ N \ {uStar}) ∧
            Tendsto u (𝓝 τ) (𝓝 uStar) ∧ ∀ t ≥ τ, u t = uStar

/-- An equilibrium `u*` is *globally finite-time stable* for `\dot{u} = T(u)` (Definition 2.1(b))
if it is finite-time stable with basin the entire space `H`. -/
@[expose] def IsGloballyFiniteTimeStable (T : H → H) (uStar : H) : Prop :=
  IsEquilibrium T uStar ∧ ODE.IsLyapunovStableOn T Set.univ uStar ∧
    ∀ u₀ ∈ ({uStar}ᶜ : Set H),
      (∃ u : ℝ → H, ODE.IsGlobalForwardODESol T Set.univ u₀ u) ∧
      ∀ u : ℝ → H, ODE.IsGlobalForwardODESol T Set.univ u₀ u →
        ∃ τ > (0 : ℝ), (∀ t ∈ Set.Ico 0 τ, u t ≠ uStar) ∧
          Tendsto u (𝓝 τ) (𝓝 uStar) ∧ ∀ t ≥ τ, u t = uStar

/-- Quantitative settling-time upper bound `τ ≤ B u₀` on a domain `S` around `u*`. -/
@[expose] def HasSettlingTimeBound (T : H → H) (uStar : H) (S : Set H) (B : H → ℝ) : Prop :=
  ∀ u₀ ∈ S \ {uStar}, ∀ u : ℝ → H, ODE.IsGlobalForwardODESol T Set.univ u₀ u →
    ∃ τ > (0 : ℝ), τ ≤ B u₀ ∧ (∀ t ∈ Set.Ico 0 τ, u t ≠ uStar) ∧
      Tendsto u (𝓝 τ) (𝓝 uStar) ∧ ∀ t ≥ τ, u t = uStar

/-- An equilibrium `u*` is *fixed-time stable* for `\dot{u} = T(u)` (Definition 2.1(c)) if it is
globally finite-time stable and admits a uniform initial-state-independent settling horizon
`Tmax ≥ 0`. -/
@[expose] def IsFixedTimeStable (T : H → H) (uStar : H) : Prop :=
  IsGloballyFiniteTimeStable T uStar ∧
    ∃ Tmax ≥ (0 : ℝ), ∀ u₀ : H, ∀ u : ℝ → H, ODE.IsGlobalForwardODESol T Set.univ u₀ u →
      ∀ t ≥ Tmax, u t = uStar

/-- Every globally finite-time stable equilibrium is finite-time stable. -/
theorem IsGloballyFiniteTimeStable.isFiniteTimeStable {T : H → H} {uStar : H}
    (h : IsGloballyFiniteTimeStable T uStar) : IsFiniteTimeStable T uStar := by
  refine ⟨h.1, h.2.1, Set.univ, isOpen_univ, mem_univ uStar, fun u₀ hu₀ ↦ ?_⟩
  obtain ⟨hex, hsettle⟩ := h.2.2 u₀ hu₀.2
  refine ⟨hex, fun u hu ↦ ?_⟩
  obtain ⟨τ, hτ_pos, hne, hlim, hzero⟩ := hsettle u hu
  exact ⟨τ, hτ_pos, fun t ht ↦ ⟨mem_univ _, hne t ht⟩, hlim, hzero⟩

/-- Every fixed-time stable equilibrium is globally finite-time stable. -/
theorem IsFixedTimeStable.isGloballyFiniteTimeStable {T : H → H} {uStar : H}
    (h : IsFixedTimeStable T uStar) : IsGloballyFiniteTimeStable T uStar := h.1

/-- Bridge from `IsFixedTimeStable T uStar` to global fixed-time stability of the shifted
vector field `x ↦ T (uStar + x)`. -/
theorem IsFixedTimeStable.to_odeIsGloballyFixedTimeStable {T : H → H} {uStar : H}
    (h : IsFixedTimeStable T uStar) :
    ODE.IsLyapunovStableOn (fun x ↦ T (uStar + x)) Set.univ 0 ∧
      ∃ Tmax ≥ (0 : ℝ), ∀ x : ℝ → H,
        ODE.IsGlobalForwardODESol (fun x ↦ T (uStar + x)) Set.univ (x 0) x →
          ∀ t ≥ Tmax, x t = 0 := by
  obtain ⟨⟨_, hlyap, _⟩, Tmax, hTmax, hsettle⟩ := h
  refine ⟨?_, Tmax, hTmax, fun x hx t ht ↦ ?_⟩
  · intro ε hε
    obtain ⟨δ, hδ, hstab⟩ := hlyap ε hε
    refine ⟨δ, hδ, fun x₀ _ hx₀ x hx t ht ↦ ?_⟩
    have hshift : ODE.IsGlobalForwardODESol T Set.univ (uStar + x₀) (fun s ↦ uStar + x s) :=
      ⟨by simp [hx.apply_zero], fun _ _ ↦ mem_univ _, fun s hs ↦ by
        simpa using (hx.hasDerivWithinAt hs).const_add uStar⟩
    have hdist : dist (uStar + x₀) uStar < δ := by simpa [dist_eq_norm] using hx₀
    simpa [dist_eq_norm] using hstab (uStar + x₀) trivial hdist (fun s ↦ uStar + x s) hshift t ht
  · have hshift : ODE.IsGlobalForwardODESol T Set.univ (uStar + x 0) (fun s ↦ uStar + x s) :=
      ⟨rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ by
        simpa using (hx.hasDerivWithinAt hs).const_add uStar⟩
    have hEq := hsettle (uStar + x 0) (fun s ↦ uStar + x s) hshift t ht
    exact add_eq_left.mp hEq

/-- Global forward ODE existence on a proper real normed space from continuity of `T` and a
continuous, positive definite, radially unbounded Lyapunov function `V` nonincreasing along
trajectories (`V'(u)(T(u)) ≤ 0` for `u ≠ u*`), via Cauchy–Peano local existence, sublevel
trapping, and uniform-step interval gluing. -/
theorem exists_isGlobalForwardODESol_of_continuous_lyapunov [ProperSpace H]
    {T : H → H} {uStar : H} {V : H → ℝ} {V' : H → H →L[ℝ] ℝ}
    (hT_cont : Continuous T)
    (hV_cont : Continuous V) (hV₀ : V uStar = 0) (hV_pos : ∀ u ≠ uStar, 0 < V u)
    (hV_rad : IsRadiallyUnbounded (fun x ↦ V (uStar + x)))
    (hV_nonpos : ∀ u ≠ uStar, HasFDerivAt V (V' u) u ∧ V' u (T u) ≤ 0) (u₀ : H) :
    ∃ u : ℝ → H, ODE.IsGlobalForwardODESol T Set.univ u₀ u := by
  let M : ℝ := V u₀ + 1
  obtain ⟨R₀, hR₀_pos, hR₀⟩ := hV_rad M
  let R : ℝ := R₀ + 1
  have hcomp : IsCompact (Metric.closedBall uStar R) := isCompact_closedBall uStar R
  have hne : (Metric.closedBall uStar R).Nonempty :=
    ⟨uStar, Metric.mem_closedBall_self (by linarith)⟩
  obtain ⟨z_max, _, hz_max⟩ := hcomp.exists_isMaxOn hne (continuous_norm.comp hT_cont).continuousOn
  let B : ℝ := max ‖T z_max‖ 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hT_bdd : ∀ z ∈ Metric.closedBall uStar R, ‖T z‖ ≤ B := fun z hz ↦
    (hz_max hz).trans (le_max_left _ _)
  let h : ℝ := 1 / B
  have hh_pos : 0 < h := one_div_pos.mpr hB_pos
  have hstep : ∀ y : H, V y ≤ V u₀ → ∃ w : ℝ → H,
      ODE.IsLocalForwardODESol T Set.univ y h w ∧ V (w h) ≤ V u₀ := by
    intro y hy
    have hy_R₀ : ‖y - uStar‖ < R₀ := by
      by_contra hge
      push Not at hge
      have := hR₀ (y - uStar) hge
      dsimp only at this
      rw [add_sub_cancel] at this
      linarith
    have hf_cont : ContinuousOn (uncurry fun _ : ℝ ↦ T) (Icc 0 h ×ˢ closedBall y 1) :=
      hT_cont.continuousOn.comp continuousOn_snd fun _ hp ↦ hp.2
    have hf_bound : ∀ t ∈ Icc 0 h, ∀ z ∈ closedBall y 1, ‖T z‖ ≤ B := fun _ _ z hz ↦ by
      refine hT_bdd z ?_
      rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
      calc ‖z - uStar‖ = ‖(z - y) + (y - uStar)‖ := by abel_nf
        _ ≤ ‖z - y‖ + ‖y - uStar‖ := norm_add_le _ _
        _ ≤ 1 + R₀ := add_le_add hz hy_R₀.le
        _ = R := by ring
    have hmul : B * max (h - 0) (0 - 0) ≤ 1 := by
      rw [sub_zero, sub_self, max_eq_left hh_pos.le]
      dsimp only [h]
      rw [mul_one_div_cancel hB_pos.ne']
    obtain ⟨w, _, hw₀, _, hw_deriv⟩ :=
      ODE.exists_eq_forall_mem_Icc_hasDerivWithinAt_of_continuousOn
        ⟨le_rfl, hh_pos.le⟩ zero_le_one hB_pos.le hmul hf_cont hf_bound
    have hw_sol : ODE.IsLocalForwardODESol T Set.univ y h w :=
      ⟨hh_pos.le, hw₀, fun _ _ ↦ mem_univ _, hw_deriv⟩
    have hv_cont : ContinuousOn (fun t ↦ V (w t)) (Icc 0 h) :=
      hV_cont.comp_continuousOn hw_sol.continuousOn
    have hv_nn : ∀ t ∈ Icc 0 h, 0 ≤ V (w t) := fun t _ ↦ by
      rcases eq_or_ne (w t) uStar with heq | hne'
      · simp [heq, hV₀]
      · exact (hV_pos (w t) hne').le
    have hv_anti : AntitoneOn (fun t ↦ V (w t)) (Icc 0 h) := by
      refine Real.antitoneOn_of_lowerLeftDini_nonpos_off_countable (convex_Icc 0 h) hv_cont
        ((countable_singleton 0).insert h) fun t ht ↦ ?_
      have ht_pos : 0 < t := lt_of_le_of_ne ht.1.1 (Ne.symm fun h0 ↦ ht.2 (Or.inr h0))
      have ht_lt : t < h := lt_of_le_of_ne ht.1.2 fun hh' ↦ ht.2 (Or.inl hh')
      rcases eq_or_ne (w t) uStar with heq | hne'
      · have hmin : IsLocalMin (fun s ↦ V (w s)) t := by
          filter_upwards [Icc_mem_nhds ht_pos ht_lt] with s hs
          simpa [heq, hV₀] using hv_nn s hs
        exact (Real.lowerLeftDini_le_upperLeftDini (fun s ↦ V (w s)) t).trans
          hmin.upperLeftDini_nonpos
      · obtain ⟨hVf, hle⟩ := hV_nonpos (w t) hne'
        have hwd : HasDerivAt w (T (w t)) t :=
          (hw_deriv t ⟨ht_pos.le, ht_lt.le⟩).hasDerivAt (Icc_mem_nhds ht_pos ht_lt)
        have hvd : HasDerivAt (fun s ↦ V (w s)) (V' (w t) (T (w t))) t :=
          hVf.comp_hasDerivAt t hwd
        rw [(Real.hasDerivWithinAt_Iio_iff_dini.mp hvd.hasDerivWithinAt).2]
        exact EReal.coe_le_coe_iff.mpr hle
    have hVh_le : V (w h) ≤ V u₀ := by
      have h1 := hv_anti ⟨le_rfl, hh_pos.le⟩ ⟨hh_pos.le, le_rfl⟩ hh_pos.le
      dsimp only at h1
      rw [hw₀] at h1
      exact h1.trans hy
    exact ⟨w, hw_sol, hVh_le⟩
  let MType : ℕ → Type _ := fun n ↦
    Σ x : ℝ → H,
      PLift (ODE.IsLocalForwardODESol T Set.univ u₀ ((n : ℝ) * h) x ∧ V (x ((n : ℝ) * h)) ≤ V u₀)
  let P : ∀ n : ℕ, MType n :=
    Nat.rec (motive := MType)
      ⟨fun _ ↦ u₀, ⟨by
        simpa only [Nat.cast_zero, zero_mul] using
          ODE.IsLocalForwardODESol.of_zero (x := fun _ ↦ u₀) (Ω := Set.univ) (x₀ := u₀) rfl
            (mem_univ u₀),
        by simp⟩⟩
      fun n ih ↦ by
        let y := ih.1 ((n : ℝ) * h)
        let w := Classical.choose (hstep y ih.2.down.2)
        have hw := Classical.choose_spec (hstep y ih.2.down.2)
        have hcast : ((n + 1 : ℕ) : ℝ) * h = (n : ℝ) * h + h := by push_cast; ring
        have hglued : ODE.IsLocalForwardODESol T Set.univ u₀ ((n + 1 : ℕ) * h)
            (ODE.glueForward ((n : ℝ) * h) ih.1 w) := by
          rw [hcast]
          exact ih.2.down.1.glue hw.1
        have hV_end : V (ODE.glueForward ((n : ℝ) * h) ih.1 w (((n + 1 : ℕ) : ℝ) * h)) ≤ V u₀ := by
          rw [hcast, ODE.glueForward_of_gt _ _ (lt_add_of_pos_right _ hh_pos), add_sub_cancel_left]
          exact hw.2
        exact ⟨ODE.glueForward ((n : ℝ) * h) ih.1 w, ⟨hglued, hV_end⟩⟩
  have hagree_succ : ∀ (n : ℕ) {t : ℝ}, t ≤ (n : ℝ) * h → (P (n + 1)).1 t = (P n).1 t :=
    fun n {t} ht ↦ ODE.glueForward_of_le _ _ ht
  have hagree : ∀ {m n : ℕ}, m ≤ n → ∀ {t : ℝ}, t ≤ (m : ℝ) * h → (P n).1 t = (P m).1 t := by
    intro m n hmn
    induction hmn with
    | refl => intro _ _; rfl
    | @step k hmk ih =>
      intro t ht
      have htk : t ≤ (k : ℝ) * h :=
        ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmk) hh_pos.le)
      exact (hagree_succ k htk).trans (ih ht)
  let u : ℝ → H := fun t ↦ (P (⌊max t 0 / h⌋₊ + 1)).1 t
  have hlt : ∀ t ≥ (0 : ℝ), t < ((⌊max t 0 / h⌋₊ + 1 : ℕ) : ℝ) * h := fun t ht ↦ by
    rw [max_eq_left ht]
    have hmul := (div_lt_iff₀ hh_pos).mp (Nat.lt_floor_add_one (t / h))
    exact_mod_cast hmul
  have hu_eq : ∀ (n : ℕ) {t : ℝ}, 0 ≤ t → t ≤ (n : ℝ) * h → u t = (P n).1 t := by
    intro n t ht htn
    let m : ℕ := ⌊max t 0 / h⌋₊ + 1
    have htm : t ≤ (m : ℝ) * h := (hlt t ht).le
    rcases le_total m n with hmn | hnm
    · exact (hagree hmn htm).symm
    · exact hagree hnm htn
  refine ⟨u, ?_, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
  · rw [hu_eq 0 le_rfl (by simp)]
    exact (P 0).2.down.1.apply_zero
  · let n : ℕ := ⌊max t 0 / h⌋₊ + 1
    have htn_lt : t < (n : ℝ) * h := hlt t ht
    have hux : u t = (P n).1 t := hu_eq n ht htn_lt.le
    rw [hux]
    have hnhds : Icc (0 : ℝ) ((n : ℝ) * h) ∈ 𝓝[Ici 0] t :=
      mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds htn_lt))
        fun _ hs ↦ ⟨hs.1, hs.2.le⟩
    exact (((P n).2.down.1.hasDerivWithinAt ⟨ht, htn_lt.le⟩).congr
      (fun s hs ↦ hu_eq n hs.1 hs.2) hux).mono_of_mem_nhdsWithin hnhds

end StabilityDefs

/-! ### 3. Nominal Projection Dynamical System, Assumption `(A)`, and Theorems 2.1–2.3 -/

section NominalAndAssumptionA

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The projected residual operator `T(u) = f(u) - P_{Φ(u)}(f(u) - α • u)` associated with
`IQVIP(Φ, f)` and scaling parameter `α`. -/
@[expose] noncomputable def iqviResidual (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u)) (f : H → H) (α : ℝ)
    (u : H) : H :=
  f u - GameTheory.hilbertProjection (Φ u) (hne u) (hcomp u) (hconv u) (f u - α • u)

/-- Definitional equality for `iqviResidual`. -/
theorem iqviResidual_def (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u)) (f : H → H) (α : ℝ) (u : H) :
    iqviResidual Φ hne hcomp hconv f α u =
      f u - GameTheory.hilbertProjection (Φ u) (hne u) (hcomp u) (hconv u) (f u - α • u) :=
  rfl

/-- Constant-gain nominal projection vector field (Eq. (2.2), `σ > 0`). -/
@[expose] noncomputable def nominalField (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u)) (f : H → H) (α σ : ℝ)
    (u : H) : H :=
  -(σ • iqviResidual Φ hne hcomp hconv f α u)

/-- Definitional equality for `nominalField`. -/
theorem nominalField_def (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u)) (f : H → H) (α σ : ℝ)
    (u : H) :
    nominalField Φ hne hcomp hconv f α σ u = -(σ • iqviResidual Φ hne hcomp hconv f α u) :=
  rfl

/-- Time-varying gain nominal projection vector field (Eq. (2.3)). -/
@[expose] noncomputable def nominalFieldTimeVar (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u)) (f : H → H) (α : ℝ)
    (σ : ℝ → ℝ) (t : ℝ) (u : H) : H :=
  -(σ t • iqviResidual Φ hne hcomp hconv f α u)

/-- Definitional equality for `nominalFieldTimeVar`. -/
theorem nominalFieldTimeVar_def (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u)) (f : H → H) (α : ℝ)
    (σ : ℝ → ℝ) (t : ℝ) (u : H) :
    nominalFieldTimeVar Φ hne hcomp hconv f α σ t u =
      -(σ t • iqviResidual Φ hne hcomp hconv f α u) :=
  rfl

/-- **Remark 2.1** (lines 311–313): for `0 < α`, `u*` solves `IQVIP(Φ, f)` if and only if it is
a zero of `iqviResidual Φ ... f α`. -/
theorem isIQVIPSol_iff_iqviResidual_eq_zero (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u)) {f : H → H} {α : ℝ}
    (hα : 0 < α) {uStar : H} :
    IsIQVIPSol Φ f uStar ↔ iqviResidual Φ hne hcomp hconv f α uStar = 0 := by
  rw [isIQVIPSol_def, GameTheory.isInverseVariationalInequalitySol_iff_hilbertProjection_eq
    (hne uStar) (hcomp uStar) (hconv uStar) hα, iqviResidual_def, sub_eq_zero, eq_comm]

/-- **Remark 2.1** (lines 311–313): for `0 < α` and `0 < σ`, `u*` solves `IQVIP(Φ, f)` if and
only if it is an equilibrium point of Eq. (2.2). -/
theorem isIQVIPSol_iff_nominalField_eq_zero (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u)) {f : H → H} {α σ : ℝ}
    (hα : 0 < α) (hσ : 0 < σ) {uStar : H} :
    IsIQVIPSol Φ f uStar ↔ IsEquilibrium (nominalField Φ hne hcomp hconv f α σ) uStar := by
  rw [isIQVIPSol_iff_iqviResidual_eq_zero Φ hne hcomp hconv hα, isEquilibrium_iff, nominalField,
    neg_eq_zero, smul_eq_zero, or_iff_right hσ.ne']

/-- **Remark 2.1** (lines 311–313): for `0 < α` and `σ t > 0` for all `t > 0`, `u*` solves
`IQVIP(Φ, f)` if and only if `u*` is an equilibrium of Eq. (2.3) for all `t > 0`. -/
theorem isIQVIPSol_iff_nominalFieldTimeVar_eq_zero (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u)) {f : H → H} {α : ℝ}
    {σ : ℝ → ℝ} (hα : 0 < α) (hσ : ∀ t > 0, 0 < σ t) {uStar : H} :
    IsIQVIPSol Φ f uStar ↔
      ∀ t > 0, IsEquilibrium (nominalFieldTimeVar Φ hne hcomp hconv f α σ t) uStar := by
  constructor
  · intro h t _
    have hz := (isIQVIPSol_iff_iqviResidual_eq_zero Φ hne hcomp hconv hα).mp h
    simp [isEquilibrium_iff, nominalFieldTimeVar, hz]
  · intro h
    rw [isIQVIPSol_iff_iqviResidual_eq_zero Φ hne hcomp hconv hα]
    have h1 := h 1 one_pos
    rw [isEquilibrium_iff, nominalFieldTimeVar, neg_eq_zero, smul_eq_zero,
      or_iff_right (hσ 1 one_pos).ne'] at h1
    exact h1

/-- Moving-set projection Lipschitz condition (Eq. (2.4)):
`‖P_{Φ(u)}(w) - P_{Φ(v)}(w)‖ ≤ μ * ‖u - v‖` for all `u, v, w`. -/
@[expose] def IsMovingProjLip (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u)) (μ : ℝ) : Prop :=
  ∀ u v w : H,
    ‖GameTheory.hilbertProjection (Φ u) (hne u) (hcomp u) (hconv u) w -
      GameTheory.hilbertProjection (Φ v) (hne v) (hcomp v) (hconv v) w‖ ≤ μ * ‖u - v‖

/-- Characterization of `IsMovingProjLip`. -/
@[simp, grind =]
theorem isMovingProjLip_iff {Φ : H → Set H} {hne : ∀ u, (Φ u).Nonempty}
    {hcomp : ∀ u, IsComplete (Φ u)} {hconv : ∀ u, Convex ℝ (Φ u)} {μ : ℝ} :
    IsMovingProjLip Φ hne hcomp hconv μ ↔
      ∀ u v w : H,
        ‖GameTheory.hilbertProjection (Φ u) (hne u) (hcomp u) (hconv u) w -
          GameTheory.hilbertProjection (Φ v) (hne v) (hcomp v) (hconv v) w‖ ≤ μ * ‖u - v‖ :=
  Iff.rfl

/-- **Assumption `(A)`** (lines 325–332): `f` is `L`-Lipschitz and `β`-strongly monotone, `μ > 0`
satisfies Eq. (2.4), and `√(L^2 + α^2 - 2αβ) + μ < α`. -/
@[expose] def IsAssumptionA (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u))
    (f : H → H) (L β α μ : ℝ) : Prop :=
  (∀ u v : H, ‖f u - f v‖ ≤ L * ‖u - v‖) ∧
    IsStronglyMonotoneOperator β f ∧
    0 < μ ∧
    IsMovingProjLip Φ hne hcomp hconv μ ∧
    Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) + μ < α

/-- Characterization of `IsAssumptionA`. -/
@[simp, grind =]
theorem isAssumptionA_iff {Φ : H → Set H} {hne : ∀ u, (Φ u).Nonempty}
    {hcomp : ∀ u, IsComplete (Φ u)} {hconv : ∀ u, Convex ℝ (Φ u)}
    {f : H → H} {L β α μ : ℝ} :
    IsAssumptionA Φ hne hcomp hconv f L β α μ ↔
      (∀ u v : H, ‖f u - f v‖ ≤ L * ‖u - v‖) ∧
      IsStronglyMonotoneOperator β f ∧
      0 < μ ∧
      IsMovingProjLip Φ hne hcomp hconv μ ∧
      Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) + μ < α :=
  Iff.rfl

namespace IsAssumptionA

variable {Φ : H → Set H} {hne : ∀ u, (Φ u).Nonempty}
  {hcomp : ∀ u, IsComplete (Φ u)} {hconv : ∀ u, Convex ℝ (Φ u)}
  {f : H → H} {L β α μ : ℝ}

theorem lip (h : IsAssumptionA Φ hne hcomp hconv f L β α μ) :
    ∀ u v : H, ‖f u - f v‖ ≤ L * ‖u - v‖ := h.1

theorem stronglyMonotone (h : IsAssumptionA Φ hne hcomp hconv f L β α μ) :
    IsStronglyMonotoneOperator β f := h.2.1

theorem mu_pos (h : IsAssumptionA Φ hne hcomp hconv f L β α μ) : 0 < μ := h.2.2.1

theorem movingProjLip (h : IsAssumptionA Φ hne hcomp hconv f L β α μ) :
    IsMovingProjLip Φ hne hcomp hconv μ := h.2.2.2.1

theorem contraction_lt (h : IsAssumptionA Φ hne hcomp hconv f L β α μ) :
    Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) + μ < α := h.2.2.2.2

/-- Assumption `(A)` unconditionally implies `0 < α`. -/
theorem alpha_pos (h : IsAssumptionA Φ hne hcomp hconv f L β α μ) : 0 < α := by
  have hsq : 0 ≤ Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) := Real.sqrt_nonneg _
  linarith [h.mu_pos, h.contraction_lt]

/-- On a nontrivial space, Assumption `(A)` implies `0 ≤ L`. -/
theorem lip_nonneg [Nontrivial H] (h : IsAssumptionA Φ hne hcomp hconv f L β α μ) : 0 ≤ L := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne H
  have hpos : 0 < ‖u - v‖ := norm_sub_pos_iff.mpr huv
  exact nonneg_of_mul_nonneg_left ((norm_nonneg (f u - f v)).trans (h.lip u v)) hpos

/-- On a nontrivial space, Assumption `(A)` implies `β ≤ L`. -/
theorem beta_le_lip [Nontrivial H] (h : IsAssumptionA Φ hne hcomp hconv f L β α μ) : β ≤ L :=
  h.stronglyMonotone.le_of_norm_sub_le h.lip

/-- On a nontrivial space, Assumption `(A)` implies `0 ≤ L ^ 2 + α ^ 2 - 2 * α * β`. -/
theorem radicand_nonneg [Nontrivial H] (h : IsAssumptionA Φ hne hcomp hconv f L β α μ) :
    0 ≤ L ^ 2 + α ^ 2 - 2 * α * β := by
  have hle : 2 * α * β ≤ 2 * α * L :=
    mul_le_mul_of_nonneg_left h.beta_le_lip (by linarith [h.alpha_pos])
  nlinarith [sq_nonneg (L - α)]

/-- On a nontrivial space, Assumption `(A)` implies `0 < β`. -/
theorem beta_pos [Nontrivial H] (h : IsAssumptionA Φ hne hcomp hconv f L β α μ) : 0 < β := by
  have hsqrt_lt : Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) < α := by
    linarith [h.mu_pos, h.contraction_lt]
  have hsq_lt : L ^ 2 + α ^ 2 - 2 * α * β < α ^ 2 := by
    calc L ^ 2 + α ^ 2 - 2 * α * β = Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) ^ 2 :=
          (Real.sq_sqrt h.radicand_nonneg).symm
      _ < α ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (L ^ 2 + α ^ 2 - 2 * α * β)]) hsqrt_lt
  nlinarith [sq_nonneg L, h.alpha_pos]

/-- On a nontrivial space, Assumption `(A)` implies `0 < L`. -/
theorem lip_pos [Nontrivial H] (h : IsAssumptionA Φ hne hcomp hconv f L β α μ) : 0 < L :=
  h.beta_pos.trans_le h.beta_le_lip

end IsAssumptionA

/-- Helper: quadratic bound `‖(f u - α • u) - (f v - α • v)‖^2 ≤ (L^2 + α^2 - 2αβ) * ‖u - v‖^2`.
-/
private lemma norm_sub_smul_sub_sq_le {f : H → H} {L β α : ℝ}
    (hLip : ∀ u v : H, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hMono : IsStronglyMonotoneOperator β f) (hα : 0 ≤ α) (u v : H) :
    ‖(f u - α • u) - (f v - α • v)‖ ^ 2 ≤ (L ^ 2 + α ^ 2 - 2 * α * β) * ‖u - v‖ ^ 2 := by
  have hdiff : (f u - α • u) - (f v - α • v) = (f u - f v) - α • (u - v) := by
    rw [smul_sub]; abel
  have hexp : ‖(f u - f v) - α • (u - v)‖ ^ 2 =
      ‖f u - f v‖ ^ 2 - 2 * (α * ⟪f u - f v, u - v⟫_ℝ) + α ^ 2 * ‖u - v‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hα, mul_pow]
  have hsq : ‖f u - f v‖ ^ 2 ≤ L ^ 2 * ‖u - v‖ ^ 2 := by
    have h0 := norm_nonneg (f u - f v)
    have h1 := hLip u v
    nlinarith
  have hstr := hMono u v
  rw [hdiff, hexp]
  nlinarith

/-- Helper: norm bound `‖(f u - α u) - (f v - α v)‖ ≤ √(L^2 + α^2 - 2αβ) * ‖u - v‖`. -/
private lemma norm_sub_smul_sub_le {f : H → H} {L β α : ℝ}
    (hLip : ∀ u v : H, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hMono : IsStronglyMonotoneOperator β f) (hα : 0 ≤ α) (u v : H) :
    ‖(f u - α • u) - (f v - α • v)‖ ≤ Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) * ‖u - v‖ := by
  rcases eq_or_ne u v with rfl | huv
  · simp
  · have hpos : 0 < ‖u - v‖ := norm_sub_pos_iff.mpr huv
    have hsq := norm_sub_smul_sub_sq_le hLip hMono hα u v
    have hrad : 0 ≤ L ^ 2 + α ^ 2 - 2 * α * β := by
      have hpos2 : 0 < ‖u - v‖ ^ 2 := sq_pos_of_pos hpos
      nlinarith [sq_nonneg ‖(f u - α • u) - (f v - α • v)‖]
    have hrhs_sq : (Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) * ‖u - v‖) ^ 2 =
        (L ^ 2 + α ^ 2 - 2 * α * β) * ‖u - v‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hrad]
    have hnn : 0 ≤ Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) * ‖u - v‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    nlinarith [norm_nonneg ((f u - α • u) - (f v - α • v))]

/-- Fixed-point contraction operator `u ↦ u - α⁻¹ • T(u)` associated with `iqviResidual`. -/
noncomputable def iqviFixedPointMap (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u)) (f : H → H) (α : ℝ)
    (u : H) : H :=
  u - (1 / α) • iqviResidual Φ hne hcomp hconv f α u

/-- Algebraic rewriting `α • iqviFixedPointMap ... u = P_{Φ(u)}(w_u) - w_u`. -/
private lemma smul_iqviFixedPointMap (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u)) (f : H → H) {α : ℝ}
    (hα : α ≠ 0) (u : H) :
    α • iqviFixedPointMap Φ hne hcomp hconv f α u =
      GameTheory.hilbertProjection (Φ u) (hne u) (hcomp u) (hconv u) (f u - α • u) -
        (f u - α • u) := by
  simp only [iqviFixedPointMap, iqviResidual_def, smul_sub, smul_smul, one_div,
    mul_inv_cancel₀ hα, one_smul]
  abel

/-- Key firm-nonexpansiveness Lipschitz bound for `iqviFixedPointMap` under Assumption `(A)`. -/
theorem norm_iqviFixedPointMap_sub_le (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u)) {f : H → H} {L β α μ : ℝ}
    (hA : IsAssumptionA Φ hne hcomp hconv f L β α μ) (u v : H) :
    ‖iqviFixedPointMap Φ hne hcomp hconv f α u - iqviFixedPointMap Φ hne hcomp hconv f α v‖ ≤
      ((Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) + μ) / α) * ‖u - v‖ := by
  have hα : 0 < α := hA.alpha_pos
  set wu := f u - α • u
  set wv := f v - α • v
  let Pu : H → H := fun z ↦ GameTheory.hilbertProjection (Φ u) (hne u) (hcomp u) (hconv u) z
  let Pv : H → H := fun z ↦ GameTheory.hilbertProjection (Φ v) (hne v) (hcomp v) (hconv v) z
  have hfirm : IsFirmlyNonexpansive (fun z : H ↦ z - Pu z) :=
    isFirmlyNonexpansive_sub_id_iff.mpr (GameTheory.isFirmlyNonexpansive_hilbertProjection
      (Φ u) (hne u) (hcomp u) (hconv u))
  have h1 : ‖(Pu wu - wu) - (Pu wv - wv)‖ ≤ ‖wu - wv‖ := by
    have heq : (Pu wu - wu) - (Pu wv - wv) = -((wu - Pu wu) - (wv - Pu wv)) := by abel
    rw [heq, norm_neg]
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
      hfirm.lipschitzWith_one.dist_le_mul wu wv
  have h2 : ‖Pu wv - Pv wv‖ ≤ μ * ‖u - v‖ := hA.movingProjLip u v wv
  have hwu : ‖wu - wv‖ ≤ Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) * ‖u - v‖ :=
    norm_sub_smul_sub_le hA.lip hA.stronglyMonotone hα.le u v
  have hsplit : α • (iqviFixedPointMap Φ hne hcomp hconv f α u -
      iqviFixedPointMap Φ hne hcomp hconv f α v) =
      ((Pu wu - wu) - (Pu wv - wv)) + (Pu wv - Pv wv) := by
    rw [smul_sub, smul_iqviFixedPointMap Φ hne hcomp hconv f hα.ne' u,
      smul_iqviFixedPointMap Φ hne hcomp hconv f hα.ne' v]
    dsimp only [Pu, Pv, wu, wv]
    abel
  have hbound : α * ‖iqviFixedPointMap Φ hne hcomp hconv f α u -
      iqviFixedPointMap Φ hne hcomp hconv f α v‖ ≤
      (Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) + μ) * ‖u - v‖ := by
    have hnorm := congrArg norm hsplit
    rw [norm_smul, Real.norm_of_nonneg hα.le] at hnorm
    rw [hnorm]
    calc ‖((Pu wu - wu) - (Pu wv - wv)) + (Pu wv - Pv wv)‖
        ≤ ‖(Pu wu - wu) - (Pu wv - wv)‖ + ‖Pu wv - Pv wv‖ := norm_add_le _ _
      _ ≤ ‖wu - wv‖ + μ * ‖u - v‖ := add_le_add h1 h2
      _ ≤ Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) * ‖u - v‖ + μ * ‖u - v‖ :=
          add_le_add hwu le_rfl
      _ = (Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) + μ) * ‖u - v‖ := by ring
  rw [div_mul_eq_mul_div, le_div_iff₀ hα, mul_comm _ α]
  exact hbound

/-- Under Assumption `(A)`, `iqviFixedPointMap` is a strict contraction. -/
theorem contractingWith_iqviFixedPointMap (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u)) {f : H → H} {L β α μ : ℝ}
    (hA : IsAssumptionA Φ hne hcomp hconv f L β α μ) :
    ContractingWith
      (Real.toNNReal ((Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) + μ) / α))
      (iqviFixedPointMap Φ hne hcomp hconv f α) := by
  have hα : 0 < α := hA.alpha_pos
  have hk_nn : 0 ≤ (Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) + μ) / α :=
    div_nonneg (add_nonneg (Real.sqrt_nonneg _) hA.mu_pos.le) hα.le
  refine ⟨?_, ?_⟩
  · change ((Real.toNNReal ((Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) + μ) / α) : ℝ≥0) : ℝ) < 1
    rw [Real.coe_toNNReal _ hk_nn, div_lt_one hα]
    exact hA.contraction_lt
  · refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [Real.coe_toNNReal _ hk_nn, dist_eq_norm, dist_eq_norm]
    exact norm_iqviFixedPointMap_sub_le Φ hne hcomp hconv hA u v

/-- **Theorem 2.1** (lines 334–337): under Assumption `(A)` on a Hilbert space `H`,
`IQVIP(Φ, f)` has a unique solution. -/
theorem existsUnique_isIQVIPSol [CompleteSpace H] (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u)) {f : H → H} {L β α μ : ℝ}
    (hA : IsAssumptionA Φ hne hcomp hconv f L β α μ) :
    ∃! uStar : H, IsIQVIPSol Φ f uStar := by
  have hα : 0 < α := hA.alpha_pos
  have hfix_iff : ∀ u : H, IsIQVIPSol Φ f u ↔ iqviFixedPointMap Φ hne hcomp hconv f α u = u := by
    intro u
    rw [isIQVIPSol_iff_iqviResidual_eq_zero Φ hne hcomp hconv hα, iqviFixedPointMap, sub_eq_self,
      smul_eq_zero, one_div, or_iff_right (inv_ne_zero hα.ne')]
  have hcontract := contractingWith_iqviFixedPointMap Φ hne hcomp hconv hA
  obtain ⟨uStar, hu_fix, -, -⟩ := hcontract.exists_fixedPoint (0 : H) (edist_ne_top _ _)
  refine ⟨uStar, (hfix_iff uStar).mpr hu_fix, fun u hu ↦ ?_⟩
  exact (hcontract.fixedPoint_unique ((hfix_iff u).mp hu)).trans
    (hcontract.fixedPoint_unique hu_fix).symm

/-- Unconditional sharp inner-product lower bound under Assumption `(A)` alone:
`(α - √(L^2 + α^2 - 2αβ) - μ) * ‖u - u*‖^2 ≤ ⟪u - u*, T(u)⟫_ℝ` for all `u`. -/
theorem inner_iqviResidual_ge_of_assumptionA (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u)) {f : H → H} {L β α μ : ℝ}
    (hA : IsAssumptionA Φ hne hcomp hconv f L β α μ) {uStar : H}
    (huStar : IsIQVIPSol Φ f uStar) (u : H) :
    (α - Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) - μ) * ‖u - uStar‖ ^ 2 ≤
      ⟪u - uStar, iqviResidual Φ hne hcomp hconv f α u⟫_ℝ := by
  have hα : 0 < α := hA.alpha_pos
  set G := iqviFixedPointMap Φ hne hcomp hconv f α
  have hG_fix : G uStar = uStar := by
    have hz := (isIQVIPSol_iff_iqviResidual_eq_zero Φ hne hcomp hconv hα).mp huStar
    simp [G, iqviFixedPointMap, hz]
  have hT : iqviResidual Φ hne hcomp hconv f α u = α • (u - G u) := by
    simp only [G, iqviFixedPointMap, sub_sub_cancel, smul_smul, one_div,
      mul_inv_cancel₀ hα.ne', one_smul]
  have hG_lip : ‖G u - G uStar‖ ≤
      ((Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) + μ) / α) * ‖u - uStar‖ :=
    norm_iqviFixedPointMap_sub_le Φ hne hcomp hconv hA u uStar
  have hsplit : α • (u - G u) = α • (u - uStar) - α • (G u - G uStar) := by
    simp only [hG_fix, smul_sub]
    abel
  have hcs : α * ⟪u - uStar, G u - G uStar⟫_ℝ ≤
      (Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) + μ) * ‖u - uStar‖ ^ 2 := by
    calc α * ⟪u - uStar, G u - G uStar⟫_ℝ
        ≤ α * (‖u - uStar‖ * ‖G u - G uStar‖) :=
          mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hα.le
      _ ≤ α * (‖u - uStar‖ *
            (((Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) + μ) / α) * ‖u - uStar‖)) := by
          gcongr
      _ = (Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) + μ) * ‖u - uStar‖ ^ 2 := by
          field_simp [hα.ne']
  rw [hT, hsplit, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  linarith

/-- Unconditional sharp norm lower bound under Assumption `(A)` alone:
`(α - √(L^2 + α^2 - 2αβ) - μ) * ‖u - u*‖ ≤ ‖T(u)‖` for all `u`. -/
theorem norm_iqviResidual_ge_of_assumptionA (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u)) {f : H → H} {L β α μ : ℝ}
    (hA : IsAssumptionA Φ hne hcomp hconv f L β α μ) {uStar : H}
    (huStar : IsIQVIPSol Φ f uStar) (u : H) :
    (α - Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) - μ) * ‖u - uStar‖ ≤
      ‖iqviResidual Φ hne hcomp hconv f α u‖ := by
  rcases eq_or_ne u uStar with rfl | hne_u
  · simp
  · have hpos : 0 < ‖u - uStar‖ := norm_sub_pos_iff.mpr hne_u
    have hin := inner_iqviResidual_ge_of_assumptionA Φ hne hcomp hconv hA huStar u
    have hcs := hin.trans (real_inner_le_norm (u - uStar) (iqviResidual Φ hne hcomp hconv f α u))
    have hmul : (α - Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) - μ) * ‖u - uStar‖ * ‖u - uStar‖ ≤
        ‖iqviResidual Φ hne hcomp hconv f α u‖ * ‖u - uStar‖ := by
      nlinarith [hcs]
    exact le_of_mul_le_mul_right hmul hpos

/-! ### 4. Lemmas 2.2 and 2.3 -/

/-- **Lemma 2.2, Part 1** (lines 349–351): for any IQVIP solution `u*` and `α > 0`,
`‖P_{Φ(u)}(f(u) - α u) - P_{Φ(u*)}(f(u*) - α u*)‖ ≤ (√(L^2 + α^2 - 2αβ) + μ) * ‖u - u*‖`. -/
theorem norm_proj_iqvi_sub_le (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u)) {f : H → H} {L β α μ : ℝ}
    (hLip : ∀ u v : H, ‖f u - f v‖ ≤ L * ‖u - v‖) (hMono : IsStronglyMonotoneOperator β f)
    (hPhi : IsMovingProjLip Φ hne hcomp hconv μ) (hα : 0 < α) {uStar : H}
    (_ : IsIQVIPSol Φ f uStar) (u : H) :
    ‖GameTheory.hilbertProjection (Φ u) (hne u) (hcomp u) (hconv u) (f u - α • u) -
      GameTheory.hilbertProjection (Φ uStar) (hne uStar) (hcomp uStar) (hconv uStar)
        (f uStar - α • uStar)‖ ≤
      (Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) + μ) * ‖u - uStar‖ := by
  set wu := f u - α • u
  set wuStar := f uStar - α • uStar
  let Pu : H → H := fun z ↦ GameTheory.hilbertProjection (Φ u) (hne u) (hcomp u) (hconv u) z
  let PuStar : H → H :=
    fun z ↦ GameTheory.hilbertProjection (Φ uStar) (hne uStar) (hcomp uStar) (hconv uStar) z
  have h1 : ‖Pu wu - Pu wuStar‖ ≤ ‖wu - wuStar‖ :=
    norm_hilbertProjection_sub_le (hne u) (hcomp u) (hconv u) wu wuStar
  have h2 : ‖Pu wuStar - PuStar wuStar‖ ≤ μ * ‖u - uStar‖ := hPhi u uStar wuStar
  have hwu : ‖wu - wuStar‖ ≤ Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) * ‖u - uStar‖ :=
    norm_sub_smul_sub_le hLip hMono hα.le u uStar
  calc ‖Pu wu - PuStar wuStar‖
      = ‖(Pu wu - Pu wuStar) + (Pu wuStar - PuStar wuStar)‖ := by abel_nf
    _ ≤ ‖Pu wu - Pu wuStar‖ + ‖Pu wuStar - PuStar wuStar‖ := norm_add_le _ _
    _ ≤ ‖wu - wuStar‖ + μ * ‖u - uStar‖ := add_le_add h1 h2
    _ ≤ Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) * ‖u - uStar‖ + μ * ‖u - uStar‖ :=
        add_le_add hwu le_rfl
    _ = (Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) + μ) * ‖u - uStar‖ := by ring

private lemma hilbertProjection_iqvi_eq_of_sol (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u)) {f : H → H} {α : ℝ}
    (hα : 0 < α) {uStar : H} (huStar : IsIQVIPSol Φ f uStar) :
    GameTheory.hilbertProjection (Φ uStar) (hne uStar) (hcomp uStar) (hconv uStar)
      (f uStar - α • uStar) = f uStar :=
  (GameTheory.isInverseVariationalInequalitySol_iff_hilbertProjection_eq (hne uStar)
    (hcomp uStar) (hconv uStar) hα).mp huStar

/-- **Lemma 2.2, Part 2 (repaired)** (lines 353–357): under the additional condition
`√(L^2 + α^2 - 2αβ) + μ < β` (Eq. (3.3)), for every `u ≠ u*`:
`0 < (β - √(L^2 + α^2 - 2αβ) - μ) * ‖u - u*‖^2 ≤ ⟪u - u*, T(u)⟫_ℝ`. -/
theorem inner_iqviResidual_ge_of_beta (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u)) {f : H → H} {L β α μ : ℝ}
    (hLip : ∀ u v : H, ‖f u - f v‖ ≤ L * ‖u - v‖) (hMono : IsStronglyMonotoneOperator β f)
    (hPhi : IsMovingProjLip Φ hne hcomp hconv μ) (hα : 0 < α)
    (hbeta : Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) + μ < β) {uStar : H}
    (huStar : IsIQVIPSol Φ f uStar) {u : H} (hu : u ≠ uStar) :
    0 < (β - Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) - μ) * ‖u - uStar‖ ^ 2 ∧
      (β - Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) - μ) * ‖u - uStar‖ ^ 2 ≤
        ⟪u - uStar, iqviResidual Φ hne hcomp hconv f α u⟫_ℝ := by
  have hPuStar := hilbertProjection_iqvi_eq_of_sol Φ hne hcomp hconv hα huStar
  have h1 := norm_proj_iqvi_sub_le Φ hne hcomp hconv hLip hMono hPhi hα huStar u
  rw [hPuStar] at h1
  have hcs : ⟪u - uStar, GameTheory.hilbertProjection (Φ u) (hne u) (hcomp u) (hconv u)
      (f u - α • u) - f uStar⟫_ℝ ≤
      (Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) + μ) * ‖u - uStar‖ ^ 2 := by
    calc ⟪u - uStar, GameTheory.hilbertProjection (Φ u) (hne u) (hcomp u) (hconv u)
          (f u - α • u) - f uStar⟫_ℝ
        ≤ ‖u - uStar‖ * ‖GameTheory.hilbertProjection (Φ u) (hne u) (hcomp u) (hconv u)
            (f u - α • u) - f uStar‖ := real_inner_le_norm _ _
      _ ≤ ‖u - uStar‖ * ((Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) + μ) * ‖u - uStar‖) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = (Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) + μ) * ‖u - uStar‖ ^ 2 := by ring
  have hstr : β * ‖u - uStar‖ ^ 2 ≤ ⟪u - uStar, f u - f uStar⟫_ℝ := by
    rw [real_inner_comm]; exact hMono u uStar
  have hsplit : iqviResidual Φ hne hcomp hconv f α u =
      (f u - f uStar) - (GameTheory.hilbertProjection (Φ u) (hne u) (hcomp u) (hconv u)
        (f u - α • u) - f uStar) := by
    rw [iqviResidual_def]; abel
  have hnorm_pos : 0 < ‖u - uStar‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hu)
  refine ⟨mul_pos (by linarith) hnorm_pos, ?_⟩
  rw [hsplit, inner_sub_right]
  linarith

/-- **Lemma 2.2, Part 3** (lines 359–361): for any IQVIP solution `u*` and `α > 0`,
`‖T(u)‖ ≤ (L + μ + √(L^2 + α^2 - 2αβ)) * ‖u - u*‖`. -/
theorem norm_iqviResidual_le (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u)) {f : H → H} {L β α μ : ℝ}
    (hLip : ∀ u v : H, ‖f u - f v‖ ≤ L * ‖u - v‖) (hMono : IsStronglyMonotoneOperator β f)
    (hPhi : IsMovingProjLip Φ hne hcomp hconv μ) (hα : 0 < α) {uStar : H}
    (huStar : IsIQVIPSol Φ f uStar) (u : H) :
    ‖iqviResidual Φ hne hcomp hconv f α u‖ ≤
      (L + μ + Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β)) * ‖u - uStar‖ := by
  have hPuStar := hilbertProjection_iqvi_eq_of_sol Φ hne hcomp hconv hα huStar
  have h1 := norm_proj_iqvi_sub_le Φ hne hcomp hconv hLip hMono hPhi hα huStar u
  rw [hPuStar] at h1
  have hsplit : iqviResidual Φ hne hcomp hconv f α u =
      (f u - f uStar) - (GameTheory.hilbertProjection (Φ u) (hne u) (hcomp u) (hconv u)
        (f u - α • u) - f uStar) := by
    rw [iqviResidual_def]; abel
  rw [hsplit]
  calc ‖(f u - f uStar) - (GameTheory.hilbertProjection (Φ u) (hne u) (hcomp u) (hconv u)
        (f u - α • u) - f uStar)‖
      ≤ ‖f u - f uStar‖ + ‖GameTheory.hilbertProjection (Φ u) (hne u) (hcomp u) (hconv u)
          (f u - α • u) - f uStar‖ := norm_sub_le _ _
    _ ≤ L * ‖u - uStar‖ + (Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) + μ) * ‖u - uStar‖ :=
        add_le_add (hLip u uStar) h1
    _ = (L + μ + Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β)) * ‖u - uStar‖ := by ring

/-- **Lemma 2.2, Part 4 (repaired)** (lines 363–367): under `√(L^2 + α^2 - 2αβ) + μ ≤ β`,
`‖T(u)‖ ≥ |β - μ - √(L^2 + α^2 - 2αβ)| * ‖u - u*‖` for all `u`. -/
theorem norm_iqviResidual_ge_of_beta (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u)) {f : H → H} {L β α μ : ℝ}
    (hLip : ∀ u v : H, ‖f u - f v‖ ≤ L * ‖u - v‖) (hMono : IsStronglyMonotoneOperator β f)
    (hPhi : IsMovingProjLip Φ hne hcomp hconv μ) (hα : 0 < α)
    (hbeta : Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) + μ ≤ β) {uStar : H}
    (huStar : IsIQVIPSol Φ f uStar) (u : H) :
    |β - μ - Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β)| * ‖u - uStar‖ ≤
      ‖iqviResidual Φ hne hcomp hconv f α u‖ := by
  have habs : |β - μ - Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β)| =
      β - μ - Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) := abs_of_nonneg (by linarith)
  rw [habs]
  have hPuStar := hilbertProjection_iqvi_eq_of_sol Φ hne hcomp hconv hα huStar
  have h1 := norm_proj_iqvi_sub_le Φ hne hcomp hconv hLip hMono hPhi hα huStar u
  rw [hPuStar] at h1
  have hstr_norm : β * ‖u - uStar‖ ≤ ‖f u - f uStar‖ := hMono.mul_norm_sub_le u uStar
  have hsplit : iqviResidual Φ hne hcomp hconv f α u =
      (f u - f uStar) - (GameTheory.hilbertProjection (Φ u) (hne u) (hcomp u) (hconv u)
        (f u - α • u) - f uStar) := by
    rw [iqviResidual_def]; abel
  rw [hsplit]
  have hrev := norm_sub_norm_le (f u - f uStar) (GameTheory.hilbertProjection (Φ u) (hne u)
    (hcomp u) (hconv u) (f u - α • u) - f uStar)
  nlinarith

/-- **Lemma 2.3** (lines 412–418): `iqviResidual` is globally `(2 * L + α + μ)`-Lipschitz
continuous when `0 ≤ α`. -/
theorem norm_iqviResidual_sub_le (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u)) {f : H → H} {L α μ : ℝ}
    (hLip : ∀ u v : H, ‖f u - f v‖ ≤ L * ‖u - v‖) (hPhi : IsMovingProjLip Φ hne hcomp hconv μ)
    (hα : 0 ≤ α) (u v : H) :
    ‖iqviResidual Φ hne hcomp hconv f α u - iqviResidual Φ hne hcomp hconv f α v‖ ≤
      (2 * L + α + μ) * ‖u - v‖ := by
  set wu := f u - α • u
  set wv := f v - α • v
  let Pu : H → H := fun z ↦ GameTheory.hilbertProjection (Φ u) (hne u) (hcomp u) (hconv u) z
  let Pv : H → H := fun z ↦ GameTheory.hilbertProjection (Φ v) (hne v) (hcomp v) (hconv v) z
  have h1 : ‖Pu wu - Pu wv‖ ≤ ‖wu - wv‖ :=
    norm_hilbertProjection_sub_le (hne u) (hcomp u) (hconv u) wu wv
  have hwu : ‖wu - wv‖ ≤ (L + α) * ‖u - v‖ := by
    have heq : wu - wv = (f u - f v) - α • (u - v) := by dsimp [wu, wv]; rw [smul_sub]; abel
    rw [heq]
    calc ‖(f u - f v) - α • (u - v)‖ ≤ ‖f u - f v‖ + ‖α • (u - v)‖ := norm_sub_le _ _
      _ = ‖f u - f v‖ + α * ‖u - v‖ := by rw [norm_smul, Real.norm_of_nonneg hα]
      _ ≤ L * ‖u - v‖ + α * ‖u - v‖ := add_le_add (hLip u v) le_rfl
      _ = (L + α) * ‖u - v‖ := by ring
  have h2 : ‖Pu wv - Pv wv‖ ≤ μ * ‖u - v‖ := hPhi u v wv
  have hsplit : iqviResidual Φ hne hcomp hconv f α u - iqviResidual Φ hne hcomp hconv f α v =
      (f u - f v) - ((Pu wu - Pu wv) + (Pu wv - Pv wv)) := by
    rw [iqviResidual_def, iqviResidual_def]; abel
  rw [hsplit]
  calc ‖(f u - f v) - ((Pu wu - Pu wv) + (Pu wv - Pv wv))‖
      ≤ ‖f u - f v‖ + ‖(Pu wu - Pu wv) + (Pu wv - Pv wv)‖ := norm_sub_le _ _
    _ ≤ ‖f u - f v‖ + (‖Pu wu - Pu wv‖ + ‖Pu wv - Pv wv‖) :=
        add_le_add le_rfl (norm_add_le _ _)
    _ ≤ L * ‖u - v‖ + ((L + α) * ‖u - v‖ + μ * ‖u - v‖) :=
        add_le_add (hLip u v) (add_le_add (h1.trans hwu) h2)
    _ = (2 * L + α + μ) * ‖u - v‖ := by ring

/-- `LipschitzWith` packaging of Lemma 2.3 (lines 412–418): `iqviResidual` is globally
`Real.toNNReal (max 0 (2 * L + α + μ))`-Lipschitz whenever `f` is `L`-Lipschitz, `Φ` satisfies
`IsMovingProjLip Φ μ`, and `0 ≤ α`. -/
theorem lipschitzWith_iqviResidual (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u)) {f : H → H} {L α μ : ℝ}
    (hLip : ∀ u v : H, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hPhi : IsMovingProjLip Φ hne hcomp hconv μ) (hα : 0 ≤ α) :
    LipschitzWith (Real.toNNReal (max 0 (2 * L + α + μ))) (iqviResidual Φ hne hcomp hconv f α) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [Real.coe_toNNReal _ (le_max_left _ _), dist_eq_norm, dist_eq_norm]
  have hle := norm_iqviResidual_sub_le Φ hne hcomp hconv hLip hPhi hα u v
  exact hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end NominalAndAssumptionA

end Papers.arxiv_2503_04590
