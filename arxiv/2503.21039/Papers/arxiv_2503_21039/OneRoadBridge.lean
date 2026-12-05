module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Héctor A. Chang-Lara and Sergio D. Zapeta-Tzul, "A dynamic model of congestion",
arXiv:2503.21039, https://arxiv.org/abs/2503.21039v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2503_21039.Appendix
public import Papers.arxiv_2503_21039.Beckmann
public import Papers.arxiv_2503_21039.DynamicKKT
public import Papers.arxiv_2503_21039.GeodesicWardrop
public import Papers.arxiv_2503_21039.OneRoad
public import Papers.arxiv_2503_21039.OneRoadQuadratic
public import Papers.arxiv_2503_21039.TimeExtended

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-Road Quadratic Bridge and Efficient Wardrop Equilibria

Section 5.1.2 (`arXiv:2503.21039v1`, lines 2395–2486) of Chang-Lara and Zapeta-Tzul,
"A dynamic model of congestion", proved under standard Lean axioms. Bridges the quadratic
one-road Beckmann potential `H_{α,β,ε}` to `quadObstacleSol` and establishes existence and exact
uniqueness of efficient Wardrop equilibrium edge flows on `depositDigraph oneRoadDigraph T` and
`timeDigraph oneRoadDigraph T`.

## Main declarations

- `oneRoadQuadPot`, `oneRoadQuadPot_scale`, `contDiffOn_oneRoadQuadPot`, `convexOn_oneRoadQuadPot`,
  `oneRoadQuadPot_strictMono_ab`, `gradWithin_oneRoadQuadPot`
- `beckmannMinimizers_oneRoadQuadPot_scale`, `oneRoadQuadPot_beckmann_iff_quadObstacleSol`
- `oneRoadQuadPot_wardrop_existence`
-/

@[expose] public section

namespace Papers.arxiv_2503_21039

open Filter Finset Function Set TauCeti
open scoped ContDiff ENNReal Topology Papers.arxiv_2503_21039

/-- Stationary quadratic potential on the one-road graph
`H_{α,β,ε}(j) = (α / 2) j_{ab}^2 + (β / 2) j_{aa}^2 + ε j_{aa}` (Section 5.1.2, line 2399). -/
noncomputable def oneRoadQuadPot (α β ε : ℝ) (j : Edge oneRoadDigraph → ℝ) : ℝ :=
  (α / 2) * j oneRoadAB ^ 2 + (β / 2) * j oneRoadAA ^ 2 + ε * j oneRoadAA

theorem oneRoadQuadPot_def (α β ε : ℝ) (j : Edge oneRoadDigraph → ℝ) :
    oneRoadQuadPot α β ε j =
      (α / 2) * j oneRoadAB ^ 2 + (β / 2) * j oneRoadAA ^ 2 + ε * j oneRoadAA := rfl
@[simp, grind =] theorem oneRoadQuadPot_pair (α β ε a b : ℝ) :
    oneRoadQuadPot α β ε (oneRoadPair a b) = (α / 2) * b ^ 2 + (β / 2) * a ^ 2 + ε * a := by
  simp [oneRoadQuadPot_def]

/-- Scaling identity `H_{α,β,ε}(j) = α * H_{1, β/α, ε/α}(j)` for `α ≠ 0` (line 2409). -/
theorem oneRoadQuadPot_scale {α : ℝ} (hα : α ≠ 0) (β ε : ℝ) (j : Edge oneRoadDigraph → ℝ) :
    oneRoadQuadPot α β ε j = α * oneRoadQuadPot 1 (β / α) (ε / α) j := by
  simp only [oneRoadQuadPot_def]; field_simp [hα]

/-- Smoothness `ContDiffOn ℝ 1` of `oneRoadQuadPot α β ε` on `orthant (Edge oneRoadDigraph)`. -/
theorem contDiffOn_oneRoadQuadPot (α β ε : ℝ) :
    ContDiffOn ℝ 1 (oneRoadQuadPot α β ε) (orthant (Edge oneRoadDigraph)) := by
  let paa : (Edge oneRoadDigraph → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj oneRoadAA
  let pab : (Edge oneRoadDigraph → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj oneRoadAB
  exact (((contDiff_const.mul (pab.contDiff.pow 2)).add
    (contDiff_const.mul (paa.contDiff.pow 2))).add (contDiff_const.mul paa.contDiff)).contDiffOn

private lemma sq_convex_comb_le {x y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
  have hsq : 0 ≤ a * b * (x - y) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  have hid :
      (a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by ring
  rw [hab, one_mul] at hid; linarith

/-- Convexity of `oneRoadQuadPot α β ε` on `orthant (Edge oneRoadDigraph)` for `α ≥ 0, β ≥ 0`. -/
theorem convexOn_oneRoadQuadPot {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (ε : ℝ) :
    ConvexOn ℝ (orthant (Edge oneRoadDigraph)) (oneRoadQuadPot α β ε) := by
  refine ⟨convex_orthant _, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [oneRoadQuadPot_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left
      (sq_convex_comb_le (x := x oneRoadAB) (y := y oneRoadAB) ha hb hab) (by linarith : 0 ≤ α / 2),
    mul_le_mul_of_nonneg_left
      (sq_convex_comb_le (x := x oneRoadAA) (y := y oneRoadAA) ha hb hab) (by linarith : 0 ≤ β / 2)]

/-- Strict monotonicity of `oneRoadQuadPot α β ε` along `oneRoadAB` when `α > 0`, `β ≥ 0`, `ε ≥ 0`
(lines 2405–2406). -/
theorem oneRoadQuadPot_strictMono_ab {α β ε : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hε : 0 ≤ ε)
    {i h : Edge oneRoadDigraph → ℝ}
    (hi : i ∈ orthant (Edge oneRoadDigraph)) (hh : h ∈ orthant (Edge oneRoadDigraph))
    (hab : 0 < h oneRoadAB) : oneRoadQuadPot α β ε i < oneRoadQuadPot α β ε (i + h) := by
  simp only [oneRoadQuadPot_def, Pi.add_apply]
  have hi_aa := hi oneRoadAA; have hh_aa := hh oneRoadAA; have hi_ab := hi oneRoadAB
  nlinarith [mul_lt_mul_of_pos_left (show i oneRoadAB ^ 2 < (i oneRoadAB + h oneRoadAB) ^ 2 by
      nlinarith) (by linarith : 0 < α / 2),
    mul_le_mul_of_nonneg_left (show i oneRoadAA ^ 2 ≤ (i oneRoadAA + h oneRoadAA) ^ 2 by
      nlinarith) (by linarith : 0 ≤ β / 2)]

/-- Orthant gradient formula for `oneRoadQuadPot α β ε`. -/
theorem gradWithin_oneRoadQuadPot (α β ε : ℝ) {j : Edge oneRoadDigraph → ℝ}
    (hj : j ∈ orthant (Edge oneRoadDigraph)) :
    gradWithin (oneRoadQuadPot α β ε) j = oneRoadPair (β * j oneRoadAA + ε) (α * j oneRoadAB) := by
  let paa : (Edge oneRoadDigraph → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj oneRoadAA
  let pab : (Edge oneRoadDigraph → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj oneRoadAB
  have hfd : HasFDerivAt (oneRoadQuadPot α β ε)
      ((α * j oneRoadAB) • pab + (β * j oneRoadAA) • paa + ε • paa) j :=
    ((((pab.hasFDerivAt.pow 2).const_mul (α / 2)).congr_fderiv (by ext m; simp [pab]; ring)).add
      (((paa.hasFDerivAt.pow 2).const_mul (β / 2)).congr_fderiv
        (by ext m; simp [paa]; ring))).add (paa.hasFDerivAt.const_mul ε)
  have hfw := hfd.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_orthant _ j hj)
  ext e; rcases oneRoad_edge_cases e with rfl | rfl <;>
    · rw [gradWithin_apply, partialDerivWithin_def, hfw]
      simp [paa, pab, oneRoadAA_ne_oneRoadAB, oneRoadAA_ne_oneRoadAB.symm]

/-- Positive scaling invariance of Beckmann minimizers for `oneRoadQuadPot α β ε` (`α > 0`,
line 2409). -/
theorem beckmannMinimizers_oneRoadQuadPot_scale {α : ℝ} (hα : 0 < α) (β ε : ℝ) (T : ℕ) :
    BeckmannMinimizers (depositDigraph oneRoadDigraph T)
      {depositInitInc T oneRoadMu - depositEndInc T oneRoadNu}
      (depositTimeSumPotential T fun j _ ↦ oneRoadQuadPot α β ε j) =
    BeckmannMinimizers (depositDigraph oneRoadDigraph T)
      {depositInitInc T oneRoadMu - depositEndInc T oneRoadNu}
      (depositTimeSumPotential T fun j _ ↦ oneRoadQuadPot 1 (β / α) (ε / α) j) := by
  have hpot : (depositTimeSumPotential T fun j _ ↦ oneRoadQuadPot α β ε j) = fun i ↦
      α * depositTimeSumPotential T (fun j _ ↦ oneRoadQuadPot 1 (β / α) (ε / α) j) i := by
    ext i; simp only [depositTimeSumPotential_apply, oneRoadQuadPot_scale hα.ne', Finset.mul_sum]
  ext i
  simp only [mem_beckmannMinimizers_iff, Set.mem_singleton_iff, IsMinOn, IsMinFilter,
    Filter.eventually_principal, Set.mem_ofPred_eq, hpot]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun k _ ↦ mul_le_mul_iff_right₀ hα

/-- Explicit quadratic Beckmann minimizer characterization (Corollary, lines 2481–2486): for
`0 ≤ β`, `0 < ε`, and `1 ≤ T`, `i` minimizes
`depositTimeSumPotential T (fun j _ ↦ oneRoadQuadPot 1 β ε j)` over nonnegative deposit flows
with divergence `ι₀[μ] - ι_ω[ν]` if and only if `i = oneRoadFlowOfSeq T (quadObstacleSol β ε T)`. -/
theorem oneRoadQuadPot_beckmann_iff_quadObstacleSol {β ε : ℝ} (hβ : 0 ≤ β) (hε : 0 < ε)
    {T : ℕ} (hT : 1 ≤ T) (i : Edge (depositDigraph oneRoadDigraph T) → ℝ) :
    i ∈ BeckmannMinimizers (depositDigraph oneRoadDigraph T)
      {depositInitInc T oneRoadMu - depositEndInc T oneRoadNu}
      (depositTimeSumPotential T fun j _ ↦ oneRoadQuadPot 1 β ε j) ↔
    i = oneRoadFlowOfSeq T (quadObstacleSol β ε T) := by
  let H : (Edge oneRoadDigraph → ℝ) → ℕ → ℝ := fun j _ ↦ oneRoadQuadPot 1 β ε j
  have hL_eq : ∀ k : ℕ → ℝ,
      obstacleFunctional (fun j dj t ↦ H (oneRoadPair j |dj|) t) T k =
        quadObstacleEnergy β ε T k := fun k ↦ by
    rw [obstacleFunctional_apply, quadObstacleEnergy_def]
    exact Finset.sum_congr rfl fun t _ ↦ by dsimp only [H]; rw [oneRoadQuadPot_pair, sq_abs]
  change i ∈ BeckmannMinimizers (depositDigraph oneRoadDigraph T)
      {depositInitInc T oneRoadMu - depositEndInc T oneRoadNu} (depositTimeSumPotential T H) ↔ _
  rw [oneRoad_beckmann_iff_obstacle hT (fun _ _ ↦ (contDiffOn_oneRoadQuadPot 1 β ε).continuousOn)
    (fun _ _ _ _ hi hh hab ↦ oneRoadQuadPot_strictMono_ab zero_lt_one hβ hε.le hi hh hab)]
  constructor
  · rintro ⟨hdiv, hi_orth, hj_obs⟩
    obtain ⟨hj0, hjT, hj_nn, _, hi_eq⟩ := oneRoadSeqOfFlow_properties hT hi_orth hdiv
    obtain ⟨_, _, _, hj_min⟩ := mem_obstacleMinimizers_iff.mp hj_obs
    have hj_obs_eq := (quadObstacle_eq_iff_isMin hβ hT hj0 hjT hj_nn).mpr fun k hk_nn hk0 hkT ↦ by
      rw [← hL_eq, ← hL_eq]; exact hj_min k hk_nn hk0 hkT
    have huniq := quadObstacle_unique hβ hT hj_obs_eq (quadObstacleSol_solves_obstacle_eq hβ hε hT)
      (hj0.trans (quadObstacleSol_zero hβ hT).symm) (hjT.trans (quadObstacleSol_self hβ hT).symm)
    rw [hi_eq]; refine eq_oneRoadFlowOfSeq_of_rel (fun t ↦ by
        rw [oneRoadFlowOfSeq_aa]; exact huniq _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      (fun t ↦ ?_) (fun _ ↦ by simp) (fun t ↦ ?_) <;>
      · simp only [oneRoadFlowOfSeq_ab, oneRoadFlowOfSeq_deposit_one, diffBack_apply,
          Nat.add_sub_cancel]
        rw [huniq (t.val + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          huniq t.val (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
  · rintro rfl
    have hgt : ∀ t, T < t → quadObstacleSol β ε T t = 0 := fun t ht ↦ by
      rw [quadObstacleSol_def]
      exact ite_eq_right_iff.mpr fun h ↦ absurd (le_trans h (min_le_left _ _)) (not_le_of_gt ht)
    refine ⟨divFlow_oneRoadFlowOfSeq hT (quadObstacleSol_zero hβ hT) (quadObstacleSol_self hβ hT),
      oneRoadFlowOfSeq_mem_orthant (fun t _ ↦ quadObstacleSol_nonneg hβ hε hT t)
        fun _ ht ↦ diffBack_quadObstacleSol_nonpos hβ hε hT (Finset.mem_Icc.mp ht).1, ?_⟩
    rw [oneRoadSeqOfFlow_oneRoadFlowOfSeq (quadObstacleSol_zero hβ hT) hgt,
      mem_obstacleMinimizers_iff]
    refine ⟨fun t _ ↦ quadObstacleSol_nonneg hβ hε hT t, quadObstacleSol_zero hβ hT,
      quadObstacleSol_self hβ hT, fun k hk_nn hk0 hkT ↦ ?_⟩
    rw [hL_eq, hL_eq]
    exact (quadObstacle_eq_iff_isMin hβ hT (quadObstacleSol_zero hβ hT)
      (quadObstacleSol_self hβ hT) (fun t _ ↦ quadObstacleSol_nonneg hβ hε hT t)).mp
      (quadObstacleSol_solves_obstacle_eq hβ hε hT) k hk_nn hk0 hkT

private lemma single_walk_feasible_oneRoad {T : ℕ} (hT : 1 ≤ T) :
    basisVec (Walk.single (timeEdge oneRoadAB ⟨0, hT⟩)) ∈
      FeasibleProfiles (timeDigraph oneRoadDigraph T)
        (extendedPlanSet T (PiCouplings oneRoadMu oneRoadNu)) := by
  classical
  let q0' : Walk (timeDigraph oneRoadDigraph T) → ℝ :=
    basisVec (Walk.single (timeEdge oneRoadAB ⟨0, hT⟩))
  have hprob : q0' ∈ ProbDistSet (Walk (timeDigraph oneRoadDigraph T)) := basisVec_mem_probDistSet _
  have htp : transportPlan q0' = basisVec ((0, (0 : Fin (T + 1))), (1, ⟨1, by omega⟩)) := by
    rw [transportPlan_single_walk]; rfl
  refine ⟨hprob, transportPlan_mem_probDistSet hprob, fun x t hp ↦ ?_, fun y s hp ↦ ?_, ?_⟩
  · rw [htp, margSrc_def] at hp; by_contra hne
    have : ∑ y : Fin 2 × Fin (T + 1), basisVec (((0 : Fin 2), (0 : Fin (T + 1))),
        ((1 : Fin 2), (⟨1, by omega⟩ : Fin (T + 1)))) ((x, t), y) = 0 :=
      Finset.sum_eq_zero fun y _ ↦ basisVec_apply_of_ne fun heq ↦
        hne <| congrArg (fun p : (Fin 2 × Fin (T + 1)) × (Fin 2 × Fin (T + 1)) ↦ p.1.2.val) heq
    linarith
  · rw [htp, margDst_def] at hp; by_contra hne
    have : ∑ x : Fin 2 × Fin (T + 1), basisVec (((0 : Fin 2), (0 : Fin (T + 1))),
        ((1 : Fin 2), (⟨1, by omega⟩ : Fin (T + 1)))) (x, (y, s)) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ basisVec_apply_of_ne fun heq ↦ hne <| by
        have hv := congrArg (fun p : (Fin 2 × Fin (T + 1)) × (Fin 2 × Fin (T + 1)) ↦ p.2.2.val) heq
        dsimp only at hv; omega
    linarith
  · have htp_eq : timeProjPlan T (transportPlan q0') = basisVec ((0 : Fin 2), (1 : Fin 2)) := by
      ext ⟨x, y⟩; rw [timeProjPlan_apply, htp]
      by_cases hxy : (x, y) = (0, 1)
      · rcases hxy with ⟨rfl, rfl⟩; rw [basisVec_apply_self]
        rw [Finset.sum_eq_single (0 : Fin (T + 1)) (fun t _ ht ↦ Finset.sum_eq_zero fun s _ ↦
            basisVec_apply_of_ne fun h ↦ ht <| congrArg Prod.snd (congrArg Prod.fst h))
            (fun h ↦ absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single (⟨1, by omega⟩ : Fin (T + 1)) (fun s _ hs ↦
            basisVec_apply_of_ne fun h ↦ hs <| congrArg Prod.snd (congrArg Prod.snd h))
            (fun h ↦ absurd (Finset.mem_univ _) h)]
        exact basisVec_apply_self _
      · rw [basisVec_apply_of_ne hxy]
        exact Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun s _ ↦
          basisVec_apply_of_ne fun h ↦ hxy <|
            congrArg (fun p : (Fin 2 × Fin (T + 1)) × (Fin 2 × Fin (T + 1)) ↦ (p.1.1, p.2.1)) h
    rw [htp_eq, mem_piCouplings_iff]
    refine ⟨basisVec_mem_probDistSet _, ?_, ?_⟩ <;> ext z <;> fin_cases z <;>
      simp [margSrc_def, margDst_def, oneRoadMu_def, oneRoadNu_def, Fin.sum_univ_two]

/-- Existence and explicit flow characterization of efficient Wardrop equilibria for the one-road
quadratic potential (Section 5.1.2, lines 2395–2486): for `α > 0`, `β ≥ 0`, `ε > 0`, and `T ≥ 1`,
an efficient Wardrop equilibrium exists on both `depositDigraph oneRoadDigraph T` and
`timeDigraph oneRoadDigraph T` for `Γ = PiCouplings oneRoadMu oneRoadNu`, and a feasible profile
`q` on `depositDigraph oneRoadDigraph T` (respectively `q'` on `timeDigraph oneRoadDigraph T`)
is an efficient Wardrop equilibrium if and only if its edge flow equals
`oneRoadFlowOfSeq T (quadObstacleSol (β / α) (ε / α) T)` (respectively its deposit lift has that
edge flow). -/
theorem oneRoadQuadPot_wardrop_existence {α β ε : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hε : 0 < ε)
    {T : ℕ} (hT : 1 ≤ T) :
    let Γ : Set (Fin 2 × Fin 2 → ℝ) := PiCouplings oneRoadMu oneRoadNu
    let g' : (Edge (timeDigraph oneRoadDigraph T) → ℝ) →
        (Edge (timeDigraph oneRoadDigraph T) → ℝ) :=
      gradWithin (timeSumPotential T fun j _ ↦ oneRoadQuadPot α β ε j)
    let iStar := oneRoadFlowOfSeq T (quadObstacleSol (β / α) (ε / α) T)
    (WardropEquilibria (depositDigraph oneRoadDigraph T) (depositExtendedPlanSet T Γ)
      (depositCostExt T g')).Nonempty ∧
    (WardropEquilibria (timeDigraph oneRoadDigraph T) (extendedPlanSet T Γ) g').Nonempty ∧
    (∀ q ∈ FeasibleProfiles (depositDigraph oneRoadDigraph T) (depositExtendedPlanSet T Γ),
      q ∈ WardropEquilibria (depositDigraph oneRoadDigraph T) (depositExtendedPlanSet T Γ)
        (depositCostExt T g') ↔ edgeFlow q = iStar) ∧
    (∀ q' ∈ FeasibleProfiles (timeDigraph oneRoadDigraph T) (extendedPlanSet T Γ),
      q' ∈ WardropEquilibria (timeDigraph oneRoadDigraph T) (extendedPlanSet T Γ) g' ↔
        edgeFlow (profileToDeposit T q') = iStar) := by
  classical
  dsimp only
  let Γ := PiCouplings oneRoadMu oneRoadNu
  let H : (Edge oneRoadDigraph → ℝ) → ℕ → ℝ := fun j _ ↦ oneRoadQuadPot α β ε j
  let H' := timeSumPotential T H; let g' := gradWithin H'
  let iStar := oneRoadFlowOfSeq T (quadObstacleSol (β / α) (ε / α) T)
  have hH_c1 : ∀ t : Fin T, ContDiffOn ℝ 1 (fun j ↦ H j (t.val + 1))
      (orthant (Edge oneRoadDigraph)) := fun _ ↦ contDiffOn_oneRoadQuadPot α β ε
  have hH_conv : ∀ t : Fin T, ConvexOn ℝ (orthant (Edge oneRoadDigraph))
      (fun j ↦ H j (t.val + 1)) := fun _ ↦ convexOn_oneRoadQuadPot hα.le hβ ε
  have hH'_pot : IsPotentialFor H' g' := ⟨contDiffOn_timeSumPotential T hH_c1, fun _ _ ↦ rfl⟩
  have hH_dep_pot := isPotentialFor_depositPotentialExt T hH'_pot
  have hg'_nn : ∀ i ∈ orthant (Edge (timeDigraph oneRoadDigraph T)), ∀ e, 0 ≤ g' i e := by
    intro i hi e; rcases (timeEdgeEquiv oneRoadDigraph T).symm.surjective e with ⟨⟨e₀, t⟩, rfl⟩
    rw [timeEdgeEquiv_symm_apply]; dsimp only [g', H']
    rw [gradWithin_timeSumPotential_timeEdge T hH_c1 hi e₀ t,
      gradWithin_oneRoadQuadPot α β ε (timeSlice_mem_orthant hi t)]
    have haa := timeSlice_mem_orthant hi t oneRoadAA
    have hab := timeSlice_mem_orthant hi t oneRoadAB
    rcases oneRoad_edge_cases e₀ with rfl | rfl
    · rw [oneRoadPair_aa]; exact add_nonneg (mul_nonneg hβ haa) hε.le
    · rw [oneRoadPair_ab]; exact mul_nonneg hα.le hab
  have hdep_nn : ∀ i ∈ orthant (Edge (depositDigraph oneRoadDigraph T)), ∀ e,
      0 ≤ depositCostExt T g' i e := fun _ hi e ↦ depositCostExt_nonneg hg'_nn hi e
  have hS_sub : ({(oneRoadMu, oneRoadNu)} : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ))) ⊆
      ProbDistSet (Fin 2) ×ˢ ProbDistSet (Fin 2) := fun _ hp ↦
    (Set.mem_singleton_iff.mp hp) ▸ ⟨oneRoadMu_mem_probDistSet, oneRoadNu_mem_probDistSet⟩
  have hdep_piDiv : depositExtendedPlanSet T Γ =
      PiDiv {depositInitInc T oneRoadMu - depositEndInc T oneRoadNu} := by
    have hΓ_eq : Γ = ⋃ p ∈ ({(oneRoadMu, oneRoadNu)} : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ))),
        PiCouplings p.1 p.2 := by simp [Γ]
    rw [hΓ_eq, (depositExtendedPlanSet_eq_piDiv T hS_sub).2]; congr 1; ext f; simp
  let q0' : Walk (timeDigraph oneRoadDigraph T) → ℝ :=
    basisVec (Walk.single (timeEdge oneRoadAB ⟨0, hT⟩))
  have hq0'_feas := single_walk_feasible_oneRoad hT
  have hdep_closed := hdep_piDiv ▸ isClosed_piDiv (V := Fin 2 × (Fin (T + 1) ⊕ Unit))
    isClosed_singleton
  have hdep_conv := hdep_piDiv ▸ convex_piDiv (V := Fin 2 × (Fin (T + 1) ⊕ Unit))
    (convex_singleton _)
  have hwe_dep := exists_efficient_wardrop_equilibrium hdep_closed hdep_conv (fun _ h ↦ h.1)
    ⟨profileToDeposit T q0',
      (mem_feasibleProfiles_extendedPlanSet_iff T Γ hq0'_feas.1).mp hq0'_feas⟩
    hH_dep_pot hdep_nn
  have hwe_time := exists_efficient_wardrop_equilibrium
    (isClosed_extendedPlanSet T (isClosed_piCouplings oneRoadMu oneRoadNu))
    (convex_extendedPlanSet T (convex_piCouplings oneRoadMu oneRoadNu))
    (extendedPlanSet_subset_probDistSet T Γ) ⟨q0', hq0'_feas⟩ hH'_pot hg'_nn
  have hMsub : ({depositInitInc T oneRoadMu - depositEndInc T oneRoadNu} :
      Set (Fin 2 × (Fin (T + 1) ⊕ Unit) → ℝ)) ⊆ {f | f⁺ ∈ ProbDistSet _ ∧ f⁻ ∈ ProbDistSet _} := by
    rintro f hf; rw [Set.mem_singleton_iff.mp hf]
    have hpos : (depositInitInc T oneRoadMu - depositEndInc T oneRoadNu)⁺ =
        depositInitInc T oneRoadMu := by
      ext ⟨x, a⟩; rw [Pi.posPart_apply, Pi.sub_apply]; rcases a with t | ⟨⟩
      · rw [depositInitInc_inl, depositEndInc_inl, sub_zero, posPart_eq_self]
        split_ifs <;> [exact ProbDistSet.nonneg oneRoadMu_mem_probDistSet x; exact le_rfl]
      · rw [depositInitInc_inr, depositEndInc_inr, zero_sub,
          posPart_eq_zero.mpr (neg_nonpos.mpr (ProbDistSet.nonneg oneRoadNu_mem_probDistSet x))]
    have hneg : (depositInitInc T oneRoadMu - depositEndInc T oneRoadNu)⁻ =
        depositEndInc T oneRoadNu := by
      ext ⟨x, a⟩; rw [Pi.negPart_apply, Pi.sub_apply]; rcases a with t | ⟨⟩
      · rw [depositInitInc_inl, depositEndInc_inl, sub_zero, negPart_eq_zero]
        split_ifs <;> [exact ProbDistSet.nonneg oneRoadMu_mem_probDistSet x; exact le_rfl]
      · rw [depositInitInc_inr, depositEndInc_inr, zero_sub,
          negPart_eq_neg.mpr (neg_nonpos.mpr (ProbDistSet.nonneg oneRoadNu_mem_probDistSet x)),
          neg_neg]
    have hpos_mem : (depositInitInc T oneRoadMu - depositEndInc T oneRoadNu)⁺ ∈
        ProbDistSet (Fin 2 × (Fin (T + 1) ⊕ Unit)) :=
      hpos.symm ▸ depositInitInc_mem_probDistSet oneRoadMu_mem_probDistSet
    have hneg_mem : (depositInitInc T oneRoadMu - depositEndInc T oneRoadNu)⁻ ∈
        ProbDistSet (Fin 2 × (Fin (T + 1) ⊕ Unit)) :=
      hneg.symm ▸ depositEndInc_mem_probDistSet oneRoadNu_mem_probDistSet
    exact ⟨hpos_mem, hneg_mem⟩
  have hstar_bp : iStar ∈ BeckmannMinimizers (depositDigraph oneRoadDigraph T)
      {depositInitInc T oneRoadMu - depositEndInc T oneRoadNu} (depositPotentialExt T H') := by
    change iStar ∈ BeckmannMinimizers (depositDigraph oneRoadDigraph T)
      {depositInitInc T oneRoadMu - depositEndInc T oneRoadNu} (depositTimeSumPotential T H)
    rw [beckmannMinimizers_oneRoadQuadPot_scale hα β ε T,
      oneRoadQuadPot_beckmann_iff_quadObstacleSol (div_nonneg hβ hα.le) (div_pos hε hα) hT]
  have heq_opt := (beckmann_equiv_opt (G := depositDigraph oneRoadDigraph T) isClosed_singleton
    hMsub ⟨iStar, hstar_bp.1, hstar_bp.2.1⟩
    (contDiffOn_depositPotentialExt T (contDiffOn_timeSumPotential T hH_c1))
    (fun i hi e ↦ by
      rw [gradWithin_depositPotentialExt T (contDiffOn_timeSumPotential T hH_c1) hi]
      exact hdep_nn i hi e)).2.2.2
  have hmin_set := argmin_beckmann_eq_wardrop_of_convex hdep_conv (fun _ h ↦ h.1) hH_dep_pot hdep_nn
    (convexOn_depositPotentialExt T (convexOn_timeSumPotential T hH_conv))
  have hdep_char : ∀ q ∈ FeasibleProfiles (depositDigraph oneRoadDigraph T)
      (depositExtendedPlanSet T Γ),
      q ∈ WardropEquilibria (depositDigraph oneRoadDigraph T) (depositExtendedPlanSet T Γ)
        (depositCostExt T g') ↔ edgeFlow q = iStar := by
    intro q hq_feas
    have hq_pi : q ∈ FeasibleProfiles (depositDigraph oneRoadDigraph T)
        (PiDiv {depositInitInc T oneRoadMu - depositEndInc T oneRoadNu}) := hdep_piDiv ▸ hq_feas
    constructor
    · intro hq
      have hq_mem := (hdep_piDiv ▸ hmin_set).symm.subset (hdep_piDiv ▸ hq)
      rw [heq_opt] at hq_mem; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hq_mem
      rcases hq_mem with ⟨i0, hi0_bp, _, _, hflow_le⟩
      have hi0_eq : i0 = iStar :=
        (oneRoadQuadPot_beckmann_iff_quadObstacleSol (div_nonneg hβ hα.le) (div_pos hε hα) hT i0).mp
          (by rw [← beckmannMinimizers_oneRoadQuadPot_scale hα β ε T]; exact hi0_bp)
      rw [hi0_eq] at hflow_le
      have hflow_div :
          divFlow (edgeFlow q) = depositInitInc T oneRoadMu - depositEndInc T oneRoadNu := by
        simpa using (mem_feasibleProfiles_piDiv_iff
          hq_feas.1 (hasFiniteFlow_depositDigraph q)).mp hq_pi
      have hflow_orth : edgeFlow q ∈ orthant (Edge (depositDigraph oneRoadDigraph T)) :=
        fun e ↦ edgeFlow_nonneg (ProbDistSet.nonneg hq_feas.1) e
      have hflow_props := oneRoadSeqOfFlow_properties hT hflow_orth hflow_div
      have hseq_eq : ∀ t ≤ T,
          oneRoadSeqOfFlow T (edgeFlow q) t = quadObstacleSol (β / α) (ε / α) T t := fun t ht ↦
        le_antisymm (by
          rcases Nat.eq_zero_or_pos t with rfl | ht_pos
          · rw [oneRoadSeqOfFlow_zero, quadObstacleSol_zero (div_nonneg hβ hα.le) hT]
          · have hle_aa := hflow_le (timeEdge oneRoadAA ⟨t - 1, by omega⟩).toDeposit
            have hsucc := oneRoadSeqOfFlow_succ T (edgeFlow q) ⟨t - 1, by omega⟩
            rw [Fin.val_mk, Nat.sub_add_cancel ht_pos] at hsucc
            change _ ≤ oneRoadFlowOfSeq T (quadObstacleSol (β / α) (ε / α) T)
              (timeEdge oneRoadAA ⟨t - 1, by omega⟩).toDeposit at hle_aa
            rw [oneRoadFlowOfSeq_aa, Fin.val_mk, Nat.sub_add_cancel ht_pos] at hle_aa; linarith)
        (by
          by_contra hlt; push Not at hlt
          have hsum_t : ∑ s ∈ Finset.Icc 1 t, (-diffBack (oneRoadSeqOfFlow T (edgeFlow q)) s) ≤
              ∑ s ∈ Finset.Icc 1 t, (-diffBack (quadObstacleSol (β / α) (ε / α) T) s) :=
            Finset.sum_le_sum fun s hs ↦ by
              obtain ⟨hs1, _⟩ := Finset.mem_Icc.mp hs
              have hle_ab := hflow_le (timeEdge oneRoadAB ⟨s - 1, by omega⟩).toDeposit
              change _ ≤ oneRoadFlowOfSeq T (quadObstacleSol (β / α) (ε / α) T)
                (timeEdge oneRoadAB ⟨s - 1, by omega⟩).toDeposit at hle_ab
              rw [oneRoadFlowOfSeq_ab, Fin.val_mk, Nat.sub_add_cancel hs1] at hle_ab
              rw [((divFlow_oneRoad_iff hT hflow_orth).mp hflow_div).2 ⟨s - 1, by omega⟩ |>.1,
                Fin.val_mk, Nat.sub_add_cancel hs1] at hle_ab; exact hle_ab
          rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib, sum_diffBack_eq, sum_diffBack_eq,
            hflow_props.1, quadObstacleSol_zero (div_nonneg hβ hα.le) hT] at hsum_t; linarith)
      rw [hflow_props.2.2.2.2]; refine eq_oneRoadFlowOfSeq_of_rel
        (fun t ↦ by rw [oneRoadFlowOfSeq_aa]; exact hseq_eq (t.val + 1) (by omega))
        (fun t ↦ ?_) (fun _ ↦ by simp) (fun t ↦ ?_) <;>
        · simp only [oneRoadFlowOfSeq_ab, oneRoadFlowOfSeq_deposit_one, diffBack_apply,
            Nat.add_sub_cancel]
          rw [hseq_eq (t.val + 1) (by omega), hseq_eq t.val (by omega)]
    · intro heq; rw [← hmin_set]; refine ⟨hq_feas, hasFiniteFlow_depositDigraph q, ?_⟩
      change IsMinOn (fun q'' ↦ depositPotentialExt T (timeSumPotential T H) (edgeFlow q'')) _ q
      have hmin_alt : q ∈ ⋃ i0 ∈ BeckmannMinimizers (depositDigraph oneRoadDigraph T)
          {depositInitInc T oneRoadMu - depositEndInc T oneRoadNu}
            (depositPotentialExt T (timeSumPotential T H)),
          {q' ∈ FeasibleProfiles (depositDigraph oneRoadDigraph T)
            (PiDiv {depositInitInc T oneRoadMu - depositEndInc T oneRoadNu}) |
            HasFiniteFlow q' ∧ ∀ e, edgeFlow q' e ≤ i0 e} := by
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
        exact ⟨iStar, hstar_bp, hq_pi, hasFiniteFlow_depositDigraph q, fun e ↦ by rw [heq]⟩
      rw [← heq_opt] at hmin_alt; simpa [hdep_piDiv] using hmin_alt.2.2
  refine ⟨hwe_dep, hwe_time, hdep_char, fun q' hq' ↦ ?_⟩
  rw [mem_wardropEquilibria_timeExtended_iff T Γ g' hq'.1]
  exact hdep_char (profileToDeposit T q')
    ((mem_feasibleProfiles_extendedPlanSet_iff T Γ hq'.1).mp hq')

end Papers.arxiv_2503_21039
