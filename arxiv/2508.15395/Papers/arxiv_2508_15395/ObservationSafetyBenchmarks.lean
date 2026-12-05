module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingqi Liu, Tianlu Pan, Jingjun Tan, Renxin
   Zhong, Can Chen, "Integrated Take-off Management and Trajectory Optimization for Merging
   Control in Urban Air Mobility Corridors", arXiv:2508.15395v1, https://arxiv.org/abs/2508.15395v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15395.MergingPairValidity
public import Papers.arxiv_2508_15395.MultiLayerCorridor

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Observation-Zone, Speed-Regulation, and Validity Benchmarks

Formal benchmark verifications on the Table 2 corridor and eVTOL parameter suite
(`table2Geometry`, `table2EvtolVehicle`) for observation-zone filtering/ordering, extended
observation-zone virtual agents, entry speed regulation, pair-length monotonicity trichotomy, and
the Proposition 3.1 empty-obstacle validity equivalence from Liu, Pan, Tan, Zhong, and Chen
(`arXiv:2508.15395v1`), proved under standard Lean axioms.

## Main declarations

- `benchmark_obsZoneList_table2`: filtering and descending longitudinal sort in `obsZoneList`.
- `benchmark_extendedObsList_table2`: interior-gap and boundary-spanning cases of
  `extendedObsList`.
- `benchmark_regulatedSpeed_table2`: speed capping, uncapped pass-through, and separation
  preservation for `regulatedSpeed`.
- `benchmark_pairLength_trichotomy_table2`: strictly increasing, strictly decreasing, and constant
  `pairLength` regimes together with terminal-safety soundness.
- `benchmark_proposition_3_1_witness`: joint satisfiability witness of `proposition_3_1_empty_obs`
  via an explicit cubic climb trajectory.
-/

public section

namespace Papers.arxiv_2508_15395

private lemma table2G_L_d : table2Geometry.L_d = 30.5 := rfl
private lemma table2G_L_c : table2Geometry.L_c = 305 := rfl
private lemma table2G_L_m : table2Geometry.L_m = 1050 := rfl
private lemma table2G_L_o : table2Geometry.L_o = 600 := rfl
private lemma table2G_L_s : table2Geometry.L_s = 50 := rfl
private lemma table2G_s_f : table2Geometry.s_f = 50 := rfl
private lemma table2G_Θ : table2Geometry.Θ_dep = 2.58 * Real.pi / 180 := rfl
private lemma table2G_φ : table2Geometry.φ = 0 := rfl

private lemma table2E_m : table2EvtolVehicle.m = 240 := rfl
private lemma table2E_F : table2EvtolVehicle.F_max = 4800 := rfl
private lemma table2E_V : table2EvtolVehicle.V_max = 40 := rfl
private lemma table2E_v : table2EvtolVehicle.v_TOSS = 8 := rfl
private lemma table2E_roc : table2EvtolVehicle.roc_max = 9 := rfl

private lemma table2G_topZ : table2Geometry.corridorTopZ = 274.5 := by
  rw [CorridorGeometry.corridorTopZ_def, table2G_φ, Real.cos_zero, table2G_L_c, table2G_L_d]
  norm_num

private lemma perm_pair_of_pairwise {α : Type*} {R : α → α → Prop} {l : List α} {a b : α}
    (hperm : List.Perm l [a, b]) (hpw : l.Pairwise R) (hnot : ¬ R a b) : l = [b, a] := by
  have hlen := hperm.length_eq
  rcases l with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp at hlen
  have hpw' : R x y := (List.pairwise_cons.mp hpw).1 y (by simp)
  have hxa := hperm.mem_iff.mp (show x ∈ [x, y] by simp)
  have hya := hperm.mem_iff.mp (show y ∈ [x, y] by simp)
  have hab := hperm.mem_iff.mpr (show a ∈ [a, b] by simp)
  have hba := hperm.mem_iff.mpr (show b ∈ [a, b] by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxa hya hab hba
  rcases hxa with rfl | rfl <;> rcases hya with rfl | rfl
  · rcases hba with h | h <;> exact False.elim (hnot ((congrArg (R _) h).mpr hpw'))
  · exact False.elim (hnot hpw')
  · rfl
  · rcases hab with h | h <;> exact False.elim (hnot ((congrArg (fun z ↦ R z _) h).mpr hpw'))

section Benchmarks

/-- Benchmark check for `obsZoneList` on `table2Geometry`: out-of-zone aircraft are filtered out
and in-zone aircraft are sorted in descending order of `x(0)`. -/
theorem benchmark_obsZoneList_table2 :
    let z0 := table2Geometry.corridorTopZ
    let a1 : CorridorAircraft := ⟨-200, z0, 20, 0, 0⟩
    let a2 : CorridorAircraft := ⟨-50, z0, 18, 0, 0⟩
    let a_out : CorridorAircraft := ⟨-700, z0, 22, 0, 0⟩
    obsZoneList table2Geometry [a_out, a1, a2] 0 = [a2, a1] := by
  classical
  have hLo : table2Geometry.L_o = 600 := rfl
  intro z0 a1 a2 a_out
  let p := fun x : CorridorAircraft ↦
    @decide (inObservationZone table2Geometry 0 x) (Classical.propDecidable _)
  let le := fun x y : CorridorAircraft ↦ @decide (y.x 0 ≤ x.x 0) (Classical.propDecidable _)
  have hf1 : p a_out = false := by
    simp only [p, decide_eq_false_iff_not, inObservationZone_def, CorridorAircraft.x_def,
      hLo, a_out]; norm_num
  have hf2 : p a1 = true := by
    simp only [p, decide_eq_true_iff, inObservationZone_def, CorridorAircraft.x_def,
      CorridorAircraft.z_def, hLo, a1, z0]; norm_num
  have hf3 : p a2 = true := by
    simp only [p, decide_eq_true_iff, inObservationZone_def, CorridorAircraft.x_def,
      CorridorAircraft.z_def, hLo, a2, z0]; norm_num
  have hfilt : [a_out, a1, a2].filter p = [a1, a2] := by simp [List.filter, hf1, hf2, hf3]
  have hperm : List.Perm (obsZoneList table2Geometry [a_out, a1, a2] 0) [a1, a2] := by
    rw [obsZoneList_def]
    change List.Perm (([a_out, a1, a2].filter p).mergeSort le) [a1, a2]
    rw [hfilt]; exact List.mergeSort_perm [a1, a2] le
  have hnot : ¬ a2.x 0 ≤ a1.x 0 := by simp only [CorridorAircraft.x_def, a1, a2]; norm_num
  exact perm_pair_of_pairwise hperm (obsZoneList_pairwise table2Geometry _ 0) hnot

/-- Benchmark checks for `extendedObsList` on `table2Geometry`: verifies both the interior gap
case (attaching both `I^+` and `I^-`) and the boundary-spanning configuration from the numerical
case study (`[-50, -200, -320, -500, -600]`, attaching neither virtual agent). -/
theorem benchmark_extendedObsList_table2 :
    let z0 := table2Geometry.corridorTopZ
    let H_int : List CorridorAircraft := [⟨-150, z0, 20, 0, 0⟩, ⟨-400, z0, 19, 0, 0⟩]
    let H_span : List CorridorAircraft :=
      [⟨-50, z0, 20, 0, 0⟩, ⟨-200, z0, 19, 0, 0⟩, ⟨-320, z0, 21, 0, 0⟩,
        ⟨-500, z0, 18, 0, 0⟩, ⟨-600, z0, 20, 0, 0⟩]
    extendedObsList table2Geometry 17 0 H_int =
        virtualLeadAgent table2Geometry 17 0 ::
          (H_int ++ [virtualTrailAgent table2Geometry ⟨-400, z0, 19, 0, 0⟩ 0]) ∧
      extendedObsList table2Geometry 17 0 H_span = H_span := by
  have hLo : table2Geometry.L_o = 600 := rfl
  have hLs : table2Geometry.L_s = 50 := rfl
  intro z0 H_int H_span
  constructor
  · dsimp only [H_int]; rw [extendedObsList_cons]
    dsimp only [List.getLast_cons, List.getLast_singleton]
    split_ifs <;> first | rfl | (exfalso; norm_num [CorridorAircraft.x_def, hLo, hLs] at *)
  · dsimp only [H_span]; rw [extendedObsList_cons]
    dsimp only [List.getLast_cons, List.getLast_singleton]
    split_ifs <;> first | rfl | (exfalso; norm_num [CorridorAircraft.x_def, hLo, hLs] at *)

/-- Benchmark checks for `regulatedSpeed` on `table2Geometry`: verifies speed reduction when a
faster follower (`v_entry = 23`) enters at `-600` behind a leader at `-550` (`v_prev = 18`, capped
to `18`), uncapped pass-through when the leader is at `-150` (`23`), and separation preservation on
`[0, t_exit]`. -/
theorem benchmark_regulatedSpeed_table2 :
    regulatedSpeed table2Geometry 23 18 (-550) = 18 ∧
      regulatedSpeed table2Geometry 23 18 (-150) = 23 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) ((1050 - (-550)) / 18),
        table2Geometry.L_s ≤
          (-550 + 18 * t) -
            (-table2Geometry.L_o + regulatedSpeed table2Geometry 23 18 (-550) * t) := by
  have hLm : table2Geometry.L_m = 1050 := rfl
  have hLo : table2Geometry.L_o = 600 := rfl
  have hLs : table2Geometry.L_s = 50 := rfl
  have hcap : regulatedSpeed table2Geometry 23 18 (-550) = 18 := by
    rw [regulatedSpeed_def, hLm, hLo, hLs]; norm_num
  have hfree : regulatedSpeed table2Geometry 23 18 (-150) = 23 := by
    rw [regulatedSpeed_def, hLm, hLo, hLs]; norm_num
  have hsep := regulatedSpeed_preserves_separation (G := table2Geometry) (v_entry := 23)
    (v_prev := 18) (x_prev_at_entry := -550) (t_e := 0) (by norm_num)
    (by rw [hLm]; norm_num) (by rw [hLo, hLs]; norm_num)
  refine ⟨hcap, hfree, fun t ht ↦ ?_⟩
  rw [zero_add, hLm] at hsep
  simpa only [sub_zero] using hsep t ht

/-- Benchmark check for the `pairLength` monotonicity trichotomy and terminal safety check on
`table2Geometry`: strictly increasing (`20 > 18`), strictly decreasing (`18 < 21`, where
`PassesTerminalSafety` implies `IsSafePair`), and constant (`20 = 20`). -/
theorem benchmark_pairLength_trichotomy_table2 :
    let z0 := table2Geometry.corridorTopZ
    let hk_fast : CorridorAircraft := ⟨-150, z0, 20, 0, 0⟩
    let hn_slow : CorridorAircraft := ⟨-300, z0, 18, 0, 0⟩
    let hk_slow : CorridorAircraft := ⟨-150, z0, 18, 0, 0⟩
    let hn_fast : CorridorAircraft := ⟨-450, z0, 21, 0, 0⟩
    let hn_eq : CorridorAircraft := ⟨-300, z0, 20, 0, 0⟩
    StrictMono (pairLength hk_fast hn_slow) ∧
      StrictAnti (pairLength hk_slow hn_fast) ∧
      (∀ t₁ t₂, pairLength hk_fast hn_eq t₁ = pairLength hk_fast hn_eq t₂) ∧
      IsSafePair table2Geometry hk_slow hn_fast 10 := by
  have hLm : table2Geometry.L_m = 1050 := rfl
  have hLs : table2Geometry.L_s = 50 := rfl
  intro z0 hk_fast hn_slow hk_slow hn_fast hn_eq
  refine ⟨pairLength_strictMono (by norm_num), pairLength_strictAnti (by norm_num),
    pairLength_const rfl, isSafePair_of_passesTerminalSafety (by norm_num) ?_⟩
  simp only [passesTerminalSafety_def, exitTime_def, pairLength_def,
    CorridorAircraft.x_def, hLm, hLs, hk_slow, hn_fast]; norm_num

private noncomputable def witnessX : ℝ → ℝ := fun t ↦
  (2 / 10 : ℝ) * (t - 10) ^ 2 - (1 / 1000 : ℝ) * (t - 10) ^ 3

private noncomputable def witnessZ : ℝ → ℝ := fun t ↦
  8 * (t - 10) - (7765 / 100000 : ℝ) * (t - 10) ^ 2 + (251 / 1000000 : ℝ) * (t - 10) ^ 3

private noncomputable def witnessVx : ℝ → ℝ := fun t ↦
  (4 / 10 : ℝ) * (t - 10) - (3 / 1000 : ℝ) * (t - 10) ^ 2

private noncomputable def witnessVz : ℝ → ℝ := fun t ↦
  8 - (1553 / 10000 : ℝ) * (t - 10) + (753 / 1000000 : ℝ) * (t - 10) ^ 2

private noncomputable def witnessUx : ℝ → ℝ := fun t ↦ (4 / 10 : ℝ) - (6 / 1000 : ℝ) * (t - 10)

private noncomputable def witnessUz : ℝ → ℝ := fun t ↦
  9.81 - (1553 / 10000 : ℝ) + (1506 / 1000000 : ℝ) * (t - 10)

private lemma witness_motion :
    IsDoubleIntegratorMotion (Set.Ioo 10 110 \ (∅ : Finset ℝ))
      witnessX witnessZ witnessVx witnessVz witnessUx witnessUz
      table2EvtolVehicle.g table2Geometry.φ := by
  have hg : table2EvtolVehicle.g = 9.81 := rfl
  have hφ : table2Geometry.φ = 0 := rfl
  have hx : witnessX = fun t ↦ (2 / 10 : ℝ) * (t - 10) ^ 2 - (1 / 1000 : ℝ) * (t - 10) ^ 3 := rfl
  have hz : witnessZ = fun t ↦
      8 * (t - 10) - (7765 / 100000 : ℝ) * (t - 10) ^ 2 + (251 / 1000000 : ℝ) * (t - 10) ^ 3 := rfl
  have hvx : witnessVx = fun t ↦ (4 / 10 : ℝ) * (t - 10) - (3 / 1000 : ℝ) * (t - 10) ^ 2 := rfl
  have hvz : witnessVz = fun t ↦
      8 - (1553 / 10000 : ℝ) * (t - 10) + (753 / 1000000 : ℝ) * (t - 10) ^ 2 := rfl
  have hux : witnessUx = fun t ↦ (4 / 10 : ℝ) - (6 / 1000 : ℝ) * (t - 10) := rfl
  have huz : witnessUz = fun t ↦
      9.81 - (1553 / 10000 : ℝ) + (1506 / 1000000 : ℝ) * (t - 10) := rfl
  rw [isDoubleIntegratorMotion_iff]
  intro t _
  rw [hx, hz, hvx, hvz, hux, huz, hg, hφ, Real.cos_zero]
  have hs : HasDerivAt (fun u : ℝ ↦ u - 10) 1 t := by
    simpa using (hasDerivAt_id t).fun_sub (hasDerivAt_const t (10 : ℝ))
  have hs2 := hs.fun_pow 2
  have hs3 := hs.fun_pow 3
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert (hs2.const_mul (2 / 10 : ℝ)).fun_sub (hs3.const_mul (1 / 1000 : ℝ)) using 1
    norm_num; ring
  · convert ((hs.const_mul (8 : ℝ)).fun_sub (hs2.const_mul (7765 / 100000 : ℝ))).fun_add
      (hs3.const_mul (251 / 1000000 : ℝ)) using 1
    norm_num; ring
  · convert (hs.const_mul (4 / 10 : ℝ)).fun_sub (hs2.const_mul (3 / 1000 : ℝ)) using 1
    norm_num; ring
  · convert ((hasDerivAt_const t (8 : ℝ)).fun_sub
      (hs.const_mul (1553 / 10000 : ℝ))).fun_add (hs2.const_mul (753 / 1000000 : ℝ)) using 1
    norm_num; ring

private lemma witness_bounds (h_k h_next : CorridorAircraft)
    (hkx : ∀ t, h_k.x t = -50 + 10 * t) (hnx : ∀ t, h_next.x t = -400 + 10 * t)
    (hkz : ∀ t, h_k.z t = 274.5) (hnz : ∀ t, h_next.z t = 274.5) :
    ∀ t ∈ Set.Icc (10 : ℝ) 110,
      Real.sqrt (witnessVx t ^ 2 + witnessVz t ^ 2) ≤ table2EvtolVehicle.V_max ∧
      (table2EvtolVehicle.m * witnessUx t) ^ 2 + (table2EvtolVehicle.m * witnessUz t) ^ 2 ≤
        table2EvtolVehicle.F_max ^ 2 -
          (table2EvtolVehicle.m * table2EvtolVehicle.g * Real.sin table2Geometry.φ) ^ 2 ∧
      witnessVz t * Real.cos table2Geometry.φ < table2EvtolVehicle.roc_max ∧
      table2Geometry.s_f ^ 2 ≤ (witnessX t - h_k.x t) ^ 2 + (witnessZ t - h_k.z t) ^ 2 ∧
      table2Geometry.s_f ^ 2 ≤ (witnessX t - h_next.x t) ^ 2 + (witnessZ t - h_next.z t) ^ 2 ∧
      (∀ c ∈ ([] : List (ℝ → EuclideanSpace ℝ (Fin 2))),
        table2Geometry.s_f ^ 2 ≤ (witnessX t - c t 0) ^ 2 + (witnessZ t - c t 1) ^ 2) ∧
      0 ≤ witnessX t ∧ witnessX t ≤ table2Geometry.L_m ∧
      0 ≤ witnessZ t ∧ witnessZ t ≤ table2Geometry.corridorTopZ ∧
      witnessX t * Real.tan table2Geometry.Θ_dep ≤ witnessZ t * Real.cos table2Geometry.φ := by
  have hz0 := table2G_topZ
  intro t ht
  set s := t - 10
  have hs0 : 0 ≤ s := sub_nonneg.mpr ht.1
  have hs100 : s ≤ 100 := by dsimp [s]; linarith only [ht.2]
  have hvx_b : 0 ≤ witnessVx t ∧ witnessVx t ≤ 20 := by
    have h1 : witnessVx t = s * (400 - 3 * s) / 1000 := by dsimp [witnessVx, s]; ring
    have h3 : 40 / 3 - witnessVx t = 3 / 1000 * (s - 200 / 3) ^ 2 := by dsimp [witnessVx, s]; ring
    exact ⟨by rw [h1]; exact div_nonneg (mul_nonneg hs0 (by linarith only [hs100])) (by norm_num),
      by linarith only [h3, sq_nonneg (s - 200 / 3)]⟩
  have hvz_b : 0 ≤ witnessVz t ∧ witnessVz t ≤ 8 := by
    have h1 : witnessVz t = (100 - s) * (0.08 - 0.000753 * s) := by dsimp [witnessVz, s]; ring
    have h2 : 8 - witnessVz t = s * (0.1553 - 0.000753 * s) := by dsimp [witnessVz, s]; ring
    exact ⟨by rw [h1]; exact mul_nonneg (by linarith only [hs100]) (by linarith only [hs100]),
      by have : 0 ≤ s * (0.1553 - 0.000753 * s) :=
           mul_nonneg hs0 (by linarith only [hs100]); linarith only [h2, this]⟩
  have hspeed : Real.sqrt (witnessVx t ^ 2 + witnessVz t ^ 2) ≤ table2EvtolVehicle.V_max := by
    rw [table2E_V]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith only [hvx_b, hvz_b]⟩
  have hdisk : (table2EvtolVehicle.m * witnessUx t) ^ 2 + (table2EvtolVehicle.m * witnessUz t) ^ 2 ≤
      table2EvtolVehicle.F_max ^ 2 -
        (table2EvtolVehicle.m * table2EvtolVehicle.g * Real.sin table2Geometry.φ) ^ 2 := by
    rw [table2E_m, table2E_F, table2G_φ, Real.sin_zero]
    have hux_b : -0.2 ≤ witnessUx t ∧ witnessUx t ≤ 0.4 := by
      dsimp [witnessUx, s]; constructor <;> linarith only [hs0, hs100]
    have huz_b : 9.6 ≤ witnessUz t ∧ witnessUz t ≤ 9.9 := by
      dsimp [witnessUz, s]; constructor <;> linarith only [hs0, hs100]
    nlinarith only [hux_b, huz_b]
  have hroc_lt : witnessVz t * Real.cos table2Geometry.φ < table2EvtolVehicle.roc_max := by
    rw [table2G_φ, Real.cos_zero, mul_one, table2E_roc]; linarith only [hvz_b.2]
  have hx_nonneg : 0 ≤ witnessX t := by
    have h1 : witnessX t = s ^ 2 * (200 - s) / 1000 := by dsimp [witnessX, s]; ring
    rw [h1]; exact div_nonneg (mul_nonneg (sq_nonneg s) (by linarith only [hs100])) (by norm_num)
  have hx_le_far : witnessX t ≤ 1000 := by
    have h1 : 1000 - witnessX t = (100 - s) * (10000 + s * (100 - s)) / 1000 := by
      dsimp [witnessX, s]; ring
    have hs100' : 0 ≤ 100 - s := by linarith only [hs100]
    have hpos : 0 ≤ (100 - s) * (10000 + s * (100 - s)) / 1000 :=
      div_nonneg (mul_nonneg hs100' (by linarith only [mul_nonneg hs0 hs100'])) (by norm_num)
    linarith only [h1, hpos]
  have hx_le_Lm : witnessX t ≤ table2Geometry.L_m := by
    rw [table2G_L_m]; linarith only [hx_le_far]
  have hk_sep : table2Geometry.s_f ^ 2 ≤
      (witnessX t - h_k.x t) ^ 2 + (witnessZ t - h_k.z t) ^ 2 := by
    have h1 : h_k.x t - witnessX t = 50 + 0.001 * s * (100 - s) ^ 2 := by
      rw [hkx t]; dsimp [witnessX, s]; ring
    have hpos : 50 ≤ h_k.x t - witnessX t := by
      have : 0 ≤ 0.001 * s * (100 - s) ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num) hs0) (sq_nonneg (100 - s))
      linarith only [h1, this]
    rw [table2G_s_f, hkz t]; nlinarith only [hpos, sq_nonneg (witnessZ t - 274.5)]
  have hnext_sep : table2Geometry.s_f ^ 2 ≤
      (witnessX t - h_next.x t) ^ 2 + (witnessZ t - h_next.z t) ^ 2 := by
    have h1 : witnessX t - h_next.x t = 300 - 0.001 * s * (100 - s) ^ 2 := by
      rw [hnx t]; dsimp [witnessX, s]; ring
    have h2 : 4000000 / 27 - s * (100 - s) ^ 2 = (400 - 3 * s) * (100 - 3 * s) ^ 2 / 27 := by ring
    have hpos_ub : s * (100 - s) ^ 2 ≤ 4000000 / 27 := by
      have : 0 ≤ (400 - 3 * s) * (100 - 3 * s) ^ 2 / 27 :=
        div_nonneg (mul_nonneg (by linarith only [hs100]) (sq_nonneg (100 - 3 * s))) (by norm_num)
      linarith only [h2, this]
    have hge : 150 ≤ witnessX t - h_next.x t := by linarith only [h1, hpos_ub]
    rw [table2G_s_f, hnz t]; nlinarith only [hge, sq_nonneg (witnessZ t - 274.5)]
  have hz_nonneg : 0 ≤ witnessZ t := by
    have h1 : witnessZ t = s * (8 - 0.07765 * s + 0.000251 * s ^ 2) := by dsimp [witnessZ, s]; ring
    have h2 : 8 - 0.07765 * s + 0.000251 * s ^ 2 =
        0.000251 * (s - 0.07765 / 0.000502) ^ 2 + (8 - 0.07765 ^ 2 / (4 * 0.000251)) := by ring
    have hquad : 0 ≤ 8 - 0.07765 * s + 0.000251 * s ^ 2 := by
      have hsq : 0 ≤ 0.000251 * (s - 0.07765 / 0.000502) ^ 2 :=
        mul_nonneg (by norm_num) (sq_nonneg _)
      linarith only [h2, hsq]
    rw [h1]; exact mul_nonneg hs0 hquad
  have hz_le : witnessZ t ≤ table2Geometry.corridorTopZ := by
    rw [hz0]
    have h1 : 274.5 - witnessZ t = (100 - s) ^ 2 * (0.02745 - 0.000251 * s) := by
      dsimp [witnessZ, s]; ring
    have hpos : 0 ≤ (100 - s) ^ 2 * (0.02745 - 0.000251 * s) :=
      mul_nonneg (sq_nonneg (100 - s)) (by linarith only [hs100])
    linarith only [h1, hpos]
  have hols : witnessX t * Real.tan table2Geometry.Θ_dep ≤
      witnessZ t * Real.cos table2Geometry.φ := by
    rw [table2G_φ, Real.cos_zero, mul_one, table2G_Θ]
    have htan_ub := mul_le_mul_of_nonneg_left tan_deg_258_lt.le hx_nonneg
    have hdiff_z : witnessZ t - 0.08 * witnessX t =
        s * (8 - 0.09365 * s + 0.000331 * s ^ 2) := by dsimp [witnessZ, witnessX, s]; ring
    have h2 : 8 - 0.09365 * s + 0.000331 * s ^ 2 =
        0.000331 * (s - 0.09365 / 0.000662) ^ 2 + (8 - 0.09365 ^ 2 / (4 * 0.000331)) := by ring
    have hquad2 : 0 ≤ 8 - 0.09365 * s + 0.000331 * s ^ 2 := by
      have hsq : 0 ≤ 0.000331 * (s - 0.09365 / 0.000662) ^ 2 :=
        mul_nonneg (by norm_num) (sq_nonneg _)
      linarith only [h2, hsq]
    have hz_ge : 0.08 * witnessX t ≤ witnessZ t := by
      have : 0 ≤ s * (8 - 0.09365 * s + 0.000331 * s ^ 2) := mul_nonneg hs0 hquad2
      linarith only [hdiff_z, this]
    linarith only [htan_ub, hz_ge]
  exact ⟨hspeed, hdisk, hroc_lt, hk_sep, hnext_sep, fun _ hmem ↦ by simp at hmem,
    hx_nonneg, hx_le_Lm, hz_nonneg, hz_le, hols⟩

/-- **Joint satisfiability benchmark**: on `(table2Geometry, table2EvtolVehicle)` with cruising pair
`h_k` at `-50` (`vx = 10`) and `h_next` at `-400` (`vx = 10`) at `t_q = 0` and climb start
`t_v = 10`, all standing hypotheses of `proposition_3_1_empty_obs` hold and an explicit cubic
trajectory witnesses both `ReachesFarthestMergeInTime` and `MeetsValidityPrinciple` with
`obsPos = []`. -/
theorem benchmark_proposition_3_1_witness :
    let z0 := table2Geometry.corridorTopZ
    let h_k : CorridorAircraft := ⟨-50, z0, 10, 0, 0⟩
    let h_next : CorridorAircraft := ⟨-400, z0, 10, 0, 0⟩
    IsCorridorCruising table2Geometry h_k ∧ IsCorridorCruising table2Geometry h_next ∧
      (∀ t ∈ Set.Icc (10 : ℝ) (exitTime table2Geometry h_k 0),
        2 * table2Geometry.L_s ≤ pairLength h_k h_next t) ∧
      ReachesFarthestMergeInTime table2Geometry table2EvtolVehicle h_k h_next [] 10 0 ∧
      MeetsValidityPrinciple table2Geometry table2EvtolVehicle h_k h_next [] 10 0 := by
  have hG := table2Geometry_wellFormed
  have hE := table2EvtolVehicle_wellFormed
  have hz0 := table2G_topZ
  intro z0 h_k h_next
  have hk : IsCorridorCruising table2Geometry h_k :=
    (isCorridorCruising_iff _ _).mpr ⟨rfl, rfl, by norm_num⟩
  have hnext : IsCorridorCruising table2Geometry h_next :=
    (isCorridorCruising_iff _ _).mpr ⟨rfl, rfl, by norm_num⟩
  have hexit : exitTime table2Geometry h_k 0 = 110 := by
    simp only [exitTime_def, CorridorAircraft.x_def, table2G_L_m, h_k]; norm_num
  have hpass : PassesTerminalSafety table2Geometry h_k h_next := by
    simp only [passesTerminalSafety_def, pairLength_def, exitTime_def, CorridorAircraft.x_def,
      table2G_L_m, table2G_L_s, h_k, h_next]; norm_num
  have hsafe : ∀ t ∈ Set.Icc (10 : ℝ) (exitTime table2Geometry h_k 0),
      2 * table2Geometry.L_s ≤ pairLength h_k h_next t := by
    intro t _
    simp only [pairLength_def, CorridorAircraft.x_def, table2G_L_s, h_k, h_next]; norm_num
  have hkx : ∀ t, h_k.x t = -50 + 10 * t := fun t ↦ by
    simp only [CorridorAircraft.x_def, h_k]; ring
  have hnx : ∀ t, h_next.x t = -400 + 10 * t := fun t ↦ by
    simp only [CorridorAircraft.x_def, h_next]; ring
  have hkz : ∀ t, h_k.z t = 274.5 := fun t ↦ (hk.z_eq t).trans hz0
  have hnz : ∀ t, h_next.z t = 274.5 := fun t ↦ (hnext.z_eq t).trans hz0
  have hx : witnessX = fun t ↦ (2 / 10 : ℝ) * (t - 10) ^ 2 - (1 / 1000 : ℝ) * (t - 10) ^ 3 := rfl
  have hz : witnessZ = fun t ↦
      8 * (t - 10) - (7765 / 100000 : ℝ) * (t - 10) ^ 2 + (251 / 1000000 : ℝ) * (t - 10) ^ 3 := rfl
  have hvx : witnessVx = fun t ↦ (4 / 10 : ℝ) * (t - 10) - (3 / 1000 : ℝ) * (t - 10) ^ 2 := rfl
  have hvz : witnessVz = fun t ↦
      8 - (1553 / 10000 : ℝ) * (t - 10) + (753 / 1000000 : ℝ) * (t - 10) ^ 2 := rfl
  have hreach :
      ReachesFarthestMergeInTime table2Geometry table2EvtolVehicle h_k h_next [] 10 0 := by
    refine ⟨110, by norm_num, le_of_eq hexit.symm, witnessX, witnessZ, witnessVx, witnessVz,
      witnessUx, witnessUz, by norm_num, ⟨∅, witness_motion⟩,
      Continuous.continuousOn (by rw [hx]; fun_prop),
      Continuous.continuousOn (by rw [hz]; fun_prop),
      Continuous.continuousOn (by rw [hvx]; fun_prop),
      Continuous.continuousOn (by rw [hvz]; fun_prop),
      witness_bounds h_k h_next hkx hnx hkz hnz, ?_⟩
    simp only [witnessX, witnessZ, witnessVx, witnessVz, table2G_L_m, table2G_L_s, hz0, h_k]
    rw [table2E_v]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hmeet : MeetsValidityPrinciple table2Geometry table2EvtolVehicle h_k h_next [] 10 0 :=
    (proposition_3_1_empty_obs hG hE hk hnext
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ isSafePair_of_passesTerminalSafety le_rfl hpass)).mpr hreach
  exact ⟨hk, hnext, hsafe, hreach, hmeet⟩

end Benchmarks

end Papers.arxiv_2508_15395
