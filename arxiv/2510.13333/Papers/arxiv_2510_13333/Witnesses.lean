module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Pacaud, Armin Nurkanović, Anton
   Pozharskiy, Alexis Montoison, and Sungho Shin, "An Augmented Lagrangian Method on GPU for
   Security-Constrained AC Optimal Power Flow", arXiv:2510.13333 (v1, 2025-10-15),
   https://arxiv.org/abs/2510.13333v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_13333.NewtonSystem

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Intended-Domain Non-Vacuity Witnesses and End-to-End AC-SCOPF / MPCC / NCL Bridge

This module verifies that every structure, theorem, and hypothesis bundle in
`Papers.arxiv_2510_13333` is jointly satisfiable on genuine, non-degenerate objects from the
paper's intended domain:

1. **Concrete 2-bus, 2-generator, 1-line, 2-contingency polar `ACNetwork` witness lifted end-to-end
   to `CoordProblem` and `MPCC.VerticalMPCC`
   (`SCOPF.exists_polar_ac_scopf_and_verticalMPCC_witness`)**:
   - Explicitly constructs a polar AC network (`PVIdx = Fin 1`, `PQIdx = Fin 1`, `GIdx = Fin 2`,
     `LineIdx = Fin 1`, `KIdx = Fin 2`) with nontrivial branch susceptance `B`, active/reactive
     loads, operational voltage/generation/thermal limits, AGC droop participation factors, and
     PV/PQ bus voltage switching.
   - Exhibits a base-case dispatch `(x₀, u₀)` and post-contingency recourse `(x, u)` where
     contingency `0` operates in the interior PV/droop regime (`vPV = v₀`, `qMin < q < qMax`),
     while contingency `1` saturates generator `1` at `pMax` (`πMinus > 0`, clipped droop) and
     switches the PV bus to PQ (`q = qMax`, `vPV < v₀`, `νMinus > 0`) while satisfying exact
     polar `cos`/`sin` active and reactive power-balance equations across all buses.
   - Lifts the feasible solution through `net.toCoordProblem` and
     `net.toCoordProblem.toVerticalMPCC` (`MPCC.VerticalMPCC.IsFeasible`).
   - Also constructs genuine polar `ACNetwork` witnesses for *structurally infeasible*
     (`SCOPF.exists_polar_structurallyInfeasible_witness`) and *conflicting*
     (`SCOPF.exists_polar_conflicting_contingencies_witness`) contingencies.
2. **Concrete non-degenerate MPCC witness satisfying `HasMPCCLICQ`
   (`MPCC.exists_stronglyStationary_with_biactive_witness`)**:
   - Instantiates `MPCC.VerticalMPCC (Fin 1) (Fin 3) (Fin 1)` at a feasible point `w` where all
     three complementarity index sets `indexPosZero w`, `indexZeroPos w`, and `indexZeroZero w`
     are simultaneously nonempty, verifying `P.IsStronglyStationary w`, `P.HasMPCCLICQ w`,
     existence of `relaxedNLP` KKT multipliers, `¬ P.toNLP.HasMFCQ w`, and
     `interior P.feasibleSet = ∅`.
3. **Strictly interior IPM Newton + Signed Cholesky witness and junk-free biactive limit witness
   (`NCL.exists_interior_newton_and_signedCholesky_witness`,
   `NCL.exists_biactive_limit_and_signedCholesky_witness`)**:
   - Exhibits a strictly interior barrier iterate (`0 < w₀, w₁, w₂, s, xi, nu0, nu1, nu2` and
     `0 < ρ`, satisfying `IsBarrierComplementarity` with zero `0 / 0` division) whose
     `newtonMatrix` is nonsingular (`IsUnit`) and admits a pivoting-free Signed Cholesky
     factorization `L * signMatrix 3 2 * Lᵀ`.
   - Exhibits a junk-free biactive boundary limit (`w₁ 0 = 0, w₂ 0 = 0`) where `blockB` lacks full
     row rank and unregularized `C = 0` is singular, while `stabilizedSaddleMatrix A B C` is
     nonsingular and admits a pivoting-free Signed Cholesky factorization `L * signMatrix 3 2 * Lᵀ`.

## Main declarations

- `SCOPF.exists_polar_ac_scopf_and_verticalMPCC_witness`,
  `SCOPF.exists_polar_structurallyInfeasible_witness`,
  `SCOPF.exists_polar_conflicting_contingencies_witness`.
- `MPCC.exists_stronglyStationary_with_biactive_witness`.
- `NCL.exists_interior_newton_and_signedCholesky_witness`,
  `NCL.exists_biactive_limit_and_signedCholesky_witness`.

## Source correspondence

- Cross-section intended-domain non-vacuity witnesses for
  `arxiv.tex` (`arXiv:2510.13333v1`), Sections II, III, IV, and V-B.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_13333

open Matrix
open scoped BigOperators Matrix

namespace SCOPF

/-- **End-to-end polar `ACNetwork` to `CoordProblem` to `MPCC.VerticalMPCC` witness with active
AGC droop clipping and PV/PQ bus voltage switching**:
On a 2-bus (`PVIdx = Fin 1`, `PQIdx = Fin 1`), 2-generator (`GIdx = Fin 2`), 1-line, 2-contingency
polar AC network with series susceptance `16 / 3`, loads `pLoad = (1, 1/2)` and `qLoad = (0, 0)`,
active bounds `[0, 2]` and `[0, 1]`, reactive bounds `[-1, 1]` at the PV regulating generator, and
voltage bounds `[1/2, 3/2]`:
- **Base case (`θ = 0, vPV = 1, vPQ = 1`)**: `p⁰ = (1, 1/2)`, `q⁰ = (0, 0)` satisfies exact polar
  active and reactive AC power balance at both buses.
- **Contingency `0` (`Δ⁰ = 0`, interior PV regime)**: `vPV = 1 = v⁰`, `vPQ = 1`, `p = (1, 1/2)`,
  and `q = (0, 0)` (`-1 < q_0 < 1`, nominal PV voltage locked).
- **Contingency `1` (`Δ¹ = 3/4`, active droop saturation + PV-to-PQ switch)**: generator `0`
  produces `7/4` while generator `1` saturates at `pMax = 1` (`πMinus = 1/4 > 0`); reactive output
  at the PV bus saturates at `qMax = 1` while PV voltage drops to `vPV = 3/4 < v⁰`
  (`νMinus = 1/4 > 0`) and `vPQ = 1/2`, satisfying exact polar AC power balance at both buses and
  lifting to feasible solutions of `net.toCoordProblem` and `net.toCoordProblem.toVerticalMPCC`. -/
theorem exists_polar_ac_scopf_and_verticalMPCC_witness :
    ∃ (net : ACNetwork (Fin 1) (Fin 1) (Fin 2) (Fin 1) (Fin 2))
      (x₀ : BaseState (Fin 1) (Fin 1) (Fin 2))
      (u₀ : BaseControl (Fin 2) (Fin 1))
      (x : Fin 2 → ContState (Fin 1) (Fin 1) (Fin 2))
      (u : Fin 2 → ContControl (Fin 2) (Fin 1)),
      net.IsPolarBaseFeasible x₀ u₀ ∧
      (∀ k, net.IsPolarContSol k u₀ (x k) (u k)) ∧
      ((u 0).vPV 0 = u₀.vPV 0 ∧ net.qMin 0 < (x 0).qGen 0 ∧ (x 0).qGen 0 < net.qMax 0) ∧
      ((u 1).vPV 0 < u₀.vPV 0 ∧ (x 1).qGen 0 = net.qMax 0 ∧ 0 < (x 1).nuMinus 0 ∧
        (u 1).pGen 1 = net.pMax 1 ∧ 0 < (x 1).piMinus 1) ∧
      net.toCoordProblem.IsFeasible (ACNetwork.encodeBaseState x₀) (ACNetwork.encodeBaseControl u₀)
        (fun k ↦ ACNetwork.encodeContState (x k)) (fun k ↦ ACNetwork.encodeContControl (u k)) ∧
      ∃ w, net.toCoordProblem.toVerticalMPCC.IsFeasible w := by
  let net : ACNetwork (Fin 1) (Fin 1) (Fin 2) (Fin 1) (Fin 2) :=
    { genBus := fun g ↦ if g = 0 then .inl 0 else .inr 0
      pvGen := fun _ ↦ 0
      baseCond := fun _ _ ↦ 0
      baseSusc := fun b m ↦ if b = m then -(16 / 3 : ℝ) else (16 / 3 : ℝ)
      contCond := fun k b m ↦
        if k = 0 then 0
        else match b, m with
          | .inl _, .inl _ => 4 / 3
          | .inr _, .inr _ => 2
          | _, _ => 0
      contSusc := fun _ b m ↦ if b = m then -(16 / 3 : ℝ) else (16 / 3 : ℝ)
      pLoad := fun | .inl _ => 1 | .inr _ => 1 / 2
      qLoad := fun _ ↦ 0
      pMin := fun _ ↦ 0
      pMax := fun g ↦ if g = 0 then 2 else 1
      qMin := fun g ↦ if g = 0 then -1 else -10
      qMax := fun g ↦ if g = 0 then 1 else 10
      vMin := fun _ ↦ 1 / 2
      vMax := fun _ ↦ 3 / 2
      alpha := fun _ ↦ 1
      cost := fun _ u₀ ↦ (u₀.pGen 0) ^ 2 + (u₀.pGen 1) ^ 2
      baseLineFlow := fun _ _ _ ↦ -1
      contLineFlow := fun _ _ _ _ ↦ -1 }
  let u₀ : BaseControl (Fin 2) (Fin 1) :=
    { pGen := ![1, 1 / 2]
      vPV := fun _ ↦ 1 }
  let x₀ : BaseState (Fin 1) (Fin 1) (Fin 2) :=
    { theta := fun _ ↦ 0
      vPQ := fun _ ↦ 1
      qGen := ![0, 0] }
  let u : Fin 2 → ContControl (Fin 2) (Fin 1) := fun k ↦
    if k = 0 then { pGen := ![1, 1 / 2], vPV := fun _ ↦ 1 }
    else { pGen := ![7 / 4, 1], vPV := fun _ ↦ 3 / 4 }
  let x : Fin 2 → ContState (Fin 1) (Fin 1) (Fin 2) := fun k ↦
    if k = 0 then
      { theta := fun _ ↦ 0, vPQ := fun _ ↦ 1, qGen := ![0, 0], delta := 0,
        piPlus := ![0, 0], piMinus := ![0, 0], nuPlus := fun _ ↦ 0, nuMinus := fun _ ↦ 0 }
    else
      { theta := fun _ ↦ 0, vPQ := fun _ ↦ 1 / 2, qGen := ![1, -(2 / 3)], delta := 3 / 4,
        piPlus := ![0, 0], piMinus := ![0, 1 / 4], nuPlus := fun _ ↦ 0, nuMinus := fun _ ↦ 1 / 4 }
  have hbase : net.IsPolarBaseFeasible x₀ u₀ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ ↦ by norm_num [net]⟩
    · rintro (b | b) <;> fin_cases b <;>
        simp [Fin.sum_univ_two, net, x₀, u₀]
    · rintro (b | b) <;> fin_cases b <;>
        simp [Fin.sum_univ_two, net, x₀, u₀]
    · intro g; fin_cases g <;> norm_num [net, u₀]
    · intro g; fin_cases g <;> norm_num [net, x₀]
    · rintro (b | b) <;> fin_cases b <;> simp [net, x₀, u₀] <;> norm_num
  have hcont : ∀ k, net.IsPolarContSol k u₀ (x k) (u k) := by
    intro k
    fin_cases k
    · refine ⟨?_, ?_, ?_, fun _ ↦ by norm_num [net], ?_, ?_, ?_⟩
      · rintro (b | b) <;> fin_cases b <;>
          simp [Fin.sum_univ_two, net, x, u]
      · rintro (b | b) <;> fin_cases b <;>
          simp [Fin.sum_univ_two, net, x, u]
      · rintro (b | b) <;> fin_cases b <;> simp [net, x, u] <;> norm_num
      · rw [isDroopComplementarity_iff_forall]
        intro g; fin_cases g <;>
          simp [isDroopComplementarityScalar_iff, complements_iff, net, u₀, x, u]; norm_num
      · rw [isPVPQComplementarity_iff_forall]
        intro b; fin_cases b
        simp [isPVPQComplementarityScalar_iff, complements_iff, net, u₀, x, u]
      · intro g; fin_cases g <;> norm_num [net, x]
    · refine ⟨?_, ?_, ?_, fun _ ↦ by norm_num [net], ?_, ?_, ?_⟩
      · rintro (b | b) <;> fin_cases b <;>
          (simp [Fin.sum_univ_two, net, x, u]; norm_num)
      · rintro (b | b) <;> fin_cases b <;>
          (simp [Fin.sum_univ_two, net, x, u]; norm_num)
      · rintro (b | b) <;> fin_cases b <;> simp [net, x, u] <;> norm_num
      · rw [isDroopComplementarity_iff_forall]
        intro g; fin_cases g <;>
          (simp [isDroopComplementarityScalar_iff, complements_iff, net, u₀, x, u]; norm_num)
      · rw [isPVPQComplementarity_iff_forall]
        intro b; fin_cases b
        simp [isPVPQComplementarityScalar_iff, complements_iff, net, u₀, x, u]; norm_num
      · intro g; fin_cases g <;> norm_num [net, x]
  have hcoord : net.toCoordProblem.IsFeasible
      (ACNetwork.encodeBaseState x₀) (ACNetwork.encodeBaseControl u₀)
      (fun k ↦ ACNetwork.encodeContState (x k)) (fun k ↦ ACNetwork.encodeContControl (u k)) :=
    (net.isFeasible_toCoordProblem_iff x₀ u₀ x u).mpr ⟨hbase, hcont⟩
  obtain ⟨w, heq, hw0, hcomp⟩ :=
    (net.toCoordProblem.exists_isFeasible_toVerticalMPCC_iff).mp ⟨_, _, _, _, hcoord⟩
  refine ⟨net, x₀, u₀, x, u, hbase, hcont,
    by norm_num [net, u₀, x, u],
    by norm_num [net, u₀, x, u],
    hcoord, w, ⟨heq, hw0, hcomp⟩⟩

/-- **Polar `ACNetwork` witness with a structurally infeasible contingency**:
On a 2-bus, 2-generator lossless polar AC network (`contCond = 0`, `contSusc` symmetric) where
total active demand `pLoadPV + pLoadPQ = 5` exceeds total maximum generation capacity
`pMax 0 + pMax 1 = 2 + 1 = 3` (while post-contingency lossless AC active power injections sum to
`0` across the two buses!), contingency `0` has no solution for *any* base dispatch `u₀`. -/
theorem exists_polar_structurallyInfeasible_witness :
    ∃ (net : ACNetwork (Fin 1) (Fin 1) (Fin 2) (Fin 1) (Fin 1)),
      net.toCoordProblem.IsStructurallyInfeasible 0 ∧
      ¬ ∃ x₀ u₀ x u, net.toCoordProblem.IsFeasible x₀ u₀ x u := by
  let net : ACNetwork (Fin 1) (Fin 1) (Fin 2) (Fin 1) (Fin 1) :=
    { genBus := fun g ↦ if g = 0 then .inl 0 else .inr 0
      pvGen := fun _ ↦ 0
      baseCond := fun _ _ ↦ 0
      baseSusc := fun b m ↦ if b = m then -1 else 1
      contCond := fun _ _ _ ↦ 0
      contSusc := fun _ b m ↦ if b = m then -1 else 1
      pLoad := fun | .inl _ => 3 | .inr _ => 2
      qLoad := fun _ ↦ 0
      pMin := fun _ ↦ 0
      pMax := fun g ↦ if g = 0 then 2 else 1
      qMin := fun _ ↦ -10
      qMax := fun _ ↦ 10
      vMin := fun _ ↦ 1 / 2
      vMax := fun _ ↦ 3 / 2
      alpha := fun _ ↦ 1
      cost := fun _ u₀ ↦ (u₀.pGen 0) ^ 2 + (u₀.pGen 1) ^ 2
      baseLineFlow := fun _ _ _ ↦ -1
      contLineFlow := fun _ _ _ _ ↦ -1 }
  have hsi : net.toCoordProblem.IsStructurallyInfeasible 0 := by
    rintro u₀ ⟨xₖ, uₖ, hsol⟩
    have hx_enc : ACNetwork.encodeContState (ACNetwork.decodeContState xₖ) = xₖ := by
      ext (b | b | g | ⟨⟩ | (g | g) | (b | b)) <;> rfl
    have hu_enc : ACNetwork.encodeContControl (ACNetwork.decodeContControl uₖ) = uₖ := by
      ext (g | b) <;> rfl
    have hu0_enc : ACNetwork.encodeBaseControl (ACNetwork.decodeBaseControl u₀) = u₀ := by
      ext (g | b) <;> rfl
    rw [← hu0_enc, ← hx_enc, ← hu_enc, net.isContingencySol_toCoordProblem_iff] at hsol
    rcases hsol with ⟨hp, _, _, _, ⟨_, hcomp_m, _⟩, _, _⟩
    have hp0 := hp (.inl 0)
    have hp1 := hp (.inr 0)
    have hmax0 : (ACNetwork.decodeContControl uₖ).pGen 0 ≤ 2 := by
      have hc := (hcomp_m 0).2.1; simp [net] at hc; linarith
    have hmax1 : (ACNetwork.decodeContControl uₖ).pGen 1 ≤ 1 := by
      have hc := (hcomp_m 1).2.1; simp [net] at hc; linarith
    -- In a lossless (`G = 0`), symmetric-`B` 2-bus network, `P_inj(.inl 0) + P_inj(.inr 0) = 0`
    -- because `sin(θ₀ - θ₁) = -sin(θ₁ - θ₀)` and `sin 0 = 0`!
    have hinj_sum :
        ACNetwork.polarActiveInj (net.contCond 0) (net.contSusc 0)
          (ACNetwork.busVoltage (ACNetwork.decodeContControl uₖ).vPV
            (ACNetwork.decodeContState xₖ).vPQ)
          (ACNetwork.decodeContState xₖ).theta (.inl 0) +
        ACNetwork.polarActiveInj (net.contCond 0) (net.contSusc 0)
          (ACNetwork.busVoltage (ACNetwork.decodeContControl uₖ).vPV
            (ACNetwork.decodeContState xₖ).vPQ)
          (ACNetwork.decodeContState xₖ).theta (.inr 0) = 0 := by
      simp only [ACNetwork.polarActiveInj_apply, Fintype.sum_sum_type, Fin.sum_univ_one, net,
        zero_mul, zero_add, sub_self, Real.sin_zero, mul_zero]
      have hsin : Real.sin ((ACNetwork.decodeContState xₖ).theta (.inr 0) -
          (ACNetwork.decodeContState xₖ).theta (.inl 0)) =
        -Real.sin ((ACNetwork.decodeContState xₖ).theta (.inl 0) -
          (ACNetwork.decodeContState xₖ).theta (.inr 0)) := by
        rw [← Real.sin_neg, neg_sub]
      simp only [show ¬ ((Sum.inl 0 : Fin 1 ⊕ Fin 1) = Sum.inr 0) by simp,
        show ¬ ((Sum.inr 0 : Fin 1 ⊕ Fin 1) = Sum.inl 0) by simp, ↓reduceIte, one_mul, hsin]
      ring
    have hgen0 : net.busGenP (ACNetwork.decodeContControl uₖ).pGen (.inl 0) =
        (ACNetwork.decodeContControl uₖ).pGen 0 := by
      simp [net]
    have hgen1 : net.busGenP (ACNetwork.decodeContControl uₖ).pGen (.inr 0) =
        (ACNetwork.decodeContControl uₖ).pGen 1 := by
      simp [Fin.sum_univ_two, net]
    have hload0 : net.pLoad (.inl 0) = 3 := rfl
    have hload1 : net.pLoad (.inr 0) = 2 := rfl
    rw [hgen0, hload0] at hp0
    rw [hgen1, hload1] at hp1
    linarith
  exact ⟨net, hsi, net.toCoordProblem.not_exists_isFeasible_of_structurallyInfeasible hsi⟩

/-- **Polar `ACNetwork` witness with two individually feasible yet conflicting contingencies**:
On a 2-bus, 2-generator polar AC network with zero AGC participation (`alpha = 0`, representing
non-participating fast contingencies where post-contingency active generation stays locked at
`pGen = agcClip p⁰ 0 Δ = p⁰`) and post-contingency line-flow limits requiring `p_0 ≤ 1 / 2` in
contingency `0` and `p_0 ≥ 3 / 2` in contingency `1`:
- Contingency `0` is feasible on the polar AC network at base dispatch `p⁰ = (1/2, 1/2), v⁰ = 1`;
- Contingency `1` is feasible on the polar AC network at base dispatch `p⁰ = (3/2, 1/2), v⁰ = 1`;
- Yet no single base control `u₀` makes both contingencies simultaneously feasible! -/
theorem exists_polar_conflicting_contingencies_witness :
    ∃ (net : ACNetwork (Fin 1) (Fin 1) (Fin 2) (Fin 1) (Fin 2)),
      (∃ u₀, net.toCoordProblem.IsContingencyFeasible 0 u₀) ∧
      (∃ u₀, net.toCoordProblem.IsContingencyFeasible 1 u₀) ∧
      net.toCoordProblem.AreConflictingContingencies 0 1 ∧
      ¬ ∃ x₀ u₀ x u, net.toCoordProblem.IsFeasible x₀ u₀ x u := by
  let net : ACNetwork (Fin 1) (Fin 1) (Fin 2) (Fin 1) (Fin 2) :=
    { genBus := fun g ↦ if g = 0 then .inl 0 else .inr 0
      pvGen := fun _ ↦ 0
      baseCond := fun _ _ ↦ 0
      baseSusc := fun b m ↦ if b = m then -1 else 1
      contCond := fun k b m ↦
        match b, m with
        | .inl _, .inl _ => if k = 0 then 1 / 2 else 3 / 2
        | _, _ => 0
      contSusc := fun _ b m ↦ if b = m then -1 else 1
      pLoad := fun _ ↦ 0
      qLoad := fun _ ↦ 0
      pMin := fun _ ↦ 0
      pMax := fun _ ↦ 2
      qMin := fun _ ↦ -10
      qMax := fun _ ↦ 10
      vMin := fun _ ↦ 1 / 2
      vMax := fun _ ↦ 3 / 2
      alpha := fun _ ↦ 0
      cost := fun _ u₀ ↦ (u₀.pGen 0) ^ 2 + (u₀.pGen 1) ^ 2
      baseLineFlow := fun _ _ _ ↦ -1
      contLineFlow := fun k _ uₖ _ ↦ if k = 0 then uₖ.pGen 0 - 1 / 2 else 3 / 2 - uₖ.pGen 0 }
  have hbd : net.pMin ≤ net.pMax := fun _ ↦ by norm_num [net]
  -- Contingency 0 feasible at `p⁰ = (1/2, 0), vPV⁰ = 1`:
  have hf0 : ∃ u₀, net.toCoordProblem.IsContingencyFeasible 0 u₀ := by
    let u₀ : BaseControl (Fin 2) (Fin 1) := { pGen := ![1 / 2, 0], vPV := fun _ ↦ 1 }
    let xₖ : ContState (Fin 1) (Fin 1) (Fin 2) :=
      { theta := fun _ ↦ 0, vPQ := fun _ ↦ 1, qGen := ![0, 0], delta := 0,
        piPlus := ![0, 0], piMinus := ![0, 0], nuPlus := fun _ ↦ 0, nuMinus := fun _ ↦ 0 }
    let uₖ : ContControl (Fin 2) (Fin 1) := { pGen := ![1 / 2, 0], vPV := fun _ ↦ 1 }
    refine ⟨ACNetwork.encodeBaseControl u₀, ACNetwork.encodeContState xₖ,
      ACNetwork.encodeContControl uₖ, (net.isContingencySol_toCoordProblem_iff 0 u₀ xₖ uₖ).mpr ?_⟩
    refine ⟨?_, ?_, ?_, fun _ ↦ by norm_num [net, uₖ], ?_, ?_, ?_⟩
    · rintro (b | b) <;> fin_cases b <;>
        simp [Fintype.sum_sum_type, Fin.sum_univ_two, net, xₖ, uₖ]
    · rintro (b | b) <;> fin_cases b <;>
        simp [Fintype.sum_sum_type, Fin.sum_univ_two, net, xₖ, uₖ]
    · rintro (b | b) <;> fin_cases b <;> simp [net, xₖ, uₖ] <;> norm_num
    · rw [isDroopComplementarity_iff_forall]
      intro g; fin_cases g <;>
        simp [isDroopComplementarityScalar_iff, complements_iff, net, u₀, xₖ, uₖ]; norm_num
    · rw [isPVPQComplementarity_iff_forall]
      intro b; fin_cases b
      simp [isPVPQComplementarityScalar_iff, complements_iff, net, u₀, xₖ, uₖ]
    · intro g; fin_cases g <;> norm_num [net, xₖ]
  -- Contingency 1 feasible at `p⁰ = (3/2, 0), vPV⁰ = 1`:
  have hf1 : ∃ u₀, net.toCoordProblem.IsContingencyFeasible 1 u₀ := by
    let u₀ : BaseControl (Fin 2) (Fin 1) := { pGen := ![3 / 2, 0], vPV := fun _ ↦ 1 }
    let xₖ : ContState (Fin 1) (Fin 1) (Fin 2) :=
      { theta := fun _ ↦ 0, vPQ := fun _ ↦ 1, qGen := ![0, 0], delta := 0,
        piPlus := ![0, 0], piMinus := ![0, 0], nuPlus := fun _ ↦ 0, nuMinus := fun _ ↦ 0 }
    let uₖ : ContControl (Fin 2) (Fin 1) := { pGen := ![3 / 2, 0], vPV := fun _ ↦ 1 }
    refine ⟨ACNetwork.encodeBaseControl u₀, ACNetwork.encodeContState xₖ,
      ACNetwork.encodeContControl uₖ, (net.isContingencySol_toCoordProblem_iff 1 u₀ xₖ uₖ).mpr ?_⟩
    refine ⟨?_, ?_, ?_, fun _ ↦ by norm_num [net, uₖ], ?_, ?_, ?_⟩
    · rintro (b | b) <;> fin_cases b <;>
        simp [Fintype.sum_sum_type, Fin.sum_univ_two, net, xₖ, uₖ]
    · rintro (b | b) <;> fin_cases b <;>
        simp [Fintype.sum_sum_type, Fin.sum_univ_two, net, xₖ, uₖ]
    · rintro (b | b) <;> fin_cases b <;> simp [net, xₖ, uₖ] <;> norm_num
    · rw [isDroopComplementarity_iff_forall]
      intro g; fin_cases g <;>
        simp [isDroopComplementarityScalar_iff, complements_iff, net, u₀, xₖ, uₖ]; norm_num
    · rw [isPVPQComplementarity_iff_forall]
      intro b; fin_cases b
      simp [isPVPQComplementarityScalar_iff, complements_iff, net, u₀, xₖ, uₖ]
    · intro g; fin_cases g <;> norm_num [net, xₖ]
  -- Conflicting: for any `u₀`, droop complementarity with `alpha = 0` forces
  -- `uₖ.pGen 0 = agcClipScalar (u₀ (.inl 0)) 0 Δ 0 2 = min (max (u₀ (.inl 0)) 0) 2`,
  -- which cannot simultaneously be `≤ 1/2` (from contingency 0) and `≥ 3/2` (from contingency 1)!
  have hconf : net.toCoordProblem.AreConflictingContingencies 0 1 := by
    rintro u₀ ⟨⟨x₀, uk₀, hs0⟩, ⟨x₁, uk₁, hs1⟩⟩
    have hu0_enc : ACNetwork.encodeBaseControl (ACNetwork.decodeBaseControl u₀) = u₀ := by
      ext (g | b) <;> rfl
    have hx0_enc : ACNetwork.encodeContState (ACNetwork.decodeContState x₀) = x₀ := by
      ext (b | b | g | ⟨⟩ | (g | g) | (b | b)) <;> rfl
    have huk0_enc : ACNetwork.encodeContControl (ACNetwork.decodeContControl uk₀) = uk₀ := by
      ext (g | b) <;> rfl
    have hx1_enc : ACNetwork.encodeContState (ACNetwork.decodeContState x₁) = x₁ := by
      ext (b | b | g | ⟨⟩ | (g | g) | (b | b)) <;> rfl
    have huk1_enc : ACNetwork.encodeContControl (ACNetwork.decodeContControl uk₁) = uk₁ := by
      ext (g | b) <;> rfl
    rw [← hu0_enc, ← hx0_enc, ← huk0_enc, net.isContingencySol_toCoordProblem_iff] at hs0
    rw [← hu0_enc, ← hx1_enc, ← huk1_enc, net.isContingencySol_toCoordProblem_iff] at hs1
    have hclip0 : (ACNetwork.decodeContControl uk₀).pGen =
        agcClip (ACNetwork.decodeBaseControl u₀).pGen net.alpha
          (ACNetwork.decodeContState x₀).delta net.pMin net.pMax :=
      (exists_isDroopComplementarity_iff hbd).mp ⟨_, _, hs0.2.2.2.2.1⟩
    have hclip1 : (ACNetwork.decodeContControl uk₁).pGen =
        agcClip (ACNetwork.decodeBaseControl u₀).pGen net.alpha
          (ACNetwork.decodeContState x₁).delta net.pMin net.pMax :=
      (exists_isDroopComplementarity_iff hbd).mp ⟨_, _, hs1.2.2.2.2.1⟩
    have heq_p : (ACNetwork.decodeContControl uk₀).pGen 0 =
        (ACNetwork.decodeContControl uk₁).pGen 0 := by
      have h0 := congr_fun hclip0 0
      have h1 := congr_fun hclip1 0
      simp only [agcClip_apply, net, zero_mul, add_zero] at h0 h1
      rw [h0, h1]
    have hline0 := hs0.2.2.2.1 0
    have hline1 := hs1.2.2.2.1 0
    simp only [net, ↓reduceIte, show ¬ ((1 : Fin 2) = 0) by decide] at hline0 hline1
    linarith
  exact ⟨net, hf0, hf1, hconf, net.toCoordProblem.not_exists_isFeasible_of_conflicting hconf⟩

end SCOPF

namespace MPCC

open VerticalMPCC in
/-- **Concrete non-degenerate vertical MPCC witness with all three complementarity regimes
(`indexPosZero`, `indexZeroPos`, `indexZeroZero` simultaneously nonempty) and `HasMPCCLICQ`**:
On `VarSpace (Fin 1) (Fin 3)` with objective `φ(w) = w₀ 0 + w₁ 1 + w₂ 0 + w₁ 2 + w₂ 2` and
equality `c(w) = w₀ 0 + w₁ 0 - 1 = 0`, at `w* = (0, (1, 0, 0), (0, 1, 0))`:
- `0 ∈ indexPosZero w*`, `1 ∈ indexZeroPos w*`, `2 ∈ indexZeroZero w*`;
- `P.HasMPCCLICQ w*` holds (the 6 active constraint gradients in `ℝ⁷` are linearly independent!);
- `w*` is feasible, strongly stationary, and KKT for `P.relaxedNLP w*` (with zero extra `Fintype`
  quantifiers!);
- `P.toNLP` fails MFCQ at `w*` and `interior P.feasibleSet = ∅`. -/
theorem exists_stronglyStationary_with_biactive_witness :
    ∃ (P : VerticalMPCC (Fin 1) (Fin 3) (Fin 1)) (w : VarSpace (Fin 1) (Fin 3)),
      P.IsFeasible w ∧
      (0 : Fin 3) ∈ indexPosZero w ∧
      (1 : Fin 3) ∈ indexZeroPos w ∧
      (2 : Fin 3) ∈ indexZeroZero w ∧
      P.HasMPCCLICQ w ∧
      P.IsStronglyStationary w ∧
      (∃ lam mu, (P.relaxedNLP w).IsKKTPoint w lam mu) ∧
      ¬ P.toNLP.HasMFCQ w ∧
      interior P.feasibleSet = ∅ := by
  let P : VerticalMPCC (Fin 1) (Fin 3) (Fin 1) :=
    { obj := fun w ↦ vecW0 w 0 + vecW1 w 1 + vecW2 w 0 + vecW1 w 2 + vecW2 w 2
      eqCon := fun _ w ↦ vecW0 w 0 + vecW1 w 0 - 1 }
  let w : VarSpace (Fin 1) (Fin 3) := mkVar ![0] ![1, 0, 0] ![0, 1, 0]
  have hw : P.IsFeasible w := by
    refine ⟨fun i ↦ by fin_cases i; simp [P, w], fun j ↦ by fin_cases j; simp [w], fun k ↦ ?_⟩
    fin_cases k <;> simp [SCOPF.complements_iff, w]
  have hlicq : P.HasMPCCLICQ w := by
    rw [hasMPCCLICQ_iff, (P.relaxedNLP w).hasLICQ_iff_forall_sum_eq_zero]
    intro muR lamR hinact hsum
    have hfeq0 : fderiv ℝ (P.eqCon 0) w = coordCLM (.inl 0) + coordCLM (.inr (.inl 0)) :=
      (((hasFDerivAt_coord (.inl 0) w).add
        (hasFDerivAt_coord (.inr (.inl 0)) w)).sub_const 1).fderiv
    have hfd0 : ∀ j : Fin 1, fderiv ℝ (fun v : VarSpace (Fin 1) (Fin 3) ↦ vecW0 v j) w =
        coordCLM (.inl j) := fun j ↦ (hasFDerivAt_coord (.inl j) w).fderiv
    have hfd1 : ∀ k : Fin 3, fderiv ℝ (fun v : VarSpace (Fin 1) (Fin 3) ↦ vecW1 v k) w =
        coordCLM (.inr (.inl k)) := fun k ↦ (hasFDerivAt_coord (.inr (.inl k)) w).fderiv
    have hfd2 : ∀ k : Fin 3, fderiv ℝ (fun v : VarSpace (Fin 1) (Fin 3) ↦ vecW2 v k) w =
        coordCLM (.inr (.inr k)) := fun k ↦ (hasFDerivAt_coord (.inr (.inr k)) w).fderiv
    have hp0 : (0 : Fin 3) ∈ indexPosZero w := by simp [w]
    have h0p : (1 : Fin 3) ∈ indexZeroPos w := by simp [w]
    have h00 : (2 : Fin 3) ∈ indexZeroZero w := by simp [w]
    -- Inactive multipliers on `w1Nonneg ⟨0, _⟩` and `w2Nonneg ⟨1, _⟩` vanish:
    have hlam_w1_0 : lamR (.w1Nonneg ⟨0, Or.inl hp0⟩) = 0 :=
      hinact _ (by simp [Optimization.NonlinearProgram.mem_activeSet_iff, w])
    have hlam_w2_1 : lamR (.w2Nonneg ⟨1, Or.inl h0p⟩) = 0 :=
      hinact _ (by simp [Optimization.NonlinearProgram.mem_activeSet_iff, w])
    -- Evaluate `hsum` against basis test vectors in `VarSpace (Fin 1) (Fin 3)`:
    have heval : ∀ d : VarSpace (Fin 1) (Fin 3),
        (∑ i, muR i • fderiv ℝ ((P.relaxedNLP w).eqCon i) w +
          ∑ j, lamR j • fderiv ℝ ((P.relaxedNLP w).ineqCon j) w) d = 0 :=
      fun d ↦ DFunLike.congr_fun hsum d
    -- Expand sums via `relaxedEqIdxEquiv` and `relaxedIneqIdxEquiv`:
    have hexp : ∀ d : VarSpace (Fin 1) (Fin 3),
        muR (.orig 0) * (d (.inl 0) + d (.inr (.inl 0))) +
          muR (.w1Zero ⟨1, h0p⟩) * d (.inr (.inl 1)) +
          muR (.w2Zero ⟨0, hp0⟩) * d (.inr (.inr 0)) +
          lamR (.w0Nonneg 0) * d (.inl 0) +
          lamR (.w1Nonneg ⟨2, Or.inr h00⟩) * d (.inr (.inl 2)) +
          lamR (.w2Nonneg ⟨2, Or.inr h00⟩) * d (.inr (.inr 2)) = 0 := by
      intro d
      classical
      have hd := heval d
      have he1 := Fintype.sum_equiv (relaxedEqIdxEquiv w)
        (fun i ↦ (muR i • fderiv ℝ ((P.relaxedNLP w).eqCon i) w) d)
        (fun s ↦ (muR ((relaxedEqIdxEquiv w).symm s) •
          fderiv ℝ ((P.relaxedNLP w).eqCon ((relaxedEqIdxEquiv w).symm s)) w) d)
        fun x ↦ by simp
      have he2 := Fintype.sum_equiv (relaxedIneqIdxEquiv w)
        (fun j ↦ (lamR j • fderiv ℝ ((P.relaxedNLP w).ineqCon j) w) d)
        (fun s ↦ (lamR ((relaxedIneqIdxEquiv w).symm s) •
          fderiv ℝ ((P.relaxedNLP w).ineqCon ((relaxedIneqIdxEquiv w).symm s)) w) d)
        fun x ↦ by simp
      simp only [add_apply, sum_apply] at hd
      rw [he1, he2, Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fintype.sum_sum_type, Fintype.sum_sum_type] at hd
      -- Subtype sums over `Fin 3`:
      have hs_0p : ∀ g : {k : Fin 3 // k ∈ indexZeroPos w} → ℝ,
          (∑ k, g k) = g ⟨1, h0p⟩ := fun g ↦ by
        rw [Finset.sum_eq_single ⟨1, h0p⟩]
        · intro ⟨k, hk⟩ _ hne
          fin_cases k
          · simp [w] at hk
          · exact absurd rfl hne
          · simp [w] at hk
        · simp
      have hs_p0 : ∀ g : {k : Fin 3 // k ∈ indexPosZero w} → ℝ,
          (∑ k, g k) = g ⟨0, hp0⟩ := fun g ↦ by
        rw [Finset.sum_eq_single ⟨0, hp0⟩]
        · intro ⟨k, hk⟩ _ hne
          fin_cases k
          · exact absurd rfl hne
          · simp [w] at hk
          · simp [w] at hk
        · simp
      have hs_p00 : ∀ g : {k : Fin 3 // k ∈ indexPosZero w ∪ indexZeroZero w} → ℝ,
          (∑ k, g k) = g ⟨0, Or.inl hp0⟩ + g ⟨2, Or.inr h00⟩ := fun g ↦ by
        have hpair : (Finset.univ : Finset {k : Fin 3 // k ∈ indexPosZero w ∪ indexZeroZero w}) =
            {⟨0, Or.inl hp0⟩, ⟨2, Or.inr h00⟩} := by
          ext ⟨k, hk⟩
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          fin_cases k
          · left; rfl
          · simp [w] at hk
          · right; rfl
        rw [hpair, Finset.sum_pair (fun h ↦ by have := congr_arg Subtype.val h; norm_num at this)]
      have hs_0p0 : ∀ g : {k : Fin 3 // k ∈ indexZeroPos w ∪ indexZeroZero w} → ℝ,
          (∑ k, g k) = g ⟨1, Or.inl h0p⟩ + g ⟨2, Or.inr h00⟩ := fun g ↦ by
        have hpair : (Finset.univ : Finset {k : Fin 3 // k ∈ indexZeroPos w ∪ indexZeroZero w}) =
            {⟨1, Or.inl h0p⟩, ⟨2, Or.inr h00⟩} := by
          ext ⟨k, hk⟩
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          fin_cases k
          · simp [w] at hk
          · left; rfl
          · right; rfl
        rw [hpair, Finset.sum_pair (fun h ↦ by have := congr_arg Subtype.val h; norm_num at this)]
      rw [Fin.sum_univ_one, Fin.sum_univ_one, hs_0p, hs_p0, hs_p00, hs_0p0] at hd
      simp only [relaxedEqIdxEquiv_symm_inl, relaxedEqIdxEquiv_symm_inr_inl,
        relaxedEqIdxEquiv_symm_inr_inr, relaxedIneqIdxEquiv_symm_inl,
        relaxedIneqIdxEquiv_symm_inr_inl, relaxedIneqIdxEquiv_symm_inr_inr,
        relaxedNLP_eqCon_orig, relaxedNLP_eqCon_w1Zero, relaxedNLP_eqCon_w2Zero,
        relaxedNLP_ineqCon_w0Nonneg, relaxedNLP_ineqCon_w1Nonneg, relaxedNLP_ineqCon_w2Nonneg,
        hfeq0, hfd0, hfd1, hfd2, smul_apply, add_apply, coordCLM_apply, smul_eq_mul,
        hlam_w1_0, hlam_w2_1, zero_mul, zero_add] at hd
      linarith
    -- Test on coordinate vectors:
    have h_mu_orig : muR (.orig 0) = 0 := by
      simpa using hexp (mkVar ![0] ![1, 0, 0] ![0, 0, 0])
    have h_lam_w0 : lamR (.w0Nonneg 0) = 0 := by
      simpa [h_mu_orig] using hexp (mkVar ![1] ![0, 0, 0] ![0, 0, 0])
    have h_mu_w1 : muR (.w1Zero ⟨1, h0p⟩) = 0 := by
      simpa using hexp (mkVar ![0] ![0, 1, 0] ![0, 0, 0])
    have h_mu_w2 : muR (.w2Zero ⟨0, hp0⟩) = 0 := by
      simpa using hexp (mkVar ![0] ![0, 0, 0] ![1, 0, 0])
    have h_lam_w1_2 : lamR (.w1Nonneg ⟨2, Or.inr h00⟩) = 0 := by
      simpa using hexp (mkVar ![0] ![0, 0, 1] ![0, 0, 0])
    have h_lam_w2_2 : lamR (.w2Nonneg ⟨2, Or.inr h00⟩) = 0 := by
      simpa using hexp (mkVar ![0] ![0, 0, 0] ![0, 0, 1])
    refine ⟨funext fun idx ↦ ?_, funext fun idx ↦ ?_⟩
    · rcases idx with i | ⟨k, hk⟩ | ⟨k, hk⟩
      · fin_cases i; exact h_mu_orig
      · fin_cases k
        · simp [w] at hk
        · exact h_mu_w1
        · simp [w] at hk
      · fin_cases k
        · exact h_mu_w2
        · simp [w] at hk
        · simp [w] at hk
    · rcases idx with j | ⟨k, hk⟩ | ⟨k, hk⟩
      · fin_cases j; exact h_lam_w0
      · fin_cases k
        · exact hlam_w1_0
        · simp [w] at hk
        · exact h_lam_w1_2
      · fin_cases k
        · simp [w] at hk
        · exact hlam_w2_1
        · exact h_lam_w2_2
  have hss : P.IsStronglyStationary w := by
    refine ⟨hw, fun _ ↦ 0, ![1], ![0, 1, 1], ![1, 0, 1], ?_,
      fun j ↦ by fin_cases j; simp [SCOPF.complements_iff, w],
      fun i hi ↦ by fin_cases i <;> simp [w] at hi ⊢,
      fun i hi ↦ by fin_cases i <;> simp [w] at hi ⊢,
      fun i hi ↦ by fin_cases i <;> simp [w] at hi ⊢⟩
    have hfobj : fderiv ℝ P.obj w =
        coordCLM (.inl 0) + coordCLM (.inr (.inl 1)) + coordCLM (.inr (.inr 0)) +
          coordCLM (.inr (.inl 2)) + coordCLM (.inr (.inr 2)) :=
      (((((hasFDerivAt_coord (.inl 0) w).add (hasFDerivAt_coord (.inr (.inl 1)) w)).add
        (hasFDerivAt_coord (.inr (.inr 0)) w)).add
        (hasFDerivAt_coord (.inr (.inl 2)) w)).add
        (hasFDerivAt_coord (.inr (.inr 2)) w)).fderiv
    rw [hfobj]
    ext d
    simp [Fin.sum_univ_three]
    ring
  exact ⟨P, w, hw, by simp [w], by simp [w], by simp [w], hlicq, hss,
    (P.isStronglyStationary_iff_exists_isKKTPoint_relaxedNLP hw).mp hss,
    P.not_hasMFCQ_toNLP hw, P.interior_feasibleSet_eq_empty⟩

end MPCC

namespace NCL

/-- Enumeration `MPCC.VarIdx (Fin 1) (Fin 1) ≃ Fin 3`. -/
def varIdxFin1Equiv : MPCC.VarIdx (Fin 1) (Fin 1) ≃ Fin 3 where
  toFun
    | .inl _ => 0
    | .inr (.inl _) => 1
    | .inr (.inr _) => 2
  invFun
    | 0 => .inl 0
    | 1 => .inr (.inl 0)
    | _ => .inr (.inr 0)
  left_inv x := by rcases x with i | k | k <;> [fin_cases i; fin_cases k; fin_cases k] <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- Enumeration `DualIdx (Fin 1) (Fin 1) ≃ Fin 2`. -/
def dualIdxFin1Equiv : DualIdx (Fin 1) (Fin 1) ≃ Fin 2 where
  toFun
    | .inl _ => 0
    | .inr _ => 1
  invFun
    | 0 => .inl 0
    | _ => .inr 0
  left_inv x := by rcases x with i | k <;> [fin_cases i; fin_cases k] <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- **Strictly interior IPM barrier-Newton and Signed Cholesky witness (zero `0 / 0` division)**:
At `μ = 1, ρ = 10` with `w₀ = 1, w₁ = 1, w₂ = 1, s = 1, xi = 1, nu0 = 1, nu1 = 1, nu2 = 1`
(all strictly positive and satisfying `IsBarrierComplementarity`), `H = 2 I`, and `J = [1, 0, 0]`:
- `blockA` and `blockC` are strictly positive definite (via `posDef_blockA_of_posDef` under strict
  positivity `0 < w₀, w₁, w₂`);
- `newtonMatrix` is nonsingular (`IsUnit`) with unique solvability and admits a pivoting-free
  Signed Cholesky factorization `L * signMatrix 3 2 * Lᵀ`
  (`exists_signedCholesky_newtonMatrix`). -/
theorem exists_interior_newton_and_signedCholesky_witness :
    ∃ (H : Matrix (MPCC.VarIdx (Fin 1) (Fin 1)) (MPCC.VarIdx (Fin 1) (Fin 1)) ℝ)
      (J : Matrix (Fin 1) (MPCC.VarIdx (Fin 1) (Fin 1)) ℝ)
      (w₀ w₁ w₂ s xi nu0 nu1 nu2 : Fin 1 → ℝ) (ρ μ : ℝ),
      0 < ρ ∧ 0 < μ ∧
      (∀ j, 0 < w₀ j) ∧ (∀ k, 0 < w₁ k) ∧ (∀ k, 0 < w₂ k) ∧
      IsBarrierComplementarity μ (MPCC.mkVar w₀ w₁ w₂) s xi nu0 nu1 nu2 ∧
      (blockA H w₀ w₁ w₂ xi nu0 nu1 nu2).PosDef ∧
      (blockC (ιEq := Fin 1) ρ s nu0).PosDef ∧
      IsUnit (newtonMatrix H J w₀ w₁ w₂ s xi nu0 nu1 nu2 ρ) ∧
      ∃ (L₁ : TauCeti.PosDiagLowerTriangular 3) (L₂ : TauCeti.PosDiagLowerTriangular 2)
        (L₂₁ : Matrix (Fin 2) (Fin 3) ℝ),
        let L : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ := Matrix.fromBlocks L₁.1 0 L₂₁ L₂.1
        Matrix.reindex (Equiv.sumCongr varIdxFin1Equiv dualIdxFin1Equiv)
          (Equiv.sumCongr varIdxFin1Equiv dualIdxFin1Equiv)
          (newtonMatrix H J w₀ w₁ w₂ s xi nu0 nu1 nu2 ρ) = L * signMatrix 3 2 * Lᵀ := by
  let H : Matrix (MPCC.VarIdx (Fin 1) (Fin 1)) (MPCC.VarIdx (Fin 1) (Fin 1)) ℝ := (2 : ℝ) • 1
  let J : Matrix (Fin 1) (MPCC.VarIdx (Fin 1) (Fin 1)) ℝ :=
    Matrix.of fun _ c ↦ match c with | .inl _ => 1 | .inr _ => 0
  let oneVec : Fin 1 → ℝ := fun _ ↦ 1
  have hpos : ∀ i : Fin 1, 0 < oneVec i := fun _ ↦ zero_lt_one
  have hHB_sym : (H + bilinearMatrix oneVec).IsSymm := by
    ext r c
    rcases r with j | k | k <;> rcases c with j' | l | l <;>
      simp [H, oneVec, bilinearMatrix_def, Matrix.one_apply, eq_comm]
  have hHB_pd : (H + bilinearMatrix oneVec).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr hHB_sym) ?_
    intro x hx
    have hquad : star x ⬝ᵥ ((H + bilinearMatrix oneVec) *ᵥ x) =
        2 * (x (.inl 0)) ^ 2 + (x (.inr (.inl 0)) + x (.inr (.inr 0))) ^ 2 +
          (x (.inr (.inl 0))) ^ 2 + (x (.inr (.inr 0))) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_one,
        bilinearMatrix_def, H, oneVec, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
      norm_num; ring
    rw [hquad]
    rcases Function.ne_iff.mp hx with ⟨j | k | k, hidx⟩
    · fin_cases j
      have : 0 < (x (.inl 0)) ^ 2 := sq_pos_of_ne_zero hidx
      nlinarith [sq_nonneg (x (.inr (.inl 0)) + x (.inr (.inr 0))),
        sq_nonneg (x (.inr (.inl 0))), sq_nonneg (x (.inr (.inr 0)))]
    · fin_cases k
      have : 0 < (x (.inr (.inl 0))) ^ 2 := sq_pos_of_ne_zero hidx
      nlinarith [sq_nonneg (x (.inl 0)), sq_nonneg (x (.inr (.inl 0)) + x (.inr (.inr 0))),
        sq_nonneg (x (.inr (.inr 0)))]
    · fin_cases k
      have : 0 < (x (.inr (.inr 0))) ^ 2 := sq_pos_of_ne_zero hidx
      nlinarith [sq_nonneg (x (.inl 0)), sq_nonneg (x (.inr (.inl 0)) + x (.inr (.inr 0))),
        sq_nonneg (x (.inr (.inl 0)))]
  have hA_pd : (blockA H oneVec oneVec oneVec oneVec oneVec oneVec oneVec).PosDef :=
    posDef_blockA_of_posDef hpos hpos hpos (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)
      (fun _ ↦ zero_le_one) hHB_pd
  have hC_pd : (blockC (ιEq := Fin 1) 10 oneVec oneVec).PosDef :=
    posDef_blockC (by norm_num) (fun _ ↦ zero_le_one) hpos
  obtain ⟨L₁, L₂, L₂₁, hfac, -, -⟩ := exists_signedCholesky_newtonMatrix varIdxFin1Equiv
    dualIdxFin1Equiv J hA_pd (ρ := 10) (by norm_num) (fun _ ↦ zero_le_one) hpos
  refine ⟨H, J, oneVec, oneVec, oneVec, oneVec, oneVec, oneVec, oneVec, oneVec, 10, 1,
    by norm_num, zero_lt_one, hpos, hpos, hpos, ?_, hA_pd, hC_pd,
    isUnit_newtonMatrix_of_posDef J hA_pd (ρ := 10) (by norm_num) (fun _ ↦ zero_le_one) hpos,
    L₁, L₂, L₂₁, hfac⟩
  exact ⟨fun _ ↦ ⟨zero_lt_one, zero_lt_one, mul_one 1⟩,
    fun _ ↦ ⟨zero_lt_one, zero_lt_one, mul_one 1⟩,
    fun _ ↦ ⟨zero_lt_one, zero_lt_one, mul_one 1⟩,
    fun _ ↦ ⟨zero_lt_one, zero_lt_one, mul_one 1⟩⟩

/-- **Junk-free biactive boundary-limit witness (`w₁ 0 = 0, w₂ 0 = 0`) with Signed Cholesky**:
At a biactive point `w₁ = 0, w₂ = 0` (`indexZeroZero ≠ ∅`), with `A = 3 I + bilinearMatrix 1`
(constructed directly without dividing by `w₁ = 0` or `w₂ = 0`), `J = [1, 0, 0]`, `ρ = 10`,
`s = 0`, `nu0 = 1`:
- `blockB J w₁ w₂` drops rank (`¬ HasFullRowRank`) and the unregularized saddle matrix
  `stabilizedSaddleMatrix A (blockB J w₁ w₂) 0` is singular (`¬ IsUnit`);
- `A` and `blockC ρ s nu0` are strictly positive definite, so the regularized saddle matrix
  `stabilizedSaddleMatrix A (blockB J w₁ w₂) (blockC ρ s nu0)` is nonsingular (`IsUnit`) and
  admits a pivoting-free Signed Cholesky factorization `L * signMatrix 3 2 * Lᵀ`! -/
theorem exists_biactive_limit_and_signedCholesky_witness :
    ∃ (A : Matrix (MPCC.VarIdx (Fin 1) (Fin 1)) (MPCC.VarIdx (Fin 1) (Fin 1)) ℝ)
      (J : Matrix (Fin 1) (MPCC.VarIdx (Fin 1) (Fin 1)) ℝ)
      (w₁ w₂ s nu0 : Fin 1 → ℝ) (ρ : ℝ),
      0 < ρ ∧ w₁ 0 = 0 ∧ w₂ 0 = 0 ∧
      ¬ (blockB J w₁ w₂).HasFullRowRank ∧
      ¬ IsUnit (Matrix.stabilizedSaddleMatrix A (blockB J w₁ w₂) 0) ∧
      A.PosDef ∧
      (blockC (ιEq := Fin 1) ρ s nu0).PosDef ∧
      IsUnit (Matrix.stabilizedSaddleMatrix A (blockB J w₁ w₂) (blockC ρ s nu0)) ∧
      ∃ (L₁ : TauCeti.PosDiagLowerTriangular 3) (L₂ : TauCeti.PosDiagLowerTriangular 2)
        (L₂₁ : Matrix (Fin 2) (Fin 3) ℝ),
        let L : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ := Matrix.fromBlocks L₁.1 0 L₂₁ L₂.1
        Matrix.reindex (Equiv.sumCongr varIdxFin1Equiv dualIdxFin1Equiv)
          (Equiv.sumCongr varIdxFin1Equiv dualIdxFin1Equiv)
          (Matrix.stabilizedSaddleMatrix A (blockB J w₁ w₂) (blockC ρ s nu0)) =
          L * signMatrix 3 2 * Lᵀ := by
  let nu0 : Fin 1 → ℝ := fun _ ↦ 1
  let A : Matrix (MPCC.VarIdx (Fin 1) (Fin 1)) (MPCC.VarIdx (Fin 1) (Fin 1)) ℝ :=
    (3 : ℝ) • 1 + bilinearMatrix nu0
  let J : Matrix (Fin 1) (MPCC.VarIdx (Fin 1) (Fin 1)) ℝ :=
    Matrix.of fun _ c ↦ match c with | .inl _ => 1 | .inr _ => 0
  let zVec : Fin 1 → ℝ := fun _ ↦ 0
  have hA_sym : A.IsSymm := by
    ext r c
    rcases r with j | k | k <;> rcases c with j' | l | l <;>
      simp [A, nu0, bilinearMatrix_def, Matrix.one_apply, eq_comm]
  have hA_pd : A.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr hA_sym) ?_
    intro x hx
    have hquad : star x ⬝ᵥ (A *ᵥ x) =
        3 * (x (.inl 0)) ^ 2 + (x (.inr (.inl 0)) + x (.inr (.inr 0))) ^ 2 +
          2 * (x (.inr (.inl 0))) ^ 2 + 2 * (x (.inr (.inr 0))) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_one,
        A, bilinearMatrix_def, nu0, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.of_apply, smul_eq_mul]
      norm_num; ring
    rw [hquad]
    rcases Function.ne_iff.mp hx with ⟨j | k | k, hidx⟩
    · fin_cases j
      have : 0 < (x (.inl 0)) ^ 2 := sq_pos_of_ne_zero hidx
      nlinarith [sq_nonneg (x (.inr (.inl 0)) + x (.inr (.inr 0))),
        sq_nonneg (x (.inr (.inl 0))), sq_nonneg (x (.inr (.inr 0)))]
    · fin_cases k
      have : 0 < (x (.inr (.inl 0))) ^ 2 := sq_pos_of_ne_zero hidx
      nlinarith [sq_nonneg (x (.inl 0)), sq_nonneg (x (.inr (.inl 0)) + x (.inr (.inr 0))),
        sq_nonneg (x (.inr (.inr 0)))]
    · fin_cases k
      have : 0 < (x (.inr (.inr 0))) ^ 2 := sq_pos_of_ne_zero hidx
      nlinarith [sq_nonneg (x (.inl 0)), sq_nonneg (x (.inr (.inl 0)) + x (.inr (.inr 0))),
        sq_nonneg (x (.inr (.inl 0)))]
  have hC_pd : (blockC (ιEq := Fin 1) 10 zVec nu0).PosDef :=
    posDef_blockC (by norm_num) (fun _ ↦ le_rfl) (fun _ ↦ zero_lt_one)
  obtain ⟨L₁, L₂, L₂₁, hfac, -, -⟩ := exists_signedCholesky_stabilizedSaddleMatrix
    (hA_pd.submatrix varIdxFin1Equiv.symm.injective)
    (Matrix.reindex dualIdxFin1Equiv varIdxFin1Equiv (blockB J zVec zVec))
    (hC_pd.submatrix dualIdxFin1Equiv.symm.injective)
  have hreind :
      Matrix.reindex (Equiv.sumCongr varIdxFin1Equiv dualIdxFin1Equiv)
        (Equiv.sumCongr varIdxFin1Equiv dualIdxFin1Equiv)
        (Matrix.stabilizedSaddleMatrix A (blockB J zVec zVec) (blockC 10 zVec nu0)) =
      Matrix.stabilizedSaddleMatrix (Matrix.reindex varIdxFin1Equiv varIdxFin1Equiv A)
        (Matrix.reindex dualIdxFin1Equiv varIdxFin1Equiv (blockB J zVec zVec))
        (Matrix.reindex dualIdxFin1Equiv dualIdxFin1Equiv (blockC 10 zVec nu0)) := by
    ext (r | r) (c | c) <;> simp [Matrix.stabilizedSaddleMatrix_def]
  exact ⟨A, J, zVec, zVec, zVec, nu0, 10, by norm_num, rfl, rfl,
    not_hasFullRowRank_blockB_of_biactive J (k := 0) rfl rfl,
    not_isUnit_unregularized_of_biactive A J (k := 0) rfl rfl,
    hA_pd, hC_pd,
    isUnit_biactive_limit_stabilizedSaddleMatrix hA_pd J zVec zVec (by norm_num)
      (fun _ ↦ le_rfl) (fun _ ↦ zero_lt_one),
    L₁, L₂, L₂₁, by rw [hreind]; exact hfac⟩

end NCL

end Papers.arxiv_2510_13333
