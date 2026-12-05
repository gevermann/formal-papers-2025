module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.OracleCatalyticDerandRound0
public import Papers.arxiv_2512_09374.OracleCatalyticDerandRound1
public import Papers.arxiv_2512_09374.OracleCatalyticFreeSlice
public import CslibFrontier.Computability.Complexity.Classes.Space
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PH
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Extension
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Round `CL^{NP}_{2-round}` Derandomization of `MA`, `BPP`, and `coMA`

This module combines the Round 0 compression trace (`OracleCatalyticDerandRound0`), the universal
free-slice `PSPACE` stage (`OracleCatalyticFreeSlice`), and the Round 1 hard-truth-table /
reverse-restoration trace (`OracleCatalyticDerandRound1`) to establish the core two-round catalytic
derandomization theorem (`derand_twoRound_core`) and three of the four headline inclusions in
`oracle.tex:293-312`:

* `derand_twoRound_core`: any `L ∈ PSPACE enc` admitting a `DerandOracleSpec` (nice-Yes/nice-No
  `NP` short-circuits and hard-truth-table STV/NW derandomization) lies in
  `CLNonAdaptiveRounds 2 (derandOracle S) enc ⊆ CLNonAdaptiveRoundsNP 2 enc`.
* `hardTT_derand_seedDecider`: hard-truth-table (`∀ C, derandCanonCert = false`) STV+NW
  derandomization for any bounded-error verifier.
* `MA_subset_CLNonAdaptiveRoundsNP_two`: `MA ⊆ CL^{NP}_{2-round}` (`oracle.tex:293-295`).
* `BPP_subset_CLNonAdaptiveRoundsNP_two`: `BPP ⊆ CL^{NP}_{2-round}` (`oracle.tex:297`).
* `coMA_subset_CLNonAdaptiveRoundsNP_two`: `coMA ⊆ CL^{NP}_{2-round}` (`oracle.tex:297, 311`).
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib Cslib.Complexity Cslib.Circuits
open Cslib.Circuits.Boolean Cslib.Crypto.PRG.NisanWigderson Cslib.HardnessEncoding

/-! ### 1. General Two-Round Validity Helper and Stage-Composition Lemmas -/

section TwoRoundCore

private theorem log2_mono_nat {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  exact Nat.log_mono_right h

private theorem stageFrom3_0_spec {k0 k1 k2 catLen : ℕ} {S0 S1 S2 : Type*}
    (M0 : CatalyticTM k0 S0) (M1 : CatalyticTM k1 S1) (M2 : CatalyticTM k2 S2)
    (inp : List Bool) (τ : Fin catLen → Bool) (t : ℕ) :
    (((stageFrom3 M0 M1 M2 ⟨0, by decide⟩).run inp τ t).tapes.state = none ↔
      (M0.run inp τ t).tapes.state = none) ∧
    ((stageFrom3 M0 M1 M2 ⟨0, by decide⟩).run inp τ t).tapes.output =
      (M0.run inp τ t).tapes.output ∧
    ((stageFrom3 M0 M1 M2 ⟨0, by decide⟩).run inp τ t).catTape = (M0.run inp τ t).catTape ∧
    (stageFrom3 M0 M1 M2 ⟨0, by decide⟩).workSpace
        ((stageFrom3 M0 M1 M2 ⟨0, by decide⟩).initCfg inp τ) t ≤
      M0.workSpace (M0.initCfg inp τ) t + max k0 (max k1 k2) := by
  rw [stageFrom3_zero]
  have he := embedStateTM_spec (Sum.inl : S0 → S0 ⊕ S1 ⊕ S2)
    (fun s => match s with | .inl a => some a | _ => none) (fun _ => rfl)
    (padCatalyticTM (le_max_left k0 (max k1 k2)) M0) inp τ t
  have hp := padCatalyticTM_spec (le_max_left k0 (max k1 k2)) M0 inp τ t
  exact ⟨he.1.trans (by rw [hp.1]), he.2.1.trans hp.2.1, he.2.2.1.trans hp.2.2.1,
    he.2.2.2.le.trans hp.2.2.2⟩

private theorem stageFrom3_1_spec {k0 k1 k2 catLen : ℕ} {S0 S1 S2 : Type*}
    (M0 : CatalyticTM k0 S0) (M1 : CatalyticTM k1 S1) (M2 : CatalyticTM k2 S2)
    (inp : List Bool) (τ : Fin catLen → Bool) (t : ℕ) :
    (((stageFrom3 M0 M1 M2 ⟨1, by decide⟩).run inp τ t).tapes.state = none ↔
      (M1.run inp τ t).tapes.state = none) ∧
    ((stageFrom3 M0 M1 M2 ⟨1, by decide⟩).run inp τ t).tapes.output =
      (M1.run inp τ t).tapes.output ∧
    ((stageFrom3 M0 M1 M2 ⟨1, by decide⟩).run inp τ t).catTape = (M1.run inp τ t).catTape ∧
    (stageFrom3 M0 M1 M2 ⟨1, by decide⟩).workSpace
        ((stageFrom3 M0 M1 M2 ⟨1, by decide⟩).initCfg inp τ) t ≤
      M1.workSpace (M1.initCfg inp τ) t + max k0 (max k1 k2) := by
  rw [stageFrom3_one]
  have he := embedStateTM_spec (fun s : S1 => (Sum.inr (Sum.inl s) : S0 ⊕ S1 ⊕ S2))
    (fun s => match s with | .inr (.inl a) => some a | _ => none) (fun _ => rfl)
    (padCatalyticTM ((le_max_left k1 k2).trans (le_max_right k0 (max k1 k2))) M1) inp τ t
  have hp := padCatalyticTM_spec
    ((le_max_left k1 k2).trans (le_max_right k0 (max k1 k2))) M1 inp τ t
  exact ⟨he.1.trans (by rw [hp.1]), he.2.1.trans hp.2.1, he.2.2.1.trans hp.2.2.1,
    he.2.2.2.le.trans hp.2.2.2⟩

private theorem stageFrom3_2_spec {k0 k1 k2 catLen : ℕ} {S0 S1 S2 : Type*}
    (M0 : CatalyticTM k0 S0) (M1 : CatalyticTM k1 S1) (M2 : CatalyticTM k2 S2)
    (inp : List Bool) (τ : Fin catLen → Bool) (t : ℕ) :
    (((stageFrom3 M0 M1 M2 ⟨2, by decide⟩).run inp τ t).tapes.state = none ↔
      (M2.run inp τ t).tapes.state = none) ∧
    ((stageFrom3 M0 M1 M2 ⟨2, by decide⟩).run inp τ t).tapes.output =
      (M2.run inp τ t).tapes.output ∧
    ((stageFrom3 M0 M1 M2 ⟨2, by decide⟩).run inp τ t).catTape = (M2.run inp τ t).catTape ∧
    (stageFrom3 M0 M1 M2 ⟨2, by decide⟩).workSpace
        ((stageFrom3 M0 M1 M2 ⟨2, by decide⟩).initCfg inp τ) t ≤
      M2.workSpace (M2.initCfg inp τ) t + max k0 (max k1 k2) := by
  rw [stageFrom3_two]
  have he := embedStateTM_spec (fun s : S2 => (Sum.inr (Sum.inr s) : S0 ⊕ S1 ⊕ S2))
    (fun s => match s with | .inr (.inr a) => some a | _ => none) (fun _ => rfl)
    (padCatalyticTM ((le_max_right k1 k2).trans (le_max_right k0 (max k1 k2))) M2) inp τ t
  have hp := padCatalyticTM_spec
    ((le_max_right k1 k2).trans (le_max_right k0 (max k1 k2))) M2 inp τ t
  exact ⟨he.1.trans (by rw [hp.1]), he.2.1.trans hp.2.1, he.2.2.1.trans hp.2.2.1,
    he.2.2.2.le.trans hp.2.2.2⟩

/-- Clean 2-round validity assembler for `CatalyticNonAdaptiveMachine 2`: reduces
`M.toStrong.ValidOn A x catLen s uBound POut` to per-stage specifications on Stage 0 (`t = 1`),
Round 0, Stage 1 (`∃ t1`), Round 1, and Stage 2 (`∃ t2`). -/
private theorem twoRound_validOn {kWork : ℕ} {State : Type*}
    (M : CatalyticNonAdaptiveMachine 2 kWork State) (A : Set (List Bool)) (x : List Bool)
    {catLen s uBound : ℕ} (POut : List Bool → Prop)
    (R0 R1 : NonAdaptiveRound)
    (hR0 : M.round ⟨0, by decide⟩ = R0)
    (hR1 : M.round ⟨1, by decide⟩ = R1)
    (hst0 : ∀ τ : Fin catLen → Bool,
      ((M.stage ⟨0, by decide⟩).run (encPair encBits encBits (x, [])) τ 1).tapes.state = none ∧
      ((M.stage ⟨0, by decide⟩).run (encPair encBits encBits (x, [])) τ 1).tapes.output = [] ∧
      ((M.stage ⟨0, by decide⟩).run (encPair encBits encBits (x, [])) τ 1).catTape = τ ∧
      (M.stage ⟨0, by decide⟩).workSpace
        ((M.stage ⟨0, by decide⟩).initCfg (encPair encBits encBits (x, [])) τ) 1 ≤ s)
    (hper : ∀ τ₀ : Fin catLen → Bool,
      let R0s := R0.toStrong
      let R1s := R1.toStrong
      let qs0 := R0s.qGen ((x, []), List.ofFn τ₀)
      let ans0 := qs0.map fun q => @decide (q ∈ A) (Classical.propDecidable _)
      let init0 := R0s.initStep.apply x 0 false [] (List.ofFn τ₀)
      let r0 := R0s.exec A x [] (List.ofFn τ₀)
      let τ1 := listToTape catLen r0.2
      (∀ i ≤ ans0.length,
        ((ans0.zipIdx.take i).foldl (fun st p => R0s.ansStep.apply x p.2 p.1 st.1 st.2)
          init0).1.length ≤ uBound) ∧
      r0.1.length ≤ uBound ∧
      ∃ t1 : ℕ,
        let cfg1 := (M.stage ⟨1, by decide⟩).run (encPair encBits encBits (x, r0.1)) τ1 t1
        let qs1 := R1s.qGen ((x, cfg1.tapes.output), List.ofFn cfg1.catTape)
        let ans1 := qs1.map fun q => @decide (q ∈ A) (Classical.propDecidable _)
        let init1 := R1s.initStep.apply x 0 false cfg1.tapes.output (List.ofFn cfg1.catTape)
        let r1 := R1s.exec A x cfg1.tapes.output (List.ofFn cfg1.catTape)
        cfg1.tapes.state = none ∧
        (M.stage ⟨1, by decide⟩).workSpace
          ((M.stage ⟨1, by decide⟩).initCfg (encPair encBits encBits (x, r0.1)) τ1) t1 ≤ s ∧
        cfg1.tapes.output.length ≤ uBound ∧
        (∀ i ≤ ans1.length,
          ((ans1.zipIdx.take i).foldl (fun st p => R1s.ansStep.apply x p.2 p.1 st.1 st.2)
            init1).1.length ≤ uBound) ∧
        r1.1.length ≤ uBound ∧
        listToTape catLen r1.2 = τ₀ ∧
        ∃ t2 : ℕ,
          let cfg2 := (M.stage ⟨2, by decide⟩).run (encPair encBits encBits (x, r1.1)) τ₀ t2
          cfg2.tapes.state = none ∧
          (M.stage ⟨2, by decide⟩).workSpace
            ((M.stage ⟨2, by decide⟩).initCfg (encPair encBits encBits (x, r1.1)) τ₀) t2 ≤ s ∧
          cfg2.catTape = τ₀ ∧
          POut cfg2.tapes.output) :
    M.toStrong.ValidOn A x catLen s uBound POut := by
  classical
  have h1ex : ∀ τ₀ : Fin catLen → Bool, ∃ t1 : ℕ,
      let R0s := R0.toStrong
      let R1s := R1.toStrong
      let r0 := R0s.exec A x [] (List.ofFn τ₀)
      let τ1 := listToTape catLen r0.2
      let cfg1 := (M.stage ⟨1, by decide⟩).run (encPair encBits encBits (x, r0.1)) τ1 t1
      let qs1 := R1s.qGen ((x, cfg1.tapes.output), List.ofFn cfg1.catTape)
      let ans1 := qs1.map fun q => @decide (q ∈ A) (Classical.propDecidable _)
      let init1 := R1s.initStep.apply x 0 false cfg1.tapes.output (List.ofFn cfg1.catTape)
      let r1 := R1s.exec A x cfg1.tapes.output (List.ofFn cfg1.catTape)
      cfg1.tapes.state = none ∧
      (M.stage ⟨1, by decide⟩).workSpace
        ((M.stage ⟨1, by decide⟩).initCfg (encPair encBits encBits (x, r0.1)) τ1) t1 ≤ s ∧
      cfg1.tapes.output.length ≤ uBound ∧
      (∀ i ≤ ans1.length,
        ((ans1.zipIdx.take i).foldl (fun st p => R1s.ansStep.apply x p.2 p.1 st.1 st.2)
          init1).1.length ≤ uBound) ∧
      r1.1.length ≤ uBound ∧
      listToTape catLen r1.2 = τ₀ ∧
      ∃ t2 : ℕ,
        let cfg2 := (M.stage ⟨2, by decide⟩).run (encPair encBits encBits (x, r1.1)) τ₀ t2
        cfg2.tapes.state = none ∧
        (M.stage ⟨2, by decide⟩).workSpace
          ((M.stage ⟨2, by decide⟩).initCfg (encPair encBits encBits (x, r1.1)) τ₀) t2 ≤ s ∧
        cfg2.catTape = τ₀ ∧
        POut cfg2.tapes.output := fun τ₀ => (hper τ₀).2.2
  let t1Fn : (Fin catLen → Bool) → ℕ := fun τ₀ => (h1ex τ₀).choose
  let t2Fn : (Fin catLen → Bool) → ℕ := fun τ₀ => (h1ex τ₀).choose_spec.2.2.2.2.2.2.choose
  let stTime : Fin 3 → (Fin catLen → Bool) → ℕ := fun j τ₀ =>
    if j.val = 0 then 1 else if j.val = 1 then t1Fn τ₀ else t2Fn τ₀
  refine ⟨stTime, fun τ₀ => ?_⟩
  obtain ⟨hr0_bd, hr0_u, -⟩ := hper τ₀
  obtain ⟨h1_halt, h1_ws, h1_out_le, hr1_bd, hr1_u, hr1_cat, h2_ex⟩ := (h1ex τ₀).choose_spec
  obtain ⟨h2_halt, h2_ws, h2_cat, h2_out⟩ := h2_ex.choose_spec
  have h0 := hst0 τ₀
  have hsr0 : M.toStrong.stageRun A x catLen stTime τ₀ 0 (by decide) = ([], τ₀) := rfl
  have hsr1 : M.toStrong.stageRun A x catLen stTime τ₀ 1 (by decide) =
      let r0 := R0.toStrong.exec A x [] (List.ofFn τ₀)
      (r0.1, listToTape catLen r0.2) := by
    change (let cfg := (M.stage ⟨0, by decide⟩).run (encPair encBits encBits (x, [])) τ₀ 1;
      let after := (M.round ⟨0, by decide⟩).toStrong.exec A x cfg.tapes.output
        (List.ofFn cfg.catTape);
      (after.1, listToTape catLen after.2)) = _
    dsimp only
    rw [hR0, h0.2.1, h0.2.2.1]
  have hsr2 : M.toStrong.stageRun A x catLen stTime τ₀ 2 (by decide) =
      let r0 := R0.toStrong.exec A x [] (List.ofFn τ₀)
      let cfg1 := (M.stage ⟨1, by decide⟩).run (encPair encBits encBits (x, r0.1))
        (listToTape catLen r0.2) (t1Fn τ₀)
      let r1 := R1.toStrong.exec A x cfg1.tapes.output (List.ofFn cfg1.catTape)
      (r1.1, τ₀) := by
    change (let prev := M.toStrong.stageRun A x catLen stTime τ₀ 1 (by decide);
      let cfg1 := (M.stage ⟨1, by decide⟩).run (encPair encBits encBits (x, prev.1)) prev.2
        (t1Fn τ₀);
      let after := (M.round ⟨1, by decide⟩).toStrong.exec A x cfg1.tapes.output
        (List.ofFn cfg1.catTape);
      (after.1, listToTape catLen after.2)) = _
    dsimp only
    rw [hsr1, hR1]
    exact Prod.ext rfl hr1_cat
  have hsr3 : M.toStrong.stageRun A x catLen stTime τ₀ 3 le_rfl =
      let r0 := R0.toStrong.exec A x [] (List.ofFn τ₀)
      let cfg1 := (M.stage ⟨1, by decide⟩).run (encPair encBits encBits (x, r0.1))
        (listToTape catLen r0.2) (t1Fn τ₀)
      let r1 := R1.toStrong.exec A x cfg1.tapes.output (List.ofFn cfg1.catTape)
      let cfg2 := (M.stage ⟨2, by decide⟩).run (encPair encBits encBits (x, r1.1)) τ₀ (t2Fn τ₀)
      (cfg2.tapes.output, cfg2.catTape) := by
    change (let prev := M.toStrong.stageRun A x catLen stTime τ₀ 2 (by decide);
      let cfg2 := (M.stage ⟨2, by decide⟩).run (encPair encBits encBits (x, prev.1)) prev.2
        (t2Fn τ₀);
      (cfg2.tapes.output, cfg2.catTape)) = _
    dsimp only
    rw [hsr2]
  refine ⟨fun j => ?_, by rw [hsr3]; exact h2_cat, by rw [hsr3]; exact h2_out⟩
  match j with
  | ⟨0, _⟩ =>
    change let prev := M.toStrong.stageRun A x catLen stTime τ₀ 0 (by decide); _
    rw [hsr0]
    dsimp only [stTime]; simp only [CatalyticNonAdaptiveMachine.toStrong_stage,
      CatalyticNonAdaptiveMachine.toStrong_round]
    simp only [↓reduceIte]
    refine ⟨by simp, h0.1, h0.2.2.2, fun _ => ?_⟩
    rw [h0.2.1, h0.2.2.1, hR0]
    exact ⟨by simp, hr0_bd⟩
  | ⟨1, _⟩ =>
    change let prev := M.toStrong.stageRun A x catLen stTime τ₀ 1 (by decide); _
    rw [hsr1]
    dsimp only [stTime]; simp only [CatalyticNonAdaptiveMachine.toStrong_stage,
      CatalyticNonAdaptiveMachine.toStrong_round]
    refine ⟨hr0_u, h1_halt, h1_ws, fun _ => ⟨h1_out_le, ?_⟩⟩
    rw [hR1]
    exact hr1_bd
  | ⟨2, _⟩ =>
    change let prev := M.toStrong.stageRun A x catLen stTime τ₀ 2 (by decide); _
    rw [hsr2]
    dsimp only [stTime]; simp only [CatalyticNonAdaptiveMachine.toStrong_stage,
      CatalyticNonAdaptiveMachine.toStrong_round]
    exact ⟨hr1_u, h2_halt, h2_ws, fun hl => absurd hl (Nat.lt_irrefl 2)⟩

private theorem exists_pow_two_log2_gt_poly (p : Polynomial ℕ) :
    ∃ c : ℕ, ∀ n, p.eval n < 2 ^ (c * (Nat.log2 n + 1) + 1) := by
  let B : ℕ := (Finset.range (p.natDegree + 1)).sum fun i => p.coeff i
  let d : ℕ := p.natDegree
  refine ⟨Nat.log2 B + 1 + d, fun n => ?_⟩
  have heval : p.eval n ≤ B * (n + 1) ^ d := by
    rw [Polynomial.eval_eq_sum_range]
    calc (Finset.range (p.natDegree + 1)).sum (fun i => p.coeff i * n ^ i)
        ≤ (Finset.range (p.natDegree + 1)).sum (fun i => p.coeff i * (n + 1) ^ d) :=
          Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _
            ((Nat.pow_le_pow_left (Nat.le_succ n) i).trans
              (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_of_lt_succ (Finset.mem_range.mp hi))))
      _ = B * (n + 1) ^ d := by rw [← Finset.sum_mul]
  have hn_le : n + 1 ≤ 2 ^ (Nat.log2 n + 1) := by
    rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self one_lt_two n
  have hB_lt : B < 2 ^ (Nat.log2 B + 1) := by
    rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self one_lt_two B
  have hpow : (n + 1) ^ d ≤ 2 ^ (d * (Nat.log2 n + 1)) := by
    calc (n + 1) ^ d ≤ (2 ^ (Nat.log2 n + 1)) ^ d := Nat.pow_le_pow_left hn_le d
      _ = 2 ^ ((Nat.log2 n + 1) * d) := (pow_mul 2 _ d).symm
      _ = 2 ^ (d * (Nat.log2 n + 1)) := by rw [Nat.mul_comm]
  have hmul : B * (n + 1) ^ d < 2 ^ (Nat.log2 B + 1) * 2 ^ (d * (Nat.log2 n + 1)) :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hB_lt (by positivity))
      (Nat.mul_le_mul_left _ hpow)
  rw [← pow_add] at hmul
  have hexp : Nat.log2 B + 1 + d * (Nat.log2 n + 1) ≤
      (Nat.log2 B + 1 + d) * (Nat.log2 n + 1) + 1 := by
    rw [Nat.add_mul]
    have : Nat.log2 B + 1 ≤ (Nat.log2 B + 1) * (Nat.log2 n + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  exact lt_of_le_of_lt heval (lt_of_lt_of_le hmul (Nat.pow_le_pow_right two_pos hexp))

private theorem drCase4_tauOut_eq {base e n N catLen freeLen : ℕ} {τ₀ τOut1 : Fin catLen → Bool}
    {bms : ℕ → DrBlockMode} {τMidL : List Bool}
    (hcp_len : (drCompPref base e n (List.ofFn τ₀) bms N).length = freeLen)
    (hfree_le : freeLen ≤ catLen)
    (hτMid_len : τMidL.length = catLen)
    (hτMid_eq : τMidL = drCompPref base e n (List.ofFn τ₀) bms N ++ List.replicate N false)
    (hpref1 : ∀ i : Fin catLen, i.val < freeLen → τOut1 i = listToTape catLen τMidL i) :
    List.ofFn τOut1 =
      drCompPref base e n (List.ofFn τ₀) bms N ++ (List.ofFn τOut1).drop freeLen := by
  conv_lhs => rw [← List.take_append_drop freeLen (List.ofFn τOut1)]
  congr 1
  refine List.ext_getElem (by rw [List.length_take, List.length_ofFn, hcp_len]; omega)
    fun idx h1 h2 => ?_
  have hidx_f : idx < freeLen := by omega
  have hidx_c : idx < catLen := by omega
  rw [List.getElem_take, List.getElem_ofFn, hpref1 ⟨idx, hidx_c⟩ hidx_f]
  have heq2 : (listToTape catLen τMidL) ⟨idx, hidx_c⟩ =
      (List.ofFn (listToTape catLen τMidL))[idx]'(by simp [hidx_c]) := by simp
  rw [heq2]
  simp_rw [ofFn_listToTape hτMid_len, hτMid_eq]
  exact List.getElem_append_left h2

private theorem drCase3_mid_len {base e n N kComp catLen : ℕ} {τ₀ : Fin catLen → Bool}
    {bms : ℕ → DrBlockMode}
    (hcat_τ : base + N * drL e n = catLen) (hkC : kComp < N)
    (hbms : ∀ i < kComp, IsDrCompressed e n (drBlkT base e n (List.ofFn τ₀) i)
      (drBlkW base e n (List.ofFn τ₀) i) (bms i)) :
    (drCompPref base e n (List.ofFn τ₀) bms kComp ++
      drRawSuf base N (drL e n) (List.ofFn τ₀) kComp ++
      List.replicate kComp false).length = catLen := by
  have hτL : (List.ofFn τ₀).length = catLen := List.length_ofFn
  have hp := length_drCompPref (base := base) (e := e) (n := n) (τ₀ := List.ofFn τ₀) kComp (by
    have : kComp * drL e n ≤ N * drL e n := Nat.mul_le_mul_right _ hkC.le; omega) hbms
  have hr := length_drRawSuf (base := base) (N := N) (L := drL e n) (τ₀ := List.ofFn τ₀)
    (k := kComp) (by omega) hkC.le
  simp only [List.length_append, List.length_replicate, hp, hr]
  have h1 : kComp * drL' e n + kComp = kComp * drL e n := by
    calc kComp * drL' e n + kComp = kComp * (drL' e n + 1) := by ring
      _ = kComp * drL e n := by rw [drL'_add_one]
  have h2 : kComp * drL e n + (N - kComp) * drL e n = N * drL e n := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hkC.le]
  omega

/-- **Master Two-Round Catalytic Derandomization Theorem (`oracle.tex:293-312`)**:
Any `L ∈ PSPACE enc` equipped with a `DerandOracleSpec` `S` whose `VYes`/`VNo` predicates are sound
for `L` and whose STV/NW seed-decider agrees with `L` on every non-nice input whenever a truth table
`T` has no canonical circuit of size `≤ drSSTV S.e |enc a|` lies in
`CLNonAdaptiveRounds 2 (derandOracle S) enc` (and hence in `CLNonAdaptiveRoundsNP 2 enc`). -/
theorem derand_twoRound_core {α : Type} {enc : α ↪ List Bool} {L : Set α}
    (hPSPACE : L ∈ PSPACE enc) (S : DerandOracleSpec)
    (hYes : ∀ a, (∃ w : List Bool, w.length = S.pNice.eval (enc a).length ∧
        S.VYes (enc a, w) = true) → a ∈ L)
    (hNo : ∀ a, (∃ w : List Bool, w.length = S.pNice.eval (enc a).length ∧
        S.VNo (enc a, w) = true) → a ∉ L)
    (hHard : ∀ a (T : List Bool),
      (¬ ∃ w : List Bool, w.length = S.pNice.eval (enc a).length ∧ S.VYes (enc a, w) = true) →
      (¬ ∃ w : List Bool, w.length = S.pNice.eval (enc a).length ∧ S.VNo (enc a, w) = true) →
      (∀ C : List Bool, C.length = drM S.e (enc a).length →
        derandCanonCert S.e (enc a).length T C = false) →
      ((∃ y : List Bool, y.length = S.q.eval (enc a).length ∧
        seedDecider (fun (u : (List Bool × List Bool) × List Bool) => S.W (u.1.1, u.1.2 ++ u.2))
          (fun _ => nwGenSTV 81 (drB S.e (enc a).length) T (drSeed S.e (enc a).length)
            (drTau S.e (enc a).length - 1) (S.p.eval (enc a).length))
          (fun _ => drSeed S.e (enc a).length) (enc a, y) = true) ↔ a ∈ L)) :
    L ∈ CLNonAdaptiveRounds 2 (derandOracle S) enc := by
  classical
  -- Unpack the `PSPACE` decider `tm` for `L`.
  obtain ⟨f, ⟨tTM, sTM, hsTM, ⟨kS, QS, hFinS, tm, htm⟩, _⟩, hLf⟩ := hPSPACE
  obtain ⟨CS, dS, hCS⟩ := polynomiallyBounded_iff_le.mp hsTM
  let pS : Polynomial ℕ := Polynomial.C CS * (Polynomial.X + Polynomial.C 1) ^ dS
  have hpS_le : ∀ n, sTM n ≤ pS.eval n := fun n => by simpa [pS] using hCS n
  -- Choose `pN` (bits freed by compressing `N` blocks), `pFree`, `pCat = pFree + pN`, and `cW`.
  let pN : Polynomial ℕ :=
    Polynomial.C 1 + Polynomial.C (2 * kS) * (Polynomial.C 2 * pS + Polynomial.C 1)
  obtain ⟨pL, hpL⟩ := exists_drPMaxL S.e
  let pFree : Polynomial ℕ := pN * pL
  let pCat : Polynomial ℕ := pFree + pN
  obtain ⟨pB, hpB⟩ := exists_drBoundPoly S.e pN
  obtain ⟨cW0, hcW0⟩ := exists_pow_two_log2_gt_poly pB
  let cW : ℕ := max 1 cW0
  have hcW_pos : 1 ≤ cW := le_max_left 1 cW0
  have hcW_gt : ∀ n, pB.eval n < 2 ^ drWBits cW n := fun n => by
    have h1 := hcW0 n
    have h2 : cW0 * (Nat.log2 n + 1) + 1 ≤ drWBits cW n := by
      rw [drWBits_eq]
      have hsz : Nat.log2 n + 1 ≤ (n + 1).size := by
        rw [Nat.log2_eq_log_two]
        by_cases h0 : n = 0
        · simp [h0]
        · have hlt_sz : n + 1 < 2 ^ (n + 1).size := Nat.lt_size_self (n + 1)
          have hlog : Nat.log 2 n < (n + 1).size := by
            by_contra hge
            have hpow := Nat.pow_le_pow_right two_pos (show (n + 1).size ≤ Nat.log 2 n by omega)
            have := Nat.pow_log_le_self 2 h0
            omega
          omega
      have hcW_ge : cW0 ≤ cW := le_max_right 1 cW0
      nlinarith
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right two_pos h2)
  -- Build Stage 1 (`pspaceInFreeSlice_stageTM`) and Stage 2 (`derandStage2Out`).
  obtain ⟨k1, S1, hFin1, M1, cS1, hM1_byp, hM1_comp⟩ := pspaceInFreeSlice_stageTM tm pFree pS
  obtain ⟨k2, S2, hFin2, M2, cS2, hM2⟩ := liftLogSpaceStage (derandStage2Out_inLogSpace cW)
  let kMax : ℕ := max 0 (max k1 k2)
  let M : CatalyticNonAdaptiveMachine 2 kMax (Unit ⊕ S1 ⊕ S2) :=
    { stage := stageFrom3 idStageTM M1 M2
      round := fun r =>
        if r.val = 0 then derandRound0 S.e pN pCat cW else derandRound1 S.e pN pCat cW }
  -- Workspace and handoff-state bounds.
  let cu₁ : ℕ := 16 * cW
  let cu₂ : ℕ := 32 * cW + 2
  let C_inp : ℕ := 2 + 2 * cu₁ + 2 * cu₂ + 4
  let cSMax : ℕ := max cS1 cS2
  let cs₁ : ℕ := cSMax
  let cs₂ : ℕ := cSMax * (Nat.log2 C_inp + 3) + kMax + 2
  refine ⟨f, ⟨pCat, kMax, Unit ⊕ S1 ⊕ S2, inferInstance, M, cs₁, cs₂, cu₁, cu₂, 1, 0,
    fun a => ?_⟩, hLf⟩
  set x := enc a
  set n := x.length
  set catLen := 1 * pCat.eval n + 0
  have hcatLen_eq : catLen = pCat.eval n := by simp [catLen]
  set N := pN.eval n
  have hN_pos : 1 ≤ N := by dsimp only [N, pN]; simp
  have hN_free : pFree.eval n + 2 * kS * (2 * pS.eval n + 1) ≤ catLen := by
    rw [hcatLen_eq]; dsimp only [pCat, pN]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; omega
  have hL_le : N * drL S.e n ≤ pFree.eval n := by
    dsimp only [pFree, N]; rw [Polynomial.eval_mul]
    exact Nat.mul_le_mul_left N (hpL n)
  have hbase_eq := drBaseOff_eqs S.e pN pFree n hL_le
  have hB_all : 2 + N * drStride0 S.e n + 1 + N * drStride1 S.e n +
      drWMax S.e n + N + drL S.e n + drM S.e n + 16 < 2 ^ drWBits cW n :=
    lt_of_le_of_lt (hpB n) (hcW_gt n)
  have hidxB0 : 2 + N * drStride0 S.e n < 2 ^ drWBits cW n := by omega
  have hidxB1 : 1 + N * drStride1 S.e n < 2 ^ drWBits cW n := by omega
  have hregB : drWMax S.e n + drM S.e n + N + 16 < 2 ^ drWBits cW n := by omega
  have huB_size : 16 * cW * (Nat.size n + 1) + 1 ≤ cu₁ * Nat.log2 n + cu₂ := by
    have hsz : Nat.size n ≤ Nat.log2 n + 1 := by
      rw [Nat.log2_eq_log_two]
      exact Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by norm_num) n)
    dsimp only [cu₁, cu₂]; nlinarith
  have hws_from_u : ∀ u : List Bool, u.length ≤ cu₁ * Nat.log2 n + cu₂ →
      cSMax * (Nat.log2 (encPair encBits encBits (x, u)).length + 1) + kMax ≤
        cs₁ * Nat.log2 n + cs₂ := by
    intro u hu
    have hlog_le : Nat.log2 n ≤ n := Nat.log2_le_self n
    have hlen : (encPair encBits encBits (x, u)).length ≤ C_inp * (n + 1) := by
      rw [length_encPair, encBits_apply, encBits_apply]
      dsimp only [C_inp]; nlinarith
    have hlg : Nat.log2 (encPair encBits encBits (x, u)).length ≤
        Nat.log2 C_inp + Nat.log2 n + 2 := by
      have hm := log2_mono_nat hlen
      simp only [Nat.log2_eq_log_two] at hm ⊢
      have hmul : Nat.log 2 (C_inp * (n + 1)) ≤ Nat.log 2 C_inp + Nat.log 2 (n + 1) + 1 := by
        have h1 : C_inp * (n + 1) < 2 ^ (Nat.log 2 C_inp + 1) * 2 ^ (Nat.log 2 (n + 1) + 1) :=
          Nat.mul_lt_mul'' (Nat.lt_pow_succ_log_self one_lt_two C_inp)
            (Nat.lt_pow_succ_log_self one_lt_two (n + 1))
        rw [← pow_add] at h1
        have hlt := (Nat.log_lt_iff_lt_pow one_lt_two (by positivity)).mpr h1
        omega
      have hsucc : Nat.log 2 (n + 1) ≤ Nat.log 2 n + 1 := by
        by_cases h0 : n = 0
        · simp [h0]
        · have h1 : n + 1 < 2 ^ (Nat.log 2 n + 2) := by
            have := Nat.lt_pow_succ_log_self one_lt_two n
            rw [pow_succ]; omega
          have hlt := (Nat.log_lt_iff_lt_pow one_lt_two (by omega)).mpr h1
          omega
      omega
    dsimp only [cs₁, cs₂]; nlinarith
  have hst0_spec : ∀ τ : Fin catLen → Bool,
      ((M.stage ⟨0, by decide⟩).run (encPair encBits encBits (x, [])) τ 1).tapes.state = none ∧
      ((M.stage ⟨0, by decide⟩).run (encPair encBits encBits (x, [])) τ 1).tapes.output = [] ∧
      ((M.stage ⟨0, by decide⟩).run (encPair encBits encBits (x, [])) τ 1).catTape = τ ∧
      (M.stage ⟨0, by decide⟩).workSpace
        ((M.stage ⟨0, by decide⟩).initCfg (encPair encBits encBits (x, [])) τ) 1 ≤
          cs₁ * Nat.log2 n + cs₂ := by
    intro τ
    have hs := stageFrom3_0_spec idStageTM M1 M2 (encPair encBits encBits (x, [])) τ 1
    obtain ⟨hh, ho, hc, hws⟩ := idStageTM_run (encPair encBits encBits (x, [])) τ
    exact ⟨hs.1.mpr hh, hs.2.1.trans ho, hs.2.2.1.trans hc,
      hs.2.2.2.trans (by dsimp only [cs₂, kMax]; omega)⟩
  refine twoRound_validOn M (derandOracle S) x (· = encBool (f a))
    (derandRound0 S.e pN pCat cW) (derandRound1 S.e pN pCat cW) rfl rfl hst0_spec (fun τ₀ => ?_)
  have hcat_τ : drBaseOff S.e pN pCat n + N * drL S.e n = (List.ofFn τ₀).length := by
    rw [List.length_ofFn, hcatLen_eq]; exact hbase_eq.1
  obtain ⟨hr0_bd, hr0_cases⟩ := derandRound0_trace S pN pCat cW x (List.ofFn τ₀)
    hN_pos hcat_τ hidxB0 hregB
  obtain ⟨hr1_m3, hr1_m1, hr1_m0⟩ := derandRound1_trace S pN pCat cW x (List.ofFn τ₀)
    hcW_pos hcat_τ hidxB1 hregB
  have h1B : 1 < 2 ^ drWBits cW n := by omega
  -- Helper to discharge Stage 2 cleanly once Round 1 finishes at `(drPack8 w md kC ans ..., τ₀)`.
  have hstage2_done : ∀ {md kC : ℕ} (b : Bool),
      let uF := drPack8 (drWBits cW n) md kC (if b then 1 else 0) 0 0 0 0 0
      b = f a →
      uF.length ≤ cu₁ * Nat.log2 n + cu₂ ∧
      ∃ t2 : ℕ,
        let cfg2 := (M.stage ⟨2, by decide⟩).run (encPair encBits encBits (x, uF)) τ₀ t2
        cfg2.tapes.state = none ∧
        (M.stage ⟨2, by decide⟩).workSpace
          ((M.stage ⟨2, by decide⟩).initCfg (encPair encBits encBits (x, uF)) τ₀) t2 ≤
            cs₁ * Nat.log2 n + cs₂ ∧
        cfg2.catTape = τ₀ ∧
        cfg2.tapes.output = encBool (f a) := by
    intro md kC b uF hbf
    have huF_len : uF.length ≤ 16 * cW * (Nat.size n + 1) := drPack8_len_le ..
    have huF_bd : uF.length ≤ cu₁ * Nat.log2 n + cu₂ := (huF_len.trans (Nat.le_succ _)).trans
      huB_size
    obtain ⟨t2, ht2⟩ := hM2 x uF catLen
    obtain ⟨hh2, ho2, hc2, hws2⟩ := ht2 τ₀
    have hsp2 := stageFrom3_2_spec idStageTM M1 M2 (encPair encBits encBits (x, uF)) τ₀ t2
    refine ⟨huF_bd, t2, hsp2.1.mpr hh2, ?_, hsp2.2.2.1.trans hc2, ?_⟩
    · have hc2_le : cS2 ≤ cSMax := le_max_right cS1 cS2
      have hws' : M2.workSpace (M2.initCfg (encPair encBits encBits (x, uF)) τ₀) t2 ≤
          cSMax * (Nat.log2 (encPair encBits encBits (x, uF)).length + 1) :=
        hws2.trans (Nat.mul_le_mul_right _ hc2_le)
      exact hsp2.2.2.2.trans ((Nat.add_le_add_right hws' kMax).trans (hws_from_u uF huF_bd))
    · rw [hsp2.2.1, ho2]
      rw [derandStage2Out_eq]; dsimp only
      rw [List.take_of_length_le huF_len]
      have hbitB : (if b then 1 else 0) < 2 ^ drWBits cW n := by split_ifs <;> omega
      rw [drGetReg_pack8_2 hbitB, hbf]
      cases f a <;> rfl
  -- Dispatch the four cases from `derandRound0_trace`.
  refine ⟨fun i hi => (hr0_bd i hi).trans huB_size, ?_⟩
  rcases hr0_cases with ⟨hYesA, hr0_eq⟩ | ⟨_, hNoA, hr0_eq⟩ |
      ⟨hNotY, hNotN, ⟨kComp, bms, hkC, hbms, hhard, hr0_eq⟩ | ⟨bms, hbms, hr0_eq⟩⟩
  · -- Case 1: Nice-Yes (`a ∈ L`, `f a = true`).
    have hfa : true = f a := ((hLf a).mp (hYes a hYesA)).symm
    set uP := drPack8 (drWBits cW n) 3 0 1 0 0 0 0 0
    have hr0_1 := congrArg Prod.fst hr0_eq
    have hr0_2 : listToTape catLen ((derandRound0 S.e pN pCat cW).toStrong.exec (derandOracle S) x
        [] (List.ofFn τ₀)).2 = τ₀ := by
      rw [congrArg Prod.snd hr0_eq]; exact listToTape_ofFn τ₀
    have huR0_bd : (false :: uP).length ≤ cu₁ * Nat.log2 n + cu₂ :=
      (drPack8_cons_len_le ..).trans huB_size
    have huP_bd : uP.length ≤ cu₁ * Nat.log2 n + cu₂ :=
      ((drPack8_len_le ..).trans (Nat.le_succ _)).trans huB_size
    obtain ⟨t1, hh1, ho1, hc1, hws1⟩ := hM1_byp x uP catLen τ₀
    have hsp1 := stageFrom3_1_spec idStageTM M1 M2 (encPair encBits encBits (x, false :: uP)) τ₀ t1
    obtain ⟨hr1_bd, hr1_eq⟩ := hr1_m3 1 le_rfl
    obtain ⟨huF_bd, t2, h2_all⟩ := hstage2_done (md := 3) (kC := 0) true hfa
    refine ⟨by rw [hr0_1]; exact huR0_bd, t1, ?_⟩
    rw [hr0_1, hr0_2]
    refine ⟨hsp1.1.mpr hh1, ?_, by rw [hsp1.2.1, ho1]; exact huP_bd, ?_, ?_, ?_, t2, ?_⟩
    · exact hsp1.2.2.2.trans ((Nat.add_le_add_right
        (hws1.trans (Nat.mul_le_mul_right _ (le_max_left cS1 cS2))) kMax).trans
        (hws_from_u _ huR0_bd))
    · rw [hsp1.2.1, ho1, hsp1.2.2.1, hc1]
      exact fun i hi => ((hr1_bd i hi).trans (Nat.le_succ _)).trans huB_size
    · rw [hsp1.2.1, ho1, hsp1.2.2.1, hc1, hr1_eq]; exact huF_bd
    · rw [hsp1.2.1, ho1, hsp1.2.2.1, hc1, hr1_eq]; exact listToTape_ofFn τ₀
    · rw [hsp1.2.1, ho1, hsp1.2.2.1, hc1, hr1_eq]; exact h2_all
  · -- Case 2: Nice-No (`a ∉ L`, `f a = false`).
    have hfa : false = f a := (Bool.eq_false_iff.mpr fun ht => hNo a hNoA ((hLf a).mpr ht)).symm
    set uP := drPack8 (drWBits cW n) 3 0 0 0 0 0 0 0
    have hr0_1 := congrArg Prod.fst hr0_eq
    have hr0_2 : listToTape catLen ((derandRound0 S.e pN pCat cW).toStrong.exec (derandOracle S) x
        [] (List.ofFn τ₀)).2 = τ₀ := by
      rw [congrArg Prod.snd hr0_eq]; exact listToTape_ofFn τ₀
    have huR0_bd : (false :: uP).length ≤ cu₁ * Nat.log2 n + cu₂ :=
      (drPack8_cons_len_le ..).trans huB_size
    have huP_bd : uP.length ≤ cu₁ * Nat.log2 n + cu₂ :=
      ((drPack8_len_le ..).trans (Nat.le_succ _)).trans huB_size
    obtain ⟨t1, hh1, ho1, hc1, hws1⟩ := hM1_byp x uP catLen τ₀
    have hsp1 := stageFrom3_1_spec idStageTM M1 M2 (encPair encBits encBits (x, false :: uP)) τ₀ t1
    obtain ⟨hr1_bd, hr1_eq⟩ := hr1_m3 0 (Nat.zero_le 1)
    obtain ⟨huF_bd, t2, h2_all⟩ := hstage2_done (md := 3) (kC := 0) false hfa
    refine ⟨by rw [hr0_1]; exact huR0_bd, t1, ?_⟩
    rw [hr0_1, hr0_2]
    refine ⟨hsp1.1.mpr hh1, ?_, by rw [hsp1.2.1, ho1]; exact huP_bd, ?_, ?_, ?_, t2, ?_⟩
    · exact hsp1.2.2.2.trans ((Nat.add_le_add_right
        (hws1.trans (Nat.mul_le_mul_right _ (le_max_left cS1 cS2))) kMax).trans
        (hws_from_u _ huR0_bd))
    · rw [hsp1.2.1, ho1, hsp1.2.2.1, hc1]
      exact fun i hi => ((hr1_bd i hi).trans (Nat.le_succ _)).trans huB_size
    · rw [hsp1.2.1, ho1, hsp1.2.2.1, hc1, hr1_eq]; exact huF_bd
    · rw [hsp1.2.1, ho1, hsp1.2.2.1, hc1, hr1_eq]; exact listToTape_ofFn τ₀
    · rw [hsp1.2.1, ho1, hsp1.2.2.1, hc1, hr1_eq]; exact h2_all
  · -- Case 3: Hard truth table `T_{kComp}` found during Round 0.
    set uP := drPack8 (drWBits cW n) 1 kComp 0 0 0 0 0 0
    have hr0_1 := congrArg Prod.fst hr0_eq
    have hr0_2 := congrArg Prod.snd hr0_eq
    set τMidL := drCompPref (drBaseOff S.e pN pCat n) S.e n (List.ofFn τ₀) bms kComp ++
      drRawSuf (drBaseOff S.e pN pCat n) (pN.eval n) (drL S.e n) (List.ofFn τ₀) kComp ++
      List.replicate kComp false
    have hτMid_len : τMidL.length = catLen :=
      drCase3_mid_len (by rw [List.length_ofFn] at hcat_τ; exact hcat_τ) hkC hbms
    have huR0_bd : (false :: uP).length ≤ cu₁ * Nat.log2 n + cu₂ :=
      (drPack8_cons_len_le ..).trans huB_size
    have huP_bd : uP.length ≤ cu₁ * Nat.log2 n + cu₂ :=
      ((drPack8_len_le ..).trans (Nat.le_succ _)).trans huB_size
    obtain ⟨t1, hh1, ho1, hc1, hws1⟩ := hM1_byp x uP catLen (listToTape catLen τMidL)
    have hsp1 := stageFrom3_1_spec idStageTM M1 M2 (encPair encBits encBits (x, false :: uP))
      (listToTape catLen τMidL) t1
    obtain ⟨hr1_bd, hr1_eq⟩ := hr1_m1 kComp bms hkC hbms
    set hardAns : Bool := decide (∃ y : List Bool, y.length = S.q.eval n ∧
      seedDecider (fun (u : (List Bool × List Bool) × List Bool) => S.W (u.1.1, u.1.2 ++ u.2))
        (fun _ => nwGenSTV 81 (drB S.e n) (drBlkT (drBaseOff S.e pN pCat n) S.e n (List.ofFn τ₀)
          kComp) (drSeed S.e n) (drTau S.e n - 1) (S.p.eval n))
        (fun _ => drSeed S.e n) (x, y) = true)
    have hhard_eq : hardAns = f a := by
      rw [Bool.eq_iff_iff, ← hLf a]
      dsimp only [hardAns]
      rw [decide_eq_true_eq]
      exact hHard a _ hNotY hNotN hhard
    obtain ⟨huF_bd, t2, h2_all⟩ := hstage2_done (md := 1) (kC := kComp) hardAns hhard_eq
    refine ⟨by rw [hr0_1]; exact huR0_bd, t1, ?_⟩
    rw [hr0_1, hr0_2]
    refine ⟨hsp1.1.mpr hh1, ?_, by rw [hsp1.2.1, ho1]; exact huP_bd, ?_, ?_, ?_, t2, ?_⟩
    · exact hsp1.2.2.2.trans ((Nat.add_le_add_right
        (hws1.trans (Nat.mul_le_mul_right _ (le_max_left cS1 cS2))) kMax).trans
        (hws_from_u _ huR0_bd))
    · rw [hsp1.2.1, ho1, hsp1.2.2.1, hc1, ofFn_listToTape hτMid_len]
      exact fun i hi => ((hr1_bd i hi).trans (Nat.le_succ _)).trans huB_size
    · rw [hsp1.2.1, ho1, hsp1.2.2.1, hc1, ofFn_listToTape hτMid_len, hr1_eq]; exact huF_bd
    · rw [hsp1.2.1, ho1, hsp1.2.2.1, hc1, ofFn_listToTape hτMid_len, hr1_eq]
      exact listToTape_ofFn τ₀
    · rw [hsp1.2.1, ho1, hsp1.2.2.1, hc1, ofFn_listToTape hτMid_len, hr1_eq]; exact h2_all
  · -- Case 4: All `N` blocks compressed; Stage 1 runs `PSPACE` decider `tm` in freed `N` bits.
    have hr0_1 := congrArg Prod.fst hr0_eq
    have hr0_2 := congrArg Prod.snd hr0_eq
    set τMidL := drCompPref (drBaseOff S.e pN pCat n) S.e n (List.ofFn τ₀) bms (pN.eval n) ++
      List.replicate (pN.eval n) false
    have hcp_len : (drCompPref (drBaseOff S.e pN pCat n) S.e n (List.ofFn τ₀) bms
        (pN.eval n)).length = pFree.eval n := by
      rw [length_drCompPref (base := drBaseOff S.e pN pCat n) (e := S.e) (n := n)
        (τ₀ := List.ofFn τ₀) (pN.eval n) (by dsimp only [N] at hcat_τ; omega) hbms]
      exact hbase_eq.2
    have hτMid_len : τMidL.length = catLen := by
      dsimp only [τMidL]
      rw [List.length_append, List.length_replicate, hcp_len, hcatLen_eq]
      simp [pCat]
    have huR0_bd : ([true] : List Bool).length ≤ cu₁ * Nat.log2 n + cu₂ := by
      simp only [List.length_singleton]; dsimp only [cu₂]; omega
    have htm_a : tm.ComputesInTimeAndSpace x (encBool (f a)) (tTM a) (pS.eval n) :=
      ⟨(htm a).1, (htm a).2.1,
        MultiTapeTM.runsInSpace_iff.mpr fun t =>
          (MultiTapeTM.space_le_of_runsInSpace (htm a).2.2 t).trans (hpS_le n)⟩
    obtain ⟨t1, hh1, ho1, hpref1, hws1⟩ := hM1_comp x [] (encBool (f a)) (tTM a) catLen
      (listToTape catLen τMidL) htm_a hN_free
    have hsp1 := stageFrom3_1_spec idStageTM M1 M2 (encPair encBits encBits (x, [true]))
      (listToTape catLen τMidL) t1
    set τOut1 := ((M.stage ⟨1, by decide⟩).run (encPair encBits encBits (x, [true]))
      (listToTape catLen τMidL) t1).catTape
    set trail' := (List.ofFn τOut1).drop (pFree.eval n)
    have htr'_len : trail'.length = pN.eval n := by
      simp only [trail', List.length_drop, List.length_ofFn, hcatLen_eq, pCat, Polynomial.eval_add]
      omega
    have hτOut1_eq : List.ofFn τOut1 =
        drCompPref (drBaseOff S.e pN pCat n) S.e n (List.ofFn τ₀) bms (pN.eval n) ++ trail' :=
      drCase4_tauOut_eq hcp_len (by omega) hτMid_len rfl fun i hi =>
        (congrFun hsp1.2.2.1 i).trans (hpref1 i hi)
    obtain ⟨hr1_bd, hr1_eq⟩ := hr1_m0 (f a) bms trail' htr'_len hbms
    obtain ⟨huF_bd, t2, h2_all⟩ := hstage2_done (md := 0) (kC := pN.eval n) (f a) rfl
    refine ⟨by rw [hr0_1]; exact huR0_bd, t1, ?_⟩
    rw [hr0_1, hr0_2]
    have hfa_len : (encBool (f a)).length ≤ cu₁ * Nat.log2 n + cu₂ := by
      rw [encBool_apply]; simp only [List.length_singleton]; dsimp only [cu₂]; omega
    have hcfg1_o : ((M.stage ⟨1, by decide⟩).run (encPair encBits encBits (x, [true]))
        (listToTape catLen τMidL) t1).tapes.output = [f a] := by
      rw [hsp1.2.1, ho1]; rfl
    refine ⟨hsp1.1.mpr hh1, ?_, by rw [hsp1.2.1, ho1]; exact hfa_len, ?_, ?_, ?_, t2, ?_⟩
    · exact hsp1.2.2.2.trans ((Nat.add_le_add_right
        (hws1.trans (Nat.mul_le_mul_right _ (le_max_left cS1 cS2))) kMax).trans
        (hws_from_u _ huR0_bd))
    · rw [hcfg1_o, hτOut1_eq]
      exact fun i hi => ((hr1_bd i hi).trans (Nat.le_succ _)).trans huB_size
    · rw [hcfg1_o, hτOut1_eq, hr1_eq]; exact huF_bd
    · rw [hcfg1_o, hτOut1_eq, hr1_eq]; exact listToTape_ofFn τ₀
    · rw [hcfg1_o, hτOut1_eq, hr1_eq]; exact h2_all

end TwoRoundCore

/-! ### 2. Hard Truth-Table STV+NW Derandomization Lemma -/

section HardTTDerand

private theorem isAverageCaseHard_cast {m₁ m₂ : ℕ} (h : m₁ = m₂)
    {f : BitString m₁ → Bool} {S : ℕ} (hf : IsAverageCaseHard f S) :
    IsAverageCaseHard (h ▸ f) S := by
  subst h; exact hf

private theorem eval_cast_ofFn {m₁ m₂ : ℕ} (h : m₁ = m₂)
    {g : List Bool → Bool} {f : BitString m₁ → Bool}
    (hg : ∀ u : BitString m₁, g (List.ofFn u) = f u) (u : BitString m₂) :
    g (List.ofFn u) = (h ▸ f) u := by
  subst h; exact hg u

/-- If no canonical De Morgan circuit of size `≤ drSSTV e n` computes truth table `T` on
`drNSTV e n` inputs, then `seedDecider` with `nwGenSTV 81 (drB e n) T` agrees with any bounded-error
test `W (x, y ++ ·)` whose circuit complexity is dominated by `2 ^ drTau e n`. -/
theorem hardTT_derand_seedDecider {e n m Tc : ℕ} {W : List Bool × List Bool → Bool}
    {x y T : List Bool} {ans : Bool}
    (hBτ : 8 * (m + Tc + 5) ≤ 2 ^ drTau e n)
    (hhard : ∀ C : List Bool, C.length = drM e n → derandCanonCert e n T C = false)
    (htest : complexity interpretation
      (single (fun r : BitString m => W (x, y ++ List.ofFn r))) ≤ Tc + 2)
    (htrue : ans = true →
      2 * 2 ^ m ≤ 3 * acceptCount (fun (u : (List Bool × List Bool) × List Bool) =>
        W (u.1.1, u.1.2 ++ u.2)) (x, y) m)
    (hfalse : ans = false →
      3 * acceptCount (fun (u : (List Bool × List Bool) × List Bool) =>
        W (u.1.1, u.1.2 ++ u.2)) (x, y) m ≤ 2 ^ m) :
    seedDecider (fun (u : (List Bool × List Bool) × List Bool) => W (u.1.1, u.1.2 ++ u.2))
      (fun _ => nwGenSTV 81 (drB e n) T (drSeed e n) (drTau e n - 1) m)
      (fun _ => drSeed e n) (x, y) = ans := by
  have hno_circ : ∀ c : Circuit signature (81 * (200 * drTau e n)) 1,
      c.size ≤ 2 ^ (40 * (200 * drTau e n)) →
      ∃ u : BitString (81 * (200 * drTau e n)),
        c.eval interpretation u 0 ≠ ttBoolFun (81 * (200 * drTau e n)) T u := by
    intro c hc
    by_contra hmatch
    push Not at hmatch
    obtain ⟨C, hCL, hCan⟩ := (exists_canonCert_iff_exists_circuit e n T).mpr ⟨c, hc, hmatch⟩
    exact Bool.noConfusion ((hhard C hCL).symm.trans hCan)
  have hτ3 : 3 ≤ drTau e n := by have := drTau_ge_ten e n; omega
  have havg0 := stv_isAverageCaseHard_of_no_small_circuit hτ3 hno_circ
  have hdim : 4 * (81 + 1) * (200 * drTau e n) = 16400 * (4 * drTau e n) := by ring
  have havg : IsAverageCaseHard
      (hdim ▸ encodedSlice (ttLang (81 * (200 * drTau e n)) T) 81
        (4 * (81 + 1) * (200 * drTau e n)))
      (2 ^ (4 * drTau e n)) :=
    isAverageCaseHard_cast hdim havg0
  have hgf : ∀ u : BitString (16400 * (4 * drTau e n)),
      stvEvalTT 81 (drB e n) T (List.ofFn u) =
        (hdim ▸ encodedSlice (ttLang (81 * (200 * drTau e n)) T) 81
          (4 * (81 + 1) * (200 * drTau e n))) u :=
    eval_cast_ofFn hdim (fun u => stvEvalTT_ofFn 81 (drB e n) T u)
  have hres := seedDecider_nwGen_eq_of_isAverageCaseHard (c := 16400) (τ := drTau e n)
    (V := fun (u : (List Bool × List Bool) × List Bool) => W (u.1.1, u.1.2 ++ u.2))
    (x := (x, y)) (m := m) (Tc := Tc) (ans := ans)
    (g := stvEvalTT 81 (drB e n) T)
    (f := hdim ▸ encodedSlice (ttLang (81 * (200 * drTau e n)) T) 81
      (4 * (81 + 1) * (200 * drTau e n)))
    (by omega) hτ3 hBτ havg hgf htest htrue hfalse
  have hnw : (fun _ : List Bool × List Bool =>
        nwGenSTV 81 (drB e n) T (drSeed e n) (drTau e n - 1) m) =
      (fun _ => listGenerator (stvEvalTT 81 (drB e n) T) (16400 * (4 * drTau e n))
        ((greedyMasks (drSeed e n) (16400 * (4 * drTau e n)) (drTau e n - 1)).take m)) := by
    funext _ z; rw [nwGenSTV_eq]; rw [← hdim]; rfl
  rw [hnw]
  simpa only [drSeed_eq, drSeedCoeff_eq] using hres

/-- Extract the scale exponent `e` and hard-truth-table circuit-complexity threshold bound for any
polynomial-time pair verifier `W` with witness length `q` and randomness length `p`. -/
theorem exists_derand_scale (q p : Polynomial ℕ) {W : List Bool × List Bool → Bool}
    (hW : ComputableInPolyTime W (encPair encBits encBits) encBool) :
    ∃ (e : ℕ) (Tc : ℕ → ℕ),
      (∀ n, 8 * (p.eval n + Tc n + 5) ≤ 2 ^ drTau e n) ∧
      (∀ (x y : List Bool), y.length = q.eval x.length →
        complexity interpretation
          (single (fun r : BitString (p.eval x.length) => W (x, y ++ List.ofFn r))) ≤
            Tc x.length + 2) := by
  let W_pair : (List Bool × List Bool) × List Bool → Bool := fun u => W (u.1.1, u.1.2 ++ u.2)
  have hW_pair : ComputableInPolyTime W_pair (encPair (encPair encBits encBits) encBits) encBool :=
    hW.comp (ComputableInPolyTime.prod (by fun_prop)
      (ComputableInPolyTime.bitsAppend (by fun_prop) (by fun_prop)))
  obtain ⟨L', hL', hWL'⟩ := PPoly.exists_of_polyTime hW_pair
  let Tc : ℕ → ℕ := fun n =>
    complexity interpretation (single (L'.slice (4 * n + 2 * q.eval n + 3 + p.eval n)))
  have hTcpoly : PolynomiallyBounded Tc :=
    (mem_PPoly.1 hL').comp (g := fun n => 4 * n + 2 * q.eval n + 3 + p.eval n) (by fun_prop)
  let B : ℕ → ℕ := fun n => p.eval n + Tc n + 5
  have hBpoly : PolynomiallyBounded B := by dsimp only [B]; fun_prop
  obtain ⟨CB, dB, hCB⟩ := polynomiallyBounded_iff_le.mp hBpoly
  let pB : Polynomial ℕ := Polynomial.C (8 * CB) * (Polynomial.X + Polynomial.C 1) ^ dB
  obtain ⟨e, he⟩ := exists_pow_two_log2_gt_poly pB
  refine ⟨e, Tc, fun n => ?_, fun x y hy => ?_⟩
  · have h8B : 8 * B n ≤ pB.eval n := by
      have h1 := hCB n
      simpa [pB, mul_assoc] using Nat.mul_le_mul_left 8 h1
    have hlt := lt_of_le_of_lt h8B (he n)
    have hexp : e * (Nat.log2 n + 1) + 1 ≤ drTau e n := by rw [drTau_eq]; omega
    exact le_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right two_pos hexp))
  · have hlen_f : (frame (encPair encBits encBits (x, y))).length =
        4 * x.length + 2 * q.eval x.length + 3 := by
      simp only [length_frame, length_encPair, encBits_apply, hy]; omega
    have hsub := complexity_le_of_append_take L' (frame (encPair encBits encBits (x, y)))
      le_rfl (f := fun r : BitString (p.eval x.length) => W (x, y ++ List.ofFn r)) fun r => by
        rw [List.take_of_length_le (by simp)]
        simpa [W_pair, encPair_apply, encBits_apply] using hWL' ((x, y), List.ofFn r)
    rwa [hlen_f] at hsub

end HardTTDerand

/-! ### 3. Headline Inclusions: `MA`, `BPP`, `coMA ⊆ CL^{NP}_{2-round}` (`oracle.tex:293-311`) -/

section MainDerandTheorems

/-- **Main Derandomization Theorem for `MA` (`oracle.tex:293-295`)**:
`MA ⊆ CL^{NP}_{2-round}` under standard Lean axioms. -/
theorem MA_subset_CLNonAdaptiveRoundsNP_two {α : Type} (enc : α ↪ List Bool) :
    MA enc ⊆ CLNonAdaptiveRoundsNP 2 enc := by
  intro L hL
  have hPSPACE : L ∈ PSPACE enc :=
    SigmaP_subset_PSPACE 2 (MA_subset_SigmaP_two hL)
  obtain ⟨q, p, V, hV, hMA⟩ := mem_MA.mp hL
  obtain ⟨W, hW, hWV⟩ := hV.exists_pair_bool_extension
  obtain ⟨e, Tc, hBτ, hTc⟩ := exists_derand_scale q p hW
  let S : DerandOracleSpec :=
    { e := e
      q := q
      p := p
      pNice := 0
      VYes := fun _ => false
      VNo := fun _ => false
      W := W
      hVYes := ComputableInPolyTime.const false
      hVNo := ComputableInPolyTime.const false
      hW := hW }
  refine mem_CLNonAdaptiveRoundsNP.mpr ⟨derandOracle S, derandOracle_mem_NP S, ?_⟩
  refine derand_twoRound_core hPSPACE S
    (fun _ ⟨_, _, h⟩ => Bool.noConfusion h) (fun _ ⟨_, _, h⟩ => Bool.noConfusion h)
    (fun a T _ _ hhard => ?_)
  have hderand : ∀ (y : List Bool) (hy : y.length = q.eval (enc a).length) (ans : Bool),
      BoundedErrorAt enc p (fun z => V (z.1, y ++ z.2)) a ans →
      seedDecider (fun (u : (List Bool × List Bool) × List Bool) => W (u.1.1, u.1.2 ++ u.2))
        (fun _ => nwGenSTV 81 (drB e (enc a).length) T (drSeed e (enc a).length)
          (drTau e (enc a).length - 1) (p.eval (enc a).length))
        (fun _ => drSeed e (enc a).length) (enc a, y) = ans := by
    intro y hy ans hans
    have hacc_eq : acceptCount (fun (u : (List Bool × List Bool) × List Bool) =>
        W (u.1.1, u.1.2 ++ u.2)) (enc a, y) (p.eval (enc a).length) =
        acceptCount (fun z => V (z.1, y ++ z.2)) a (p.eval (enc a).length) := by
      unfold acceptCount
      refine congrArg Finset.card (Finset.filter_congr fun r _ => ?_)
      simp [hWV]
    exact hardTT_derand_seedDecider (hBτ (enc a).length) hhard (hTc (enc a) y hy)
      (fun ht => by rw [hacc_eq]; exact boundedErrorAt_true_iff.1 (ht ▸ hans))
      (fun hf => by rw [hacc_eq]; exact boundedErrorAt_false_iff.1 (hf ▸ hans))
  constructor
  · rintro ⟨y, hy, hsd⟩
    by_contra haL
    have hfalse := (hMA a).2 haL (BitString.ofList (q.eval (enc a).length) y)
    rw [BitString.ofFn_ofList hy] at hfalse
    exact Bool.noConfusion ((hderand y hy false hfalse).symm.trans hsd)
  · intro haL
    obtain ⟨y, hy⟩ := (hMA a).1 haL
    exact ⟨List.ofFn y, List.length_ofFn,
      hderand (List.ofFn y) List.length_ofFn true hy⟩

/-- **Main Derandomization Theorem for `BPP` (`oracle.tex:297`)**:
`BPP ⊆ CL^{NP}_{2-round}` under standard Lean axioms. -/
theorem BPP_subset_CLNonAdaptiveRoundsNP_two {α : Type} (enc : α ↪ List Bool) :
    BPP enc ⊆ CLNonAdaptiveRoundsNP 2 enc :=
  BPP_subset_MA.trans (MA_subset_CLNonAdaptiveRoundsNP_two enc)

/-- **Main Derandomization Theorem for `coMA` (`oracle.tex:297, 311`)**:
`coMA ⊆ CL^{NP}_{2-round}` under standard Lean axioms. -/
theorem coMA_subset_CLNonAdaptiveRoundsNP_two {α : Type} (enc : α ↪ List Bool) :
    coMA enc ⊆ CLNonAdaptiveRoundsNP 2 enc := by
  intro L hL
  have hcompl : Lᶜ ∈ CLNonAdaptiveRoundsNP 2 enc := MA_subset_CLNonAdaptiveRoundsNP_two enc hL
  simpa [compl_compl] using compl_mem_CLNonAdaptiveRoundsNP hcompl

end MainDerandTheorems

end Papers.arxiv_2512_09374
