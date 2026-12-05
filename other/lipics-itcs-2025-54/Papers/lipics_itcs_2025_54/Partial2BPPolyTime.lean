module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludmila Glinskih and Artur Riazanov, "Partial
   Minimum Branching Program Size Problem Is ETH-Hard", lipics-itcs-2025-54, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2025.54. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2025_54.Partial2BPReduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-!
# Read-`2` Bound and Polynomial-Time Computability for `ilangoPartialBP` (Corollary 28)

This module proves:
* `isReadK_ilangoPartialBP`: `ilangoPartialBP G hn` is read-`2` (`PartialBP.IsReadK 2`).
* `computableInPolyTime_ilangoPartialInstance`: `ilangoPartialInstance` is polynomial-time
  computable from `encBipartitePermutationGraph` to `encPartialBPInstance`.
-/

namespace Papers.lipics_itcs_2025_54

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

public section

/-! ### Read-`2` Property (`IsReadK 2`) for `ilangoPartialBP` -/

private theorem hasRoute_cons_of_stepLt {ι : Type*} {n : ℕ} {P : PartialBP.Nodes ι n}
    {v : Fin n} {L : List ι} (hroute : PartialBP.Nodes.HasRoute P v L)
    {i : ι} {next : Bool → Fin v.1} (hstep : P.stepLt v = .branch i next) :
    ∃ (a : Bool) (r : List ι), L = i :: r ∧
      PartialBP.Nodes.HasRoute P ((next a).castLE (Nat.le_of_lt v.isLt)) r := by
  cases hroute with
  | sink _ _ hs => rw [hstep] at hs; cases hs
  | branch _ j next' a r hs hr =>
    rw [hstep] at hs; cases hs
    exact ⟨a, r, rfl, hr⟩

private theorem hasRoute_nil_of_stepLt {ι : Type*} {n : ℕ} {P : PartialBP.Nodes ι n}
    {v : Fin n} {L : List ι} (hroute : PartialBP.Nodes.HasRoute P v L)
    {out : Option Bool} (hstep : P.stepLt v = .sink out) : L = [] := by
  cases hroute with
  | sink _ _ _ => rfl
  | branch _ _ _ _ _ hs _ => rw [hstep] at hs; cases hs

private theorem route_count_phase2 (G : BipartitePermutationGraph) (hn : 1 ≤ G.1) :
    ∀ (r₂ s₂ : ℕ), r₂ < 6 * G.1 → s₂ < phase2Width G.1 →
      ∀ (hk : 3 + r₂ * phase2Width G.1 + s₂ < ilangoBPSize G.1) (L : List (Fin (6 * G.1))),
      PartialBP.Nodes.HasRoute (PartialBP.Nodes.ofFn (ilangoBPStepFn G hn))
        ⟨3 + r₂ * phase2Width G.1 + s₂, hk⟩ L →
      ∀ i : Fin (6 * G.1),
        L.count i ≤ if 6 * G.1 - 1 - r₂ ≤ i.1 then 1 else 0
  | 0, s₂, hr, hs, hk, L, hroute, i => by
    set W₂ := phase2Width G.1
    set k := 3 + 0 * W₂ + s₂
    have hk3 : ¬ (k < 3) := by omega
    have h0 : k ≠ 0 := by omega
    have h1 : k ≠ 1 := by omega
    have h2 : k ≠ 2 := by omega
    have hdiv : (k - 3) / W₂ = 0 := by dsimp [k]; simp [Nat.div_eq_of_lt hs]
    have hmod : (k - 3) % W₂ = s₂ := by dsimp [k]; simp [Nat.mod_eq_of_lt hs]
    have hlt : k < 3 + 6 * G.1 * W₂ := by dsimp [k]; nlinarith [phase2Width_pos G.1]
    have hk_eq : ilangoBPNodeStep G k =
        (false, none, 6 * G.1 - 1,
          (if phase2Accept G (phase2Step G.1 (6 * G.1 - 1) s₂ false) then 2 else 0),
          (if phase2Accept G (phase2Step G.1 (6 * G.1 - 1) s₂ true) then 2 else 0)) := by
      simpa only [W₂, hdiv, hmod, Nat.sub_zero, beq_self_eq_true, ↓reduceIte] using
        ilangoBPNodeStep_phase2 G (by dsimp [k]; omega) hlt
    have hnxt_lt : ∀ b,
        (if phase2Accept G (phase2Step G.1 (6 * G.1 - 1) s₂ b) then 2 else 0) < k := by
      intro b; have : 3 ≤ k := by dsimp [k]; omega
      split_ifs <;> omega
    have hstep' : (PartialBP.Nodes.ofFn (ilangoBPStepFn G hn)).stepLt ⟨k, hk⟩ =
        .branch ⟨6 * G.1 - 1, by omega⟩
          fun b => ⟨if phase2Accept G (phase2Step G.1 (6 * G.1 - 1) s₂ b) then 2 else 0,
            hnxt_lt b⟩ := by
      rw [PartialBP.Nodes.stepLt_ofFn, ilangoBPStepFn_of_not_lt G hn hk hk3]
      congr 1
      · exact Fin.ext (congrArg (·.2.2.1) hk_eq)
      · funext b; cases b <;> exact Fin.ext (by simp [hk_eq])
    obtain ⟨a, r, rfl, hnext⟩ := hasRoute_cons_of_stepLt hroute hstep'
    have ha_lt3 :
        ((⟨if phase2Accept G (phase2Step G.1 (6 * G.1 - 1) s₂ a) then 2 else 0,
          hnxt_lt a⟩ : Fin k).castLE hk.le).1 < 3 := by
      simp only [Fin.val_castLE]; split_ifs <;> omega
    have ha_step : ∃ out, (PartialBP.Nodes.ofFn (ilangoBPStepFn G hn)).stepLt
        ((⟨if phase2Accept G (phase2Step G.1 (6 * G.1 - 1) s₂ a) then 2 else 0,
          hnxt_lt a⟩ : Fin k).castLE hk.le) = .sink out := by
      rw [PartialBP.Nodes.stepLt_ofFn, ilangoBPStepFn_of_lt G hn _ ha_lt3]
      exact ⟨_, rfl⟩
    obtain ⟨_, ha_step'⟩ := ha_step
    obtain rfl := hasRoute_nil_of_stepLt hnext ha_step'
    rw [List.count_singleton]
    by_cases heq : (⟨6 * G.1 - 1, by omega⟩ : Fin (6 * G.1)) = i
    · have hval : i.1 = 6 * G.1 - 1 := congrArg Fin.val heq.symm
      rw [heq]; simp [hval]
    · simp only [beq_false_of_ne heq]; exact Nat.zero_le _
  | r₂ + 1, s₂, hr, hs, hk, L, hroute, i => by
    set W₂ := phase2Width G.1
    set k := 3 + (r₂ + 1) * W₂ + s₂
    have hk3 : ¬ (k < 3) := by omega
    have h0 : k ≠ 0 := by omega
    have h1 : k ≠ 1 := by omega
    have h2 : k ≠ 2 := by omega
    have hpos_eq : k - 3 = s₂ + W₂ * (r₂ + 1) := by
      dsimp [k]; rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.mul_comm, Nat.add_comm]
    have hdiv : (k - 3) / W₂ = r₂ + 1 := by
      rw [hpos_eq, Nat.add_mul_div_left _ _ (phase2Width_pos G.1), Nat.div_eq_of_lt hs,
        Nat.zero_add]
    have hmod : (k - 3) % W₂ = s₂ := by
      rw [hpos_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
    have hlt : k < 3 + 6 * G.1 * W₂ := by
      dsimp [k]; have : (r₂ + 1) + 1 ≤ 6 * G.1 := hr; nlinarith [phase2Width_pos G.1]
    have ht_lt : 6 * G.1 - 1 - (r₂ + 1) < 6 * G.1 := by omega
    have hk_eq : ilangoBPNodeStep G k =
        (false, none, 6 * G.1 - 1 - (r₂ + 1),
          3 + r₂ * W₂ + phase2Step G.1 (6 * G.1 - 1 - (r₂ + 1)) s₂ false,
          3 + r₂ * W₂ + phase2Step G.1 (6 * G.1 - 1 - (r₂ + 1)) s₂ true) := by
      simpa only [W₂, hdiv, hmod, Nat.succ_sub_one, beq_iff_eq, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte] using ilangoBPNodeStep_phase2 G (by dsimp [k]; omega) hlt
    have hnxt_lt : ∀ b, 3 + r₂ * W₂ + phase2Step G.1 (6 * G.1 - 1 - (r₂ + 1)) s₂ b < k := by
      intro b; have := phase2Step_lt ht_lt hs b; dsimp [k]; nlinarith [phase2Width_pos G.1]
    have hstep' : (PartialBP.Nodes.ofFn (ilangoBPStepFn G hn)).stepLt ⟨k, hk⟩ =
        .branch ⟨6 * G.1 - 1 - (r₂ + 1), ht_lt⟩
          fun b => ⟨3 + r₂ * W₂ + phase2Step G.1 (6 * G.1 - 1 - (r₂ + 1)) s₂ b, hnxt_lt b⟩ := by
      rw [PartialBP.Nodes.stepLt_ofFn, ilangoBPStepFn_of_not_lt G hn hk hk3]
      congr 1
      · exact Fin.ext (congrArg (·.2.2.1) hk_eq)
      · funext b; cases b <;> exact Fin.ext (by simp [hk_eq])
    obtain ⟨a, r, rfl, hnext⟩ := hasRoute_cons_of_stepLt hroute hstep'
    have ih := route_count_phase2 G hn r₂ (phase2Step G.1 (6 * G.1 - 1 - (r₂ + 1)) s₂ a)
      (by omega) (phase2Step_lt ht_lt hs a) _ r hnext i
    rw [List.count_cons]
    by_cases heq : (⟨6 * G.1 - 1 - (r₂ + 1), ht_lt⟩ : Fin (6 * G.1)) = i
    · have hval : i.1 = 6 * G.1 - 1 - (r₂ + 1) := congrArg Fin.val heq.symm
      rw [heq]; simp only [beq_self_eq_true, ↓reduceIte]
      have hnot : ¬ (6 * G.1 - 1 - r₂ ≤ i.1) := by omega
      simp only [hnot, ↓reduceIte] at ih
      have hle : 6 * G.1 - 1 - (r₂ + 1) ≤ i.1 := by omega
      simp only [hle, ↓reduceIte]; omega
    · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
      refine ih.trans ?_
      split_ifs <;> omega

private theorem route_count_phase1 (G : BipartitePermutationGraph) (hn : 1 ≤ G.1) :
    ∀ (r₁ s₁ : ℕ), r₁ < 6 * G.1 → s₁ < 8192 →
      ∀ (hk : 3 + 6 * G.1 * phase2Width G.1 + r₁ * 8192 + s₁ < ilangoBPSize G.1)
      (L : List (Fin (6 * G.1))),
      PartialBP.Nodes.HasRoute (PartialBP.Nodes.ofFn (ilangoBPStepFn G hn))
        ⟨3 + 6 * G.1 * phase2Width G.1 + r₁ * 8192 + s₁, hk⟩ L →
      ∀ i : Fin (6 * G.1),
        L.count i ≤
          (if ∃ t < 6 * G.1, 6 * G.1 - 1 - r₁ ≤ t ∧ phase1Var G.1 t = i.1 then 1 else 0) + 1
  | 0, s₁, hr, hs, hk, L, hroute, i => by
    set base₁ := 3 + 6 * G.1 * phase2Width G.1
    set k := base₁ + 0 * 8192 + s₁
    have hk3 : ¬ (k < 3) := by omega
    have h0 : k ≠ 0 := by omega
    have h1 : k ≠ 1 := by omega
    have h2 : k ≠ 2 := by omega
    have hdiv : (k - base₁) / 8192 = 0 := by dsimp [k]; simp [Nat.div_eq_of_lt hs]
    have hmod : (k - base₁) % 8192 = s₁ := by dsimp [k]; simp [Nat.mod_eq_of_lt hs]
    have hlt : ¬ (k < base₁) := by dsimp [k]; omega
    set p2s := 3 + (6 * G.1 - 1) * phase2Width G.1 + phase2Init G.1
    have hp2_lt : p2s < k := by
      dsimp [p2s, k, base₁]
      have := phase2Init_lt G.1
      have hmul : (6 * G.1 - 1 + 1) * phase2Width G.1 = 6 * G.1 * phase2Width G.1 := by
        rw [Nat.sub_add_cancel (by omega)]
      rw [Nat.succ_mul] at hmul
      omega
    have hk_eq : ilangoBPNodeStep G k =
        (false, none, phase1Var G.1 (6 * G.1 - 1),
          (match phase1Final (phase1Step G.1 (6 * G.1 - 1) s₁ false) with
            | some false => 1 | some true => 2 | none => p2s),
          (match phase1Final (phase1Step G.1 (6 * G.1 - 1) s₁ true) with
            | some false => 1 | some true => 2 | none => p2s)) := by
      rw [ilangoBPNodeStep_phase1 G (by omega : 3 + 6 * G.1 * phase2Width G.1 ≤ k)]
      simp only [base₁, p2s, hdiv, hmod, Nat.sub_zero, beq_self_eq_true, ↓reduceIte]
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))) <;>
        (cases phase1Final _ with | none => rfl | some out => cases out <;> rfl)
    have hnxt_lt : ∀ b, (match phase1Final (phase1Step G.1 (6 * G.1 - 1) s₁ b) with
        | some false => 1 | some true => 2 | none => p2s) < k := by
      intro b; have : 3 ≤ k := by dsimp [k, base₁]; omega
      cases phase1Final (phase1Step G.1 (6 * G.1 - 1) s₁ b) with
      | none => exact hp2_lt
      | some out => cases out <;> (dsimp [k, base₁]; omega)
    have hstep' : (PartialBP.Nodes.ofFn (ilangoBPStepFn G hn)).stepLt ⟨k, hk⟩ =
        .branch ⟨phase1Var G.1 (6 * G.1 - 1), phase1Var_lt (by omega)⟩
          fun b => ⟨match phase1Final (phase1Step G.1 (6 * G.1 - 1) s₁ b) with
            | some false => 1 | some true => 2 | none => p2s, hnxt_lt b⟩ := by
      rw [PartialBP.Nodes.stepLt_ofFn, ilangoBPStepFn_of_not_lt G hn hk hk3]
      congr 1
      · exact Fin.ext (congrArg (·.2.2.1) hk_eq)
      · funext b; cases b <;> exact Fin.ext (by simp [hk_eq])
    obtain ⟨a, r, rfl, hnext⟩ := hasRoute_cons_of_stepLt hroute hstep'
    have hr_le : r.count i ≤ 1 := by
      cases hfin : phase1Final (phase1Step G.1 (6 * G.1 - 1) s₁ a) with
      | some out =>
        have ha_lt3 :
            ((⟨match phase1Final (phase1Step G.1 (6 * G.1 - 1) s₁ a) with
              | some false => 1 | some true => 2 | none => p2s,
              hnxt_lt a⟩ : Fin k).castLE hk.le).1 < 3 := by
          cases out <;> simp [hfin]
        have ha_step : ∃ res, (PartialBP.Nodes.ofFn (ilangoBPStepFn G hn)).stepLt
            ((⟨match phase1Final (phase1Step G.1 (6 * G.1 - 1) s₁ a) with
              | some false => 1 | some true => 2 | none => p2s,
              hnxt_lt a⟩ : Fin k).castLE hk.le) = .sink res := by
          rw [PartialBP.Nodes.stepLt_ofFn, ilangoBPStepFn_of_lt G hn _ ha_lt3]
          exact ⟨_, rfl⟩
        obtain ⟨_, ha_step'⟩ := ha_step
        obtain rfl := hasRoute_nil_of_stepLt hnext ha_step'
        simp
      | none =>
        have hnxt_eq :
            ((⟨match phase1Final (phase1Step G.1 (6 * G.1 - 1) s₁ a) with
              | some false => 1 | some true => 2 | none => p2s,
              hnxt_lt a⟩ : Fin k).castLE hk.le) =
            ⟨p2s, lt_trans hp2_lt hk⟩ :=
          Fin.ext (by simp [hfin])
        rw [hnxt_eq] at hnext
        have hp2 := route_count_phase2 G hn (6 * G.1 - 1) (phase2Init G.1) (by omega)
          (phase2Init_lt G.1) _ r hnext i
        refine hp2.trans ?_; split_ifs <;> omega
    rw [List.count_cons]
    by_cases heq : (⟨phase1Var G.1 (6 * G.1 - 1), phase1Var_lt (by omega)⟩ : Fin (6 * G.1)) = i
    · have hval : i.1 = phase1Var G.1 (6 * G.1 - 1) := congrArg Fin.val heq.symm
      rw [heq]
      have hex : ∃ t < 6 * G.1, 6 * G.1 - 1 - 0 ≤ t ∧ phase1Var G.1 t = i.1 :=
        ⟨6 * G.1 - 1, by omega, le_rfl, hval.symm⟩
      simp only [beq_self_eq_true, hex, ↓reduceIte]
      omega
    · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
      omega
  | r₁ + 1, s₁, hr, hs, hk, L, hroute, i => by
    set base₁ := 3 + 6 * G.1 * phase2Width G.1
    set k := base₁ + (r₁ + 1) * 8192 + s₁
    have hk3 : ¬ (k < 3) := by omega
    have h0 : k ≠ 0 := by omega
    have h1 : k ≠ 1 := by omega
    have h2 : k ≠ 2 := by omega
    have hpos_eq : k - base₁ = s₁ + 8192 * (r₁ + 1) := by
      dsimp [k]; rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.mul_comm, Nat.add_comm]
    have hdiv : (k - base₁) / 8192 = r₁ + 1 := by
      rw [hpos_eq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hs, Nat.zero_add]
    have hmod : (k - base₁) % 8192 = s₁ := by
      rw [hpos_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
    have hlt : ¬ (k < base₁) := by dsimp [k]; omega
    have ht_lt : 6 * G.1 - 1 - (r₁ + 1) < 6 * G.1 := by omega
    have hk_eq : ilangoBPNodeStep G k =
        (false, none, phase1Var G.1 (6 * G.1 - 1 - (r₁ + 1)),
          base₁ + r₁ * 8192 + phase1Step G.1 (6 * G.1 - 1 - (r₁ + 1)) s₁ false,
          base₁ + r₁ * 8192 + phase1Step G.1 (6 * G.1 - 1 - (r₁ + 1)) s₁ true) := by
      simpa only [base₁, hdiv, hmod, Nat.succ_sub_one, beq_iff_eq, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, ↓reduceIte] using
        ilangoBPNodeStep_phase1 G (by omega : 3 + 6 * G.1 * phase2Width G.1 ≤ k)
    have hnxt_lt : ∀ b,
        base₁ + r₁ * 8192 + phase1Step G.1 (6 * G.1 - 1 - (r₁ + 1)) s₁ b < k := by
      intro b
      have hst := phase1Step_lt G.1 (6 * G.1 - 1 - (r₁ + 1)) s₁ b
      have h1 : base₁ + r₁ * 8192 + phase1Step G.1 (6 * G.1 - 1 - (r₁ + 1)) s₁ b <
          base₁ + r₁ * 8192 + 8192 := Nat.add_lt_add_left hst _
      have h2 : base₁ + r₁ * 8192 + 8192 ≤ base₁ + (r₁ + 1) * 8192 := by
        rw [Nat.add_assoc, ← Nat.succ_mul]
      exact Nat.lt_of_lt_of_le h1 (h2.trans (Nat.le_add_right _ _))
    have hstep' : (PartialBP.Nodes.ofFn (ilangoBPStepFn G hn)).stepLt ⟨k, hk⟩ =
        .branch ⟨phase1Var G.1 (6 * G.1 - 1 - (r₁ + 1)), phase1Var_lt ht_lt⟩
          fun b => ⟨base₁ + r₁ * 8192 + phase1Step G.1 (6 * G.1 - 1 - (r₁ + 1)) s₁ b,
            hnxt_lt b⟩ := by
      rw [PartialBP.Nodes.stepLt_ofFn, ilangoBPStepFn_of_not_lt G hn hk hk3]
      congr 1
      · exact Fin.ext (congrArg (·.2.2.1) hk_eq)
      · funext b; cases b <;> exact Fin.ext (by simp [hk_eq])
    obtain ⟨a, r, rfl, hnext⟩ := hasRoute_cons_of_stepLt hroute hstep'
    have ih := route_count_phase1 G hn r₁ (phase1Step G.1 (6 * G.1 - 1 - (r₁ + 1)) s₁ a)
      (by omega) (phase1Step_lt ..) _ r hnext i
    rw [List.count_cons]
    by_cases heq : (⟨phase1Var G.1 (6 * G.1 - 1 - (r₁ + 1)),
        phase1Var_lt ht_lt⟩ : Fin (6 * G.1)) = i
    · have hval : i.1 = phase1Var G.1 (6 * G.1 - 1 - (r₁ + 1)) := congrArg Fin.val heq.symm
      rw [heq]
      have hnot : ¬ ∃ t < 6 * G.1, 6 * G.1 - 1 - r₁ ≤ t ∧ phase1Var G.1 t = i.1 := by
        rintro ⟨t, ht2, ht1, heqv⟩
        have := phase1Var_injOn ht2 ht_lt (heqv.trans hval)
        omega
      have hex : ∃ t < 6 * G.1, 6 * G.1 - 1 - (r₁ + 1) ≤ t ∧ phase1Var G.1 t = i.1 :=
        ⟨6 * G.1 - 1 - (r₁ + 1), ht_lt, le_rfl, hval.symm⟩
      simp only [beq_self_eq_true, hex, ↓reduceIte]
      simp only [hnot, ↓reduceIte] at ih
      omega
    · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
      refine ih.trans ?_
      split_ifs with h1 h2
      · exact le_rfl
      · rcases h1 with ⟨t, ht2, ht1, htv⟩
        exact absurd ⟨t, ht2, by omega, htv⟩ h2
      · omega
      · exact le_rfl

/-- `ilangoPartialBP G hn` is read-`2` (`PartialBP.IsReadK 2`). -/
theorem isReadK_ilangoPartialBP (G : BipartitePermutationGraph) (hn : 1 ≤ G.1) :
    (ilangoPartialBP G hn).IsReadK 2 := by
  intro L hroute i
  have hr := route_count_phase1 G hn (6 * G.1 - 1) phase1Init (by omega) phase1Init_lt
    (ilangoPartialBP G hn).start.2 L hroute i
  refine hr.trans ?_
  split_ifs <;> omega

/-! ### Polynomial-Time Computability of `ilangoPartialInstance` -/

/-- Total polynomial-time map `G ↦ PartialBPCompressionInstance` used in Corollary 28. -/
@[expose] def ilangoPartialInstance (G : BipartitePermutationGraph) :
    PartialBPCompressionInstance :=
  if hn : 1 ≤ G.1 then
    ⟨6 * G.1, ilangoPartialBP G hn, 6 * G.1⟩
  else
    ⟨0, ⟨PartialBP.Nodes.ofFn (n := 1) fun _ _ => .sink (some false), ⟨0, by decide⟩⟩, 0⟩

theorem ilangoPartialInstance_of_le {G : BipartitePermutationGraph} (hn : 1 ≤ G.1) :
    ilangoPartialInstance G = ⟨6 * G.1, ilangoPartialBP G hn, 6 * G.1⟩ :=
  dite_eq_left hn

private theorem poly_bitGet (j : ℕ) :
    ComputableInPolyTime (fun s => bitGet s j) encUnary encBool := by
  simp_rw [bitGet_def]
  fun_prop

private theorem poly_pack13_tuple :
    ComputableInPolyTime
      (fun p : (Bool × Bool × Bool × Bool) ×
          ((Bool × Bool × Bool × Bool) × (Bool × Bool × Bool × Bool × Bool)) =>
        pack13 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1.1 p.2.1.2.1 p.2.1.2.2.1 p.2.1.2.2.2
          p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2)
      (encPair (encPair encBool (encPair encBool (encPair encBool encBool)))
        (encPair (encPair encBool (encPair encBool (encPair encBool encBool)))
          (encPair encBool (encPair encBool (encPair encBool (encPair encBool encBool))))))
      encUnary := by
  let encT := encPair (encPair encBool (encPair encBool (encPair encBool encBool)))
    (encPair (encPair encBool (encPair encBool (encPair encBool encBool)))
      (encPair encBool (encPair encBool (encPair encBool (encPair encBool encBool)))))
  let T := (Bool × Bool × Bool × Bool) ×
    ((Bool × Bool × Bool × Bool) × (Bool × Bool × Bool × Bool × Bool))
  have p11 : ComputableInPolyTime (fun p : T => p.1.1) encT encBool :=
    (fst _ _).comp (fst _ _)
  have p12 : ComputableInPolyTime (fun p : T => p.1.2) encT _ := (snd _ _).comp (fst _ _)
  have p21 : ComputableInPolyTime (fun p : T => p.2.1) encT _ := (fst _ _).comp (snd _ _)
  have p22 : ComputableInPolyTime (fun p : T => p.2.2) encT _ := (snd _ _).comp (snd _ _)
  have b0 := bool_toUnary.comp p11
  have b1 := bool_toUnary.comp ((fst _ _).comp p12)
  have b2 := bool_toUnary.comp ((fst _ _).comp ((snd _ _).comp p12))
  have b3 := bool_toUnary.comp ((snd _ _).comp ((snd _ _).comp p12))
  have b4 := bool_toUnary.comp ((fst _ _).comp p21)
  have b5 := bool_toUnary.comp ((fst _ _).comp ((snd _ _).comp p21))
  have b6 := bool_toUnary.comp ((fst _ _).comp ((snd _ _).comp ((snd _ _).comp p21)))
  have b7 := bool_toUnary.comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp p21)))
  have b8 := bool_toUnary.comp ((fst _ _).comp p22)
  have b9 := bool_toUnary.comp ((fst _ _).comp ((snd _ _).comp p22))
  have b10 := bool_toUnary.comp ((fst _ _).comp ((snd _ _).comp ((snd _ _).comp p22)))
  have p22t := (snd _ _).comp ((snd _ _).comp ((snd _ _).comp p22))
  have b11 := bool_toUnary.comp ((fst _ _).comp p22t)
  have b12 := bool_toUnary.comp ((snd _ _).comp p22t)
  have acc := b11.unary_add' (unary_mul' (const 2) b12)
  have acc := b10.unary_add' (unary_mul' (const 2) acc)
  have acc := b9.unary_add' (unary_mul' (const 2) acc)
  have acc := b8.unary_add' (unary_mul' (const 2) acc)
  have acc := b7.unary_add' (unary_mul' (const 2) acc)
  have acc := b6.unary_add' (unary_mul' (const 2) acc)
  have acc := b5.unary_add' (unary_mul' (const 2) acc)
  have acc := b4.unary_add' (unary_mul' (const 2) acc)
  have acc := b3.unary_add' (unary_mul' (const 2) acc)
  have acc := b2.unary_add' (unary_mul' (const 2) acc)
  have acc := b1.unary_add' (unary_mul' (const 2) acc)
  exact b0.unary_add' (unary_mul' (const 2) acc)

private theorem poly_phase1Step :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × Bool) => phase1Step q.1.1 q.1.2 q.2.1 q.2.2)
      (encPair (encPair encUnary encUnary) (encPair encUnary encBool)) encUnary := by
  let encQ := encPair (encPair encUnary encUnary) (encPair encUnary encBool)
  have hb (j : ℕ) : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (ℕ × Bool) => bitGet q.2.1 j) encQ encBool :=
    (poly_bitGet j).comp ((fst encUnary encBool).comp (snd _ _))
  have hsub : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × Bool) => q.1.2 % 3) encQ encUnary := by
    fun_prop
  have hleft : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × Bool) => decide (q.1.2 / 3 < q.1.1))
      encQ encBool := by fun_prop
  have hqb : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × Bool) => q.2.2) encQ encBool :=
    (snd encUnary encBool).comp (snd _ _)
  have br0 := poly_pack13_tuple.comp
    ((((hb 0).bool_and' (bool_not.comp hqb)).prod
      (((hb 1).bool_and' hqb).prod
        (((hb 2).bool_or' (hleft.bool_and' hqb)).prod
          ((hb 3).bool_or' ((bool_not.comp hleft).bool_and' hqb))))).prod
      ((((hb 4).prod (((hb 5).bool_or' hqb).prod ((hb 6).prod (hb 7)))).prod
        ((hb 8).prod ((hb 9).prod ((hb 10).prod ((hb 11).prod (hb 12))))))))
  have br1 := poly_pack13_tuple.comp
    ((((hb 0).prod ((hb 1).prod ((hb 2).prod (hb 3)))).prod
      (((((hb 4).bool_and' (bool_not.comp hqb)).prod
        (((hb 5).bool_or' hqb).prod ((hb 6).prod (hb 7)))).prod
        ((hb 8).prod ((hb 9).prod ((hb 10).prod ((hb 11).prod hqb))))))))
  have br2 := poly_pack13_tuple.comp
    ((((hb 0).prod ((hb 1).prod ((hb 2).prod (hb 3)))).prod
      ((((hb 4).prod ((hb 5).prod
        (((hb 6).bool_or' ((hb 12).bool_and' hqb)).prod
          ((hb 7).bool_and' (bool_not.comp hqb))))).prod
        (((hb 8).bool_and' hqb).prod (((hb 9).bool_or' hqb).prod
          (((hb 10).bool_and' (hqb.decide_eq' hleft)).prod
            (((hb 11).bool_and' (hqb.decide_eq' (bool_not.comp hleft))).prod (hb 12)))))))))
  have hres := ((hsub.decide_eq' (const 0)).ite' br0
    ((hsub.decide_eq' (const 1)).ite' br1 br2))
  refine hres.of_enc_eq fun q => congrArg encUnary ?_
  rw [phase1Step_def]
  simp only [beq_eq_decide]
  rfl

private theorem poly_phase1Final :
    ComputableInPolyTime phase1Final encUnary (encOption encBool) := by
  have hb (j : ℕ) := poly_bitGet j
  exact (hb 0).ite' ((optionSome encBool).comp (hb 6))
    ((hb 1).ite' ((optionSome encBool).comp (hb 9))
      ((hb 8).ite' ((optionSome encBool).comp (hb 5))
        ((hb 7).ite' (const (some false))
          (((hb 10).bool_and' (hb 4)).ite' ((optionSome encBool).comp (hb 2))
            (((hb 11).bool_and' (hb 4)).ite' ((optionSome encBool).comp (hb 3)) (const none))))))

private theorem poly_pack5 :
    ComputableInPolyTime
      (fun q : ℕ × Bool × ℕ × ℕ × ℕ × ℕ =>
        pack5 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2)
      (encPair encUnary (encPair encBool (encPair encUnary
        (encPair encUnary (encPair encUnary encUnary)))))
      encUnary := by
  simp_rw [pack5_def]
  fun_prop

private theorem poly_phase2Init :
    ComputableInPolyTime phase2Init encUnary encUnary := by
  simp_rw [funext phase2Init_def, pack5_def]
  fun_prop

private theorem poly_phase2Width :
    ComputableInPolyTime phase2Width encUnary encUnary := by
  rw [funext phase2Width_def]
  exact (const 2).unary_mul' ((unary_pow 4).comp (id'.unary_add' (const 1)))

private theorem poly_phase2Step :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × Bool) => phase2Step q.1.1 q.1.2 q.2.1 q.2.2)
      (encPair (encPair encUnary encUnary) (encPair encUnary encBool)) encUnary := by
  have hp := poly_pack5
  simp_rw [phase2Step_def]
  fun_prop

private theorem poly_phase2Accept :
    ComputableInPolyTime (fun q : BipartitePermutationGraph × ℕ => phase2Accept q.1 q.2)
      (encPair encBipartitePermutationGraph encUnary) encBool := by
  simp_rw [phase2Accept_def]
  have h1 : ComputableInPolyTime
      (fun (p : (ℕ × ℕ × ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) =>
        decide (p.2.1.1 = p.1.2.2.1) && decide (p.2.1.2 = p.1.1) &&
          decide (p.2.2.1 = p.1.2.2.2) && decide (p.2.2.2 = p.1.2.1))
      (encPair (encPair encNat (encPair encNat (encPair encNat encNat)))
        (encPair (encPair encNat encNat) (encPair encNat encNat)))
      encBool :=
    ((((ComputableInPolyTime.decide_eq' (by fun_prop) (by fun_prop)).bool_and'
      (ComputableInPolyTime.decide_eq' (by fun_prop) (by fun_prop))).bool_and'
      (ComputableInPolyTime.decide_eq' (by fun_prop) (by fun_prop))).bool_and'
      (ComputableInPolyTime.decide_eq' (by fun_prop) (by fun_prop)))
  have h2 : ComputableInPolyTime
      (fun q : BipartitePermutationGraph × ℕ =>
        let B := q.1.1 + 1
        let rem := q.2 % B ^ 4
        (rem / B ^ 3, (rem / B ^ 2) % B, (rem / B) % B, rem % B))
      (encPair encBipartitePermutationGraph encUnary)
      (encPair encNat (encPair encNat (encPair encNat encNat))) :=
    (unary_to_binary.comp (by fun_prop)).prod
      ((unary_to_binary.comp (by fun_prop)).prod
        ((unary_to_binary.comp (by fun_prop)).prod
          (unary_to_binary.comp (by fun_prop))))
  have h3 : ComputableInPolyTime (fun q : BipartitePermutationGraph × ℕ => q.1.2)
      (encPair encBipartitePermutationGraph encUnary)
      (encList (encPair (encPair encNat encNat) (encPair encNat encNat))) := by
    unfold BipartitePermutationGraph encBipartitePermutationGraph
    fun_prop
  have hany := anyWith h1 h2 h3
  have hcomp : ComputableInPolyTime
      (fun q : BipartitePermutationGraph × ℕ =>
        let B := q.1.1 + 1
        let rem := q.2 % B ^ 4
        !(decide (q.2 / B ^ 4 == 1)) &&
          decide (rem / B ^ 3 < q.1.1) && decide ((rem / B ^ 2) % B < q.1.1) &&
          decide ((rem / B) % B < q.1.1) && decide (rem % B < q.1.1) &&
          q.1.2.any fun e =>
            decide (e.1.1 = (rem / B) % B) && decide (e.1.2 = rem / B ^ 3) &&
              decide (e.2.1 = rem % B) && decide (e.2.2 = (rem / B ^ 2) % B))
      (encPair encBipartitePermutationGraph encUnary) encBool := by
    have hbd : ComputableInPolyTime
        (fun q : BipartitePermutationGraph × ℕ =>
          let B := q.1.1 + 1
          let rem := q.2 % B ^ 4
          !(decide (q.2 / B ^ 4 == 1)) &&
            decide (rem / B ^ 3 < q.1.1) && decide ((rem / B ^ 2) % B < q.1.1) &&
            decide ((rem / B) % B < q.1.1) && decide (rem % B < q.1.1))
        (encPair encBipartitePermutationGraph encUnary) encBool := by
      unfold BipartitePermutationGraph encBipartitePermutationGraph
      fun_prop
    exact hbd.bool_and' hany
  refine hcomp.of_enc_eq fun q => congrArg encBool ?_
  dsimp only
  congr 1; congr 1; funext ⟨⟨e11, e12⟩, ⟨e21, e22⟩⟩
  simp [Prod.ext_iff, Bool.and_assoc]

private theorem poly_bpNode_G1 :
    ComputableInPolyTime (fun q : BipartitePermutationGraph × ℕ => q.1.1)
      (encPair encBipartitePermutationGraph encUnary) encUnary := by
  unfold BipartitePermutationGraph encBipartitePermutationGraph
  fun_prop

private theorem poly_bpNode_base1 :
    ComputableInPolyTime
      (fun q : BipartitePermutationGraph × ℕ => 3 + 6 * q.1.1 * phase2Width q.1.1)
      (encPair encBipartitePermutationGraph encUnary) encUnary :=
  (const 3).unary_add' (((const 6).unary_mul' poly_bpNode_G1).unary_mul'
    (poly_phase2Width.comp poly_bpNode_G1))

private theorem poly_bpNode_p2next (b : Bool) :
    ComputableInPolyTime
      (fun q : BipartitePermutationGraph × ℕ =>
        let n := q.1.1
        let W₂ := phase2Width n
        let pos := q.2 - 3
        let r₂ := pos / W₂
        let s₂ := pos % W₂
        let t₂ := 6 * n - 1 - r₂
        let s₂' := phase2Step n t₂ s₂ b
        if r₂ == 0 then if phase2Accept q.1 s₂' then 2 else 0
        else 3 + (r₂ - 1) * W₂ + s₂')
      (encPair encBipartitePermutationGraph encUnary) encUnary := by
  have hG1 := poly_bpNode_G1
  have hk : ComputableInPolyTime (fun q : BipartitePermutationGraph × ℕ => q.2)
      (encPair encBipartitePermutationGraph encUnary) encUnary := snd _ _
  have hW₂ := poly_phase2Width.comp hG1
  have hpos := hk.unary_sub' (const 3)
  have hr₂ := hpos.unary_div' hW₂
  have hs₂ := hpos.unary_mod' hW₂
  have ht₂ := (((const 6).unary_mul' hG1).unary_sub' (const 1)).unary_sub' hr₂
  have hs₂' := poly_phase2Step.comp ((hG1.prod ht₂).prod (hs₂.prod (const b)))
  have hacc := poly_phase2Accept.comp ((fst _ _).prod hs₂')
  exact (hr₂.decide_eq' (const 0)).ite' (hacc.ite' (const 2) (const 0))
    (((const 3).unary_add' ((hr₂.unary_sub' (const 1)).unary_mul' hW₂)).unary_add' hs₂')

private theorem poly_bpNode_p1var :
    ComputableInPolyTime
      (fun q : BipartitePermutationGraph × ℕ =>
        let base₁ := 3 + 6 * q.1.1 * phase2Width q.1.1
        let r₁ := (q.2 - base₁) / 8192
        phase1Var q.1.1 (6 * q.1.1 - 1 - r₁))
      (encPair encBipartitePermutationGraph encUnary) encUnary := by
  have hG1 := poly_bpNode_G1
  have hk : ComputableInPolyTime (fun q : BipartitePermutationGraph × ℕ => q.2)
      (encPair encBipartitePermutationGraph encUnary) encUnary := snd _ _
  have hr₁ := (hk.unary_sub' poly_bpNode_base1).unary_div' (const 8192)
  have ht₁ := (((const 6).unary_mul' hG1).unary_sub' (const 1)).unary_sub' hr₁
  have hdiv := ht₁.unary_div' (const 3)
  have hmod := ht₁.unary_mod' (const 3)
  exact (hmod.decide_eq' (const 0)).ite' hdiv
    ((hmod.decide_eq' (const 1)).ite' (((const 2).unary_mul' hG1).unary_add' hdiv)
      (((const 4).unary_mul' hG1).unary_add' hdiv))

private theorem poly_bpNode_p1next (b : Bool) :
    ComputableInPolyTime
      (fun q : BipartitePermutationGraph × ℕ =>
        let n := q.1.1
        let W₂ := phase2Width n
        let base₁ := 3 + 6 * n * W₂
        let pos := q.2 - base₁
        let r₁ := pos / 8192
        let s₁ := pos % 8192
        let t₁ := 6 * n - 1 - r₁
        let p2start := 3 + (6 * n - 1) * W₂ + phase2Init n
        let s₁' := phase1Step n t₁ s₁ b
        if r₁ == 0 then
          (phase1Final s₁').elim p2start (fun out => if out then 2 else 1)
        else base₁ + (r₁ - 1) * 8192 + s₁')
      (encPair encBipartitePermutationGraph encUnary) encUnary := by
  have hG1 := poly_bpNode_G1
  have hk : ComputableInPolyTime (fun q : BipartitePermutationGraph × ℕ => q.2)
      (encPair encBipartitePermutationGraph encUnary) encUnary := snd _ _
  have hW₂ := poly_phase2Width.comp hG1
  have hbase₁ := poly_bpNode_base1
  have hpos := hk.unary_sub' hbase₁
  have hr₁ := hpos.unary_div' (const 8192)
  have hs₁ := hpos.unary_mod' (const 8192)
  have ht₁ := (((const 6).unary_mul' hG1).unary_sub' (const 1)).unary_sub' hr₁
  have hs₁' := poly_phase1Step.comp ((hG1.prod ht₁).prod (hs₁.prod (const b)))
  have hp2s := ((const 3).unary_add'
    (((const 6).unary_mul' hG1).unary_sub' (const 1) |>.unary_mul' hW₂)).unary_add'
    (poly_phase2Init.comp hG1)
  have helim : ComputableInPolyTime
      (fun q : BipartitePermutationGraph × ℕ =>
        (phase1Final (phase1Step q.1.1 (6 * q.1.1 - 1 - (q.2 - (3 +
          6 * q.1.1 * phase2Width q.1.1)) / 8192)
          ((q.2 - (3 + 6 * q.1.1 * phase2Width q.1.1)) % 8192) b)).elim
          (3 + (6 * q.1.1 - 1) * phase2Width q.1.1 + phase2Init q.1.1)
          (fun out => if out then 2 else 1))
      (encPair encBipartitePermutationGraph encUnary) encUnary :=
    optionElimWithInput (poly_phase1Final.comp hs₁') hp2s
      ((snd (encPair encBipartitePermutationGraph encUnary) encBool).ite' (const 2) (const 1))
  exact (hr₁.decide_eq' (const 0)).ite' helim
    ((hbase₁.unary_add' ((hr₁.unary_sub' (const 1)).unary_mul' (const 8192))).unary_add' hs₁')

private theorem poly_ilangoBPNodeStep :
    ComputableInPolyTime (fun q : BipartitePermutationGraph × ℕ => ilangoBPNodeStep q.1 q.2)
      (encPair encBipartitePermutationGraph encUnary)
      (encPair encBool (encPair (encOption encBool) (encPair encNat (encPair encNat encNat)))) := by
  let encQ := encPair encBipartitePermutationGraph encUnary
  let encU5 := encPair encBool
    (encPair (encOption encBool) (encPair encUnary (encPair encUnary encUnary)))
  have hG1 := poly_bpNode_G1
  have hk : ComputableInPolyTime (fun q : BipartitePermutationGraph × ℕ => q.2) encQ encUnary :=
    snd _ _
  have hW₂ := poly_phase2Width.comp hG1
  have hbase₁ := poly_bpNode_base1
  have hp2branch : ComputableInPolyTime
      (fun q : BipartitePermutationGraph × ℕ =>
        let n := q.1.1
        let W₂ := phase2Width n
        let r₂ := (q.2 - 3) / W₂
        let s₂ := (q.2 - 3) % W₂
        let t₂ := 6 * n - 1 - r₂
        (false, none, t₂,
          (if r₂ == 0 then if phase2Accept q.1 (phase2Step n t₂ s₂ false) then 2 else 0
            else 3 + (r₂ - 1) * W₂ + phase2Step n t₂ s₂ false),
          (if r₂ == 0 then if phase2Accept q.1 (phase2Step n t₂ s₂ true) then 2 else 0
            else 3 + (r₂ - 1) * W₂ + phase2Step n t₂ s₂ true)))
      encQ encU5 :=
    (const false).prod ((const none).prod
      (((((const 6).unary_mul' hG1).unary_sub' (const 1)).unary_sub'
        ((hk.unary_sub' (const 3)).unary_div' hW₂)).prod
          ((poly_bpNode_p2next false).prod (poly_bpNode_p2next true))))
  have hp1branch : ComputableInPolyTime
      (fun q : BipartitePermutationGraph × ℕ =>
        let n := q.1.1
        let W₂ := phase2Width n
        let base₁ := 3 + 6 * n * W₂
        let r₁ := (q.2 - base₁) / 8192
        let s₁ := (q.2 - base₁) % 8192
        let t₁ := 6 * n - 1 - r₁
        let p2start := 3 + (6 * n - 1) * W₂ + phase2Init n
        (false, none, phase1Var n t₁,
          (if r₁ == 0 then
              (phase1Final (phase1Step n t₁ s₁ false)).elim p2start
                (fun out => if out then 2 else 1)
            else base₁ + (r₁ - 1) * 8192 + phase1Step n t₁ s₁ false),
          (if r₁ == 0 then
              (phase1Final (phase1Step n t₁ s₁ true)).elim p2start (fun out => if out then 2 else 1)
            else base₁ + (r₁ - 1) * 8192 + phase1Step n t₁ s₁ true)))
      encQ encU5 :=
    (const false).prod ((const none).prod
      (poly_bpNode_p1var.prod ((poly_bpNode_p1next false).prod (poly_bpNode_p1next true))))
  have hU : ComputableInPolyTime (fun q : BipartitePermutationGraph × ℕ => ilangoBPNodeStep q.1 q.2)
      encQ encU5 := by
    refine ((hk.decide_eq' (const 0)).ite' (const (true, none, 0, 0, 0))
      ((hk.decide_eq' (const 1)).ite' (const (true, some false, 0, 0, 0))
        ((hk.decide_eq' (const 2)).ite' (const (true, some true, 0, 0, 0))
          ((hk.unary_lt' hbase₁).ite' hp2branch hp1branch)))).of_enc_eq fun q =>
      congrArg encU5 ?_
    by_cases h0 : q.2 = 0
    · simp only [decide_eq_true_eq, h0, ↓reduceIte]; rw [ilangoBPNodeStep_zero]
    · by_cases h1 : q.2 = 1
      · simp only [decide_eq_true_eq, h1, ↓reduceIte]; rw [ilangoBPNodeStep_one]; decide
      · by_cases h2 : q.2 = 2
        · simp only [decide_eq_true_eq, h2, ↓reduceIte]; rw [ilangoBPNodeStep_two]; decide
        · by_cases hlt : q.2 < 3 + 6 * q.1.1 * phase2Width q.1.1
          · rw [ilangoBPNodeStep_phase2 q.1 (by omega) hlt]
            simp only [decide_eq_true_eq, h0, h1, h2, hlt, ↓reduceIte]
          · rw [ilangoBPNodeStep_phase1 q.1 (le_of_not_gt hlt)]
            simp only [decide_eq_true_eq, h0, h1, h2, hlt, ↓reduceIte]
            congr 1; congr 1; congr 1; congr 1 <;>
              split_ifs <;>
              first
              | rfl
              | (cases phase1Final _ with | none => rfl | some out => cases out <;> rfl)
  have hconv : ComputableInPolyTime (fun r : Bool × Option Bool × ℕ × ℕ × ℕ => r)
      encU5
      (encPair encBool (encPair (encOption encBool) (encPair encNat (encPair encNat encNat)))) :=
    (fst _ _).prod (((fst _ _).comp (snd _ _)).prod
      ((unary_to_binary.comp ((fst _ _).comp ((snd _ _).comp (snd _ _)))).prod
        ((unary_to_binary.comp ((fst _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _))))).prod
          (unary_to_binary.comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _))))))))
  exact hconv.comp hU

attribute [local fun_prop] ComputableInPolyTime.unary_range'

theorem computableInPolyTime_ilangoPartialInstance :
    ComputableInPolyTime ilangoPartialInstance encBipartitePermutationGraph
      encPartialBPInstance := by
  let rawFn (G : BipartitePermutationGraph) :
      (ℕ × ℕ × ℕ) × List (Bool × Option Bool × ℕ × ℕ × ℕ) :=
    if G.1 == 0 then
      ((0, 0, 0), [(true, some false, 0, 0, 0)])
    else
      ((6 * G.1, 3 + 6 * G.1 * phase2Width G.1 + (6 * G.1 - 1) * 8192 + phase1Init, 6 * G.1),
        ((List.range (ilangoBPSize G.1)).map (ilangoBPNodeStep G)).reverse)
  have hlist : ComputableInPolyTime
      (fun G : BipartitePermutationGraph =>
        ((List.range (ilangoBPSize G.1)).map (ilangoBPNodeStep G)).reverse)
      encBipartitePermutationGraph (encList encRawPartialStep) := by
    refine (listReverse encRawPartialStep).comp ?_
    refine mapWith poly_ilangoBPNodeStep id' ?_
    simp_rw [ilangoBPSize_def, phase2Width_def]
    fun_prop
  have hhdr : ComputableInPolyTime
      (fun G : BipartitePermutationGraph =>
        (6 * G.1, 3 + 6 * G.1 * phase2Width G.1 + (6 * G.1 - 1) * 8192 + phase1Init, 6 * G.1))
      encBipartitePermutationGraph (encPair encNat (encPair encNat encNat)) := by
    have hu : ComputableInPolyTime
        (fun G : BipartitePermutationGraph =>
          (6 * G.1, 3 + 6 * G.1 * phase2Width G.1 + (6 * G.1 - 1) * 8192 + phase1Init, 6 * G.1))
        encBipartitePermutationGraph (encPair encUnary (encPair encUnary encUnary)) := by
      simp_rw [phase2Width_def, phase1Init_def]
      fun_prop
    exact ((unary_to_binary.comp (fst _ _)).prod
      ((unary_to_binary.comp ((fst _ _).comp (snd _ _))).prod
        (unary_to_binary.comp ((snd _ _).comp (snd _ _))))).comp hu
  have hraw : ComputableInPolyTime rawFn encBipartitePermutationGraph
      (encPair (encPair encNat (encPair encNat encNat)) (encList encRawPartialStep)) := by
    have hcond : ComputableInPolyTime (fun G : BipartitePermutationGraph => G.1 == 0)
        encBipartitePermutationGraph encBool := by
      have hG1 : ComputableInPolyTime (fun G : BipartitePermutationGraph => G.1)
          encBipartitePermutationGraph encUnary := by
        unfold BipartitePermutationGraph encBipartitePermutationGraph; fun_prop
      exact ((hG1.unary_lt' (const 1)).of_enc_eq fun G =>
        congrArg encBool (by cases G.1 <;> rfl))
    exact ite' hcond (const ((0, 0, 0), [(true, some false, 0, 0, 0)])) (hhdr.prod hlist)
  refine hraw.of_enc_eq (g := ilangoPartialInstance) fun G => ?_
  rw [encPartialBPInstance_apply]
  apply congrArg (encPair (encPair encNat (encPair encNat encNat)) (encList encRawPartialStep))
  by_cases hn : 1 ≤ G.1
  · have hne0 : (G.1 == 0) = false := beq_false_of_ne (by omega)
    rw [ilangoPartialInstance_of_le hn, PartialBPCompressionInstance.toRaw_apply]
    dsimp only [rawFn]
    simp only [hne0, Bool.false_eq_true, ↓reduceIte, ilangoPartialBP_nodes, ilangoPartialBP_start]
    apply Prod.ext
    · rfl
    · exact partialNodesToList_ofFn_eq_map (ilangoBPSize G.1) (ilangoBPStepFn G hn)
        (ilangoBPNodeStep G) fun k hk => (partialStepToRaw_ilangoBPStepFn G hn k hk).symm
  · have heq0 : (G.1 == 0) = true := beq_iff_eq.mpr (by omega)
    have hinst : ilangoPartialInstance G =
        ⟨0, ⟨PartialBP.Nodes.ofFn (n := 1) fun _ _ => .sink (some false), ⟨0, by decide⟩⟩, 0⟩ :=
      dite_eq_right hn
    rw [hinst, PartialBPCompressionInstance.toRaw_apply]
    dsimp only [rawFn]
    simp only [heq0, ↓reduceIte]
    rfl

end

end Papers.lipics_itcs_2025_54

