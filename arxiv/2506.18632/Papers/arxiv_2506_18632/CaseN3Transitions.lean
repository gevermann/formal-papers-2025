module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Casse, Irène Marcovici, Maxence
   Poutrel, "Ergodicity of the hard-core PCA with a random walk method", arXiv:2506.18632,
   https://arxiv.org/abs/2506.18632v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18632.CaseN2
public import Papers.arxiv_2506_18632.NoiseCylinders
public import Papers.arxiv_2506_18632.CaseN3Drifts

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Case `n = 3`: Right-Padded Boundary Process, Second Moment, and Shift Invariance

Formalizes the `n = 3` right-padded boundary walk `nextRightBoundary3`, updated sequence
`nextBoundarySeq3`, modified position `modPos3` (`Section 4.1`), uniform
lower bound `-3 ≤ n3StepInc`, uniform second-moment bound and integrability (`secondMomentBoundN3`),
and spatial translation invariance for Casse–Marcovici–Poutrel (`arXiv:2506.18632v1`).
Standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2506_18632

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

/-! ### Part 1: Right-Padded Boundary Dynamics and Modified Position (`n = 3`) -/

section RightPaddedN3

/-- New rightmost known boundary site after one `n = 3` envelope step from `padRight z a`. -/
noncomputable def nextRightBoundary3 (z : ℕ → Bool) (a : ℤ) (u : NoiseLayer) : ℤ :=
  if z 1 = false ∧ z 0 = false ∧ u (a - 1) = .openSite then a - 2
  else if z 0 = false ∧ u a = .openSite then a - 1
  else @dite _ (∃ k : ℕ, u (a + 1 + (k : ℤ)) = .openSite) (Classical.propDecidable _)
    (fun h ↦ a + (Nat.find h : ℤ))
    (fun _ ↦ a)

theorem nextRightBoundary3_def (z : ℕ → Bool) (a : ℤ) (u : NoiseLayer) :
    nextRightBoundary3 z a u =
      if z 1 = false ∧ z 0 = false ∧ u (a - 1) = .openSite then a - 2
      else if z 0 = false ∧ u a = .openSite then a - 1
      else @dite _ (∃ k : ℕ, u (a + 1 + (k : ℤ)) = .openSite) (Classical.propDecidable _)
        (fun h ↦ a + (Nat.find h : ℤ))
        (fun _ ↦ a) := by
  exact rfl

/-- Updated semi-infinite binary sequence to the left of `a'` after one `n = 3` step. -/
def nextBoundarySeq3 (z : ℕ → Bool) (a : ℤ) (u : NoiseLayer) (a' : ℤ) : ℕ → Bool :=
  fun m ↦ decide (graphicalStep 3 (padRight z a) u (a' - (m : ℤ)) = .one)

theorem nextBoundarySeq3_def (z : ℕ → Bool) (a : ℤ) (u : NoiseLayer) (a' : ℤ) :
    nextBoundarySeq3 z a u a' =
      fun m : ℕ ↦ decide (graphicalStep 3 (padRight z a) u (a' - (m : ℤ)) = .one) := by
  exact rfl

@[simp, grind =] theorem nextBoundarySeq3_apply (z : ℕ → Bool) (a : ℤ) (u : NoiseLayer)
    (a' : ℤ) (m : ℕ) :
    nextBoundarySeq3 z a u a' m =
      decide (graphicalStep 3 (padRight z a) u (a' - (m : ℤ)) = .one) := by
  exact rfl

/-- `padRight (nextBoundarySeq3 z a u a') a'` is bounded above in `≼` by the true 1-step image
`graphicalStep 3 (padRight z a) u` at every site `i ≤ a'`. -/
theorem padRight_nextBoundary_le_graphicalStep3 (z : ℕ → Bool) (a : ℤ) (u : NoiseLayer)
    (a' i : ℤ) (hi : i ≤ a') :
    padRight (nextBoundarySeq3 z a u a') a' i ≼ graphicalStep 3 (padRight z a) u i := by
  rw [padRight_of_le hi, nextBoundarySeq3_apply]
  have hidx : a' - ((a' - i).toNat : ℤ) = i := by omega
  rw [hidx]
  cases hs : graphicalStep 3 (padRight z a) u i <;> simp

/-- Every site `i ≤ nextRightBoundary3 z a u` is non-unknown after one `n = 3` step from
`padRight z a`. -/
theorem graphicalStep3_padRight_ne_unknown (z : ℕ → Bool) (a : ℤ) (u : NoiseLayer)
    {i : ℤ} (hi : i ≤ nextRightBoundary3 z a u) :
    graphicalStep 3 (padRight z a) u i ≠ .unknown := by
  by_cases hi_le2 : i ≤ a - 2
  · simp only [graphicalStep_apply]
    cases hui : u i
    · simp
    · simp
    · simp only [envelopeLocalFn_openSite, windowAt_apply]
      have hw : ∀ k : Fin 3, padRight z a (i + (k.1 : ℤ)) ≠ .unknown := fun k ↦ by
        rw [padRight_ne_unknown_iff]; have := k.2; omega
      split_ifs with h0 h1
      · simp
      · simp
      · exfalso; apply h0; intro k
        cases hk : padRight z a (i + (k.1 : ℤ)) with
        | zero => rfl
        | one => exact absurd hk (fun heq ↦ h1 ⟨k, heq⟩)
        | unknown => exact absurd hk (hw k)
  · have hi_ge1 : a - 1 ≤ i := by omega
    have hnot1 : ¬ (z 1 = false ∧ z 0 = false ∧ u (a - 1) = .openSite) := by
      intro hbad
      have ha' : nextRightBoundary3 z a u = a - 2 := by
        rw [nextRightBoundary3_def, ite_eq_left hbad]
      omega
    by_cases him1 : i = a - 1
    · simp only [graphicalStep_apply, him1]
      cases hum1 : u (a - 1) with
      | forceZero => simp
      | forceOne => simp
      | openSite =>
        have hz : z 1 = true ∨ z 0 = true := by
          by_contra hno; push Not at hno
          exact hnot1 ⟨Bool.eq_false_iff.mpr hno.1, Bool.eq_false_iff.mpr hno.2, hum1⟩
        simp only [envelopeLocalFn_openSite, windowAt_apply]
        have h1 : ∃ k : Fin 3, padRight z a (a - 1 + (k.1 : ℤ)) = .one := by
          rcases hz with h1' | h0'
          · exact ⟨0, by rw [padRight_of_le (by omega)]; simp [h1']⟩
          · exact ⟨1, by rw [padRight_of_le (by omega)]; simp [h0']⟩
        have hnot0 : ¬ ∀ k : Fin 3, padRight z a (a - 1 + (k.1 : ℤ)) = .zero := fun hall ↦ by
          rcases h1 with ⟨k, hk⟩
          have hk0 := hall k; rw [hk] at hk0; simp at hk0
        rw [ite_eq_right hnot0, ite_eq_left h1]; simp
    · have hi_ge0 : a ≤ i := by omega
      have hnot2 : ¬ (z 0 = false ∧ u a = .openSite) := by
        intro hbad
        have ha' : nextRightBoundary3 z a u = a - 1 := by
          rw [nextRightBoundary3_def, ite_eq_right hnot1, ite_eq_left hbad]
        omega
      by_cases hia : i = a
      · simp only [graphicalStep_apply, hia]
        cases hua : u a with
        | forceZero => simp
        | forceOne => simp
        | openSite =>
          have hz0 : z 0 = true := by
            by_contra hf; exact hnot2 ⟨Bool.eq_false_iff.mpr hf, hua⟩
          simp only [envelopeLocalFn_openSite, windowAt_apply]
          have h1 : ∃ k : Fin 3, padRight z a (a + (k.1 : ℤ)) = .one := ⟨0, by simp [hz0]⟩
          have hnot0 : ¬ ∀ k : Fin 3, padRight z a (a + (k.1 : ℤ)) = .zero := fun hall ↦ by
            have := hall 0; simp [hz0] at this
          rw [ite_eq_right hnot0, ite_eq_left h1]; simp
      · have hi_gt : a + 1 ≤ i := by omega
        have hex : ∃ k : ℕ, u (a + 1 + (k : ℤ)) = .openSite := by
          by_contra hno
          have ha' : nextRightBoundary3 z a u = a := by
            rw [nextRightBoundary3_def, ite_eq_right hnot1, ite_eq_right hnot2, dite_eq_right hno]
          omega
        have ha' : nextRightBoundary3 z a u = a + (Nat.find hex : ℤ) := by
          rw [nextRightBoundary3_def, ite_eq_right hnot1, ite_eq_right hnot2, dite_eq_left hex]
        have hidx_lt : (i - (a + 1)).toNat < Nat.find hex := by omega
        have hne : u i ≠ .openSite := by
          have hm := Nat.find_min hex hidx_lt
          convert hm using 2; omega
        simp only [graphicalStep_apply]
        cases hui : u i
        · simp
        · simp
        · exact absurd hui hne

/-- Exact equality `padRight (nextBoundarySeq3 z a u a') a' i = graphicalStep 3 (padRight z a) u i`
for all `i ≤ nextRightBoundary3 z a u`. -/
theorem padRight_nextBoundary3_eq_graphicalStep (z : ℕ → Bool) (a : ℤ) (u : NoiseLayer)
    {i : ℤ} (hi : i ≤ nextRightBoundary3 z a u) :
    padRight (nextBoundarySeq3 z a u (nextRightBoundary3 z a u))
        (nextRightBoundary3 z a u) i =
      graphicalStep 3 (padRight z a) u i :=
  envelopeLe_ne_unknown_eq
    (padRight_nextBoundary_le_graphicalStep3 z a u (nextRightBoundary3 z a u) i hi)
    (graphicalStep3_padRight_ne_unknown z a u hi)

/-- The updated boundary satisfies `a - 2 ≤ nextRightBoundary3 z a u`. -/
theorem nextRightBoundary3_ge_sub_two (z : ℕ → Bool) (a : ℤ) (u : NoiseLayer) :
    a - 2 ≤ nextRightBoundary3 z a u := by
  rw [nextRightBoundary3_def]
  by_cases h1 : z 1 = false ∧ z 0 = false ∧ u (a - 1) = .openSite
  · rw [ite_eq_left h1]
  · rw [ite_eq_right h1]
    by_cases h2 : z 0 = false ∧ u a = .openSite
    · rw [ite_eq_left h2]; omega
    · rw [ite_eq_right h2]
      by_cases hex : ∃ k : ℕ, u (a + 1 + (k : ℤ)) = .openSite
      · rw [dite_eq_left hex]; omega
      · rw [dite_eq_right hex]; omega

/-- Exact formula for `nextRightBoundary3` given the first `k : ℕ` with `u (a + 1 + k) = .openSite`.
-/
theorem nextRightBoundary3_of_firstOpen {z : ℕ → Bool} {a : ℤ} {u : NoiseLayer} {k : ℕ}
    (hprev : ∀ m < k, u (a + 1 + (m : ℤ)) ≠ .openSite) (hk : u (a + 1 + (k : ℤ)) = .openSite) :
    nextRightBoundary3 z a u =
      if z 1 = false ∧ z 0 = false ∧ u (a - 1) = .openSite then a - 2
      else if z 0 = false ∧ u a = .openSite then a - 1
      else a + (k : ℤ) := by
  have hex : ∃ m : ℕ, u (a + 1 + (m : ℤ)) = .openSite := ⟨k, hk⟩
  have hfind : Nat.find hex = k := by
    refine le_antisymm (Nat.find_min' hex hk) ?_
    by_contra hlt
    exact hprev (Nat.find hex) (not_le.mp hlt) (Nat.find_spec hex)
  rw [nextRightBoundary3_def]
  by_cases h1 : z 1 = false ∧ z 0 = false ∧ u (a - 1) = .openSite
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : z 0 = false ∧ u a = .openSite
    · rw [ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_right h2, dite_eq_left hex, hfind]

/-- Modified right boundary position $\tilde{j}_t = a + \mathrm{modOffset}_3(z_2, z_1, z_0)$ for
`n = 3`. -/
noncomputable def modPos3 (z : ℕ → Bool) (a : ℤ) : ℝ :=
  (a : ℝ) + (modOffset3 (toEnvelope (z 2)) (toEnvelope (z 1)) (toEnvelope (z 0)) : ℝ)

theorem modPos3_def (z : ℕ → Bool) (a : ℤ) :
    modPos3 z a =
      (a : ℝ) + (modOffset3 (toEnvelope (z 2)) (toEnvelope (z 1)) (toEnvelope (z 0)) : ℝ) := by
  exact rfl

theorem modPos3_eq (z : ℕ → Bool) (a : ℤ) :
    modPos3 z a =
      (a : ℝ) + (modOffset3 (toEnvelope (z 2)) (toEnvelope (z 1)) (toEnvelope (z 0)) : ℝ) := by
  exact rfl

/-- One-step modified boundary increment $\tilde{j}_{t+1} - \tilde{j}_t$ for `n = 3`. -/
noncomputable def n3StepInc (z : ℕ → Bool) (a : ℤ) (u : NoiseLayer) : ℝ :=
  let a' := nextRightBoundary3 z a u
  modPos3 (nextBoundarySeq3 z a u a') a' - modPos3 z a

theorem n3StepInc_def (z : ℕ → Bool) (a : ℤ) (u : NoiseLayer) :
    n3StepInc z a u =
      let a' := nextRightBoundary3 z a u
      modPos3 (nextBoundarySeq3 z a u a') a' - modPos3 z a := by
  exact rfl

/-- Spatial translation invariance of `n3StepInc`. -/
theorem n3StepInc_shift (z : ℕ → Bool) (a : ℤ) (u : NoiseLayer) :
    n3StepInc z a u = n3StepInc z 0 (fun i ↦ u (i + a)) := by
  have hstep : ∀ i : ℤ,
      graphicalStep 3 (padRight z a) u (i + a) =
        graphicalStep 3 (padRight z 0) (fun j ↦ u (j + a)) i := by
    intro i
    simp only [graphicalStep_apply]
    congr 1; funext k
    simp only [windowAt_apply, padRight_apply]
    by_cases hi : i + (k.1 : ℤ) ≤ 0
    · have hi' : i + a + (k.1 : ℤ) ≤ a := by omega
      rw [ite_eq_left hi', ite_eq_left hi]; congr 2; omega
    · have hi' : ¬ (i + a + (k.1 : ℤ) ≤ a) := by omega
      rw [ite_eq_right hi', ite_eq_right hi]
  have hex_iff : (∃ k : ℕ, u (a + 1 + (k : ℤ)) = .openSite) ↔
      (∃ k : ℕ, u (0 + 1 + (k : ℤ) + a) = .openSite) := by
    constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨k, ?_⟩
    · convert hk using 2; omega
    · convert hk using 2; omega
  have ha' : nextRightBoundary3 z a u =
      a + nextRightBoundary3 z 0 (fun j ↦ u (j + a)) := by
    rw [nextRightBoundary3_def, nextRightBoundary3_def]
    have hum1 : u (a - 1) = u (0 - 1 + a) := by congr 1; omega
    have hua : u a = u (0 + a) := by simp
    rw [hum1, hua]
    by_cases h1 : z 1 = false ∧ z 0 = false ∧ u (0 - 1 + a) = .openSite
    · rw [ite_eq_left h1, ite_eq_left h1]; omega
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : z 0 = false ∧ u (0 + a) = .openSite
      · rw [ite_eq_left h2, ite_eq_left h2]; omega
      · rw [ite_eq_right h2, ite_eq_right h2]
        by_cases hex : ∃ k : ℕ, u (a + 1 + (k : ℤ)) = .openSite
        · have hex0 : ∃ k : ℕ, u (0 + 1 + (k : ℤ) + a) = .openSite := hex_iff.mp hex
          rw [dite_eq_left hex, dite_eq_left hex0]
          have hfind : Nat.find hex = Nat.find hex0 := by
            refine le_antisymm (Nat.find_min' hex ?_) (Nat.find_min' hex0 ?_)
            · convert Nat.find_spec hex0 using 2; omega
            · convert Nat.find_spec hex using 2; omega
          rw [hfind]; omega
        · have hex0 : ¬ ∃ k : ℕ, u (0 + 1 + (k : ℤ) + a) = .openSite :=
            fun h ↦ hex (hex_iff.mpr h)
          rw [dite_eq_right hex, dite_eq_right hex0]; omega
  have hz' : nextBoundarySeq3 z a u (nextRightBoundary3 z a u) =
      nextBoundarySeq3 z 0 (fun j ↦ u (j + a)) (nextRightBoundary3 z 0 (fun j ↦ u (j + a))) := by
    funext m
    simp only [nextBoundarySeq3_apply]
    rw [ha']
    have harg : a + nextRightBoundary3 z 0 (fun j ↦ u (j + a)) - (m : ℤ) =
        (nextRightBoundary3 z 0 (fun j ↦ u (j + a)) - (m : ℤ)) + a := by omega
    rw [harg, hstep]
  simp only [n3StepInc_def, modPos3_eq]
  rw [hz', ha', Int.cast_add, Int.cast_zero]
  ring

/-- Uniform deterministic lower bound `-3 ≤ n3StepInc z a u` for `n = 3`. -/
theorem n3_step_ge_neg_three (z : ℕ → Bool) (a : ℤ) (u : NoiseLayer) :
    -(3 : ℝ) ≤ n3StepInc z a u := by
  simp only [n3StepInc_def, modPos3_eq]
  set a' := nextRightBoundary3 z a u
  set z' := nextBoundarySeq3 z a u a'
  have hnew : -(2 : ℝ) ≤
      (modOffset3 (toEnvelope (z' 2)) (toEnvelope (z' 1)) (toEnvelope (z' 0)) : ℝ) := by
    exact_mod_cast modOffset3_ge_neg_two _ _ _
  have hold :
      (modOffset3 (toEnvelope (z 2)) (toEnvelope (z 1)) (toEnvelope (z 0)) : ℝ) ≤ 0 := by
    exact_mod_cast modOffset3_le_zero _ _ _
  by_cases ha_ge0 : a ≤ a'
  · have ha_cast : (a : ℝ) ≤ (a' : ℝ) := Int.cast_le.mpr ha_ge0
    linarith
  · have hz0 : z 0 = false := by
      have hlt : a' < a := not_le.mp ha_ge0
      rw [show a' = nextRightBoundary3 z a u from rfl, nextRightBoundary3_def] at hlt
      by_cases h1 : z 1 = false ∧ z 0 = false ∧ u (a - 1) = .openSite
      · exact h1.2.1
      · rw [ite_eq_right h1] at hlt
        by_cases h2 : z 0 = false ∧ u a = .openSite
        · exact h2.1
        · rw [ite_eq_right h2] at hlt
          by_cases hex : ∃ k : ℕ, u (a + 1 + (k : ℤ)) = .openSite
          · rw [dite_eq_left hex] at hlt; omega
          · rw [dite_eq_right hex] at hlt; omega
    have hold_neg1 :
        (modOffset3 (toEnvelope (z 2)) (toEnvelope (z 1)) (toEnvelope (z 0)) : ℝ) ≤ -1 := by
      rw [hz0, toEnvelope_false]
      cases z 2 <;> cases z 1 <;> norm_num
    have ha_ge : a - 2 ≤ a' := nextRightBoundary3_ge_sub_two z a u
    have ha_cast : (a : ℝ) - 2 ≤ (a' : ℝ) := by exact_mod_cast ha_ge
    linarith

/-- Deterministic bound `|n3StepInc z a u| ≤ k + 4` when the first `.openSite` to the right of
`a` occurs at `a + 1 + k`. -/
theorem n3StepInc_abs_le_of_firstOpen {z : ℕ → Bool} {a : ℤ} {u : NoiseLayer} {k : ℕ}
    (hprev : ∀ m < k, u (a + 1 + (m : ℤ)) ≠ .openSite) (hk : u (a + 1 + (k : ℤ)) = .openSite) :
    |n3StepInc z a u| ≤ (k : ℝ) + 4 := by
  have hlow : -(3 : ℝ) ≤ n3StepInc z a u := n3_step_ge_neg_three z a u
  have ha' : nextRightBoundary3 z a u ≤ a + (k : ℤ) := by
    rw [nextRightBoundary3_of_firstOpen hprev hk]
    split_ifs <;> omega
  have hup : n3StepInc z a u ≤ (k : ℝ) + 2 := by
    simp only [n3StepInc_def, modPos3_eq]
    have h1 :
        (modOffset3 (toEnvelope (nextBoundarySeq3 z a u (nextRightBoundary3 z a u) 2))
          (toEnvelope (nextBoundarySeq3 z a u (nextRightBoundary3 z a u) 1))
          (toEnvelope (nextBoundarySeq3 z a u (nextRightBoundary3 z a u) 0)) : ℝ) ≤ 0 := by
      exact_mod_cast modOffset3_le_zero _ _ _
    have h2 : -(2 : ℝ) ≤
        (modOffset3 (toEnvelope (z 2)) (toEnvelope (z 1)) (toEnvelope (z 0)) : ℝ) := by
      exact_mod_cast modOffset3_ge_neg_two _ _ _
    have h3 : (nextRightBoundary3 z a u : ℝ) ≤ (a : ℝ) + (k : ℝ) := by exact_mod_cast ha'
    linarith
  rw [abs_le]; constructor <;> linarith

/-- Effective first-open base index `b = if z 0 then 0 else if z 1 then -1 else -2` for
right-padded `n = 3` walks. -/
def rightBaseN3 (z : ℕ → Bool) : ℤ := if z 0 then 0 else if z 1 then -1 else -2

theorem rightBaseN3_def (z : ℕ → Bool) :
    rightBaseN3 z = if z 0 then 0 else if z 1 then -1 else -2 := by
  exact rfl

/-- On `firstOpenSet (rightBaseN3 z) k`, `nextRightBoundary3 z 0 u` always equals
`rightBaseN3 z + k`. -/
theorem nextRightBoundary3_zero_eq_of_firstOpen_rightBase {z : ℕ → Bool} {u : NoiseLayer} {k : ℕ}
    (hu : u ∈ firstOpenSet (rightBaseN3 z) k) :
    nextRightBoundary3 z 0 u = rightBaseN3 z + (k : ℤ) := by
  rw [firstOpenSet_def] at hu
  rcases hu with ⟨hprev, hopen⟩
  cases hz0 : z 0
  · cases hz1 : z 1
    · have hb : rightBaseN3 z = -2 := by simp [rightBaseN3_def, hz0, hz1]
      rw [hb] at hprev hopen ⊢
      cases k with
      | zero =>
        have hum1 : u (-1) = .openSite := by convert hopen using 2; omega
        rw [nextRightBoundary3_def, ite_eq_left (by simp [hz1, hz0, hum1])]; omega
      | succ j =>
        have hum1 : u (-1) ≠ .openSite := by
          have := hprev 0 (by omega); convert this using 2; omega
        cases j with
        | zero =>
          have hu0 : u 0 = .openSite := by convert hopen using 2; omega
          rw [nextRightBoundary3_def, ite_eq_right (by simp [hum1]),
            ite_eq_left (by simp [hz0, hu0])]
          omega
        | succ m =>
          have hu0 : u 0 ≠ .openSite := by
            have := hprev 1 (by omega); convert this using 2; omega
          have hprev' : ∀ r < m, u (0 + 1 + (r : ℤ)) ≠ .openSite := fun r hr ↦ by
            have := hprev (r + 2) (by omega); convert this using 2; omega
          have hopen' : u (0 + 1 + (m : ℤ)) = .openSite := by convert hopen using 2; omega
          rw [nextRightBoundary3_of_firstOpen hprev' hopen', ite_eq_right (by simp [hum1]),
            ite_eq_right (by simp [hu0])]
          omega
    · have hb : rightBaseN3 z = -1 := by simp [rightBaseN3_def, hz0, hz1]
      rw [hb] at hprev hopen ⊢
      cases k with
      | zero =>
        have hu0 : u 0 = .openSite := by convert hopen using 2; omega
        rw [nextRightBoundary3_def, ite_eq_right (by simp [hz1]),
          ite_eq_left (by simp [hz0, hu0])]
        omega
      | succ j =>
        have hu0 : u 0 ≠ .openSite := by
          have := hprev 0 (by omega); convert this using 2; omega
        have hprev' : ∀ r < j, u (0 + 1 + (r : ℤ)) ≠ .openSite := fun r hr ↦ by
          have := hprev (r + 1) (by omega); convert this using 2; omega
        have hopen' : u (0 + 1 + (j : ℤ)) = .openSite := by convert hopen using 2; omega
        rw [nextRightBoundary3_of_firstOpen hprev' hopen', ite_eq_right (by simp [hz1]),
          ite_eq_right (by simp [hu0])]
        omega
  · have hb : rightBaseN3 z = 0 := by simp [rightBaseN3_def, hz0]
    rw [hb] at hprev hopen ⊢
    rw [nextRightBoundary3_of_firstOpen hprev hopen, ite_eq_right (by simp [hz0]),
      ite_eq_right (by simp [hz0])]

/-- Deterministic bound `|n3StepInc z 0 u| ≤ k + 4` on `firstOpenSet (rightBaseN3 z) k`. -/
theorem n3StepInc_abs_le_of_firstOpen_rightBase {z : ℕ → Bool} {u : NoiseLayer} {k : ℕ}
    (hu : u ∈ firstOpenSet (rightBaseN3 z) k) :
    |n3StepInc z 0 u| ≤ (k : ℝ) + 4 := by
  have ha' := nextRightBoundary3_zero_eq_of_firstOpen_rightBase hu
  have hb_le : rightBaseN3 z ≤ 0 := by
    rw [rightBaseN3_def]; split_ifs <;> omega
  have hlow : -(3 : ℝ) ≤ n3StepInc z 0 u := n3_step_ge_neg_three z 0 u
  have hup : n3StepInc z 0 u ≤ (k : ℝ) + 2 := by
    simp only [n3StepInc_def, modPos3_eq, Int.cast_zero, zero_add]
    have h1 :
        (modOffset3 (toEnvelope (nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 2))
          (toEnvelope (nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 1))
          (toEnvelope (nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 0)) : ℝ) ≤ 0 := by
      exact_mod_cast modOffset3_le_zero _ _ _
    have h2 : -(2 : ℝ) ≤
        (modOffset3 (toEnvelope (z 2)) (toEnvelope (z 1)) (toEnvelope (z 0)) : ℝ) := by
      exact_mod_cast modOffset3_ge_neg_two _ _ _
    have h3 : (nextRightBoundary3 z 0 u : ℝ) ≤ (k : ℝ) := by exact_mod_cast ha'.le.trans (by omega)
    linarith
  rw [abs_le]; constructor <;> linarith

end RightPaddedN3

/-! ### Part 2: Second-Moment Bound, Integrability, and Shift Invariance (`n = 3`) -/

section SecondMomentN3

/-- Uniform upper bound on the second moment of the `n = 3` modified boundary increment. -/
noncomputable def secondMomentBoundN3 (ε₀ ε₁ : ℝ) : ℝ :=
  ∑' k : ℕ, ((k : ℝ) + 4) ^ 2 * (1 - rParam ε₀ ε₁) ^ k * rParam ε₀ ε₁

theorem secondMomentBoundN3_def (ε₀ ε₁ : ℝ) :
    secondMomentBoundN3 ε₀ ε₁ =
      ∑' k : ℕ, ((k : ℝ) + 4) ^ 2 * (1 - rParam ε₀ ε₁) ^ k * rParam ε₀ ε₁ := by
  exact rfl

/-- Summability of the geometric-polynomial series bounding `secondMomentBoundN3`. -/
theorem summable_secondMomentBoundN3 {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : 0 < rParam ε₀ ε₁) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 4) ^ 2 * (1 - rParam ε₀ ε₁) ^ k * rParam ε₀ ε₁) :=
  summable_quad_geom_mul_r h hr (K := 4) (by norm_num)

/-- Measurability of `nextRightBoundary3 z a` on `NoiseLayer`. -/
theorem measurable_nextRightBoundary3 (z : ℕ → Bool) (a : ℤ) :
    Measurable (fun u : NoiseLayer ↦ nextRightBoundary3 z a u) := by
  have hcond1_meas :
      MeasurableSet {u : NoiseLayer | z 1 = false ∧ z 0 = false ∧ u (a - 1) = .openSite} := by
    by_cases hz : z 1 = false ∧ z 0 = false
    · have : {u : NoiseLayer | z 1 = false ∧ z 0 = false ∧ u (a - 1) = .openSite} =
          {u : NoiseLayer | u (a - 1) = .openSite} := by ext u; simp [hz]
      rw [this]; exact measurableSet_coord_eq (a - 1) .openSite
    · have : {u : NoiseLayer | z 1 = false ∧ z 0 = false ∧ u (a - 1) = .openSite} = ∅ := by
        ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h0, _⟩; exact hz ⟨h1, h0⟩
      rw [this]; exact MeasurableSet.empty
  have hcond2_meas : MeasurableSet {u : NoiseLayer | z 0 = false ∧ u a = .openSite} := by
    by_cases hz : z 0 = false
    · have : {u : NoiseLayer | z 0 = false ∧ u a = .openSite} =
          {u : NoiseLayer | u a = .openSite} := by ext u; simp [hz]
      rw [this]; exact measurableSet_coord_eq a .openSite
    · have : {u : NoiseLayer | z 0 = false ∧ u a = .openSite} = ∅ := by ext u; simp [hz]
      rw [this]; exact MeasurableSet.empty
  have hzero_fn : Measurable (fun u : NoiseLayer ↦
      if z 1 = false ∧ z 0 = false ∧ u (a - 1) = .openSite then a - 2
      else if z 0 = false ∧ u a = .openSite then a - 1
      else a) :=
    Measurable.ite hcond1_meas measurable_const
      (Measurable.ite hcond2_meas measurable_const measurable_const)
  have htail_fn : ∀ k : ℕ, Measurable (fun u : NoiseLayer ↦
      if z 1 = false ∧ z 0 = false ∧ u (a - 1) = .openSite then a - 2
      else if z 0 = false ∧ u a = .openSite then a - 1
      else a + (k : ℤ)) := fun k ↦
    Measurable.ite hcond1_meas measurable_const
      (Measurable.ite hcond2_meas measurable_const measurable_const)
  have hmeas : ∀ m : ℤ,
      MeasurableSet ((fun u : NoiseLayer ↦ nextRightBoundary3 z a u) ⁻¹' {m}) := by
    intro m
    have heq : (fun u : NoiseLayer ↦ nextRightBoundary3 z a u) ⁻¹' {m} =
        (noOpenSet a ∩ {u : NoiseLayer |
            (if z 1 = false ∧ z 0 = false ∧ u (a - 1) = .openSite then a - 2
             else if z 0 = false ∧ u a = .openSite then a - 1 else a) = m}) ∪
          ⋃ k : ℕ, firstOpenSet a k ∩ {u : NoiseLayer |
            (if z 1 = false ∧ z 0 = false ∧ u (a - 1) = .openSite then a - 2
             else if z 0 = false ∧ u a = .openSite then a - 1 else a + (k : ℤ)) = m} := by
      ext u
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_iUnion, Set.mem_singleton_iff, noOpenSet_def, firstOpenSet_def]
      by_cases hno : ∀ k : ℕ, u (a + 1 + (k : ℤ)) ≠ .openSite
      · have hnotex : ¬ ∃ k : ℕ, u (a + 1 + (k : ℤ)) = .openSite :=
          fun ⟨k, hk⟩ ↦ hno k hk
        constructor
        · intro hm; left; refine ⟨hno, ?_⟩; simpa [nextRightBoundary3_def, hnotex] using hm
        · rintro (⟨_, hm⟩ | ⟨k, ⟨_, hk⟩, _⟩)
          · simpa [nextRightBoundary3_def, hnotex] using hm
          · exact absurd hk (hno k)
      · have hex : ∃ k : ℕ, u (a + 1 + (k : ℤ)) = .openSite := by push Not at hno; exact hno
        let k₀ := Nat.find hex
        have hk₀_prev : ∀ j < k₀, u (a + 1 + (j : ℤ)) ≠ .openSite :=
          fun j hj ↦ Nat.find_min hex hj
        have hk₀_eq : u (a + 1 + (k₀ : ℤ)) = .openSite := Nat.find_spec hex
        have huniq : ∀ k : ℕ,
            ((∀ j < k, u (a + 1 + (j : ℤ)) ≠ .openSite) ∧ u (a + 1 + (k : ℤ)) = .openSite) ↔
              k = k₀ := by
          intro k
          refine ⟨fun ⟨hp, he⟩ ↦ ?_, fun hkk ↦ hkk ▸ ⟨hk₀_prev, hk₀_eq⟩⟩
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hk₀_prev k hlt he
          · exact hp k₀ hgt hk₀_eq
        simp only [hno, false_and, false_or, huniq, exists_eq_left]
        rw [nextRightBoundary3_of_firstOpen hk₀_prev hk₀_eq]
    rw [heq]
    exact ((measurableSet_noOpenSet a).inter (hzero_fn (measurableSet_singleton m))).union
      (MeasurableSet.iUnion fun k ↦
        (measurableSet_firstOpenSet a k).inter ((htail_fn k) (measurableSet_singleton m)))
  exact measurable_to_countable fun u ↦ hmeas (nextRightBoundary3 z a u)

/-- Measurability of `n3StepInc z a` on `NoiseLayer`. -/
theorem measurable_n3StepInc (z : ℕ → Bool) (a : ℤ) :
    Measurable (fun u : NoiseLayer ↦ n3StepInc z a u) := by
  let proj : NoiseLayer → ℤ × NoiseLayer := fun u ↦ (nextRightBoundary3 z a u, u)
  have hproj : Measurable proj := (measurable_nextRightBoundary3 z a).prodMk measurable_id
  let eval : ℤ × NoiseLayer → ℝ := fun p ↦
    let z' : ℕ → Bool := nextBoundarySeq3 z a p.2 p.1
    modPos3 z' p.1 - modPos3 z a
  have heq : (fun u : NoiseLayer ↦ n3StepInc z a u) = eval ∘ proj :=
    funext fun u ↦ by simp [n3StepInc_def, eval, proj]
  rw [heq]
  refine Measurable.comp ?_ hproj
  refine measurable_of_countable_fst fun m ↦ ?_
  have hm : ∀ k : ℕ, Measurable (fun u : NoiseLayer ↦ nextBoundarySeq3 z a u m k) := by
    intro k
    have hfun : (fun u : NoiseLayer ↦ nextBoundarySeq3 z a u m k) =
        (fun s : EnvelopeState ↦ decide (s = .one)) ∘
          (fun x : ℤ → EnvelopeState ↦ x (m - (k : ℤ))) ∘
          (fun u : NoiseLayer ↦ graphicalStep 3 (padRight z a) u) := by
      funext u; simp [nextBoundarySeq3_apply]
    rw [hfun]
    exact (measurable_of_countable (fun s : EnvelopeState ↦ decide (s = .one))).comp
      ((measurable_pi_apply (m - (k : ℤ))).comp
        ((measurable_graphicalStep 3).comp (measurable_const.prodMk measurable_id)))
  have heval_eq : (fun u : NoiseLayer ↦ eval (m, u)) =
      (fun q : Bool × Bool × Bool ↦
        (m : ℝ) + (modOffset3 (toEnvelope q.1) (toEnvelope q.2.1) (toEnvelope q.2.2) : ℝ) -
          modPos3 z a) ∘
        (fun u ↦ (nextBoundarySeq3 z a u m 2,
          nextBoundarySeq3 z a u m 1, nextBoundarySeq3 z a u m 0)) := by
    funext u; dsimp only [eval, Function.comp_apply]; rw [modPos3_eq]
  rw [heval_eq]
  exact (measurable_of_countable (fun q : Bool × Bool × Bool ↦
    (m : ℝ) + (modOffset3 (toEnvelope q.1) (toEnvelope q.2.1) (toEnvelope q.2.2) : ℝ) -
      modPos3 z a)).comp
    ((hm 2).prodMk ((hm 1).prodMk (hm 0)))

/-- Uniform integrability of `n3StepInc z a ^ 2` under `noiseLayerMeasure` when `r > 0`. -/
theorem integrable_n3StepInc_sq {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : 0 < rParam ε₀ ε₁) (z : ℕ → Bool) (a : ℤ) :
    Integrable (fun u : NoiseLayer ↦ n3StepInc z a u ^ 2) (noiseLayerMeasure ε₀ ε₁ h) := by
  let P := noiseLayerMeasure ε₀ ε₁ h
  have hmeas : AEStronglyMeasurable (fun u : NoiseLayer ↦ n3StepInc z a u ^ 2) P :=
    ((measurable_n3StepInc z a).pow_const 2).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  have hcompl : (⋃ k : ℕ, firstOpenSet a k) =ᵐ[P] Set.univ := by
    rw [iUnion_firstOpenSet_eq_compl_noOpenSet, Filter.eventuallyEqSet_univ,
      MeasureTheory.mem_ae_iff, compl_compl]
    exact noiseLayerMeasure_noOpenSet_eq_zero h hr a
  calc ∫⁻ u, ‖n3StepInc z a u ^ 2‖ₑ ∂P
      = ∫⁻ u in Set.univ, ‖n3StepInc z a u ^ 2‖ₑ ∂P := by rw [setLIntegral_univ]
    _ = ∫⁻ u in ⋃ k : ℕ, firstOpenSet a k, ‖n3StepInc z a u ^ 2‖ₑ ∂P :=
        setLIntegral_congr hcompl.symm
    _ = ∑' k : ℕ, ∫⁻ u in firstOpenSet a k, ‖n3StepInc z a u ^ 2‖ₑ ∂P :=
        lintegral_iUnion (measurableSet_firstOpenSet a) (pairwise_disjoint_firstOpenSet a) _
    _ ≤ ∑' k : ℕ,
          ENNReal.ofReal (((k : ℝ) + 4) ^ 2 * (1 - rParam ε₀ ε₁) ^ k * rParam ε₀ ε₁) := by
        refine tsum_le_tsum fun k ↦ ?_
        have hbound : ∀ u ∈ firstOpenSet a k,
            ‖n3StepInc z a u ^ 2‖ₑ ≤ ENNReal.ofReal (((k : ℝ) + 4) ^ 2) := by
          intro u hu
          rw [firstOpenSet_def] at hu
          have habs := n3StepInc_abs_le_of_firstOpen (z := z) hu.1 hu.2
          have hsq : n3StepInc z a u ^ 2 ≤ ((k : ℝ) + 4) ^ 2 := by
            nlinarith [sq_abs (n3StepInc z a u), abs_nonneg (n3StepInc z a u)]
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal hsq
        calc ∫⁻ u in firstOpenSet a k, ‖n3StepInc z a u ^ 2‖ₑ ∂P
            ≤ ∫⁻ _u in firstOpenSet a k, ENNReal.ofReal (((k : ℝ) + 4) ^ 2) ∂P :=
              setLIntegral_mono' (measurableSet_firstOpenSet a k) hbound
          _ = ENNReal.ofReal (((k : ℝ) + 4) ^ 2) * P (firstOpenSet a k) :=
              setLIntegral_const _ _
          _ = ENNReal.ofReal (((k : ℝ) + 4) ^ 2 * (1 - rParam ε₀ ε₁) ^ k * rParam ε₀ ε₁) := by
              have hP : P (firstOpenSet a k) =
                  ENNReal.ofReal ((1 - rParam ε₀ ε₁) ^ k * rParam ε₀ ε₁) := by
                rw [← noiseLayerMeasure_firstOpenSet_real h a k, Measure.real_def,
                  ENNReal.ofReal_toReal (measure_ne_top P _)]
              rw [hP, ← ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
    _ = ENNReal.ofReal (secondMomentBoundN3 ε₀ ε₁) := by
        rw [secondMomentBoundN3_def,
          ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by
            have : 0 ≤ 1 - rParam ε₀ ε₁ := by linarith [rParam_le_one h]
            positivity) (summable_secondMomentBoundN3 h hr)]
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- Uniform second-moment bound `E[(Δj̃)^2] ≤ secondMomentBoundN3 ε₀ ε₁` for all `(z, a)`. -/
theorem integral_n3StepInc_sq_le {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : 0 < rParam ε₀ ε₁) (z : ℕ → Bool) (a : ℤ) :
    ∫ u, n3StepInc z a u ^ 2 ∂(noiseLayerMeasure ε₀ ε₁ h) ≤ secondMomentBoundN3 ε₀ ε₁ := by
  let P := noiseLayerMeasure ε₀ ε₁ h
  have hint := integrable_n3StepInc_sq h hr z a
  have hcompl : (⋃ k : ℕ, firstOpenSet a k) =ᵐ[P] Set.univ := by
    rw [iUnion_firstOpenSet_eq_compl_noOpenSet, Filter.eventuallyEqSet_univ,
      MeasureTheory.mem_ae_iff, compl_compl]
    exact noiseLayerMeasure_noOpenSet_eq_zero h hr a
  have hdecomp : ∫ u, n3StepInc z a u ^ 2 ∂P =
      ∑' k : ℕ, ∫ u in firstOpenSet a k, n3StepInc z a u ^ 2 ∂P := by
    rw [← setIntegral_univ, setIntegral_congr_set hcompl.symm,
      integral_iUnion (measurableSet_firstOpenSet a) (pairwise_disjoint_firstOpenSet a)
        hint.integrableOn]
  have hterm_le : ∀ k : ℕ,
      ∫ u in firstOpenSet a k, n3StepInc z a u ^ 2 ∂P ≤
        ((k : ℝ) + 4) ^ 2 * (1 - rParam ε₀ ε₁) ^ k * rParam ε₀ ε₁ := by
    intro k
    have hconst : IntegrableOn (fun _ : NoiseLayer ↦ ((k : ℝ) + 4) ^ 2)
        (firstOpenSet a k) P :=
      integrableOn_const (hs := measure_ne_top P _)
    calc ∫ u in firstOpenSet a k, n3StepInc z a u ^ 2 ∂P
        ≤ ∫ _u in firstOpenSet a k, ((k : ℝ) + 4) ^ 2 ∂P :=
          setIntegral_mono_on hint.integrableOn hconst (measurableSet_firstOpenSet a k)
            (fun u hu ↦ by
                rw [firstOpenSet_def] at hu
                have habs := n3StepInc_abs_le_of_firstOpen (z := z) hu.1 hu.2
                nlinarith [sq_abs (n3StepInc z a u), abs_nonneg (n3StepInc z a u)])
      _ = ((k : ℝ) + 4) ^ 2 * (1 - rParam ε₀ ε₁) ^ k * rParam ε₀ ε₁ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, noiseLayerMeasure_firstOpenSet_real h a k,
            mul_assoc]
  rw [hdecomp, secondMomentBoundN3_def]
  refine Summable.tsum_le_tsum hterm_le ?_ (summable_secondMomentBoundN3 h hr)
  exact Summable.of_nonneg_of_le (fun k ↦ setIntegral_nonneg (measurableSet_firstOpenSet a k)
    (fun _ _ ↦ sq_nonneg _)) hterm_le (summable_secondMomentBoundN3 h hr)

/-- First-moment integrability of `n3StepInc z a` under `noiseLayerMeasure` when `r > 0`. -/
theorem integrable_n3StepInc {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : 0 < rParam ε₀ ε₁) (z : ℕ → Bool) (a : ℤ) :
    Integrable (fun u : NoiseLayer ↦ n3StepInc z a u) (noiseLayerMeasure ε₀ ε₁ h) := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add (integrable_n3StepInc_sq h hr z a))
    (measurable_n3StepInc z a).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, Pi.add_apply]
  nlinarith [sq_nonneg (|n3StepInc z a u| - 1), sq_abs (n3StepInc z a u)]

/-- Spatial translation invariance of the expected 1-step increment `E[n3StepInc z a]`. -/
theorem integral_n3StepInc_eq_zero {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (_hr : 0 < rParam ε₀ ε₁) (z : ℕ → Bool) (a : ℤ) :
    ∫ u, n3StepInc z a u ∂(noiseLayerMeasure ε₀ ε₁ h) =
      ∫ u, n3StepInc z 0 u ∂(noiseLayerMeasure ε₀ ε₁ h) := by
  have hshift_meas : Measurable (fun u : NoiseLayer ↦ fun i ↦ u (i + a)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i + a)
  have heq : (fun u : NoiseLayer ↦ n3StepInc z a u) =
      (fun u : NoiseLayer ↦ n3StepInc z 0 u) ∘ (fun u : NoiseLayer ↦ fun i ↦ u (i + a)) :=
    funext (n3StepInc_shift z a)
  rw [heq]
  exact (integral_map hshift_meas.aemeasurable
    (measurable_n3StepInc z 0).aestronglyMeasurable).symm.trans
    (by rw [noiseLayerMeasure_map_shift ε₀ ε₁ h a])

end SecondMomentN3

end Papers.arxiv_2506_18632
