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

public import Papers.arxiv_2506_18632.Defs
public import Papers.arxiv_2506_18632.Bernstein

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Case `n = 2`: Right-Padded Boundary Process, Drift Identities, and Appendix 6.1 Positivity

Formalizes Section 3 and Appendix 6.1 of
Casse–Marcovici–Poutrel (*Ergodicity of the hard-core PCA with a random walk method*,
`arXiv:2506.18632v1`), including the right-padded boundary process `padRight`, modified boundary
position `modPos2`, exact transition drift polynomials, strict positivity on `[0, 1/2]^2 \ {(0, 0)}`
via bivariate Bernstein certificates, the `ERRATA #3` polynomial discrepancy counterexample, and
uniform conditional drift and second-moment bounds. Standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2506_18632

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

/-! ### Part 1: Right-Padded Process and Modified Boundary Position (`n = 2`) -/

section RightPaddedN2

/-- Half-infinite binary configuration padded with `.unknown` to the right of site `a : ℤ`. -/
def padRight (z : ℕ → Bool) (a : ℤ) : ℤ → EnvelopeState :=
  fun i ↦ if i ≤ a then toEnvelope (z (a - i).toNat) else .unknown

theorem padRight_def (z : ℕ → Bool) (a : ℤ) :
    padRight z a = fun i ↦ if i ≤ a then toEnvelope (z (a - i).toNat) else .unknown := by
  exact rfl

@[simp, grind =] theorem padRight_apply (z : ℕ → Bool) (a i : ℤ) :
    padRight z a i = if i ≤ a then toEnvelope (z (a - i).toNat) else .unknown := by
  exact rfl

theorem padRight_of_le {z : ℕ → Bool} {a i : ℤ} (hi : i ≤ a) :
    padRight z a i = toEnvelope (z (a - i).toNat) := ite_eq_left hi

theorem padRight_of_gt {z : ℕ → Bool} {a i : ℤ} (hi : a < i) :
    padRight z a i = .unknown := ite_eq_right (not_le.mpr hi)

theorem padRight_self (z : ℕ → Bool) (a : ℤ) :
    padRight z a a = toEnvelope (z 0) := by simp [padRight_apply]

theorem padRight_sub_one (z : ℕ → Bool) (a : ℤ) :
    padRight z a (a - 1) = toEnvelope (z 1) := by
  rw [padRight_of_le (by omega)]; congr 2; omega

theorem padRight_ne_unknown_iff (z : ℕ → Bool) (a i : ℤ) :
    padRight z a i ≠ .unknown ↔ i ≤ a := by
  by_cases hi : i ≤ a
  · rw [padRight_of_le hi]; exact ⟨fun _ ↦ hi, fun _ ↦ by simp⟩
  · rw [padRight_of_gt (not_le.mp hi)]; exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h hi⟩

/-- New rightmost known boundary site after one `n = 2` envelope step from `padRight z a`. -/
noncomputable def nextRightBoundary2 (z : ℕ → Bool) (a : ℤ) (u : NoiseLayer) : ℤ :=
  if z 0 = false ∧ u a = .openSite then a - 1
  else @dite _ (∃ k : ℕ, u (a + 1 + (k : ℤ)) = .openSite) (Classical.propDecidable _)
    (fun h ↦ a + (Nat.find h : ℤ))
    (fun _ ↦ a)

theorem nextRightBoundary2_def (z : ℕ → Bool) (a : ℤ) (u : NoiseLayer) :
    nextRightBoundary2 z a u =
      if z 0 = false ∧ u a = .openSite then a - 1
      else @dite _ (∃ k : ℕ, u (a + 1 + (k : ℤ)) = .openSite) (Classical.propDecidable _)
        (fun h ↦ a + (Nat.find h : ℤ))
        (fun _ ↦ a) := by
  exact rfl

/-- Updated semi-infinite binary sequence to the left of `a'` after one `n = 2` step. -/
def nextBoundarySeq2 (z : ℕ → Bool) (a : ℤ) (u : NoiseLayer) (a' : ℤ) : ℕ → Bool :=
  fun m ↦ decide (graphicalStep 2 (padRight z a) u (a' - (m : ℤ)) = .one)

theorem nextBoundarySeq2_def (z : ℕ → Bool) (a : ℤ) (u : NoiseLayer) (a' : ℤ) :
    nextBoundarySeq2 z a u a' =
      fun m : ℕ ↦ decide (graphicalStep 2 (padRight z a) u (a' - (m : ℤ)) = .one) := by
  exact rfl

@[simp, grind =] theorem nextBoundarySeq2_apply (z : ℕ → Bool) (a : ℤ) (u : NoiseLayer)
    (a' : ℤ) (m : ℕ) :
    nextBoundarySeq2 z a u a' m =
      decide (graphicalStep 2 (padRight z a) u (a' - (m : ℤ)) = .one) := by
  exact rfl

/-- `padRight (nextBoundarySeq2 z a u a') a'` is bounded above in `≼` by the true 1-step image
`graphicalStep 2 (padRight z a) u` at every site `i ≤ a'`. -/
theorem padRight_nextBoundary_le_graphicalStep (z : ℕ → Bool) (a : ℤ) (u : NoiseLayer)
    (a' i : ℤ) (hi : i ≤ a') :
    padRight (nextBoundarySeq2 z a u a') a' i ≼ graphicalStep 2 (padRight z a) u i := by
  rw [padRight_of_le hi, nextBoundarySeq2_apply]
  have hidx : a' - ((a' - i).toNat : ℤ) = i := by omega
  rw [hidx]
  cases hs : graphicalStep 2 (padRight z a) u i <;> simp

/-- Every site `i ≤ nextRightBoundary2 z a u` is non-unknown after one `n = 2` step from
`padRight z a`. -/
theorem graphicalStep2_padRight_ne_unknown (z : ℕ → Bool) (a : ℤ) (u : NoiseLayer)
    {i : ℤ} (hi : i ≤ nextRightBoundary2 z a u) :
    graphicalStep 2 (padRight z a) u i ≠ .unknown := by
  by_cases hi_lt : i ≤ a - 1
  · simp only [graphicalStep_apply]
    cases hui : u i
    · simp
    · simp
    · simp only [envelopeLocalFn_openSite, windowAt_apply]
      have hw0 : padRight z a (i + ((0 : Fin 2).1 : ℤ)) ≠ .unknown := by
        rw [padRight_ne_unknown_iff]; omega
      have hw1 : padRight z a (i + ((1 : Fin 2).1 : ℤ)) ≠ .unknown := by
        rw [padRight_ne_unknown_iff]; omega
      split_ifs with h0 h1
      · simp
      · simp
      · exfalso; apply h0; intro k; fin_cases k
        · cases h : padRight z a (i + ((0 : Fin 2).1 : ℤ)) with
          | zero => dsimp only; exact h
          | one => exact absurd h (fun heq ↦ h1 ⟨0, heq⟩)
          | unknown => exact absurd h hw0
        · cases h : padRight z a (i + ((1 : Fin 2).1 : ℤ)) with
          | zero => dsimp only; exact h
          | one => exact absurd h (fun heq ↦ h1 ⟨1, heq⟩)
          | unknown => exact absurd h hw1
  · have hi_ge : a ≤ i := by omega
    have hnot : ¬ (z 0 = false ∧ u a = .openSite) := by
      intro hbad
      have ha' : nextRightBoundary2 z a u = a - 1 := by
        rw [nextRightBoundary2_def, ite_eq_left hbad]
      omega
    by_cases hia : i = a
    · simp only [graphicalStep_apply, hia]
      cases hua : u a with
      | forceZero => simp
      | forceOne => simp
      | openSite =>
        have hz0 : z 0 = true := by
          by_contra hf
          exact hnot ⟨Bool.eq_false_iff.mpr hf, hua⟩
        simp only [envelopeLocalFn_openSite, windowAt_apply]
        have h1 : ∃ k : Fin 2, padRight z a (a + (k.1 : ℤ)) = .one :=
          ⟨0, by simp [hz0]⟩
        have hnot0 : ¬ ∀ k : Fin 2, padRight z a (a + (k.1 : ℤ)) = .zero := fun hall ↦ by
          have := hall 0; simp [hz0] at this
        rw [ite_eq_right hnot0, ite_eq_left h1]
        simp
    · have hi_gt : a + 1 ≤ i := by omega
      have hex : ∃ k : ℕ, u (a + 1 + (k : ℤ)) = .openSite := by
        by_contra hno
        have ha' : nextRightBoundary2 z a u = a := by
          rw [nextRightBoundary2_def, ite_eq_right hnot, dite_eq_right hno]
        omega
      have ha' : nextRightBoundary2 z a u = a + (Nat.find hex : ℤ) := by
        rw [nextRightBoundary2_def, ite_eq_right hnot, dite_eq_left hex]
      have hidx_lt : (i - (a + 1)).toNat < Nat.find hex := by omega
      have hne : u i ≠ .openSite := by
        have hm := Nat.find_min hex hidx_lt
        convert hm using 2; omega
      simp only [graphicalStep_apply]
      cases hui : u i
      · simp
      · simp
      · exact absurd hui hne

/-- Exact equality `padRight (nextBoundarySeq2 z a u a') a' i = graphicalStep 2 (padRight z a) u i`
for all `i ≤ nextRightBoundary2 z a u`. -/
theorem padRight_nextBoundary2_eq_graphicalStep (z : ℕ → Bool) (a : ℤ) (u : NoiseLayer)
    {i : ℤ} (hi : i ≤ nextRightBoundary2 z a u) :
    padRight (nextBoundarySeq2 z a u (nextRightBoundary2 z a u))
        (nextRightBoundary2 z a u) i =
      graphicalStep 2 (padRight z a) u i :=
  envelopeLe_ne_unknown_eq
    (padRight_nextBoundary_le_graphicalStep z a u (nextRightBoundary2 z a u) i hi)
    (graphicalStep2_padRight_ne_unknown z a u hi)

/-- The updated boundary satisfies `a - 1 ≤ nextRightBoundary2 z a u`. -/
theorem nextRightBoundary2_ge_sub_one (z : ℕ → Bool) (a : ℤ) (u : NoiseLayer) :
    a - 1 ≤ nextRightBoundary2 z a u := by
  rw [nextRightBoundary2_def]
  by_cases h : z 0 = false ∧ u a = .openSite
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    by_cases hex : ∃ k : ℕ, u (a + 1 + (k : ℤ)) = .openSite
    · rw [dite_eq_left hex]; omega
    · rw [dite_eq_right hex]; omega

/-- Exact formula for `nextRightBoundary2` given the first `k : ℕ` with `u (a + 1 + k) = .openSite`.
-/
theorem nextRightBoundary2_of_firstOpen {z : ℕ → Bool} {a : ℤ} {u : NoiseLayer} {k : ℕ}
    (hprev : ∀ m < k, u (a + 1 + (m : ℤ)) ≠ .openSite) (hk : u (a + 1 + (k : ℤ)) = .openSite) :
    nextRightBoundary2 z a u =
      if z 0 = false ∧ u a = .openSite then a - 1 else a + (k : ℤ) := by
  have hex : ∃ m : ℕ, u (a + 1 + (m : ℤ)) = .openSite := ⟨k, hk⟩
  have hfind : Nat.find hex = k := by
    refine le_antisymm (Nat.find_min' hex hk) ?_
    by_contra hlt
    exact hprev (Nat.find hex) (not_le.mp hlt) (Nat.find_spec hex)
  rw [nextRightBoundary2_def]
  by_cases hcond : z 0 = false ∧ u a = .openSite
  · rw [ite_eq_left hcond, ite_eq_left hcond]
  · rw [ite_eq_right hcond, ite_eq_right hcond, dite_eq_left hex, hfind]

/-- Modified right boundary position $\tilde{j}_t = a + \mathrm{modOffset}_2(z_1, z_0)$ for `n = 2`.
-/
noncomputable def modPos2 (z : ℕ → Bool) (a : ℤ) : ℝ :=
  (a : ℝ) + modOffset2 (toEnvelope (z 1)) (toEnvelope (z 0))

theorem modPos2_def (z : ℕ → Bool) (a : ℤ) :
    modPos2 z a = (a : ℝ) + modOffset2 (toEnvelope (z 1)) (toEnvelope (z 0)) := by
  exact rfl

theorem modPos2_eq (z : ℕ → Bool) (a : ℤ) :
    modPos2 z a = (a : ℝ) + modOffset2 (toEnvelope (z 1)) (toEnvelope (z 0)) := by
  exact rfl

/-- One-step modified boundary increment $\tilde{j}_{t+1} - \tilde{j}_t$ for `n = 2`. -/
noncomputable def n2StepInc (z : ℕ → Bool) (a : ℤ) (u : NoiseLayer) : ℝ :=
  let a' := nextRightBoundary2 z a u
  modPos2 (nextBoundarySeq2 z a u a') a' - modPos2 z a

theorem n2StepInc_def (z : ℕ → Bool) (a : ℤ) (u : NoiseLayer) :
    n2StepInc z a u =
      let a' := nextRightBoundary2 z a u
      modPos2 (nextBoundarySeq2 z a u a') a' - modPos2 z a := by
  exact rfl

/-- Spatial translation invariance of `n2StepInc`. -/
theorem n2StepInc_shift (z : ℕ → Bool) (a : ℤ) (u : NoiseLayer) :
    n2StepInc z a u = n2StepInc z 0 (fun i ↦ u (i + a)) := by
  have hstep : ∀ i : ℤ,
      graphicalStep 2 (padRight z a) u (i + a) =
        graphicalStep 2 (padRight z 0) (fun j ↦ u (j + a)) i := by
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
  have ha' : nextRightBoundary2 z a u =
      a + nextRightBoundary2 z 0 (fun j ↦ u (j + a)) := by
    rw [nextRightBoundary2_def, nextRightBoundary2_def]
    have hua : u a = u (0 + a) := by simp
    rw [hua]
    by_cases hcond : z 0 = false ∧ u (0 + a) = .openSite
    · rw [ite_eq_left hcond, ite_eq_left hcond]; omega
    · rw [ite_eq_right hcond, ite_eq_right hcond]
      by_cases hex : ∃ k : ℕ, u (a + 1 + (k : ℤ)) = .openSite
      · have hex0 : ∃ k : ℕ, u (0 + 1 + (k : ℤ) + a) = .openSite := hex_iff.mp hex
        rw [dite_eq_left hex, dite_eq_left hex0]
        have hfind : Nat.find hex = Nat.find hex0 := by
          refine le_antisymm (Nat.find_min' hex ?_) (Nat.find_min' hex0 ?_)
          · convert Nat.find_spec hex0 using 2; omega
          · convert Nat.find_spec hex using 2; omega
        rw [hfind]; omega
      · have hex0 : ¬ ∃ k : ℕ, u (0 + 1 + (k : ℤ) + a) = .openSite := fun h ↦ hex (hex_iff.mpr h)
        rw [dite_eq_right hex, dite_eq_right hex0]; omega
  have hz' : nextBoundarySeq2 z a u (nextRightBoundary2 z a u) =
      nextBoundarySeq2 z 0 (fun j ↦ u (j + a)) (nextRightBoundary2 z 0 (fun j ↦ u (j + a))) := by
    funext m
    simp only [nextBoundarySeq2_apply]
    rw [ha']
    have harg : a + nextRightBoundary2 z 0 (fun j ↦ u (j + a)) - (m : ℤ) =
        (nextRightBoundary2 z 0 (fun j ↦ u (j + a)) - (m : ℤ)) + a := by omega
    rw [harg, hstep]
  simp only [n2StepInc_def, modPos2_eq]
  rw [hz', ha', Int.cast_add, Int.cast_zero]
  ring

/-- Uniform deterministic lower bound `-3 / 2 ≤ n2StepInc z a u` for `n = 2`. -/
theorem n2_step_ge_neg_three_halves (z : ℕ → Bool) (a : ℤ) (u : NoiseLayer) :
    -(3 / 2 : ℝ) ≤ n2StepInc z a u := by
  simp only [n2StepInc_def, modPos2_eq]
  set a' := nextRightBoundary2 z a u
  set z' := nextBoundarySeq2 z a u a'
  have hnew : -(1 : ℝ) ≤ modOffset2 (toEnvelope (z' 1)) (toEnvelope (z' 0)) :=
    modOffset2_ge_neg_one _ _
  have hold : modOffset2 (toEnvelope (z 1)) (toEnvelope (z 0)) ≤ 0 :=
    modOffset2_le_zero _ _
  have ha_ge : a - 1 ≤ a' := nextRightBoundary2_ge_sub_one z a u
  by_cases ha_ge0 : a ≤ a'
  · have ha_cast : (a : ℝ) ≤ (a' : ℝ) := Int.cast_le.mpr ha_ge0
    linarith
  · have ha_eq : a' = a - 1 := by omega
    have hz0 : z 0 = false := by
      have : a' = a - 1 := ha_eq
      rw [show a' = nextRightBoundary2 z a u from rfl, nextRightBoundary2_def] at this
      by_cases hcond : z 0 = false ∧ u a = .openSite
      · exact hcond.1
      · simp only [hcond, ↓reduceIte] at this
        by_cases hex : ∃ k : ℕ, u (a + 1 + (k : ℤ)) = .openSite
        · rw [dite_eq_left hex] at this; omega
        · rw [dite_eq_right hex] at this; omega
    have hold_half : modOffset2 (toEnvelope (z 1)) (toEnvelope (z 0)) ≤ -(1 / 2 : ℝ) := by
      rw [hz0, toEnvelope_false]
      cases z 1 <;> norm_num
    have ha_cast : (a' : ℝ) = (a : ℝ) - 1 := by exact_mod_cast ha_eq
    linarith

/-- Deterministic bound `|n2StepInc z a u| ≤ k + 5 / 2` when the first `.openSite` to the right of
`a` occurs at `a + 1 + k`. -/
theorem n2StepInc_abs_le_of_firstOpen {z : ℕ → Bool} {a : ℤ} {u : NoiseLayer} {k : ℕ}
    (hprev : ∀ m < k, u (a + 1 + (m : ℤ)) ≠ .openSite) (hk : u (a + 1 + (k : ℤ)) = .openSite) :
    |n2StepInc z a u| ≤ (k : ℝ) + 5 / 2 := by
  have hlow : -(3 / 2 : ℝ) ≤ n2StepInc z a u := n2_step_ge_neg_three_halves z a u
  have ha' : nextRightBoundary2 z a u ≤ a + (k : ℤ) := by
    rw [nextRightBoundary2_of_firstOpen hprev hk]
    split_ifs <;> omega
  have hup : n2StepInc z a u ≤ (k : ℝ) + 1 := by
    simp only [n2StepInc_def, modPos2_eq]
    have h1 : modOffset2 (toEnvelope (nextBoundarySeq2 z a u (nextRightBoundary2 z a u) 1))
        (toEnvelope (nextBoundarySeq2 z a u (nextRightBoundary2 z a u) 0)) ≤ 0 :=
      modOffset2_le_zero _ _
    have h2 : -(1 : ℝ) ≤ modOffset2 (toEnvelope (z 1)) (toEnvelope (z 0)) :=
      modOffset2_ge_neg_one _ _
    have h3 : (nextRightBoundary2 z a u : ℝ) ≤ (a : ℝ) + (k : ℝ) := by exact_mod_cast ha'
    linarith
  rw [abs_le]
  constructor <;> linarith

end RightPaddedN2

/-! ### Part 2: Drift Polynomials, Strict Positivity (`Appendix 6.1`), and `ERRATA #3` -/

section DriftPolynomialsN2

/-- One-step drift `E[Δj̃ | f_t ∈ {(0, 1), (1, 0), (1, 1)}]` for `n = 2` (`eq:1stepn21`). -/
noncomputable def driftN2_S1 (ε₀ ε₁ : ℝ) : ℝ :=
  -1 / 2 + ε₀ / 2 + ε₁ / 2 + ε₁ * (1 - ε₀ - ε₁) +
    ε₀ * (1 - ε₁) * (1 - ε₀ - ε₁) / 2 + ε₁ ^ 2 * (1 - ε₀ - ε₁) / 2 +
    (ε₀ + ε₁) ^ 2 / 2 + ε₁ ^ 2 / 2 + (ε₀ + ε₁) ^ 2 / (1 - ε₀ - ε₁)

theorem driftN2_S1_def (ε₀ ε₁ : ℝ) :
    driftN2_S1 ε₀ ε₁ =
      -1 / 2 + ε₀ / 2 + ε₁ / 2 + ε₁ * (1 - ε₀ - ε₁) +
        ε₀ * (1 - ε₁) * (1 - ε₀ - ε₁) / 2 + ε₁ ^ 2 * (1 - ε₀ - ε₁) / 2 +
        (ε₀ + ε₁) ^ 2 / 2 + ε₁ ^ 2 / 2 + (ε₀ + ε₁) ^ 2 / (1 - ε₀ - ε₁) := by
  exact rfl

/-- One-step drift lower bound for `f_t = (0, 0)` when `n = 2` (`eq:inf00`). -/
noncomputable def driftN2_00_lb (ε₀ ε₁ : ℝ) : ℝ :=
  -(1 - ε₀ - ε₁) ^ 2 / 2 - 2 * ε₀ * (1 - ε₀ - ε₁) + ε₀ ^ 2 * (1 - ε₀ - ε₁) +
    ε₁ ^ 2 / 2 + (ε₀ + ε₁) ^ 2 / (1 - ε₀ - ε₁)

theorem driftN2_00_lb_def (ε₀ ε₁ : ℝ) :
    driftN2_00_lb ε₀ ε₁ =
      -(1 - ε₀ - ε₁) ^ 2 / 2 - 2 * ε₀ * (1 - ε₀ - ε₁) + ε₀ ^ 2 * (1 - ε₀ - ε₁) +
        ε₁ ^ 2 / 2 + (ε₀ + ε₁) ^ 2 / (1 - ε₀ - ε₁) := by
  exact rfl

/-- Transition weight `P(f_{t+1} = (*, 0) | f_t = (0, 0)) = ε₀ r^2` (`Ergodicity.tex:532`). -/
noncomputable def probN2_00_star0 (ε₀ ε₁ : ℝ) : ℝ := ε₀ * (1 - ε₀ - ε₁) ^ 2

theorem probN2_00_star0_def (ε₀ ε₁ : ℝ) :
    probN2_00_star0 ε₀ ε₁ = ε₀ * (1 - ε₀ - ε₁) ^ 2 := by exact rfl

/-- Transition weight `P(f_{t+1} = (0, 0) | f_t = (0, 0)) = 2 ε₀^2 r + ε₀^2`. -/
noncomputable def probN2_00_00 (ε₀ ε₁ : ℝ) : ℝ := 2 * ε₀ ^ 2 * (1 - ε₀ - ε₁) + ε₀ ^ 2

theorem probN2_00_00_def (ε₀ ε₁ : ℝ) :
    probN2_00_00 ε₀ ε₁ = 2 * ε₀ ^ 2 * (1 - ε₀ - ε₁) + ε₀ ^ 2 := by exact rfl

/-- Remaining transition weight `1 - ε₀ r^2 - 2 ε₀^2 r - ε₀^2` into `S₁` (`Ergodicity.tex:534`). -/
noncomputable def probN2_00_other (ε₀ ε₁ : ℝ) : ℝ :=
  1 - probN2_00_star0 ε₀ ε₁ - probN2_00_00 ε₀ ε₁

theorem probN2_00_other_def (ε₀ ε₁ : ℝ) :
    probN2_00_other ε₀ ε₁ = 1 - probN2_00_star0 ε₀ ε₁ - probN2_00_00 ε₀ ε₁ := by exact rfl

/-- Two-step drift lower bound from `f_t = (0, 0)` for `n = 2` (`Ergodicity.tex:760-761`). -/
noncomputable def driftN2_2step00_lb (ε₀ ε₁ : ℝ) : ℝ :=
  (1 + probN2_00_star0 ε₀ ε₁ + probN2_00_00 ε₀ ε₁) * driftN2_00_lb ε₀ ε₁ +
    probN2_00_other ε₀ ε₁ * driftN2_S1 ε₀ ε₁

theorem driftN2_2step00_lb_def (ε₀ ε₁ : ℝ) :
    driftN2_2step00_lb ε₀ ε₁ =
      (1 + probN2_00_star0 ε₀ ε₁ + probN2_00_00 ε₀ ε₁) * driftN2_00_lb ε₀ ε₁ +
        probN2_00_other ε₀ ε₁ * driftN2_S1 ε₀ ε₁ := by
  exact rfl

/-- Exact algebraic difference `eq:diff10` (`Ergodicity.tex:547-548`) showing
`driftN2_00_lb ε₀ ε₁ ≤ driftN2_S1 ε₀ ε₁`. -/
theorem driftN2_S1_ge_driftN2_00_lb {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : 0 < rParam ε₀ ε₁) :
    driftN2_00_lb ε₀ ε₁ ≤ driftN2_S1 ε₀ ε₁ := by
  have hdiff : driftN2_S1 ε₀ ε₁ - driftN2_00_lb ε₀ ε₁ =
      (ε₀ + ε₁) ^ 2 / 2 + ε₁ * rParam ε₀ ε₁ / 2 + ε₁ ^ 2 * rParam ε₀ ε₁ / 2 +
        ε₀ * (1 - ε₁) * rParam ε₀ ε₁ / 2 + ε₀ * (3 / 2 - ε₀) * rParam ε₀ ε₁ := by
    rw [driftN2_S1_def, driftN2_00_lb_def, rParam_eq]; ring
  obtain ⟨hε0, hε1, hε12⟩ := (validNoiseParams_iff ε₀ ε₁).mp h
  have hε0_le : ε₀ ≤ 1 := by linarith
  have hε1_le : ε₁ ≤ 1 := by linarith
  have h1 : 0 ≤ (ε₀ + ε₁) ^ 2 / 2 := by positivity
  have h2 : 0 ≤ ε₁ * rParam ε₀ ε₁ / 2 := by positivity
  have h3 : 0 ≤ ε₁ ^ 2 * rParam ε₀ ε₁ / 2 := by positivity
  have h4 : 0 ≤ ε₀ * (1 - ε₁) * rParam ε₀ ε₁ / 2 :=
    div_nonneg (mul_nonneg (mul_nonneg hε0 (sub_nonneg.mpr hε1_le)) hr.le) (by norm_num)
  have h5 : 0 ≤ ε₀ * (3 / 2 - ε₀) * rParam ε₀ ε₁ :=
    mul_nonneg (mul_nonneg hε0 (by linarith)) hr.le
  linarith

private def polyN2_S1_rat : List (List ℚ) :=
  [ [0, mkRat 3 2, 0, -1, mkRat 1 2],
    [1, mkRat (-3) 2, mkRat 1 2, mkRat 1 2, 0],
    [0, mkRat 3 2, mkRat (-1) 2, 0, 0],
    [0, mkRat (-1) 2, 0, 0, 0] ]

private lemma evalPoly2Rat_polyN2_S1 (ε₀ ε₁ : ℝ) (hr : 1 - ε₀ - ε₁ ≠ 0) :
    evalPoly2Rat polyN2_S1_rat ε₀ ε₁ = (1 - ε₀ - ε₁) * (driftN2_S1 ε₀ ε₁ + 1 / 2) := by
  simp only [polyN2_S1_rat, evalPoly2Rat_cons, evalPoly2Rat_nil,
    evalPoly1Rat_cons, evalPoly1Rat_nil]
  norm_num
  rw [driftN2_S1_def]
  field_simp [hr]
  ring

/-- Strict one-step drift inequality `-1 / 2 < driftN2_S1 ε₀ ε₁` on `[0, 1/2]^2 \ {(0, 0)}` with
`r > 0` (`eq:1stepn21`). -/
theorem driftN2_S1_gt_neg_half {ε₀ ε₁ : ℝ}
    (h0a : 0 ≤ ε₀) (h0b : ε₀ ≤ 1 / 2) (h1a : 0 ≤ ε₁) (h1b : ε₁ ≤ 1 / 2)
    (hne : ε₀ ≠ 0 ∨ ε₁ ≠ 0) (hr : 0 < rParam ε₀ ε₁) :
    -(1 / 2 : ℝ) < driftN2_S1 ε₀ ε₁ := by
  have hr' : 0 < 1 - ε₀ - ε₁ := by simpa [rParam_eq] using hr
  have hpos : 0 < evalPoly2Rat polyN2_S1_rat ε₀ ε₁ :=
    evalPoly2Rat_pos_halfBox_punctured (by decide) h0a h0b h1a h1b hne
  rw [evalPoly2Rat_polyN2_S1 ε₀ ε₁ hr'.ne'] at hpos
  have hsub : 0 < driftN2_S1 ε₀ ε₁ + 1 / 2 := pos_of_mul_pos_right hpos hr'.le
  linarith

private def polyN2_2step00_rat : List (List ℚ) :=
  [ [0, mkRat 5 2, 0, -1, mkRat 1 2, 0, 0],
    [0, 1, mkRat 1 2, 1, mkRat (-5) 2, 2, mkRat (-1) 2],
    [mkRat 5 2, 5, -12, 8, -1, mkRat (-1) 2, 0],
    [-1, mkRat (-17) 2, mkRat 33 2, mkRat (-21) 2, 2, 0, 0],
    [4, -1, mkRat (-11) 2, 3, 0, 0, 0],
    [-7, mkRat 13 2, mkRat (-1) 2, 0, 0, 0, 0],
    [mkRat 9 2, mkRat (-5) 2, 0, 0, 0, 0, 0],
    [-1, 0, 0, 0, 0, 0, 0] ]

private lemma evalPoly2Rat_polyN2_2step00 (ε₀ ε₁ : ℝ) (hr : 1 - ε₀ - ε₁ ≠ 0) :
    evalPoly2Rat polyN2_2step00_rat ε₀ ε₁ =
      (1 - ε₀ - ε₁) * (driftN2_2step00_lb ε₀ ε₁ + 1) := by
  simp only [polyN2_2step00_rat, evalPoly2Rat_cons, evalPoly2Rat_nil,
    evalPoly1Rat_cons, evalPoly1Rat_nil]
  norm_num
  rw [driftN2_2step00_lb_def, probN2_00_other, probN2_00_star0, probN2_00_00,
    driftN2_00_lb_def, driftN2_S1_def]
  field_simp [hr]
  ring

/-- Strict two-step drift inequality `-1 < driftN2_2step00_lb ε₀ ε₁` on `[0, 1/2]^2 \ {(0, 0)}`
with `r > 0` (`eq:2stepn200`, Appendix 6.1). -/
theorem driftN2_2step00_lb_gt_neg_one {ε₀ ε₁ : ℝ}
    (h0a : 0 ≤ ε₀) (h0b : ε₀ ≤ 1 / 2) (h1a : 0 ≤ ε₁) (h1b : ε₁ ≤ 1 / 2)
    (hne : ε₀ ≠ 0 ∨ ε₁ ≠ 0) (hr : 0 < rParam ε₀ ε₁) :
    -(1 : ℝ) < driftN2_2step00_lb ε₀ ε₁ := by
  have hr' : 0 < 1 - ε₀ - ε₁ := by simpa [rParam_eq] using hr
  have hpos : 0 < evalPoly2Rat polyN2_2step00_rat ε₀ ε₁ :=
    evalPoly2Rat_pos_halfBox_punctured (by decide) h0a h0b h1a h1b hne
  rw [evalPoly2Rat_polyN2_2step00 ε₀ ε₁ hr'.ne'] at hpos
  have hsub : 0 < driftN2_2step00_lb ε₀ ε₁ + 1 := pos_of_mul_pos_right hpos hr'.le
  linarith

/-- Expanded polynomial expression displayed in `Ergodicity.tex:766-769` (Appendix 6.1). -/
noncomputable def appendix61DisplayedRhs (ε₀ ε₁ : ℝ) : ℝ :=
  -1 + 2 * (ε₀ + ε₁) ^ 2 / (1 - ε₀ - ε₁) +
    (ε₀ ^ 6 + 3 / 2 * ε₀ ^ 5 * ε₁ + 7 / 2 * ε₀ ^ 4 + 6 * ε₀ ^ 3 * ε₁ ^ 2 +
      5 / 2 * ε₀ ^ 2 * ε₁ ^ 3 + 4 * ε₀ ^ 2 * ε₁ + 3 / 2 * ε₀ ^ 2 +
      1 / 2 * ε₀ * ε₁ ^ 5 + ε₀ * ε₁ ^ 3 + ε₀ * ε₁ ^ 2 + 5 / 2 * ε₁) -
    (7 / 2 * ε₀ ^ 5 + ε₀ ^ 4 * ε₁ ^ 2 + 3 / 2 * ε₀ ^ 4 * ε₁ + 2 * ε₀ ^ 3 * ε₁ ^ 3 +
      4 * ε₀ ^ 3 * ε₁ + 3 / 2 * ε₀ ^ 3 + 13 / 2 * ε₀ ^ 2 * ε₁ ^ 2 +
      3 / 2 * ε₀ * ε₁ ^ 4 + 1 / 2 * ε₀ * ε₁)

/-- `ERRATA #3`: exact polynomial identity and rational counterexamples showing the transcription
discrepancy between `Ergodicity.tex:760-761` (`driftN2_2step00_lb`) and `Ergodicity.tex:766-769`
(`appendix61DisplayedRhs`). -/
theorem errata_appendix61_poly_mismatch :
    (∀ ε₀ ε₁ : ℝ, rParam ε₀ ε₁ ≠ 0 →
      driftN2_2step00_lb ε₀ ε₁ - appendix61DisplayedRhs ε₀ ε₁ =
        -rParam ε₀ ε₁ * (ε₀ ^ 2 - ε₁ ^ 2 / 2)) ∧
      driftN2_2step00_lb (1 / 2) 0 = 3 / 16 ∧
      appendix61DisplayedRhs (1 / 2) 0 = 5 / 16 ∧
      driftN2_2step00_lb 0 (1 / 2) = 21 / 16 ∧
      appendix61DisplayedRhs 0 (1 / 2) = 5 / 4 := by
  refine ⟨fun ε₀ ε₁ hr ↦ ?_, ?_, ?_, ?_, ?_⟩
  · have hr' : 1 - ε₀ - ε₁ ≠ 0 := by simpa [rParam_eq] using hr
    rw [driftN2_2step00_lb_def, probN2_00_other, probN2_00_star0, probN2_00_00,
      driftN2_00_lb_def, driftN2_S1_def, appendix61DisplayedRhs, rParam_eq]
    field_simp [hr']
    ring
  · norm_num [driftN2_2step00_lb_def, probN2_00_other, probN2_00_star0, probN2_00_00,
      driftN2_00_lb_def, driftN2_S1_def]
  · norm_num [appendix61DisplayedRhs]
  · norm_num [driftN2_2step00_lb_def, probN2_00_other, probN2_00_star0, probN2_00_00,
      driftN2_00_lb_def, driftN2_S1_def]
  · norm_num [appendix61DisplayedRhs]

end DriftPolynomialsN2

end Papers.arxiv_2506_18632
