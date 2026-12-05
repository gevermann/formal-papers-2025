module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katariina Paturi, "Reversibility, balance
   and expansivity of non-uniform cellular automata", arXiv:2507.06896,
   https://arxiv.org/abs/2507.06896. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_06896.Defs
import Papers.arxiv_2507_06896.Reversibility

/-!
# Unconditional Joint-Hypothesis Witness for Section 3 (Reversibility)

This module provides an unconditional non-degenerate joint-hypothesis witness
(`Papers.arxiv_2507_06896.alternatingFlip_isUniformlyRecurrent_witness`) showing that the
standing and local hypotheses of Section 3 (`lemma_inj`, `unif_revers_fin`, `unif_revers_unif`)
are jointly satisfiable on a nontrivial finite alphabet (`Fin 2`) and a two-rule set `{r₀, r₁}`.

## Source correspondence

Supports Section 3 of `samplepaper.tex` (`arXiv:2507.06896`).
-/

public section

namespace Papers.arxiv_2507_06896

/-- Unconditional non-degenerate joint-hypothesis witness for Section 3 (`lemma_inj`,
`unif_revers_fin`, `unif_revers_unif`): the period-`2` alternating flip rule distribution over
`Fin 2` takes values in a two-rule set `ℛ = {r₀, r₁}` containing no distinct identical rules, is
uniformly recurrent, induces an involutive (hence injective and bijective) global transition, is
stably injective, and is reversible with inverse rule distribution `θ` itself. -/
theorem alternatingFlip_isUniformlyRecurrent_witness :
    let r₀ : GradedLocalRule (Fin 2) := { radius := 0, rule := fun w ↦ w 0 }
    let r₁ : GradedLocalRule (Fin 2) :=
      { radius := 0, rule := fun w ↦ if w 0 = 0 then 1 else 0 }
    let θ : ℤ → GradedLocalRule (Fin 2) := fun x ↦ if x % 2 = 0 then r₀ else r₁
    ∃ ℛ : RuleSet (Fin 2),
      (∀ f, f ∈ ℛ ↔ f = r₀ ∨ f = r₁) ∧
      r₀ ≠ r₁ ∧
      (∀ x : ℤ, θ x ∈ ℛ) ∧
      IsUniformlyRecurrent θ ∧
      Function.Injective (globalTransition θ) ∧
      (∀ f ∈ ℛ, ∀ g ∈ ℛ, AreIdenticalRules f g → f = g) ∧
      Function.LeftInverse (globalTransition θ) (globalTransition θ) ∧
      Function.RightInverse (globalTransition θ) (globalTransition θ) ∧
      IsStablyInjective θ ∧
      IsReversible θ := by
  classical
  intro r₀ r₁ θ
  let ℛ : RuleSet (Fin 2) := {r₀, r₁}
  have hℛ : ∀ f, f ∈ ℛ ↔ f = r₀ ∨ f = r₁ := fun f ↦ by simp [ℛ]
  have hne : r₀ ≠ r₁ := by
    intro h
    have h0 := congrArg (fun r ↦ r.rule (fun _ ↦ 0)) h
    dsimp [r₀, r₁] at h0
    exact absurd h0 (by decide)
  have hmem : ∀ x : ℤ, θ x ∈ ℛ := fun x ↦ by
    by_cases hx : x % 2 = 0 <;> simp [θ, ℛ, hx]
  have hur : IsUniformlyRecurrent θ := by
    intro D
    rcases D.eq_empty_or_nonempty with rfl | hD
    · refine ⟨1, one_pos, fun x ↦ ⟨0, by simp, by simp⟩⟩
    · let m : ℤ := D.min' hD
      let M : ℤ := D.max' hD
      have hmM : m ≤ M := Finset.min'_le D M (Finset.max'_mem D hD)
      refine ⟨(M - m).toNat + 2, by omega, fun x ↦ ?_⟩
      let d : ℤ := x - m
      let k : ℤ := if d % 2 = 0 then d else d + 1
      have hk2 : k % 2 = 0 := by dsimp [k]; split_ifs <;> omega
      refine ⟨k, fun z hz ↦ ?_, fun y _ ↦ ?_⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
        have hym : m ≤ y := Finset.min'_le D y hy
        have hyM : y ≤ M := Finset.le_max' D y hy
        rw [Finset.mem_Icc]
        change x ≤ y + k ∧ y + k ≤ x + ↑((M - m).toNat + 2)
        dsimp only [k, d]
        split_ifs <;> omega
      · have hmod : (y + k) % 2 = y % 2 := by omega
        by_cases hy : y % 2 = 0
        · simp [θ, hy, hmod]
        · simp [θ, hy, hmod]
  have hinv : Function.LeftInverse (globalTransition θ) (globalTransition θ) := by
    intro c
    funext x
    have happly : ∀ u : ℤ → Fin 2, globalTransition θ u x =
        if x % 2 = 0 then u x else (if u x = 0 then 1 else 0) := by
      intro u
      rw [globalTransition_apply]
      by_cases hx : x % 2 = 0
      · have hθ : θ x = r₀ := by dsimp only [θ]; split_ifs; rfl
        rw [hθ]
        simp [r₀, Dynamics.twoSidedWindow_apply, hx]
      · have hθ : θ x = r₁ := by dsimp only [θ]; split_ifs; rfl
        rw [hθ]
        simp [r₁, Dynamics.twoSidedWindow_apply, hx]
    rw [happly, happly]
    by_cases hx : x % 2 = 0
    · simp [hx]
    · simp only [hx, ↓reduceIte]
      rcases (show c x = 0 ∨ c x = 1 by omega) with hc | hc <;> simp [hc]
  have hinj : Function.Injective (globalTransition θ) := hinv.injective
  have hNoIdent : ∀ f ∈ ℛ, ∀ g ∈ ℛ, AreIdenticalRules f g → f = g := by
    intro f hf g hg hident
    have h01 : r₀.rule (fun _ ↦ 0) ≠ r₁.rule (fun _ ↦ 0) := by decide
    have hid : f.rule (fun _ ↦ 0) = g.rule (fun _ ↦ 0) := by
      have h_eq := hident (fun _ ↦ 0)
      rcases (hℛ f).mp hf with rfl | rfl <;> rcases (hℛ g).mp hg with rfl | rfl
      · rfl
      · simp [r₀, r₁, Dynamics.twoSidedWindow_apply] at h_eq
      · simp [r₀, r₁, Dynamics.twoSidedWindow_apply] at h_eq
      · rfl
    rcases (hℛ f).mp hf with rfl | rfl <;> rcases (hℛ g).mp hg with rfl | rfl
    · rfl
    · exact absurd hid h01
    · exact absurd hid.symm h01
    · rfl
  exact ⟨ℛ, hℛ, hne, hmem, hur, hinj, hNoIdent, hinv, hinv,
    lemma_inj ℛ θ hmem hur hinj, ⟨ℛ, θ, hmem, hinv, hinv⟩⟩

end Papers.arxiv_2507_06896
