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

/-!
# Reversibility Base: Inverse Rule Distribution Uniform Recurrence

This module formalizes Theorem 2 (`Papers.arxiv_2507_06896.unif_revers_unif`) from Section 3
of `samplepaper.tex` (`arXiv:2507.06896`) strictly under standard
Lean axioms.

## Source correspondence

Corresponds to `samplepaper.tex` (`arXiv:2507.06896`, Section 3,
Theorem `unif_revers_unif`).
-/

public section

namespace Papers.arxiv_2507_06896

open Topology
open scoped Papers.arxiv_2507_06896

/-! ### Theorem 2: Uniform recurrence of the inverse rule distribution -/

private lemma twoSidedWindow_intShift_neg {S : Type*} (m : ℕ) (c : ℤ → S) (x : ℤ) :
    Dynamics.twoSidedWindow m (intShift (-x) c) x = Dynamics.twoSidedWindow m c 0 := by
  funext k
  simp only [Dynamics.twoSidedWindow_apply, intShift_apply]
  exact congrArg c (by omega)

/-- If `H_θ` has a uniformly recurrent rule distribution `θ` over `ℛ₁` and an inverse NUCA
`H_φ` over a finite rule set `ℛ₂` containing no distinct identical rules, then `φ` is uniformly
recurrent. -/
theorem unif_revers_unif {S : Type*}
    (ℛ₁ : RuleSet S) (θ : ℤ → GradedLocalRule S) (hθ : ∀ x : ℤ, θ x ∈ ℛ₁)
    (hur : IsUniformlyRecurrent θ)
    (ℛ₂ : RuleSet S) (hNoIdent : ∀ f ∈ ℛ₂, ∀ g ∈ ℛ₂, AreIdenticalRules f g → f = g)
    (φ : ℤ → GradedLocalRule S) (hφ : ∀ x : ℤ, φ x ∈ ℛ₂)
    (hinv : Function.LeftInverse (globalTransition φ) (globalTransition θ) ∧
      Function.RightInverse (globalTransition φ) (globalTransition θ)) :
    IsUniformlyRecurrent φ := by
  let r : ℕ := max (maxRadius ℛ₁) (maxRadius ℛ₂)
  have hθr : ∀ z : ℤ, (θ z).radius ≤ r := fun z ↦
    le_trans (radius_le_maxRadius (hθ z)) (le_max_left _ _)
  have hφr : ∀ z : ℤ, (φ z).radius ≤ r := fun z ↦
    le_trans (radius_le_maxRadius (hφ z)) (le_max_right _ _)
  have hlocal : ∀ x y : ℤ,
      (∀ z ∈ Finset.Icc (x - (r : ℤ)) (x + (r : ℤ)), θ z = θ (z + (y - x))) →
      φ x = φ y := by
    intro x y hagree
    let k : ℤ := y - x
    have hshift_eq : ∀ c : ℤ → S,
        globalTransition (intShift k φ) (globalTransition (intShift k θ) c) x = c x := by
      intro c
      have hL := congrFun (hinv.1 (intShift (-k) c)) (x + k)
      have hcomm2 : intShift k (globalTransition φ (globalTransition θ (intShift (-k) c))) =
          globalTransition (intShift k φ)
            (globalTransition (intShift k θ) (intShift k (intShift (-k) c))) := by
        rw [intShift_globalTransition, intShift_globalTransition]
      have hcancel : intShift k (intShift (-k) c) = c := by
        funext z
        simp only [intShift_apply]
        exact congrArg c (by omega)
      rw [hcancel] at hcomm2
      have hpoint := congrFun hcomm2 x
      simp only [intShift_apply] at hpoint
      rw [← hpoint]
      have hx_eq : x + k + -k = x := by omega
      simpa [intShift_apply, hx_eq] using hL
    have hθ_agree : ∀ c : ℤ → S,
        globalTransition φ (globalTransition θ c) x =
          globalTransition φ (globalTransition (intShift k θ) c) x := by
      intro c
      refine globalTransition_apply_congr φ fun z hz ↦ ?_
      rw [mem_cellNeighborhood_iff] at hz
      have hzIcc : z ∈ Finset.Icc (x - (r : ℤ)) (x + (r : ℤ)) := by
        rw [Finset.mem_Icc]
        have := hφr x
        omega
      have hθz : θ z = intShift k θ z := hagree z hzIcc
      rw [globalTransition_apply, globalTransition_apply]
      exact congrArg
        (fun f : GradedLocalRule S ↦ f.rule (Dynamics.twoSidedWindow f.radius c z)) hθz
    have hφ_agree : ∀ e : ℤ → S,
        globalTransition (intShift k φ) e x = globalTransition φ e x := by
      intro e
      let d := globalTransition φ (intShift (-k) e)
      let c := intShift k d
      have hpre : globalTransition (intShift k θ) c = e := by
        rw [← intShift_globalTransition k θ d, hinv.2 (intShift (-k) e)]
        funext z
        simp only [intShift_apply]
        exact congrArg e (by abel)
      calc globalTransition (intShift k φ) e x
          = globalTransition (intShift k φ) (globalTransition (intShift k θ) c) x := by
              rw [hpre]
        _ = c x := hshift_eq c
        _ = globalTransition φ (globalTransition θ c) x := (congrFun (hinv.1 c) x).symm
        _ = globalTransition φ (globalTransition (intShift k θ) c) x := hθ_agree c
        _ = globalTransition φ e x := by rw [hpre]
    have hident : AreIdenticalRules (φ y) (φ x) := by
      intro c₀
      have h0 := hφ_agree (intShift (-x) c₀)
      have hyx : x + k = y := by dsimp only [k]; omega
      simp only [globalTransition_apply, intShift_apply, twoSidedWindow_intShift_neg] at h0
      rwa [hyx] at h0
    exact (hNoIdent (φ y) (hφ y) (φ x) (hφ x) hident).symm
  intro D'
  rcases D'.eq_empty_or_nonempty with rfl | hD'
  · exact ⟨1, one_pos, fun x ↦ ⟨0, by simp, by simp⟩⟩
  · let a := D'.min' hD'
    let b := D'.max' hD'
    let D := Finset.Icc (a - (r : ℤ)) (b + (r : ℤ))
    obtain ⟨n, hn, hunif⟩ := hur D
    refine ⟨n, hn, fun x ↦ ?_⟩
    obtain ⟨k, hsub, hcopy⟩ := hunif (x - (r : ℤ))
    refine ⟨k, ?_, ?_⟩
    · intro w hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hw
      have hza : a ≤ z := Finset.min'_le D' z hz
      have hzb : z ≤ b := Finset.le_max' D' z hz
      have hm1 : z - (r : ℤ) + k ∈ Finset.Icc (x - (r : ℤ)) (x - (r : ℤ) + (n : ℤ)) :=
        hsub (Finset.mem_map.2 ⟨z - (r : ℤ), Finset.mem_Icc.2 ⟨by omega, by omega⟩, rfl⟩)
      have hm2 : z + (r : ℤ) + k ∈ Finset.Icc (x - (r : ℤ)) (x - (r : ℤ) + (n : ℤ)) :=
        hsub (Finset.mem_map.2 ⟨z + (r : ℤ), Finset.mem_Icc.2 ⟨by omega, by omega⟩, rfl⟩)
      rw [Finset.mem_Icc] at hm1 hm2 ⊢
      simp only [addRightEmbedding_apply]
      omega
    · intro w hw
      refine hlocal w (w + k) fun z hz ↦ ?_
      rw [Finset.mem_Icc] at hz
      have hza : a ≤ w := Finset.min'_le D' w hw
      have hzb : w ≤ b := Finset.le_max' D' w hw
      have heq : z + (w + k - w) = z + k := by omega
      rw [heq]
      have hzD : z ∈ D := Finset.mem_Icc.2 ⟨by omega, by omega⟩
      exact hcopy z hzD

end Papers.arxiv_2507_06896
