module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Sara Krehbiel, Howard W.
   Levinson, "Coloring graphs as complete graph invariants", arXiv:2504.20978,
   https://arxiv.org/abs/2504.20978, DOI: https://doi.org/10.1016/j.disc.2026.115245. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RecoloringProduct
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_2504_20978.Defs

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum

/-!
# Errata and Explicit Counterexamples for `lem:length-4-path`

This module formally refutes Lemma `lem:length-4-path` in Shamil Asgarli, Sara Krehbiel, and
Howard W. Levinson, "Coloring graphs as complete graph invariants" (`arXiv:2504.20978`,
`paper.tex:1284-1308`).

1. **Standing-hypothesis non-vacuity** (`standing_hypotheses_nonvacuous`,
   `standing_hypotheses_nonvacuous_sum`): both counterexample graphs are finite, nonempty,
   satisfy `G.chromaticNumber < (k : ℕ∞)`, and admit link `k`-colorings.
2. **Counterexample 1 (`completeGraph (Fin 2)`, `k = 4 > χ(K_2) = 2`)**:
   - `erratum_length_three_path_K2_four_colors`: `(2, 1) - (3, 1) - (3, 2) - (0, 2)` is an
     `α₀`-avoiding path of length `3 < 4` in `linkGraph k2Alpha`.
   - `erratum_two_induced_six_cycles_K2_four_colors`: `(2, 0)-(1, 0)-(1, 2)` and
     `(2, 3)-(1, 3)-(1, 2)` both complete `(α₀, α₁, ..., α₂)` to induced `6`-cycles.
3. **Counterexample 2 (`completeGraph (Fin 2) ⊕g completeGraph (Fin 1)`, `k = 3 > χ = 2`)**:
   - `k2PlusK1_no_avoiding_walk_le_three`: NO `α₀`-avoiding walk of length `≤ 3` exists.
   - `erratum_two_length_four_paths_K2_plus_K1_three_colors`: two distinct `α₀`-avoiding paths
     of length `4` exist: `(2,1;0)-(2,0;0)-(1,0;0)-(1,2;0)-(0,2;0)` and
     `(2,1;0)-(2,1;1)-(0,1;1)-(0,2;1)-(0,2;0)`.

All results are formalised under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2504_20978

open SimpleGraph

private def permPair {α : Type*} [DecidableEq α] (a₀ a₁ b₀ b₁ : α) : Equiv.Perm α :=
  Equiv.swap (Equiv.swap a₀ b₀ a₁) b₁ * Equiv.swap a₀ b₀

private lemma permPair_left {α : Type*} [DecidableEq α] {a₀ a₁ b₀ b₁ : α}
    (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁) : permPair a₀ a₁ b₀ b₁ a₀ = b₀ := by
  dsimp [permPair]
  rw [Equiv.swap_apply_left]
  refine Equiv.swap_apply_of_ne_of_ne (fun h ↦ ?_) hb
  exact ha ((Equiv.swap a₀ b₀).injective (by simpa [Equiv.swap_apply_left] using h))

private lemma permPair_right {α : Type*} [DecidableEq α] (a₀ a₁ b₀ b₁ : α) :
    permPair a₀ a₁ b₀ b₁ a₁ = b₁ := by
  dsimp [permPair]
  rw [Equiv.swap_apply_left]

section Counterexample1

/-- A proper `4`-coloring of `completeGraph (Fin 2)` assigning `a, b` to `0, 1`. -/
def k2Coloring (a b : Fin 4) (hab : a ≠ b) : (completeGraph (Fin 2)).Coloring (Fin 4) :=
  Coloring.mk ![a, b] fun {u v} hadj huv ↦ by
    fin_cases u <;> fin_cases v <;> simp_all

@[simp]
theorem k2Coloring_apply (a b : Fin 4) (hab : a ≠ b) (v : Fin 2) :
    k2Coloring a b hab v = ![a, b] v := by rfl

theorem k2Coloring_zero (a b : Fin 4) (hab : a ≠ b) : k2Coloring a b hab 0 = a := by rfl

theorem k2Coloring_one (a b : Fin 4) (hab : a ≠ b) : k2Coloring a b hab 1 = b := by rfl

/-- The base link `4`-coloring `(0, 1)` on `completeGraph (Fin 2)`. -/
def k2Alpha : (completeGraph (Fin 2)).Coloring (Fin 4) := k2Coloring 0 1 (by decide)

@[simp]
theorem k2Alpha_apply (v : Fin 2) : k2Alpha v = k2Coloring 0 1 (by decide) v := by rfl

/-- The unique connected component of `completeGraph (Fin 2)`. -/
def k2Comp : (completeGraph (Fin 2)).ConnectedComponent :=
  (completeGraph (Fin 2)).connectedComponentMk 0

theorem k2Comp_def : k2Comp = (completeGraph (Fin 2)).connectedComponentMk 0 := by rfl

theorem k2_mem_comp (v : Fin 2) : v ∈ k2Comp := by
  change (completeGraph (Fin 2)).connectedComponentMk v = k2Comp
  rw [k2Comp_def]
  fin_cases v
  · rfl
  · exact ConnectedComponent.sound (Adj.reachable (by simp))

private lemma k2_comp_eq (c : (completeGraph (Fin 2)).ConnectedComponent) : c = k2Comp := by
  obtain ⟨v, rfl⟩ := c.exists_rep; exact k2_mem_comp v

theorem k2_areEquivalent (α β : (completeGraph (Fin 2)).Coloring (Fin 4)) :
    AreEquivalentColorings α β := by
  rw [areEquivalentColorings_iff]
  have hα : α 0 ≠ α 1 := α.valid (by simp)
  have hβ : β 0 ≠ β 1 := β.valid (by simp)
  refine ⟨fun _ ↦ permPair (α 0) (α 1) (β 0) (β 1), DFunLike.ext _ _ fun v ↦ ?_⟩
  rw [componentPermAct_apply]
  fin_cases v
  · exact permPair_left hα hβ
  · exact permPair_right _ _ _ _

/-- Every proper `4`-coloring of `completeGraph (Fin 2)` is a link coloring. -/
theorem k2_isLinkColoring (α : (completeGraph (Fin 2)).Coloring (Fin 4)) :
    IsLinkColoring α := by
  rw [isLinkColoring_iff]
  intro c
  obtain rfl := k2_comp_eq c
  have hsub : ((compColorImage α k2Comp).card : ℕ∞) ≤ 2 := by
    have hsubf : compColorImage α k2Comp ⊆ {α 0, α 1} := by
      intro a ha
      obtain ⟨v, _, rfl⟩ := mem_compColorImage.mp ha
      fin_cases v <;> simp
    exact_mod_cast (Finset.card_le_card hsubf).trans Finset.card_le_two
  have hchr : k2Comp.toSimpleGraph.chromaticNumber = 2 := by
    have htop : (completeGraph (Fin 2)).chromaticNumber = 2 := by
      rw [completeGraph_eq_top, chromaticNumber_top, Fintype.card_fin]; rfl
    have hEq := chromaticNumber_eq_iSup_connectedComponent (completeGraph (Fin 2))
    rw [htop] at hEq
    let uinst : Unique (completeGraph (Fin 2)).ConnectedComponent := ⟨⟨k2Comp⟩, k2_comp_eq⟩
    rw [iSup_unique] at hEq
    exact hEq.symm
  rw [hchr]
  exact le_antisymm hsub (hchr ▸ chromaticNumber_component_le_card_compColorImage α k2Comp)

/-- Standing-hypothesis non-vacuity witness for `completeGraph (Fin 2)` and `k = 4`. -/
theorem standing_hypotheses_nonvacuous :
    Nonempty (Fintype (Fin 2)) ∧ Nonempty (Fin 2) ∧
      (completeGraph (Fin 2)).chromaticNumber < (4 : ℕ∞) ∧
      ∃ α : (completeGraph (Fin 2)).Coloring (Fin 4), IsLinkColoring α := by
  refine ⟨⟨inferInstance⟩, ⟨0⟩, ?_, k2Alpha, k2_isLinkColoring k2Alpha⟩
  rw [completeGraph_eq_top, chromaticNumber_top, Fintype.card_fin]
  exact Nat.cast_lt.mpr (by decide)

/-- Embed a proper `4`-coloring of `completeGraph (Fin 2)` into `linkOrbit k2Alpha`. -/
def k2Orbit (a b : Fin 4) (hab : a ≠ b) : linkOrbit k2Alpha :=
  ⟨k2Coloring a b hab, k2_areEquivalent _ _⟩

@[simp]
theorem k2Orbit_coe (a b : Fin 4) (hab : a ≠ b) :
    (k2Orbit a b hab).1 = k2Coloring a b hab := by rfl

/-- Witness vertex `α₀ = (0, 1)` in `linkOrbit k2Alpha`. -/
def k2Alpha0 : linkOrbit k2Alpha := k2Orbit 0 1 (by decide)

/-- Witness vertex `α₁ = (2, 1)` in `linkOrbit k2Alpha`. -/
def k2Alpha1 : linkOrbit k2Alpha := k2Orbit 2 1 (by decide)

/-- Witness vertex `α₂ = (0, 2)` in `linkOrbit k2Alpha`. -/
def k2Alpha2 : linkOrbit k2Alpha := k2Orbit 0 2 (by decide)

theorem k2Alpha0_def : k2Alpha0 = k2Orbit 0 1 (by decide) := by rfl
theorem k2Alpha1_def : k2Alpha1 = k2Orbit 2 1 (by decide) := by rfl
theorem k2Alpha2_def : k2Alpha2 = k2Orbit 0 2 (by decide) := by rfl

/-- Part `(k2Comp, 0)` of `k2Alpha` on `completeGraph (Fin 2)`. -/
def k2Part0 : compColorImage k2Alpha k2Comp :=
  ⟨0, mem_compColorImage.mpr ⟨0, k2_mem_comp 0, by rfl⟩⟩

/-- Part `(k2Comp, 1)` of `k2Alpha` on `completeGraph (Fin 2)`. -/
def k2Part1 : compColorImage k2Alpha k2Comp :=
  ⟨1, mem_compColorImage.mpr ⟨1, k2_mem_comp 1, by rfl⟩⟩

@[simp] theorem k2Part0_val : k2Part0.1 = 0 := by rfl
@[simp] theorem k2Part1_val : k2Part1.1 = 1 := by rfl

private lemma k2_partColor_zero (β : linkOrbit k2Alpha) :
    partColor k2Alpha β.1 k2Comp k2Part0 = β.1 0 :=
  partColor_eq_of_areEquivalent β.2 (k2_mem_comp 0) (by rfl)

private lemma k2_partColor_one (β : linkOrbit k2Alpha) :
    partColor k2Alpha β.1 k2Comp k2Part1 = β.1 1 :=
  partColor_eq_of_areEquivalent β.2 (k2_mem_comp 1) (by rfl)

private lemma k2_sigma_part_cases
    (p : Σ c : (completeGraph (Fin 2)).ConnectedComponent, compColorImage k2Alpha c) :
    p = ⟨k2Comp, k2Part0⟩ ∨ p = ⟨k2Comp, k2Part1⟩ := by
  rcases p with ⟨c, ⟨a, ha⟩⟩
  obtain rfl := k2_comp_eq c
  obtain ⟨v, _, hv⟩ := mem_compColorImage.mp ha
  fin_cases v
  · simp only [k2Alpha_apply] at hv; dsimp at hv; subst hv
    exact Or.inl (Sigma.ext rfl (heq_of_eq (Subtype.ext k2Part0_val.symm)))
  · simp only [k2Alpha_apply] at hv; dsimp at hv; subst hv
    exact Or.inr (Sigma.ext rfl (heq_of_eq (Subtype.ext k2Part1_val.symm)))

private lemma k2LinkGraph_adj_iff {β γ : linkOrbit k2Alpha} :
    (linkGraph k2Alpha).Adj β γ ↔
      (β.1 0 ≠ γ.1 0 ∧ β.1 1 = γ.1 1) ∨ (β.1 0 = γ.1 0 ∧ β.1 1 ≠ γ.1 1) := by
  rw [linkGraph_adj]
  constructor
  · rintro ⟨p, hp, huniq⟩
    rcases k2_sigma_part_cases p with rfl | rfl
    · refine Or.inl ⟨by simpa [k2_partColor_zero] using hp, ?_⟩
      by_contra hne
      have heq := huniq ⟨k2Comp, k2Part1⟩ (by simpa [k2_partColor_one] using hne)
      have h01 : (0 : Fin 4) = 1 := by
        simpa using congrArg (fun q : Σ c, compColorImage k2Alpha c ↦ q.2.1) heq
      exact absurd h01 (by decide)
    · refine Or.inr ⟨?_, by simpa [k2_partColor_one] using hp⟩
      by_contra hne
      have heq := huniq ⟨k2Comp, k2Part0⟩ (by simpa [k2_partColor_zero] using hne)
      have h01 : (0 : Fin 4) = 1 := by
        simpa using (congrArg (fun q : Σ c, compColorImage k2Alpha c ↦ q.2.1) heq).symm
      exact absurd h01 (by decide)
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · refine ⟨⟨k2Comp, k2Part0⟩, by simpa [k2_partColor_zero] using h0, fun q hq ↦ ?_⟩
      rcases k2_sigma_part_cases q with rfl | rfl
      · rfl
      · exact False.elim (hq (by simpa [k2_partColor_one] using h1))
    · refine ⟨⟨k2Comp, k2Part1⟩, by simpa [k2_partColor_one] using h1, fun q hq ↦ ?_⟩
      rcases k2_sigma_part_cases q with rfl | rfl
      · exact False.elim (hq (by simpa [k2_partColor_zero] using h0))
      · rfl

private lemma k2Orbit_adj_iff (a₁ b₁ a₂ b₂ : Fin 4) (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂) :
    (linkGraph k2Alpha).Adj (k2Orbit a₁ b₁ h₁) (k2Orbit a₂ b₂ h₂) ↔
      (a₁ ≠ a₂ ∧ b₁ = b₂) ∨ (a₁ = a₂ ∧ b₁ ≠ b₂) := by
  rw [k2LinkGraph_adj_iff]; simp

/-- `(k2Alpha1, k2Alpha0, k2Alpha2)` satisfies all hypotheses of Lemma `lem:length-4-path`. -/
theorem k2_lem_length_4_path_hypotheses :
    IsLinkColoring k2Alpha ∧
      HasLLGEdgeLabel k2Alpha k2Alpha1 k2Alpha0 k2Comp k2Part0 2 0 ∧
      HasLLGEdgeLabel k2Alpha k2Alpha0 k2Alpha2 k2Comp k2Part1 1 2 ∧
      ¬ (linkGraph k2Alpha).Adj k2Alpha1 k2Alpha2 ∧
      ∀ ζ : linkOrbit k2Alpha,
        (linkGraph k2Alpha).Adj k2Alpha1 ζ → (linkGraph k2Alpha).Adj ζ k2Alpha2 →
          ζ = k2Alpha0 := by
  refine ⟨k2_isLinkColoring k2Alpha, ?_, ?_, ?_, ?_⟩
  · rw [hasLLGEdgeLabel_def]
    refine ⟨?_, ?_, ?_, by decide, fun p hp ↦ ?_⟩
    · rw [k2Alpha1_def, k2Alpha0_def, k2Orbit_adj_iff]; decide
    · rw [k2_partColor_zero, k2Alpha1_def]; simp
    · rw [k2_partColor_zero, k2Alpha0_def]; simp
    · rcases k2_sigma_part_cases p with rfl | rfl
      · exact False.elim (hp rfl)
      · rw [k2_partColor_one, k2_partColor_one, k2Alpha1_def, k2Alpha0_def]; simp
  · rw [hasLLGEdgeLabel_def]
    refine ⟨?_, ?_, ?_, by decide, fun p hp ↦ ?_⟩
    · rw [k2Alpha0_def, k2Alpha2_def, k2Orbit_adj_iff]; decide
    · rw [k2_partColor_one, k2Alpha0_def]; simp
    · rw [k2_partColor_one, k2Alpha2_def]; simp
    · rcases k2_sigma_part_cases p with rfl | rfl
      · rw [k2_partColor_zero, k2_partColor_zero, k2Alpha0_def, k2Alpha2_def]; simp
      · exact False.elim (hp rfl)
  · rw [k2Alpha1_def, k2Alpha2_def, k2Orbit_adj_iff]; decide
  · intro ζ h1 h2
    rw [k2LinkGraph_adj_iff] at h1 h2
    have hval : ζ.1 0 ≠ ζ.1 1 := ζ.1.valid (by simp)
    simp only [k2Alpha1_def, k2Alpha2_def, k2Orbit_coe, k2Coloring_zero, k2Coloring_one] at h1 h2
    have hz0 : ζ.1 0 = 0 := by omega
    have hz1 : ζ.1 1 = 1 := by omega
    refine Subtype.ext (DFunLike.ext _ _ fun v ↦ ?_)
    fin_cases v <;> simp [k2Alpha0_def, hz0, hz1]

/-- Disproof (a): `(2, 1) - (3, 1) - (3, 2) - (0, 2)` is an `α₀`-avoiding path of length
`3 < 4` in `linkGraph k2Alpha`. -/
theorem erratum_length_three_path_K2_four_colors :
    ∃ p : (linkGraph k2Alpha).Walk k2Alpha1 k2Alpha2,
      p.IsPath ∧ p.length = 3 ∧ k2Alpha0 ∉ p.support := by
  let β : linkOrbit k2Alpha := k2Orbit 3 1 (by decide)
  let δ : linkOrbit k2Alpha := k2Orbit 3 2 (by decide)
  have h1 : (linkGraph k2Alpha).Adj k2Alpha1 β := by
    rw [k2Alpha1_def, k2Orbit_adj_iff]; decide
  have h2 : (linkGraph k2Alpha).Adj β δ := by rw [k2Orbit_adj_iff]; decide
  have h3 : (linkGraph k2Alpha).Adj δ k2Alpha2 := by
    rw [k2Alpha2_def, k2Orbit_adj_iff]; decide
  let p := Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil))
  let f : linkOrbit k2Alpha → Fin 4 × Fin 4 := fun x ↦ (x.1 0, x.1 1)
  refine ⟨p, Walk.IsPath.mk' (List.Nodup.of_map f ?_), rfl, fun hmem ↦ ?_⟩
  · simp only [p, Walk.support_cons, Walk.support_nil, List.map_cons, List.map_nil, f,
      k2Alpha1_def, k2Alpha2_def, β, δ, k2Orbit_coe, k2Coloring_zero, k2Coloring_one]
    decide
  · have hf := List.mem_map_of_mem (f := f) hmem
    simp only [p, Walk.support_cons, Walk.support_nil, List.map_cons, List.map_nil, f,
      k2Alpha0_def, k2Alpha1_def, k2Alpha2_def, β, δ, k2Orbit_coe, k2Coloring_zero,
      k2Coloring_one] at hf
    revert hf; decide

private def mkK2SixCycle (p : Fin 6 → Fin 4 × Fin 4) (hp : ∀ i, (p i).1 ≠ (p i).2)
    (hinj : Function.Injective p)
    (hmap : ∀ i j : Fin 6, (cycleGraph 6).Adj i j ↔
      ((p i).1 ≠ (p j).1 ∧ (p i).2 = (p j).2) ∨
      ((p i).1 = (p j).1 ∧ (p i).2 ≠ (p j).2)) :
    cycleGraph 6 ↪g linkGraph k2Alpha where
  toFun i := k2Orbit (p i).1 (p i).2 (hp i)
  inj' i j hij := hinj <| by
    have h0 := congrArg (fun x : linkOrbit k2Alpha ↦ x.1 0) hij
    have h1 := congrArg (fun x : linkOrbit k2Alpha ↦ x.1 1) hij
    exact Prod.ext (by simpa using h0) (by simpa using h1)
  map_rel_iff' {i j} := by
    change (linkGraph k2Alpha).Adj (k2Orbit _ _ _) (k2Orbit _ _ _) ↔ (cycleGraph 6).Adj i j
    rw [k2Orbit_adj_iff]
    exact (hmap i j).symm

/-- Disproof (b): `(2, 0)-(1, 0)-(1, 2)` and `(2, 3)-(1, 3)-(1, 2)` both complete
`(α₀, α₁, ..., α₂)` to distinct induced `6`-cycles in `linkGraph k2Alpha`. -/
theorem erratum_two_induced_six_cycles_K2_four_colors :
    ∃ (β₁ γ₁ δ₁ β₂ γ₂ δ₂ : linkOrbit k2Alpha)
      (f₁ f₂ : cycleGraph 6 ↪g linkGraph k2Alpha),
      (β₁, γ₁, δ₁) ≠ (β₂, γ₂, δ₂) ∧
      f₁ 0 = k2Alpha0 ∧ f₁ 1 = k2Alpha1 ∧ f₁ 2 = β₁ ∧
      f₁ 3 = γ₁ ∧ f₁ 4 = δ₁ ∧ f₁ 5 = k2Alpha2 ∧
      f₂ 0 = k2Alpha0 ∧ f₂ 1 = k2Alpha1 ∧ f₂ 2 = β₂ ∧
      f₂ 3 = γ₂ ∧ f₂ 4 = δ₂ ∧ f₂ 5 = k2Alpha2 := by
  let p₁ : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (2, 1), (2, 0), (1, 0), (1, 2), (0, 2)]
  let p₂ : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (2, 1), (2, 3), (1, 3), (1, 2), (0, 2)]
  let f₁ := mkK2SixCycle p₁ (by decide) (by decide) (by decide)
  let f₂ := mkK2SixCycle p₂ (by decide) (by decide) (by decide)
  refine ⟨f₁ 2, f₁ 3, f₁ 4, f₂ 2, f₂ 3, f₂ 4, f₁, f₂, ?_, ?_, ?_, rfl, rfl, rfl, ?_,
    ?_, ?_, rfl, rfl, rfl, ?_⟩
  · intro h
    have h1 := congrArg (fun t : linkOrbit k2Alpha × linkOrbit k2Alpha × linkOrbit k2Alpha ↦
      t.1.1 1) h
    change (k2Orbit 2 0 (by decide)).1 1 = (k2Orbit 2 3 (by decide)).1 1 at h1
    simp at h1
  all_goals
    first
    | (rw [k2Alpha0_def]; rfl)
    | (rw [k2Alpha1_def]; rfl)
    | (rw [k2Alpha2_def]; rfl)

end Counterexample1

section Counterexample2

/-- The disjoint union `K_2 ⊕g K_1` on `Fin 2 ⊕ Fin 1`. -/
abbrev k2PlusK1Graph : SimpleGraph (Fin 2 ⊕ Fin 1) :=
  completeGraph (Fin 2) ⊕g completeGraph (Fin 1)

/-- A proper `3`-coloring of `K_2 ⊕g K_1` assigning `a, b` on `K_2` and `c` on `K_1`. -/
def k2PlusK1Coloring (a b c : Fin 3) (hab : a ≠ b) : k2PlusK1Graph.Coloring (Fin 3) :=
  Coloring.mk (Sum.elim ![a, b] ![c]) fun {u v} hadj h ↦ by
    rcases u with u | u <;> rcases v with v | v
    · rw [sum_adj_inl] at hadj; fin_cases u <;> fin_cases v <;> simp_all
    · exact not_adj_sum_inl_inr u v hadj
    · exact not_adj_sum_inl_inr v u hadj.symm
    · rw [sum_adj_inr] at hadj; fin_cases u; fin_cases v; exact hadj rfl

@[simp]
theorem k2PlusK1Coloring_apply (a b c : Fin 3) (hab : a ≠ b) (v : Fin 2 ⊕ Fin 1) :
    k2PlusK1Coloring a b c hab v = Sum.elim ![a, b] ![c] v := by rfl

/-- The base link `3`-coloring `(0, 1; 0)` of `K_2 ⊕g K_1`. -/
def k2PlusK1Alpha : k2PlusK1Graph.Coloring (Fin 3) := k2PlusK1Coloring 0 1 0 (by decide)

@[simp]
theorem k2PlusK1Alpha_apply (v : Fin 2 ⊕ Fin 1) :
    k2PlusK1Alpha v = k2PlusK1Coloring 0 1 0 (by decide) v := by rfl

/-- The `K_2` connected component of `k2PlusK1Graph`. -/
def k2PlusK1CompL : k2PlusK1Graph.ConnectedComponent :=
  k2PlusK1Graph.connectedComponentMk (.inl 0)

/-- The `K_1` connected component of `k2PlusK1Graph`. -/
def k2PlusK1CompR : k2PlusK1Graph.ConnectedComponent :=
  k2PlusK1Graph.connectedComponentMk (.inr 0)

theorem k2PlusK1CompL_def :
    k2PlusK1CompL = k2PlusK1Graph.connectedComponentMk (.inl 0) := by rfl

theorem k2PlusK1CompR_def :
    k2PlusK1CompR = k2PlusK1Graph.connectedComponentMk (.inr 0) := by rfl

theorem k2PlusK1_comp_ne : k2PlusK1CompL ≠ k2PlusK1CompR := fun h ↦
  not_reachable_sum_inl_inr (G := completeGraph (Fin 2)) (H := completeGraph (Fin 1))
    0 0 (ConnectedComponent.exact h)

theorem k2PlusK1_mem_compL (v : Fin 2) : Sum.inl v ∈ k2PlusK1CompL := by
  change k2PlusK1Graph.connectedComponentMk (.inl v) = k2PlusK1CompL
  rw [k2PlusK1CompL_def]
  fin_cases v
  · rfl
  · exact ConnectedComponent.sound (Adj.reachable (sum_adj_inl.mpr (by simp)))

theorem k2PlusK1_mem_compR (w : Fin 1) : Sum.inr w ∈ k2PlusK1CompR := by
  change k2PlusK1Graph.connectedComponentMk (.inr w) = k2PlusK1CompR
  rw [k2PlusK1CompR_def]; fin_cases w; rfl

private lemma k2PlusK1_comp_cases (c : k2PlusK1Graph.ConnectedComponent) :
    c = k2PlusK1CompL ∨ c = k2PlusK1CompR := by
  obtain ⟨v | w, rfl⟩ := c.exists_rep
  · exact Or.inl (k2PlusK1_mem_compL v)
  · exact Or.inr (k2PlusK1_mem_compR w)

theorem k2PlusK1_areEquivalent (α β : k2PlusK1Graph.Coloring (Fin 3)) :
    AreEquivalentColorings α β := by
  classical
  rw [areEquivalentColorings_iff]
  have hα : α (.inl 0) ≠ α (.inl 1) := α.valid (sum_adj_inl.mpr (by simp))
  have hβ : β (.inl 0) ≠ β (.inl 1) := β.valid (sum_adj_inl.mpr (by simp))
  let σL := permPair (α (.inl 0)) (α (.inl 1)) (β (.inl 0)) (β (.inl 1))
  let σR := Equiv.swap (α (.inr 0)) (β (.inr 0))
  refine ⟨fun c ↦ if c = k2PlusK1CompL then σL else σR, DFunLike.ext _ _ fun v ↦ ?_⟩
  rw [componentPermAct_apply]
  rcases v with u | w
  · fin_cases u <;> dsimp <;> split_ifs with h
    · exact permPair_left hα hβ
    · exact False.elim (h (k2PlusK1_mem_compL 0))
    · exact permPair_right _ _ _ _
    · exact False.elim (h (k2PlusK1_mem_compL 1))
  · fin_cases w; dsimp; split_ifs with h
    · exact False.elim (k2PlusK1_comp_ne (h.symm.trans (k2PlusK1_mem_compR 0)))
    · simp [σR]

/-- Every proper `3`-coloring of `K_2 ⊕g K_1` is a link coloring. -/
theorem k2PlusK1_isLinkColoring (α : k2PlusK1Graph.Coloring (Fin 3)) :
    IsLinkColoring α := by
  rw [isLinkColoring_iff]
  intro c
  rcases k2PlusK1_comp_cases c with rfl | rfl
  · have hsub : ((compColorImage α k2PlusK1CompL).card : ℕ∞) ≤ 2 := by
      have hsubf : compColorImage α k2PlusK1CompL ⊆ {α (.inl 0), α (.inl 1)} := by
        intro a ha
        obtain ⟨v | w, hv, rfl⟩ := mem_compColorImage.mp ha
        · fin_cases v <;> simp
        · exact False.elim (k2PlusK1_comp_ne (hv.symm.trans (k2PlusK1_mem_compR w)))
      exact_mod_cast (Finset.card_le_card hsubf).trans Finset.card_le_two
    have hlow : (2 : ℕ∞) ≤ k2PlusK1CompL.toSimpleGraph.chromaticNumber := by
      refine two_le_chromaticNumber_of_adj (u := ⟨.inl 0, k2PlusK1_mem_compL 0⟩)
        (v := ⟨.inl 1, k2PlusK1_mem_compL 1⟩) ?_
      change k2PlusK1Graph.Adj (.inl 0) (.inl 1)
      rw [sum_adj_inl]; simp
    exact le_antisymm (hsub.trans hlow) (chromaticNumber_component_le_card_compColorImage α _)
  · have hsub : ((compColorImage α k2PlusK1CompR).card : ℕ∞) ≤ 1 := by
      have hsubf : compColorImage α k2PlusK1CompR ⊆ {α (.inr 0)} := by
        intro a ha
        obtain ⟨v | w, hv, rfl⟩ := mem_compColorImage.mp ha
        · exact False.elim (k2PlusK1_comp_ne ((k2PlusK1_mem_compL v).symm.trans hv))
        · fin_cases w; simp
      exact_mod_cast (Finset.card_le_card hsubf).trans (by simp)
    have hchr : k2PlusK1CompR.toSimpleGraph.chromaticNumber = 1 := by
      refine chromaticNumber_eq_one_iff.mpr ⟨?_, ⟨⟨.inr 0, k2PlusK1_mem_compR 0⟩⟩⟩
      ext ⟨x, hx⟩ ⟨y, hy⟩
      have hx0 : x = .inr 0 := by
        rcases x with u | w
        · exact False.elim (k2PlusK1_comp_ne ((k2PlusK1_mem_compL u).symm.trans hx))
        · fin_cases w; rfl
      have hy0 : y = .inr 0 := by
        rcases y with u | w
        · exact False.elim (k2PlusK1_comp_ne ((k2PlusK1_mem_compL u).symm.trans hy))
        · fin_cases w; rfl
      subst hx0; subst hy0; simp [ConnectedComponent.toSimpleGraph]
    rw [hchr]
    exact le_antisymm hsub (hchr ▸ chromaticNumber_component_le_card_compColorImage α _)

/-- Standing-hypothesis non-vacuity witness for `K_2 ⊕g K_1` and `k = 3`. -/
theorem standing_hypotheses_nonvacuous_sum :
    Nonempty (Fintype (Fin 2 ⊕ Fin 1)) ∧ Nonempty (Fin 2 ⊕ Fin 1) ∧
      k2PlusK1Graph.chromaticNumber < (3 : ℕ∞) ∧
      ∃ α : k2PlusK1Graph.Coloring (Fin 3), IsLinkColoring α := by
  refine ⟨⟨inferInstance⟩, ⟨.inl 0⟩, ?_, k2PlusK1Alpha, k2PlusK1_isLinkColoring k2PlusK1Alpha⟩
  rw [chromaticNumber_sum, completeGraph_eq_top, chromaticNumber_top,
    completeGraph_eq_top, chromaticNumber_top, Fintype.card_fin, Fintype.card_fin]
  exact Nat.cast_lt.mpr (by decide)

/-- Embed a proper `3`-coloring of `K_2 ⊕g K_1` into `linkOrbit k2PlusK1Alpha`. -/
def k2PlusK1Orbit (a b c : Fin 3) (hab : a ≠ b) : linkOrbit k2PlusK1Alpha :=
  ⟨k2PlusK1Coloring a b c hab, k2PlusK1_areEquivalent _ _⟩

@[simp]
theorem k2PlusK1Orbit_coe (a b c : Fin 3) (hab : a ≠ b) :
    (k2PlusK1Orbit a b c hab).1 = k2PlusK1Coloring a b c hab := by rfl

/-- Witness vertex `α₀ = (0, 1; 0)` in `linkOrbit k2PlusK1Alpha`. -/
def k2PlusK1Alpha0 : linkOrbit k2PlusK1Alpha := k2PlusK1Orbit 0 1 0 (by decide)

/-- Witness vertex `α₁ = (2, 1; 0)` in `linkOrbit k2PlusK1Alpha`. -/
def k2PlusK1Alpha1 : linkOrbit k2PlusK1Alpha := k2PlusK1Orbit 2 1 0 (by decide)

/-- Witness vertex `α₂ = (0, 2; 0)` in `linkOrbit k2PlusK1Alpha`. -/
def k2PlusK1Alpha2 : linkOrbit k2PlusK1Alpha := k2PlusK1Orbit 0 2 0 (by decide)

theorem k2PlusK1Alpha0_def : k2PlusK1Alpha0 = k2PlusK1Orbit 0 1 0 (by decide) := by rfl
theorem k2PlusK1Alpha1_def : k2PlusK1Alpha1 = k2PlusK1Orbit 2 1 0 (by decide) := by rfl
theorem k2PlusK1Alpha2_def : k2PlusK1Alpha2 = k2PlusK1Orbit 0 2 0 (by decide) := by rfl

/-- Color-`0` part of `k2PlusK1Alpha` on the `K_2` component. -/
def k2PlusK1PartL0 : compColorImage k2PlusK1Alpha k2PlusK1CompL :=
  ⟨0, mem_compColorImage.mpr ⟨.inl 0, k2PlusK1_mem_compL 0, by rfl⟩⟩

/-- Color-`1` part of `k2PlusK1Alpha` on the `K_2` component. -/
def k2PlusK1PartL1 : compColorImage k2PlusK1Alpha k2PlusK1CompL :=
  ⟨1, mem_compColorImage.mpr ⟨.inl 1, k2PlusK1_mem_compL 1, by rfl⟩⟩

/-- Color-`0` part of `k2PlusK1Alpha` on the `K_1` component. -/
def k2PlusK1PartR0 : compColorImage k2PlusK1Alpha k2PlusK1CompR :=
  ⟨0, mem_compColorImage.mpr ⟨.inr 0, k2PlusK1_mem_compR 0, by rfl⟩⟩

@[simp] theorem k2PlusK1PartL0_val : k2PlusK1PartL0.1 = 0 := by rfl
@[simp] theorem k2PlusK1PartL1_val : k2PlusK1PartL1.1 = 1 := by rfl
@[simp] theorem k2PlusK1PartR0_val : k2PlusK1PartR0.1 = 0 := by rfl

private lemma k2PlusK1_partColor_L0 (β : linkOrbit k2PlusK1Alpha) :
    partColor k2PlusK1Alpha β.1 k2PlusK1CompL k2PlusK1PartL0 = β.1 (.inl 0) :=
  partColor_eq_of_areEquivalent β.2 (k2PlusK1_mem_compL 0) (by rfl)

private lemma k2PlusK1_partColor_L1 (β : linkOrbit k2PlusK1Alpha) :
    partColor k2PlusK1Alpha β.1 k2PlusK1CompL k2PlusK1PartL1 = β.1 (.inl 1) :=
  partColor_eq_of_areEquivalent β.2 (k2PlusK1_mem_compL 1) (by rfl)

private lemma k2PlusK1_partColor_R0 (β : linkOrbit k2PlusK1Alpha) :
    partColor k2PlusK1Alpha β.1 k2PlusK1CompR k2PlusK1PartR0 = β.1 (.inr 0) :=
  partColor_eq_of_areEquivalent β.2 (k2PlusK1_mem_compR 0) (by rfl)

private lemma k2PlusK1_sigma_part_cases
    (p : Σ c : k2PlusK1Graph.ConnectedComponent, compColorImage k2PlusK1Alpha c) :
    p = ⟨k2PlusK1CompL, k2PlusK1PartL0⟩ ∨
      p = ⟨k2PlusK1CompL, k2PlusK1PartL1⟩ ∨
      p = ⟨k2PlusK1CompR, k2PlusK1PartR0⟩ := by
  rcases p with ⟨c, ⟨a, ha⟩⟩
  rcases k2PlusK1_comp_cases c with rfl | rfl
  · obtain ⟨v | w, hv, hval⟩ := mem_compColorImage.mp ha
    · fin_cases v
      · simp only [k2PlusK1Alpha_apply, k2PlusK1Coloring_apply, Sum.elim_inl] at hval
        dsimp at hval; subst hval
        exact Or.inl (Sigma.ext rfl (heq_of_eq (Subtype.ext k2PlusK1PartL0_val.symm)))
      · simp only [k2PlusK1Alpha_apply, k2PlusK1Coloring_apply, Sum.elim_inl] at hval
        dsimp at hval; subst hval
        exact Or.inr (Or.inl (Sigma.ext rfl (heq_of_eq (Subtype.ext k2PlusK1PartL1_val.symm))))
    · exact False.elim (k2PlusK1_comp_ne (hv.symm.trans (k2PlusK1_mem_compR w)))
  · obtain ⟨v | w, hv, hval⟩ := mem_compColorImage.mp ha
    · exact False.elim (k2PlusK1_comp_ne ((k2PlusK1_mem_compL v).symm.trans hv))
    · fin_cases w
      simp only [k2PlusK1Alpha_apply, k2PlusK1Coloring_apply, Sum.elim_inr] at hval
      dsimp at hval; subst hval
      exact Or.inr (Or.inr (Sigma.ext rfl (heq_of_eq (Subtype.ext k2PlusK1PartR0_val.symm))))

private lemma k2PlusK1LinkGraph_adj_iff {β γ : linkOrbit k2PlusK1Alpha} :
    (linkGraph k2PlusK1Alpha).Adj β γ ↔
      (β.1 (.inl 0) ≠ γ.1 (.inl 0) ∧
        β.1 (.inl 1) = γ.1 (.inl 1) ∧ β.1 (.inr 0) = γ.1 (.inr 0)) ∨
      (β.1 (.inl 0) = γ.1 (.inl 0) ∧
        β.1 (.inl 1) ≠ γ.1 (.inl 1) ∧ β.1 (.inr 0) = γ.1 (.inr 0)) ∨
      (β.1 (.inl 0) = γ.1 (.inl 0) ∧
        β.1 (.inl 1) = γ.1 (.inl 1) ∧ β.1 (.inr 0) ≠ γ.1 (.inr 0)) := by
  rw [linkGraph_adj]
  constructor
  · rintro ⟨p, hp, huniq⟩
    rcases k2PlusK1_sigma_part_cases p with rfl | rfl | rfl
    · refine Or.inl ⟨by simpa [k2PlusK1_partColor_L0] using hp, ?_, ?_⟩
      · by_contra hne
        have heq := huniq ⟨k2PlusK1CompL, k2PlusK1PartL1⟩
          (by simpa [k2PlusK1_partColor_L1] using hne)
        have h01 : (0 : Fin 3) = 1 := by
          simpa using congrArg (fun q : Σ c, compColorImage k2PlusK1Alpha c ↦ q.2.1) heq
        exact absurd h01 (by decide)
      · by_contra hne
        exact k2PlusK1_comp_ne (congrArg Sigma.fst (huniq ⟨k2PlusK1CompR, k2PlusK1PartR0⟩
          (by simpa [k2PlusK1_partColor_R0] using hne))).symm
    · refine Or.inr (Or.inl ⟨?_, by simpa [k2PlusK1_partColor_L1] using hp, ?_⟩)
      · by_contra hne
        have heq := huniq ⟨k2PlusK1CompL, k2PlusK1PartL0⟩
          (by simpa [k2PlusK1_partColor_L0] using hne)
        have h01 : (0 : Fin 3) = 1 := by
          simpa using (congrArg (fun q : Σ c, compColorImage k2PlusK1Alpha c ↦ q.2.1) heq).symm
        exact absurd h01 (by decide)
      · by_contra hne
        exact k2PlusK1_comp_ne (congrArg Sigma.fst (huniq ⟨k2PlusK1CompR, k2PlusK1PartR0⟩
          (by simpa [k2PlusK1_partColor_R0] using hne))).symm
    · refine Or.inr (Or.inr ⟨?_, ?_, by simpa [k2PlusK1_partColor_R0] using hp⟩)
      · by_contra hne
        exact k2PlusK1_comp_ne (congrArg Sigma.fst (huniq ⟨k2PlusK1CompL, k2PlusK1PartL0⟩
          (by simpa [k2PlusK1_partColor_L0] using hne)))
      · by_contra hne
        exact k2PlusK1_comp_ne (congrArg Sigma.fst (huniq ⟨k2PlusK1CompL, k2PlusK1PartL1⟩
          (by simpa [k2PlusK1_partColor_L1] using hne)))
  · rintro (⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩)
    · refine ⟨⟨k2PlusK1CompL, k2PlusK1PartL0⟩, by simpa [k2PlusK1_partColor_L0] using h0, ?_⟩
      rintro q hq; rcases k2PlusK1_sigma_part_cases q with rfl | rfl | rfl
      · rfl
      · exact False.elim (hq (by simpa [k2PlusK1_partColor_L1] using h1))
      · exact False.elim (hq (by simpa [k2PlusK1_partColor_R0] using h2))
    · refine ⟨⟨k2PlusK1CompL, k2PlusK1PartL1⟩, by simpa [k2PlusK1_partColor_L1] using h1, ?_⟩
      rintro q hq; rcases k2PlusK1_sigma_part_cases q with rfl | rfl | rfl
      · exact False.elim (hq (by simpa [k2PlusK1_partColor_L0] using h0))
      · rfl
      · exact False.elim (hq (by simpa [k2PlusK1_partColor_R0] using h2))
    · refine ⟨⟨k2PlusK1CompR, k2PlusK1PartR0⟩, by simpa [k2PlusK1_partColor_R0] using h2, ?_⟩
      rintro q hq; rcases k2PlusK1_sigma_part_cases q with rfl | rfl | rfl
      · exact False.elim (hq (by simpa [k2PlusK1_partColor_L0] using h0))
      · exact False.elim (hq (by simpa [k2PlusK1_partColor_L1] using h1))
      · rfl

private lemma k2PlusK1Orbit_adj_iff (a₁ b₁ c₁ a₂ b₂ c₂ : Fin 3)
    (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂) :
    (linkGraph k2PlusK1Alpha).Adj (k2PlusK1Orbit a₁ b₁ c₁ h₁) (k2PlusK1Orbit a₂ b₂ c₂ h₂) ↔
      (a₁ ≠ a₂ ∧ b₁ = b₂ ∧ c₁ = c₂) ∨
      (a₁ = a₂ ∧ b₁ ≠ b₂ ∧ c₁ = c₂) ∨
      (a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ ≠ c₂) := by
  rw [k2PlusK1LinkGraph_adj_iff]; simp

/-- `(k2PlusK1Alpha1, k2PlusK1Alpha0, k2PlusK1Alpha2)` satisfies all hypotheses of
Lemma `lem:length-4-path`. -/
theorem k2PlusK1_lem_length_4_path_hypotheses :
    IsLinkColoring k2PlusK1Alpha ∧
      HasLLGEdgeLabel k2PlusK1Alpha k2PlusK1Alpha1 k2PlusK1Alpha0 k2PlusK1CompL
        k2PlusK1PartL0 2 0 ∧
      HasLLGEdgeLabel k2PlusK1Alpha k2PlusK1Alpha0 k2PlusK1Alpha2 k2PlusK1CompL
        k2PlusK1PartL1 1 2 ∧
      ¬ (linkGraph k2PlusK1Alpha).Adj k2PlusK1Alpha1 k2PlusK1Alpha2 ∧
      ∀ ζ : linkOrbit k2PlusK1Alpha,
        (linkGraph k2PlusK1Alpha).Adj k2PlusK1Alpha1 ζ →
        (linkGraph k2PlusK1Alpha).Adj ζ k2PlusK1Alpha2 →
        ζ = k2PlusK1Alpha0 := by
  refine ⟨k2PlusK1_isLinkColoring k2PlusK1Alpha, ?_, ?_, ?_, ?_⟩
  · rw [hasLLGEdgeLabel_def]
    refine ⟨?_, ?_, ?_, by decide, fun p hp ↦ ?_⟩
    · rw [k2PlusK1Alpha1_def, k2PlusK1Alpha0_def, k2PlusK1Orbit_adj_iff]; decide
    · rw [k2PlusK1_partColor_L0, k2PlusK1Alpha1_def]; simp
    · rw [k2PlusK1_partColor_L0, k2PlusK1Alpha0_def]; simp
    · rcases k2PlusK1_sigma_part_cases p with rfl | rfl | rfl
      · exact False.elim (hp rfl)
      · rw [k2PlusK1_partColor_L1, k2PlusK1_partColor_L1, k2PlusK1Alpha1_def, k2PlusK1Alpha0_def]
        simp
      · rw [k2PlusK1_partColor_R0, k2PlusK1_partColor_R0, k2PlusK1Alpha1_def, k2PlusK1Alpha0_def]
        simp
  · rw [hasLLGEdgeLabel_def]
    refine ⟨?_, ?_, ?_, by decide, fun p hp ↦ ?_⟩
    · rw [k2PlusK1Alpha0_def, k2PlusK1Alpha2_def, k2PlusK1Orbit_adj_iff]; decide
    · rw [k2PlusK1_partColor_L1, k2PlusK1Alpha0_def]; simp
    · rw [k2PlusK1_partColor_L1, k2PlusK1Alpha2_def]; simp
    · rcases k2PlusK1_sigma_part_cases p with rfl | rfl | rfl
      · rw [k2PlusK1_partColor_L0, k2PlusK1_partColor_L0, k2PlusK1Alpha0_def, k2PlusK1Alpha2_def]
        simp
      · exact False.elim (hp rfl)
      · rw [k2PlusK1_partColor_R0, k2PlusK1_partColor_R0, k2PlusK1Alpha0_def, k2PlusK1Alpha2_def]
        simp
  · rw [k2PlusK1Alpha1_def, k2PlusK1Alpha2_def, k2PlusK1Orbit_adj_iff]; decide
  · intro ζ h1 h2
    rw [k2PlusK1LinkGraph_adj_iff] at h1 h2
    have hval : ζ.1 (.inl 0) ≠ ζ.1 (.inl 1) := ζ.1.valid (sum_adj_inl.mpr (by simp))
    simp only [k2PlusK1Alpha1_def, k2PlusK1Alpha2_def, k2PlusK1Orbit_coe, k2PlusK1Coloring_apply,
      Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h1 h2
    have h0 : ζ.1 (.inl 0) = 0 := by omega
    have h1' : ζ.1 (.inl 1) = 1 := by omega
    have h2' : ζ.1 (.inr 0) = 0 := by omega
    refine Subtype.ext (DFunLike.ext _ _ fun v ↦ ?_)
    rcases v with u | w
    · fin_cases u <;> simp [k2PlusK1Alpha0_def, h0, h1']
    · fin_cases w; simp [k2PlusK1Alpha0_def, h2']

private lemma k2PlusK1_no_avoiding_walk_le_three_aux {a b : linkOrbit k2PlusK1Alpha}
    (p : (linkGraph k2PlusK1Alpha).Walk a b)
    (ha : a = k2PlusK1Alpha1) (hb : b = k2PlusK1Alpha2)
    (hlen : p.length ≤ 3) : k2PlusK1Alpha0 ∈ p.support := by
  cases p with
  | nil =>
    exfalso
    have h0 : k2PlusK1Alpha1.1 (.inl 0) = k2PlusK1Alpha2.1 (.inl 0) :=
      congrArg (fun x : linkOrbit k2PlusK1Alpha ↦ x.1 (.inl 0)) (ha.symm.trans hb)
    simp [k2PlusK1Alpha1_def, k2PlusK1Alpha2_def] at h0
  | cons hadj1 p1 =>
    cases p1 with
    | nil =>
      subst ha; subst hb
      exact False.elim (k2PlusK1_lem_length_4_path_hypotheses.2.2.2.1 hadj1)
    | cons hadj2 p2 =>
      cases p2 with
      | nil =>
        subst ha; subst hb
        have hu := k2PlusK1_lem_length_4_path_hypotheses.2.2.2.2 _ hadj1 hadj2
        subst hu; simp
      | cons hadj3 p3 =>
        cases p3 with
        | nil =>
          subst ha; subst hb
          by_contra hnot
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false, not_or] at hnot
          rename_i u v
          have hval_u : u.1 (.inl 0) ≠ u.1 (.inl 1) := u.1.valid (sum_adj_inl.mpr (by simp))
          have hval_v : v.1 (.inl 0) ≠ v.1 (.inl 1) := v.1.valid (sum_adj_inl.mpr (by simp))
          rw [k2PlusK1LinkGraph_adj_iff] at hadj1 hadj2 hadj3
          simp only [k2PlusK1Alpha1_def, k2PlusK1Alpha2_def, k2PlusK1Orbit_coe,
            k2PlusK1Coloring_apply, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one] at hadj1 hadj3
          have hneq : ∀ {x : linkOrbit k2PlusK1Alpha}, k2PlusK1Alpha0 ≠ x →
              ¬ (x.1 (.inl 0) = 0 ∧ x.1 (.inl 1) = 1 ∧ x.1 (.inr 0) = 0) := by
            intro x hne ⟨hxa, hxb, hxc⟩
            apply hne; refine Subtype.ext (DFunLike.ext _ _ fun y ↦ ?_)
            rcases y with i | j
            · fin_cases i <;> simp [k2PlusK1Alpha0_def, hxa, hxb]
            · fin_cases j; simp [k2PlusK1Alpha0_def, hxc]
          have hu0 := hneq hnot.2.1
          have hv0 := hneq hnot.2.2.1
          omega
        | cons hadj4 p4 => simp only [Walk.length_cons] at hlen; omega

/-- No `k2PlusK1Alpha0`-avoiding walk from `k2PlusK1Alpha1` to `k2PlusK1Alpha2` has length
`≤ 3` in `linkGraph k2PlusK1Alpha`. -/
theorem k2PlusK1_no_avoiding_walk_le_three
    (p : (linkGraph k2PlusK1Alpha).Walk k2PlusK1Alpha1 k2PlusK1Alpha2)
    (hlen : p.length ≤ 3) : k2PlusK1Alpha0 ∈ p.support :=
  k2PlusK1_no_avoiding_walk_le_three_aux p rfl rfl hlen

/-- Disproof of uniqueness in `lem:length-4-path` when `k = χ + 1 = 3` and no shorter
`α₀`-avoiding walk exists: two distinct `α₀`-avoiding paths of length `4` exist on
`K_2 ⊕g K_1`. -/
theorem erratum_two_length_four_paths_K2_plus_K1_three_colors :
    (∀ p : (linkGraph k2PlusK1Alpha).Walk k2PlusK1Alpha1 k2PlusK1Alpha2,
      k2PlusK1Alpha0 ∉ p.support → 4 ≤ p.length) ∧
    ∃ p₁ p₂ : (linkGraph k2PlusK1Alpha).Walk k2PlusK1Alpha1 k2PlusK1Alpha2,
      p₁ ≠ p₂ ∧
      p₁.IsPath ∧ p₁.length = 4 ∧ k2PlusK1Alpha0 ∉ p₁.support ∧
      p₂.IsPath ∧ p₂.length = 4 ∧ k2PlusK1Alpha0 ∉ p₂.support := by
  refine ⟨fun p hp ↦ by_contra fun hlt ↦
      hp (k2PlusK1_no_avoiding_walk_le_three p (by omega)), ?_⟩
  let b₁ := k2PlusK1Orbit 2 0 0 (by decide); let g₁ := k2PlusK1Orbit 1 0 0 (by decide)
  let d₁ := k2PlusK1Orbit 1 2 0 (by decide); let b₂ := k2PlusK1Orbit 2 1 1 (by decide)
  let g₂ := k2PlusK1Orbit 0 1 1 (by decide); let d₂ := k2PlusK1Orbit 0 2 1 (by decide)
  have h1a : (linkGraph k2PlusK1Alpha).Adj k2PlusK1Alpha1 b₁ := by
    rw [k2PlusK1Alpha1_def, k2PlusK1Orbit_adj_iff]; decide
  have h1b : (linkGraph k2PlusK1Alpha).Adj b₁ g₁ := by rw [k2PlusK1Orbit_adj_iff]; decide
  have h1c : (linkGraph k2PlusK1Alpha).Adj g₁ d₁ := by rw [k2PlusK1Orbit_adj_iff]; decide
  have h1d : (linkGraph k2PlusK1Alpha).Adj d₁ k2PlusK1Alpha2 := by
    rw [k2PlusK1Alpha2_def, k2PlusK1Orbit_adj_iff]; decide
  have h2a : (linkGraph k2PlusK1Alpha).Adj k2PlusK1Alpha1 b₂ := by
    rw [k2PlusK1Alpha1_def, k2PlusK1Orbit_adj_iff]; decide
  have h2b : (linkGraph k2PlusK1Alpha).Adj b₂ g₂ := by rw [k2PlusK1Orbit_adj_iff]; decide
  have h2c : (linkGraph k2PlusK1Alpha).Adj g₂ d₂ := by rw [k2PlusK1Orbit_adj_iff]; decide
  have h2d : (linkGraph k2PlusK1Alpha).Adj d₂ k2PlusK1Alpha2 := by
    rw [k2PlusK1Alpha2_def, k2PlusK1Orbit_adj_iff]; decide
  let p₁ := Walk.cons h1a (Walk.cons h1b (Walk.cons h1c (Walk.cons h1d Walk.nil)))
  let p₂ := Walk.cons h2a (Walk.cons h2b (Walk.cons h2c (Walk.cons h2d Walk.nil)))
  let f : linkOrbit k2PlusK1Alpha → Fin 3 × Fin 3 × Fin 3 :=
    fun x ↦ (x.1 (.inl 0), x.1 (.inl 1), x.1 (.inr 0))
  refine ⟨p₁, p₂, ?_, Walk.IsPath.mk' (List.Nodup.of_map f ?_), rfl, fun hmem ↦ ?_,
    Walk.IsPath.mk' (List.Nodup.of_map f ?_), rfl, fun hmem ↦ ?_⟩
  · intro heq
    have hsup := congrArg Walk.support heq
    simp only [p₁, p₂, Walk.support_cons, List.cons.injEq] at hsup
    have hfst := congrArg (fun x : linkOrbit k2PlusK1Alpha ↦ x.1 (.inl 1)) hsup.2.1
    simp [b₁, b₂] at hfst
  · simp only [p₁, Walk.support_cons, Walk.support_nil, List.map_cons, List.map_nil, f,
      k2PlusK1Alpha1_def, k2PlusK1Alpha2_def, b₁, g₁, d₁, k2PlusK1Orbit_coe,
      k2PlusK1Coloring_apply, Sum.elim_inl, Sum.elim_inr]
    decide
  · have hf := List.mem_map_of_mem (f := f) hmem
    simp only [p₁, Walk.support_cons, Walk.support_nil, List.map_cons, List.map_nil, f,
      k2PlusK1Alpha0_def, k2PlusK1Alpha1_def, k2PlusK1Alpha2_def, b₁, g₁, d₁, k2PlusK1Orbit_coe,
      k2PlusK1Coloring_apply, Sum.elim_inl, Sum.elim_inr] at hf
    revert hf; decide
  · simp only [p₂, Walk.support_cons, Walk.support_nil, List.map_cons, List.map_nil, f,
      k2PlusK1Alpha1_def, k2PlusK1Alpha2_def, b₂, g₂, d₂, k2PlusK1Orbit_coe,
      k2PlusK1Coloring_apply, Sum.elim_inl, Sum.elim_inr]
    decide
  · have hf := List.mem_map_of_mem (f := f) hmem
    simp only [p₂, Walk.support_cons, Walk.support_nil, List.map_cons, List.map_nil, f,
      k2PlusK1Alpha0_def, k2PlusK1Alpha1_def, k2PlusK1Alpha2_def, b₂, g₂, d₂, k2PlusK1Orbit_coe,
      k2PlusK1Coloring_apply, Sum.elim_inl, Sum.elim_inr] at hf
    revert hf; decide

end Counterexample2

end Papers.arxiv_2504_20978
