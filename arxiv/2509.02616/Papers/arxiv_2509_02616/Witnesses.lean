module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Manas, "Sorting with constraints",
   arXiv:2509.02616, https://arxiv.org/abs/2509.02616. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.Sort.LEQuery
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Finset.Basic
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2509_02616.CliqueSolve
public import Papers.arxiv_2509_02616.ColorSolve
public import Papers.arxiv_2509_02616.Defs
public import Papers.arxiv_2509_02616.RandomGraph
public import Papers.arxiv_2509_02616.SelectPivot

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Non-Vacuity Witnesses for `arXiv:2509.02616`

Concrete, non-degenerate intended-domain witnesses jointly inhabiting all hypotheses of the main
theorems across Sections 1–5 of A. Manas, "Sorting with constraints" (`arXiv:2509.02616`),
including:

- A Hamiltonian instance on `Fin 3` (`pathThreeGraph` / `pathThreeDigraph`) witnessing
  `IsHamiltonianPath` and `isHamiltonianPath_unique`.
- A non-Hamiltonian `n = 33 > 10 * 3` comparability graph `matchingComplGraph` with 16 forbidden
  edges (`ω(H) = 2`, `χ(H) = 2`, `k = 3`), acyclic orientation `matchingComplDigraph`, and
  neighborhood `S` of size `32 > 10 * 3`, jointly inhabiting all hypotheses of `ColorSolve`,
  `Select`, `Pivot` (Lemmas 4.1, 4.2, Claim 4.3), `DirectEdges` (Lemma 4.4), `CliqueSolve`, and
  `erdosRenyiSolve`.
-/

public section

namespace Papers.arxiv_2509_02616

open Cslib.Query unitInterval

/-! ### Hamiltonian Witness (`Fin 3`) -/

/-- The 3-vertex path `0 → 1 → 2` in `pathThreeDigraph` is a Hamiltonian path, and it is the
unique Hamiltonian path of `pathThreeDigraph`. -/
theorem pathThree_hamiltonianPath_witness :
    IsHamiltonianPath pathThreeDigraph [(0 : Fin 3), 1, 2] ∧
      ∀ l : List (Fin 3), IsHamiltonianPath pathThreeDigraph l → l = [0, 1, 2] := by
  have hham : IsHamiltonianPath pathThreeDigraph [(0 : Fin 3), 1, 2] := by
    refine ⟨by decide, fun x ↦ ?_, ?_⟩
    · fin_cases x <;> simp
    · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true,
        pathThreeDigraph_adj_iff]
      decide
  refine ⟨hham, fun l hl ↦ isHamiltonianPath_unique pathThree_valid_instance.1.acyclic hl hham⟩

/-! ### Non-Hamiltonian Large (`n = 33 > 10k`) Witness -/

/-- Comparability graph on `Fin 33` whose forbidden complement `H = Gᶜ` is a matching of 16
disjoint edges `{2i, 2i+1}` (`0 ≤ i < 16`) plus isolated vertex `32`. Thus `G ≠ ⊥`, `G ≠ ⊤`,
`ω(H) = 2`, and `χ(H) = 2`. -/
def matchingComplGraph : SimpleGraph (Fin 33) where
  Adj u v := u.val / 2 ≠ v.val / 2
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

/-- Acyclic orientation of `matchingComplGraph` directing `u → v` whenever `u / 2 < v / 2`. -/
def matchingComplDigraph : Digraph (Fin 33) where
  Adj u v := u.val / 2 < v.val / 2

/-- Proper 2-coloring of `matchingComplGraphᶜ` by vertex parity (`v % 2`). -/
def matchingComplColoring : matchingComplGraphᶜ.Coloring (Fin 2) :=
  SimpleGraph.Coloring.mk (fun v ↦ ⟨v.val % 2, Nat.mod_lt _ (by omega)⟩) fun {v w} h ↦ by
    have hne : v ≠ w := h.1
    have hnot : ¬ matchingComplGraph.Adj v w := h.2
    have hdiv : v.val / 2 = w.val / 2 := not_ne_iff.mp hnot
    intro heq
    have hmod : v.val % 2 = w.val % 2 := congrArg Fin.val heq
    exact hne (Fin.ext (by omega))

private lemma matchingComplDigraph_transGen {u v : Fin 33}
    (h : Relation.TransGen matchingComplDigraph.Adj u v) : u.val / 2 < v.val / 2 := by
  induction h with
  | single h1 => exact h1
  | tail _ h2 ih => exact lt_trans ih h2

/-- `matchingComplDigraph` is an acyclic orientation of `matchingComplGraph` which is neither
empty nor complete, has no empty induced 3-vertex subgraph (`k = 3`), and admits no Hamiltonian
path. -/
theorem matchingCompl_properties :
    IsAcyclicOrientation matchingComplGraph matchingComplDigraph ∧
    HasNoEmptyInduced matchingComplDigraph 3 ∧
    matchingComplGraph ≠ ⊥ ∧
    matchingComplGraph ≠ ⊤ ∧
    ¬ ∃ l : List (Fin 33), IsHamiltonianPath matchingComplDigraph l := by
  have hO : IsOrientation matchingComplGraph matchingComplDigraph :=
    { adj_of_dir := fun {_ _} h ↦ ne_of_lt h
      dir_of_adj := fun {_ _} h ↦ lt_or_gt_of_ne h
      asymm := fun {_ _} h1 h2 ↦ lt_asymm h1 h2 }
  have hA : IsAcyclic matchingComplDigraph := by
    rw [isAcyclic_iff]
    intro v h
    exact lt_irrefl _ (matchingComplDigraph_transGen h)
  have hOD : IsAcyclicOrientation matchingComplGraph matchingComplDigraph := ⟨hO, hA⟩
  have hNoEmpty : HasNoEmptyInduced matchingComplDigraph 3 := by
    rw [hasNoEmptyInduced_iff]
    intro S hScard
    by_contra hnone
    push Not at hnone
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨u₀, hu₀⟩
    have hinj : Set.InjOn (fun v : Fin 33 ↦ (⟨v.val % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2))
        (S : Set (Fin 33)) := by
      intro a ha b hb hab
      have ha1 : ¬ u₀.val / 2 < a.val / 2 := hnone u₀ hu₀ a ha
      have ha2 : ¬ a.val / 2 < u₀.val / 2 := hnone a ha u₀ hu₀
      have hb1 : ¬ u₀.val / 2 < b.val / 2 := hnone u₀ hu₀ b hb
      have hb2 : ¬ b.val / 2 < u₀.val / 2 := hnone b hb u₀ hu₀
      have hmod : a.val % 2 = b.val % 2 := congrArg Fin.val hab
      exact Fin.ext (by omega)
    have hle : S.card ≤ (Finset.univ : Finset (Fin 2)).card :=
      Finset.card_le_card_of_injOn _ (fun _ _ ↦ Finset.mem_univ _) hinj
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    omega
  have hne_bot : matchingComplGraph ≠ ⊥ := by
    intro h
    have hadj : matchingComplGraph.Adj 0 2 := by
      change (0 : Fin 33).val / 2 ≠ (2 : Fin 33).val / 2
      omega
    rw [h] at hadj
    exact hadj
  have hne_top : matchingComplGraph ≠ ⊤ := by
    intro h
    have hnot : ¬ matchingComplGraph.Adj 0 1 := by
      change ¬ (0 : Fin 33).val / 2 ≠ (1 : Fin 33).val / 2
      omega
    rw [h] at hnot
    exact hnot (by decide)
  have hno_ham : ¬ ∃ l : List (Fin 33), IsHamiltonianPath matchingComplDigraph l := by
    rintro ⟨l, hnodup, hmem, hchain⟩
    have h0 : (0 : Fin 33) ∈ l := hmem 0
    have h1 : (1 : Fin 33) ∈ l := hmem 1
    obtain ⟨i, hi, rfl_i⟩ := List.getElem_of_mem h0
    obtain ⟨j, hj, rfl_j⟩ := List.getElem_of_mem h1
    have hlt_or : i < j ∨ j < i := by
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact Or.inl hij
      · exfalso
        have : (0 : Fin 33) = 1 := rfl_i.symm.trans rfl_j
        exact absurd this (by decide)
      · exact Or.inr hji
    have hpath : ∀ a b : ℕ, (ha : a < l.length) → (hb : b < l.length) → a < b →
        Relation.TransGen matchingComplDigraph.Adj l[a] l[b] := by
      intro a b ha hb hab
      induction b with
      | zero => omega
      | succ b ih =>
        have hstep : matchingComplDigraph.Adj l[b] l[b + 1] :=
          List.isChain_iff_getElem.mp hchain b (by omega)
        by_cases hEq : a = b
        · subst hEq; exact Relation.TransGen.single hstep
        · exact Relation.TransGen.tail (ih (by omega) (by omega)) hstep
    rcases hlt_or with hij | hji
    · have hp := matchingComplDigraph_transGen (hpath i j hi hj hij)
      rw [rfl_i, rfl_j] at hp
      norm_num at hp
    · have hp := matchingComplDigraph_transGen (hpath j i hj hi hji)
      rw [rfl_i, rfl_j] at hp
      norm_num at hp
  exact ⟨hOD, hNoEmpty, hne_bot, hne_top, hno_ham⟩

/-- Joint non-vacuity witness for the headline theorems of Sections 3, 4, and 5 on the
non-degenerate 33-vertex instance `matchingComplGraph` / `matchingComplDigraph` (with `k = 3`,
`n = 33 > 10k`, `H ≠ ⊥`, `G ≠ ⊥`, and pivot-triggering neighborhood `S` of size `32 > 10k`). -/
theorem main_theorems_joint_witness :
    let G := matchingComplGraph
    let D := matchingComplDigraph
    let S : Finset (Fin 33) := Finset.univ.erase 32
    let pHalf : I := ⟨1 / 2, by norm_num⟩
    ∃ oracle : {ι : Type} → LEQuery (Fin 33) ι → ι,
      IsProbeOracle G D oracle ∧
      (colorSolve G matchingComplColoring).eval oracle = D ∧
      (colorSolveByChromaticNumber G).eval oracle = D ∧
      ((colorSolveByChromaticNumber G).countQueries oracle : ℝ) ≤
        4 * (33 : ℝ) * Real.log 33 + 2 * (33 : ℝ) * (Gᶜ.chromaticNumber.toNat : ℝ) ∧
      (33 : ℝ) / 2 < ((select D 3).active.card : ℝ) ∧
      (33 : ℝ) / 9 ≤ ((pivot matchingCompl_properties.1.acyclic matchingCompl_properties.2.1
        (by simp)).upper.card : ℝ) ∧
      ((directEdges D 3 32 S).countQueries oracle : ℝ) ≤ 26 * 3 * Real.log 32 ∧
      (cliqueSolve G 3).eval oracle = D ∧
      (cliqueSolveByCliqueNum G).eval oracle = D ∧
      ((cliqueSolveByCliqueNum G).countQueries oracle : ℝ) ≤
        52 * (33 : ℝ) * (Gᶜ.cliqueNum : ℝ) * Real.log 33 ∧
      (erdosRenyiSolve pHalf G).eval oracle = D := by
  classical
  intro G D S pHalf
  have hOD : IsAcyclicOrientation G D := matchingCompl_properties.1
  have hNoEmpty : HasNoEmptyInduced D 3 := matchingCompl_properties.2.1
  let o : {ι : Type} → LEQuery (Fin 33) ι → ι := fun {_} q ↦ probeOracle D q
  have hP : IsProbeOracle G D o := isProbeOracle_probeOracle G D
  refine ⟨o, hP, ?_⟩
  have hcard33 : 10 * 3 < Fintype.card (Fin 33) := by simp
  have hS_card : S.card = 32 := by
    simp [S]
  have h42 := lem_4_2_upper hOD.acyclic hNoEmpty hcard33
  have h41 := lem_4_1 hOD.acyclic hNoEmpty hcard33
  have h44 := lem_4_4 D (k := 3) (by omega) o 32 S (by omega)
    (hOD.acyclic.induced S) (hNoEmpty.induced S)
  rw [hS_card] at h44
  have hcs_q := colorSolveByChromaticNumber_queries_le_real G (by simp) o
  have hcl_q := cliqueSolveByCliqueNum_queries_le (G := G) (D := D) (by simp) hOD hP
  simp only [Fintype.card_fin] at h42 h41 hcs_q hcl_q
  refine ⟨colorSolve_correct hOD matchingComplColoring hP,
    colorSolveByChromaticNumber_correct hOD hP,
    hcs_q,
    h42.1,
    ?_,
    ?_,
    cliqueSolve_correct 3 hOD hP,
    cliqueSolveByCliqueNum_correct hOD hP,
    hcl_q,
    erdosRenyiSolve_correct pHalf hOD hP⟩
  · have hup := h41.2.2.2.1
    norm_num at hup ⊢
    exact hup
  · simpa only [Nat.cast_ofNat] using h44

end Papers.arxiv_2509_02616
