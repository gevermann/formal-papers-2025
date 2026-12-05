module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Clow, Erin Meger, "Cops and
   Robbers on Graphs with Path Constraints", arXiv:2509.10941v1,
   https://arxiv.org/abs/2509.10941v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10941.Defs
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Clique Substitution and Path-to-Claw Reduction (Section 4 & Theorem 1.3)

Formalization of Section 4 and Theorem 1.3 of Alexander Clow and Erin Meger,
*Cops and Robbers on Graphs with Path Constraints* (`arXiv:2509.10941`), under standard Lean
axioms:

- `lemma_4_1_cliqueSub_neighborhood`, `lemma_4_1_cliqueSub_neighborhood_ncard`,
  `lemma_4_1_cliqueSub_neighborhood_card`: Lemma 4.1 — the neighborhood of each dart `(u, v)` in
  `cliqueSubstitution G` partitions into two disjoint cliques with no cross edges, one of size
  `deg(u) - 1` and the other `{ (v, u) }` of size `1`.
- `cliqueSubstitution_clawFree`, `cliqueSubstitution_butterflyFree`: immediate corollaries that
  `cliqueSubstitution G` is `(claw, butterfly)`-free.
- `lemma_4_2_cliqueSub_c4_free`, `lemma_4_2_cliqueSub_c5_free`,
  `lemma_4_2_cliqueSub_c4_c5_free`: Lemma 4.2 — `cliqueSubstitution G` is `(C_4, C_5)`-free.
- `lemma_4_3_cliqueSub_induced_paths_of_forall`, `lemma_4_3_cliqueSub_induced_paths`: Lemma 4.3 —
  if every path in `G` has order at most `p`, then `cliqueSubstitution G` is `P_{2p+1}`-free.
- `lemma_4_4_cliqueSub_copNumber`, `lemma_4_4_cliqueSub_copNumber_of_connected`: Lemma 4.4
  (Joret–Kamiński–Theis, Lemma 2.2) — `c(G) ≤ c(cliqueSubstitution G)` whenever `G` has no
  isolated vertices (in particular when `G` is connected on at least two vertices).
- `theorem_1_3_path_to_claw_reduction`: Theorem 1.3 — every finite connected graph `G` with
  longest path order `p` and `c(G) ≥ t` yields a finite connected
  `(P_{2p+1}, claw, butterfly, C_4, C_5)`-free graph `H` with `c(H) ≥ t`.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2509_10941

/-! ### Private Dart and Induced-Path Helpers -/

private lemma cliqueSub_adj_of_eq_fst {V : Type*} {G : SimpleGraph V} {x y : G.Dart}
    (hfst : x.fst = y.fst) (hne : x ≠ y) : (cliqueSubstitution G).Adj x y := by
  rw [cliqueSubstitution_adj_iff]
  refine .inl ⟨hfst, fun hsnd ↦ hne ?_⟩
  exact Dart.ext x y (Prod.ext hfst hsnd)

private lemma cliqueSub_fst_ne_of_not_adj {V : Type*} {G : SimpleGraph V} {x y : G.Dart}
    (hna : ¬ (cliqueSubstitution G).Adj x y) (hne : x ≠ y) : x.fst ≠ y.fst :=
  fun hfst ↦ hna (cliqueSub_adj_of_eq_fst hfst hne)

private lemma hasPathOfOrder_of_injective_seq {V : Type*} {G : SimpleGraph V} :
    ∀ (m : ℕ) (v : Fin (m + 1) → V),
      Function.Injective v →
      (∀ (i : ℕ) (hi : i + 1 < m + 1), G.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩)) →
      ∃ p : G.Walk (v ⟨0, Nat.zero_lt_succ m⟩) (v ⟨m, Nat.lt_succ_self m⟩),
        p.IsPath ∧ p.support.length = m + 1 ∧ ∀ u ∈ p.support, ∃ i : Fin (m + 1), u = v i
  | 0, v, _, _ =>
      ⟨Walk.nil, Walk.IsPath.nil, rfl, fun u hu ↦ by
        simp only [Walk.support_nil, List.mem_singleton] at hu
        exact ⟨⟨0, Nat.zero_lt_succ 0⟩, hu⟩⟩
  | m + 1, v, hinj, hadj => by
      let v' : Fin (m + 1) → V := fun i ↦ v i.succ
      have hinj' : Function.Injective v' := hinj.comp (Fin.succ_injective _)
      have hadj' : ∀ (i : ℕ) (hi : i + 1 < m + 1),
          G.Adj (v' ⟨i, by omega⟩) (v' ⟨i + 1, hi⟩) := fun i hi ↦ by
        exact hadj (i + 1) (by omega)
      obtain ⟨q, hq_path, hq_len, hq_mem⟩ :=
        hasPathOfOrder_of_injective_seq m v' hinj' hadj'
      have h01 : G.Adj (v ⟨0, Nat.zero_lt_succ (m + 1)⟩) (v' ⟨0, Nat.zero_lt_succ m⟩) :=
        hadj 0 (by omega)
      have hnotmem : v ⟨0, Nat.zero_lt_succ (m + 1)⟩ ∉ q.support := by
        intro hmem
        obtain ⟨j, hj⟩ := hq_mem _ hmem
        have hzero : (⟨0, Nat.zero_lt_succ (m + 1)⟩ : Fin (m + 2)) = j.succ := hinj hj
        exact Fin.succ_ne_zero j hzero.symm
      refine ⟨Walk.cons h01 q, hq_path.cons hnotmem, ?_, fun u hu ↦ ?_⟩
      · rw [Walk.support_cons, List.length_cons, hq_len]
      · simp only [Walk.support_cons, List.mem_cons] at hu
        rcases hu with rfl | hmem
        · exact ⟨⟨0, Nat.zero_lt_succ (m + 1)⟩, rfl⟩
        · obtain ⟨j, rfl⟩ := hq_mem u hmem
          exact ⟨j.succ, rfl⟩

/-! ### 1. Lemma 4.1: Neighborhood Structure and `(claw, butterfly)`-Freeness -/

section Lemma4_1

/-- **Lemma 4.1** (neighborhood structure): for any dart `d` in `cliqueSubstitution G`, its
neighborhood splits into two disjoint cliques `A = {x | x.fst = d.fst ∧ x ≠ d}` and
`B = {d.symm}` with no edges between `A` and `B`, where `B` has cardinality `1`. -/
theorem lemma_4_1_cliqueSub_neighborhood {V : Type*} (G : SimpleGraph V) (d : G.Dart) :
    let A : Set G.Dart := {x : G.Dart | x.fst = d.fst ∧ x ≠ d}
    let B : Set G.Dart := {d.symm}
    (cliqueSubstitution G).neighborSet d = A ∪ B ∧
    Disjoint A B ∧
    (cliqueSubstitution G).IsClique A ∧
    (cliqueSubstitution G).IsClique B ∧
    (∀ x ∈ A, ∀ y ∈ B, ¬ (cliqueSubstitution G).Adj x y) ∧
    B.ncard = 1 := by
  intro A B
  refine ⟨?_, ?_, ?_, ?_, ?_, Set.ncard_singleton d.symm⟩
  · ext x
    simp only [mem_neighborSet, cliqueSubstitution_adj_iff, Set.mem_union, Set.mem_ofPred_eq,
      Set.mem_singleton_iff, A, B]
    constructor
    · rintro (⟨h1, h2⟩ | rfl)
      · exact .inl ⟨h1.symm, fun hxd ↦ h2 (congrArg (fun z : G.Dart ↦ z.snd) hxd.symm)⟩
      · exact .inr rfl
    · rintro (⟨h1, hne⟩ | rfl)
      · exact .inl ⟨h1.symm, fun h2 ↦ hne (Dart.ext x d (Prod.ext h1 h2.symm))⟩
      · exact .inr rfl
  · rw [Set.disjoint_singleton_right]
    rintro ⟨hfst, _⟩
    exact d.adj.ne hfst.symm
  · intro x hx y hy hxy
    exact cliqueSub_adj_of_eq_fst (hx.1.trans hy.1.symm) hxy
  · intro x hx y hy hxy
    simp only [Set.mem_singleton_iff, B] at hx hy
    exact (hxy (hx.trans hy.symm)).elim
  · intro x hx y hy hadj
    simp only [Set.mem_singleton_iff, B] at hy
    subst hy
    rw [cliqueSubstitution_adj_iff] at hadj
    rcases hadj with ⟨h1, _⟩ | h2
    · exact d.adj.ne (hx.1.symm.trans h1)
    · have hxd : x = d := by
        simpa [Dart.symm_symm] using congrArg Dart.symm h2.symm
      exact hx.2 hxd

/-- **Lemma 4.1** (cardinality in terms of `ncard`): the first clique
`{x : G.Dart | x.fst = d.fst ∧ x ≠ d}` in the neighborhood of `d` has size
`(G.neighborSet d.fst).ncard - 1`. -/
theorem lemma_4_1_cliqueSub_neighborhood_ncard {V : Type*} {G : SimpleGraph V} (d : G.Dart) :
    ({x : G.Dart | x.fst = d.fst ∧ x ≠ d} : Set G.Dart).ncard =
      (G.neighborSet d.fst).ncard - 1 := by
  let S : Set G.Dart := {x : G.Dart | x.fst = d.fst}
  have hS_eq : {x : G.Dart | x.fst = d.fst ∧ x ≠ d} = S \ {d} := by
    ext x
    simp [S]
  have himg : (fun x : G.Dart ↦ x.snd) '' S = G.neighborSet d.fst := by
    ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq, mem_neighborSet, S]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hx]
      exact x.adj
    · intro hw
      exact ⟨⟨(d.fst, w), hw⟩, rfl, rfl⟩
  have hinj : Set.InjOn (fun x : G.Dart ↦ x.snd) S := by
    intro x hx y hy hxy
    exact Dart.ext x y (Prod.ext (hx.trans hy.symm) hxy)
  have hScard : S.ncard = (G.neighborSet d.fst).ncard := by
    rw [← himg, hinj.ncard_image]
  have hdmem : d ∈ S := rfl
  rw [hS_eq, Set.ncard_sdiff_singleton_of_mem hdmem, hScard]

/-- **Lemma 4.1** (cardinality in terms of `G.degree`): when `[Fintype (G.neighborSet d.fst)]`,
the first clique `{x : G.Dart | x.fst = d.fst ∧ x ≠ d}` in the neighborhood of `d` has size
`G.degree d.fst - 1`. -/
theorem lemma_4_1_cliqueSub_neighborhood_card {V : Type*} {G : SimpleGraph V} (d : G.Dart)
    [Fintype (G.neighborSet d.fst)] :
    ({x : G.Dart | x.fst = d.fst ∧ x ≠ d} : Set G.Dart).ncard = G.degree d.fst - 1 := by
  rw [lemma_4_1_cliqueSub_neighborhood_ncard d, Set.ncard_eq_toFinset_card',
    ← SimpleGraph.card_neighborSet_eq_degree]
  congr 1
  simp [Set.toFinset_card]

/-- Immediate corollary of Lemma 4.1: `cliqueSubstitution G` is claw-free. -/
theorem cliqueSubstitution_clawFree {V : Type*} (G : SimpleGraph V) :
    (cliqueSubstitution G).IsInducedSubgraphFree clawGraph := by
  rw [SimpleGraph.isInducedSubgraphFree_iff]
  refine ⟨fun emb ↦ ?_⟩
  let d : G.Dart := emb (Sum.inl 0)
  let x₀ : G.Dart := emb (Sum.inr 0)
  let x₁ : G.Dart := emb (Sum.inr 1)
  let x₂ : G.Dart := emb (Sum.inr 2)
  obtain ⟨hnb, _, hA, _, _, _⟩ := lemma_4_1_cliqueSub_neighborhood G d
  have hx₀ : x₀ ∈ {x : G.Dart | x.fst = d.fst ∧ x ≠ d} ∪ {d.symm} := by
    rw [← hnb, mem_neighborSet]
    exact emb.map_rel_iff.mpr (by rw [completeBipartiteGraph_adj]; simp)
  have hx₁ : x₁ ∈ {x : G.Dart | x.fst = d.fst ∧ x ≠ d} ∪ {d.symm} := by
    rw [← hnb, mem_neighborSet]
    exact emb.map_rel_iff.mpr (by rw [completeBipartiteGraph_adj]; simp)
  have hx₂ : x₂ ∈ {x : G.Dart | x.fst = d.fst ∧ x ≠ d} ∪ {d.symm} := by
    rw [← hnb, mem_neighborSet]
    exact emb.map_rel_iff.mpr (by rw [completeBipartiteGraph_adj]; simp)
  have hne01 : x₀ ≠ x₁ := fun h ↦ by have := emb.injective h; simp at this
  have hne02 : x₀ ≠ x₂ := fun h ↦ by have := emb.injective h; simp at this
  have hne12 : x₁ ≠ x₂ := fun h ↦ by have := emb.injective h; simp at this
  have hna01 : ¬ (cliqueSubstitution G).Adj x₀ x₁ := by
    rw [emb.map_rel_iff, completeBipartiteGraph_adj]; simp
  have hna02 : ¬ (cliqueSubstitution G).Adj x₀ x₂ := by
    rw [emb.map_rel_iff, completeBipartiteGraph_adj]; simp
  have hna12 : ¬ (cliqueSubstitution G).Adj x₁ x₂ := by
    rw [emb.map_rel_iff, completeBipartiteGraph_adj]; simp
  rcases hx₀ with h0A | h0B <;> rcases hx₁ with h1A | h1B <;> rcases hx₂ with h2A | h2B
  · exact hna01 (hA h0A h1A hne01)
  · exact hna01 (hA h0A h1A hne01)
  · exact hna02 (hA h0A h2A hne02)
  · exact hne12 (h1B.trans h2B.symm)
  · exact hna12 (hA h1A h2A hne12)
  · exact hne02 (h0B.trans h2B.symm)
  · exact hne01 (h0B.trans h1B.symm)
  · exact hne01 (h0B.trans h1B.symm)

/-- Immediate corollary of Lemma 4.1: `cliqueSubstitution G` is butterfly-free. -/
theorem cliqueSubstitution_butterflyFree {V : Type*} (G : SimpleGraph V) :
    (cliqueSubstitution G).IsInducedSubgraphFree butterflyGraph := by
  rw [SimpleGraph.isInducedSubgraphFree_iff]
  refine ⟨fun emb ↦ ?_⟩
  let a₁ : G.Dart := emb 0
  let a₂ : G.Dart := emb 1
  let d : G.Dart := emb 2
  let b₁ : G.Dart := emb 3
  let b₂ : G.Dart := emb 4
  obtain ⟨hnb, _, hA, _, hno, _⟩ := lemma_4_1_cliqueSub_neighborhood G d
  have mem_nb : ∀ i : Fin 5, butterflyGraph.Adj 2 i →
      emb i ∈ {x : G.Dart | x.fst = d.fst ∧ x ≠ d} ∪ {d.symm} := fun i hi ↦ by
    rw [← hnb, mem_neighborSet]
    exact emb.map_rel_iff.mpr hi
  have ha₁ : a₁ ∈ {x : G.Dart | x.fst = d.fst ∧ x ≠ d} ∪ {d.symm} :=
    mem_nb 0 (by decide)
  have ha₂ : a₂ ∈ {x : G.Dart | x.fst = d.fst ∧ x ≠ d} ∪ {d.symm} :=
    mem_nb 1 (by decide)
  have hb₁ : b₁ ∈ {x : G.Dart | x.fst = d.fst ∧ x ≠ d} ∪ {d.symm} :=
    mem_nb 3 (by decide)
  have hb₂ : b₂ ∈ {x : G.Dart | x.fst = d.fst ∧ x ≠ d} ∪ {d.symm} :=
    mem_nb 4 (by decide)
  have ha₁₂ : (cliqueSubstitution G).Adj a₁ a₂ := emb.map_rel_iff.mpr (by decide)
  have hb₁₂ : (cliqueSubstitution G).Adj b₁ b₂ := emb.map_rel_iff.mpr (by decide)
  have hna : ¬ (cliqueSubstitution G).Adj a₁ b₁ := by
    rw [emb.map_rel_iff]; decide
  have hne : a₁ ≠ b₁ := fun h ↦ by have := emb.injective h; simp at this
  have ha₁A : a₁ ∈ {x : G.Dart | x.fst = d.fst ∧ x ≠ d} := by
    rcases ha₁ with h | h
    · exact h
    · rcases ha₂ with h2 | h2
      · exact (hno a₂ h2 a₁ h ha₁₂.symm).elim
      · exact (ha₁₂.ne (h.trans h2.symm)).elim
  have hb₁A : b₁ ∈ {x : G.Dart | x.fst = d.fst ∧ x ≠ d} := by
    rcases hb₁ with h | h
    · exact h
    · rcases hb₂ with h2 | h2
      · exact (hno b₂ h2 b₁ h hb₁₂.symm).elim
      · exact (hb₁₂.ne (h.trans h2.symm)).elim
  exact hna (hA ha₁A hb₁A hne)

end Lemma4_1

/-! ### 2. Lemma 4.2: `(C_4, C_5)`-Freeness of Clique Substitution -/

section Lemma4_2

/-- **Lemma 4.2** (`C_4`-freeness): `cliqueSubstitution G` contains no induced `4`-cycle. -/
theorem lemma_4_2_cliqueSub_c4_free {V : Type*} (G : SimpleGraph V) :
    (cliqueSubstitution G).IsInducedSubgraphFree (cycleGraph 4) := by
  rw [SimpleGraph.isInducedSubgraphFree_iff]
  refine ⟨fun emb ↦ ?_⟩
  let a : G.Dart := emb 0
  let b : G.Dart := emb 1
  let c : G.Dart := emb 2
  let d : G.Dart := emb 3
  have hab : (cliqueSubstitution G).Adj a b := emb.map_rel_iff.mpr (by decide)
  have hbc : (cliqueSubstitution G).Adj b c := emb.map_rel_iff.mpr (by decide)
  have hcd : (cliqueSubstitution G).Adj c d := emb.map_rel_iff.mpr (by decide)
  have hda : (cliqueSubstitution G).Adj d a := emb.map_rel_iff.mpr (by decide)
  have hnac : ¬ (cliqueSubstitution G).Adj a c := by rw [emb.map_rel_iff]; decide
  have hnbd : ¬ (cliqueSubstitution G).Adj b d := by rw [emb.map_rel_iff]; decide
  have hne_ac : a ≠ c := fun h ↦ by have := emb.injective h; simp at this
  have hne_bd : b ≠ d := fun h ↦ by have := emb.injective h; simp at this
  have hfac : a.fst ≠ c.fst := cliqueSub_fst_ne_of_not_adj hnac hne_ac
  rw [cliqueSubstitution_adj_iff] at hab hbc hcd hda
  rcases hab with ⟨hab_fst, _⟩ | hba_symm
  · rcases hbc with ⟨hbc_fst, _⟩ | hcb_symm
    · exact hfac (hab_fst.trans hbc_fst)
    · rcases hcd with ⟨hcd_fst, _⟩ | hdc_symm
      · rcases hda with ⟨hda_fst, _⟩ | had_symm
        · exact hfac (hda_fst.symm.trans hcd_fst.symm)
        · have hab_snd : a.snd = b.snd := by
            have h1 : a.snd = d.fst := by rw [had_symm]; rfl
            have h2 : c.fst = b.snd := by rw [hcb_symm]; rfl
            exact h1.trans (hcd_fst.symm.trans h2)
          have hab_eq : a = b := Dart.ext a b (Prod.ext hab_fst hab_snd)
          exact (emb.injective hab_eq |> fun h ↦ by simp at h)
      · have hdb : d = b := by rw [hdc_symm, hcb_symm, Dart.symm_symm]
        exact hne_bd hdb.symm
  · rcases hbc with ⟨hbc_fst, _⟩ | hcb_symm
    · rcases hda with ⟨hda_fst, _⟩ | had_symm
      · rcases hcd with ⟨hcd_fst, _⟩ | hdc_symm
        · exact hfac (hda_fst.symm.trans hcd_fst.symm)
        · have hda_snd : d.snd = a.snd := by
            have h1 : d.snd = c.fst := by rw [hdc_symm]; rfl
            have h2 : b.fst = a.snd := by rw [hba_symm]; rfl
            exact h1.trans (hbc_fst.symm.trans h2)
          have hda_eq : d = a := Dart.ext d a (Prod.ext hda_fst hda_snd)
          exact (emb.injective hda_eq |> fun h ↦ by simp at h)
      · have hdb : d = b := by
          have : d = a.symm := by rw [had_symm, Dart.symm_symm]
          exact this.trans hba_symm.symm
        exact hne_bd hdb.symm
    · have hca : c = a := by rw [hcb_symm, hba_symm, Dart.symm_symm]
      exact hne_ac hca.symm

/-- **Lemma 4.2** (`C_5`-freeness): `cliqueSubstitution G` contains no induced `5`-cycle. -/
theorem lemma_4_2_cliqueSub_c5_free {V : Type*} (G : SimpleGraph V) :
    (cliqueSubstitution G).IsInducedSubgraphFree (cycleGraph 5) := by
  rw [SimpleGraph.isInducedSubgraphFree_iff]
  refine ⟨fun emb ↦ ?_⟩
  let v : Fin 5 → G.Dart := fun i ↦ emb i
  let isRed : Fin 5 → Prop := fun i ↦ v (i + 1) = (v i).symm
  have hadj : ∀ i : Fin 5, (cliqueSubstitution G).Adj (v i) (v (i + 1)) := fun i ↦
    emb.map_rel_iff.mpr (by fin_cases i <;> decide)
  have hna2 : ∀ i : Fin 5, ¬ (cliqueSubstitution G).Adj (v i) (v (i + 2)) := fun i h ↦ by
    have h' : (cycleGraph 5).Adj i (i + 2) := emb.map_rel_iff.mp h
    fin_cases i <;> exact absurd h' (by decide)
  have hne2 : ∀ i : Fin 5, v i ≠ v (i + 2) := fun i h ↦ by
    have h' : i = i + 2 := emb.injective h
    fin_cases i <;> simp at h'
  have halt : ∀ i : Fin 5, isRed (i + 1) ↔ ¬ isRed i := fun i ↦ by
    constructor
    · intro h2 h1
      have heq : v (i + 2) = v i := by
        have hadd : i + 1 + 1 = i + 2 := add_assoc i 1 1
        rw [← hadd, h2, h1, Dart.symm_symm]
      exact hne2 i heq.symm
    · intro hnot1
      have hfst1 : (v i).fst = (v (i + 1)).fst := by
        rcases (cliqueSubstitution_adj_iff.mp (hadj i)) with ⟨hf, _⟩ | hr
        · exact hf
        · exact (hnot1 hr).elim
      rcases (cliqueSubstitution_adj_iff.mp (hadj (i + 1))) with ⟨hf2, _⟩ | hr2
      · have hadd : i + 1 + 1 = i + 2 := add_assoc i 1 1
        rw [hadd] at hf2
        exact (hna2 i (cliqueSub_adj_of_eq_fst (hfst1.trans hf2) (hne2 i))).elim
      · exact hr2
  have h01 := halt 0
  have h12 := halt 1
  have h23 := halt 2
  have h34 := halt 3
  have h40 := halt 4
  have h40' : isRed 0 ↔ ¬ isRed 4 := by simpa using h40
  tauto

/-- **Lemma 4.2**: `cliqueSubstitution G` is `(C_4, C_5)`-free. -/
theorem lemma_4_2_cliqueSub_c4_c5_free {V : Type*} (G : SimpleGraph V) :
    (cliqueSubstitution G).IsInducedSubgraphFree (cycleGraph 4) ∧
    (cliqueSubstitution G).IsInducedSubgraphFree (cycleGraph 5) :=
  ⟨lemma_4_2_cliqueSub_c4_free G, lemma_4_2_cliqueSub_c5_free G⟩

end Lemma4_2

/-! ### 3. Lemma 4.3: Longest Induced Path Bound under Clique Substitution -/

section Lemma4_3

/-- **Lemma 4.3** (general form): if every path in `G` has order at most `p`, then
`cliqueSubstitution G` is `P_{2p+1}`-free. -/
theorem lemma_4_3_cliqueSub_induced_paths_of_forall {V : Type*} {G : SimpleGraph V} {p : ℕ}
    (hp : ∀ m : ℕ, G.HasPathOfOrder m → m ≤ p) :
    (cliqueSubstitution G).IsInducedSubgraphFree (pathGraph (2 * p + 1)) := by
  rw [SimpleGraph.isInducedSubgraphFree_iff]
  refine ⟨fun emb ↦ ?_⟩
  rcases eq_or_ne p 0 with rfl | hp0
  · let d : G.Dart := emb ⟨0, Nat.zero_lt_one⟩
    have h1 : G.HasPathOfOrder 1 := SimpleGraph.hasPathOfOrder_one_iff.mpr ⟨d.fst⟩
    have hle := hp 1 h1
    omega
  have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp0
  let x : Fin (2 * p + 1) → G.Dart := fun i ↦ emb i
  have hadj_step : ∀ (i : ℕ) (hi : i + 1 < 2 * p + 1),
      (cliqueSubstitution G).Adj (x ⟨i, by omega⟩) (x ⟨i + 1, hi⟩) := fun i hi ↦ by
    refine emb.map_rel_iff.mpr ?_
    rw [pathGraph_adj]
    exact .inl rfl
  have hna_far : ∀ (a b : Fin (2 * p + 1)), a.1 + 2 ≤ b.1 →
      ¬ (cliqueSubstitution G).Adj (x a) (x b) := fun a b hab h ↦ by
    have h' := emb.map_rel_iff.mp h
    rw [pathGraph_adj] at h'
    omega
  have halt : ∀ (i : ℕ) (hi : i + 2 < 2 * p + 1),
      (x ⟨i + 2, hi⟩ = (x ⟨i + 1, by omega⟩).symm) ↔
        ¬ (x ⟨i + 1, by omega⟩ = (x ⟨i, by omega⟩).symm) := fun i hi ↦ by
    constructor
    · intro h2 h1
      have heq : x ⟨i + 2, hi⟩ = x ⟨i, by omega⟩ := by rw [h2, h1, Dart.symm_symm]
      have hfin : (⟨i + 2, hi⟩ : Fin (2 * p + 1)) = ⟨i, by omega⟩ := emb.injective heq
      have hval : i + 2 = i := congrArg Fin.val hfin
      omega
    · intro hnot1
      have hfst1 : (x ⟨i, by omega⟩).fst = (x ⟨i + 1, by omega⟩).fst := by
        rcases cliqueSubstitution_adj_iff.mp (hadj_step i (by omega)) with ⟨hf, _⟩ | hr
        · exact hf
        · exact (hnot1 hr).elim
      rcases cliqueSubstitution_adj_iff.mp (hadj_step (i + 1) hi) with ⟨hf2, _⟩ | hr2
      · have hne : x ⟨i, by omega⟩ ≠ x ⟨i + 2, hi⟩ := fun h ↦ by
          have := congrArg Fin.val (emb.injective h)
          dsimp at this
          omega
        exact (hna_far ⟨i, by omega⟩ ⟨i + 2, hi⟩ (by simp)
          (cliqueSub_adj_of_eq_fst (hfst1.trans hf2) hne)).elim
      · exact hr2
  obtain ⟨off, hoff_le, hred0⟩ :
      ∃ (off : ℕ) (hoff : off ≤ 1),
        x ⟨off + 1, by omega⟩ = (x ⟨off, by omega⟩).symm := by
    by_cases h0 : x ⟨1, by omega⟩ = (x ⟨0, by omega⟩).symm
    · exact ⟨0, by omega, h0⟩
    · exact ⟨1, by omega, (halt 0 (by omega)).mpr h0⟩
  have hred : ∀ (s : ℕ) (hs : s < p),
      x ⟨2 * s + off + 1, by omega⟩ = (x ⟨2 * s + off, by omega⟩).symm := by
    intro s
    induction s with
    | zero =>
      intro _
      simpa using hred0
    | succ s ih =>
      intro hs
      have hprev : x ⟨2 * s + off + 1, by omega⟩ = (x ⟨2 * s + off, by omega⟩).symm :=
        ih (by omega)
      have hblue : ¬ (x ⟨2 * s + off + 2, by omega⟩ = (x ⟨2 * s + off + 1, by omega⟩).symm) :=
        fun h ↦ (halt (2 * s + off) (by omega)).mp h hprev
      have hnext := (halt (2 * s + off + 1) (by omega)).mpr hblue
      have hidx1 : (⟨2 * (s + 1) + off + 1, by omega⟩ : Fin (2 * p + 1)) =
          ⟨2 * s + off + 1 + 2, by omega⟩ := Fin.ext (by dsimp; omega)
      have hidx2 : (⟨2 * (s + 1) + off, by omega⟩ : Fin (2 * p + 1)) =
          ⟨2 * s + off + 1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx1, hidx2]
      exact hnext
  have hblue_fst : ∀ (s : ℕ) (hs : s + 1 < p),
      (x ⟨2 * s + off + 1, by omega⟩).fst = (x ⟨2 * s + off + 2, by omega⟩).fst := by
    intro s hs
    have hnot : ¬ (x ⟨2 * s + off + 2, by omega⟩ = (x ⟨2 * s + off + 1, by omega⟩).symm) :=
      fun h ↦ (halt (2 * s + off) (by omega)).mp h (hred s (by omega))
    rcases cliqueSubstitution_adj_iff.mp (hadj_step (2 * s + off + 1) (by omega)) with
      ⟨hf, _⟩ | hr
    · exact hf
    · exact (hnot hr).elim
  let v : Fin (p + 1) → V := fun s ↦
    if hs : s.1 = 0 then (x ⟨off, by omega⟩).fst
    else (x ⟨2 * s.1 - 1 + off, by omega⟩).fst
  have hv_eq_even : ∀ (s : ℕ) (hs : s < p),
      v ⟨s, by omega⟩ = (x ⟨2 * s + off, by omega⟩).fst := by
    intro s hs
    rcases eq_or_ne s 0 with rfl | hs0
    · simp [v]
    · have hidx1 : (⟨2 * s - 1 + off, by omega⟩ : Fin (2 * p + 1)) =
          ⟨2 * (s - 1) + off + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hidx2 : (⟨2 * s + off, by omega⟩ : Fin (2 * p + 1)) =
          ⟨2 * (s - 1) + off + 2, by omega⟩ := Fin.ext (by dsimp; omega)
      simp only [v, hs0, ↓reduceDIte]
      rw [hidx1, hidx2]
      exact hblue_fst (s - 1) (by omega)
  have hv_adj : ∀ (s : ℕ) (hs : s + 1 < p + 1),
      G.Adj (v ⟨s, by omega⟩) (v ⟨s + 1, hs⟩) := by
    intro s hs
    rw [hv_eq_even s (by omega)]
    have hs1 : s + 1 ≠ 0 := Nat.succ_ne_zero s
    simp only [v, hs1, ↓reduceDIte]
    have hidx : 2 * (s + 1) - 1 + off = 2 * s + off + 1 := by omega
    have hr := hred s (by omega)
    have hfst : (x ⟨2 * (s + 1) - 1 + off, by omega⟩).fst = (x ⟨2 * s + off, by omega⟩).snd := by
      have h1 : x ⟨2 * (s + 1) - 1 + off, by omega⟩ = x ⟨2 * s + off + 1, by omega⟩ :=
        congrArg x (Fin.ext hidx)
      rw [h1, hr]
      rfl
    rw [hfst]
    exact (x ⟨2 * s + off, by omega⟩).adj
  have hv_inj : Function.Injective v := by
    intro a b hab
    by_contra hne
    wlog hlt : a.1 < b.1 generalizing a b
    · exact this hab.symm (Ne.symm hne) (by omega)
    rcases eq_or_ne b.1 (a.1 + 1) with hsucc | hfar
    · have hb_eq : b = ⟨a.1 + 1, by omega⟩ := Fin.ext hsucc
      rw [hb_eq] at hab
      exact (hv_adj a.1 (by omega)).ne hab
    · have hgap : a.1 + 2 ≤ b.1 := by omega
      have ha_eq : v a = (x ⟨2 * a.1 + off, by omega⟩).fst := hv_eq_even a.1 (by omega)
      have hb0 : b.1 ≠ 0 := by omega
      have hb_eq : v b = (x ⟨2 * b.1 - 1 + off, by omega⟩).fst := by
        simp only [v, hb0, ↓reduceDIte]
      have hfst : (x ⟨2 * a.1 + off, by omega⟩).fst = (x ⟨2 * b.1 - 1 + off, by omega⟩).fst :=
        ha_eq.symm.trans (hab.trans hb_eq)
      have hne_x : x ⟨2 * a.1 + off, by omega⟩ ≠ x ⟨2 * b.1 - 1 + off, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val (emb.injective h)
        dsimp at this
        omega
      exact hna_far ⟨2 * a.1 + off, by omega⟩ ⟨2 * b.1 - 1 + off, by omega⟩ (by simp; omega)
        (cliqueSub_adj_of_eq_fst hfst hne_x)
  obtain ⟨q, hq_path, hq_len, _⟩ := hasPathOfOrder_of_injective_seq p v hv_inj hv_adj
  have hpath : G.HasPathOfOrder (p + 1) :=
    SimpleGraph.hasPathOfOrder_iff G (p + 1) |>.mpr ⟨_, _, q, hq_path, hq_len⟩
  have hle := hp (p + 1) hpath
  omega

/-- **Lemma 4.3**: if `G` is a finite graph with `G.longestPathOrder = p`, then
`cliqueSubstitution G` is `P_{2p+1}`-free. -/
theorem lemma_4_3_cliqueSub_induced_paths {V : Type*} [Finite V] {G : SimpleGraph V} {p : ℕ}
    (hp : G.longestPathOrder = p) :
    (cliqueSubstitution G).IsInducedSubgraphFree (pathGraph (2 * p + 1)) :=
  lemma_4_3_cliqueSub_induced_paths_of_forall
    (SimpleGraph.longestPathOrder_le_iff.mp (le_of_eq hp))

end Lemma4_3

/-! ### 4. Lemma 4.4: Cop Number Monotonicity under Clique Substitution -/

section Lemma4_4

private theorem isStepOrStay_fst_of_isStepOrStay {V : Type*} {G : SimpleGraph V}
    {x y : G.Dart} (h : (cliqueSubstitution G).IsStepOrStay x y) :
    G.IsStepOrStay x.fst y.fst := by
  rw [SimpleGraph.isStepOrStay_iff] at h ⊢
  rcases h with rfl | hadj
  · exact .inl rfl
  · rw [cliqueSubstitution_adj_iff] at hadj
    rcases hadj with ⟨hfst, _⟩ | rfl
    · exact .inl hfst
    · exact .inr x.adj

private theorem isStepOrStay_fst_of_two_steps {V : Type*} {G : SimpleGraph V}
    {x y z : G.Dart}
    (hxy : (cliqueSubstitution G).IsStepOrStay x y)
    (hyz : (cliqueSubstitution G).IsStepOrStay y z) :
    G.IsStepOrStay x.fst z.fst := by
  rw [SimpleGraph.isStepOrStay_iff] at hxy hyz
  rcases hxy with rfl | hxy
  · exact isStepOrStay_fst_of_isStepOrStay (SimpleGraph.isStepOrStay_iff.mpr hyz)
  rcases hyz with rfl | hyz
  · exact isStepOrStay_fst_of_isStepOrStay (SimpleGraph.isStepOrStay_iff.mpr (.inr hxy))
  rw [cliqueSubstitution_adj_iff] at hxy hyz
  rw [SimpleGraph.isStepOrStay_iff]
  rcases hxy with ⟨h1, _⟩ | rfl <;> rcases hyz with ⟨h2, _⟩ | rfl
  · exact .inl (h1.trans h2)
  · rw [h1]; exact .inr y.adj
  · rw [← h2]; exact .inr x.adj
  · simp

private theorem robberFirstCaptures_fst_aux {V ι : Type*} {G : SimpleGraph V}
    {c : ι → G.Dart} {d : G.Dart}
    (h : (cliqueSubstitution G).RobberFirstCaptures c d) :
    G.RobberFirstCaptures (fun i ↦ (c i).fst) d.fst ∧
    ∀ (c₀ : ι → G.Dart), (cliqueSubstitution G).IsLegalCopStep c₀ c →
      ∀ (d' : G.Dart), (cliqueSubstitution G).IsStepOrStay d d' →
        ∃ c' : ι → V, G.IsLegalCopStep (fun i ↦ (c₀ i).fst) c' ∧
          G.RobberFirstCaptures c' d'.fst := by
  induction h with
  | @caught c d hr =>
    obtain ⟨i, hi⟩ := hr
    refine ⟨.caught ⟨i, congrArg (fun z : G.Dart ↦ z.fst) hi⟩, ?_⟩
    intro c₀ hc₀ d' hd'
    classical
    have hstep : G.IsStepOrStay (c₀ i).fst d'.fst := by
      have hc₀i : (cliqueSubstitution G).IsStepOrStay (c₀ i) d := by
        simpa [hi] using hc₀ i
      exact isStepOrStay_fst_of_two_steps hc₀i hd'
    refine ⟨fun j ↦ if j = i then d'.fst else (c₀ j).fst, ?_, .caught ⟨i, by simp⟩⟩
    intro j
    by_cases hj : j = i
    · subst hj; simpa using hstep
    · simp [hj]
  | @step c d resp hlegal hnext ih =>
    refine ⟨?_, ?_⟩
    · refine SimpleGraph.RobberFirstCaptures.of_forall_exists fun r' hr' ↦ ?_
      rw [SimpleGraph.isStepOrStay_iff] at hr'
      rcases hr' with rfl | hadj
      · have hrefl := (cliqueSubstitution G).isStepOrStay_refl d
        refine ⟨fun i ↦ (resp d i).fst, ?_, (ih d hrefl).1⟩
        intro i
        exact isStepOrStay_fst_of_isStepOrStay (hlegal d hrefl i)
      · let d₁ : G.Dart := ⟨(d.fst, r'), hadj⟩
        let d₂ : G.Dart := d₁.symm
        have hd₁ : (cliqueSubstitution G).IsStepOrStay d d₁ := by
          rw [SimpleGraph.isStepOrStay_iff]
          by_cases hdd₁ : d = d₁
          · exact .inl hdd₁
          · exact .inr (cliqueSub_adj_of_eq_fst rfl hdd₁)
        have hd₂ : (cliqueSubstitution G).IsStepOrStay d₁ d₂ :=
          SimpleGraph.IsStepOrStay.of_adj (cliqueSubstitution_adj_iff.mpr (.inr rfl))
        exact (ih d₁ hd₁).2 c (hlegal d₁ hd₁) d₂ hd₂
    · intro c₀ hc₀ d' hd'
      refine ⟨fun i ↦ (resp d' i).fst, ?_, (ih d' hd').1⟩
      intro i
      exact isStepOrStay_fst_of_two_steps (hc₀ i) (hlegal d' hd' i)

/-- **Lemma 4.4** (Joret–Kamiński–Theis, Lemma 2.2): if every vertex of `G` has at least one
neighbor, then `G.copNumber ≤ (cliqueSubstitution G).copNumber`. -/
theorem lemma_4_4_cliqueSub_copNumber {V : Type*} {G : SimpleGraph V}
    (hdeg : ∀ v : V, ∃ u : V, G.Adj v u) :
    G.copNumber ≤ (cliqueSubstitution G).copNumber := by
  rw [(cliqueSubstitution G).copNumber_def]
  refine le_sInf ?_
  rintro n ⟨k, hk, rfl⟩
  obtain ⟨c₀, hc₀⟩ := SimpleGraph.isCopWin_iff.mp hk
  refine G.copNumber_le_of_isCopWin ?_
  rw [SimpleGraph.isCopWin_iff]
  refine ⟨fun i ↦ (c₀ i).fst, ?_⟩
  rw [SimpleGraph.isWinningCopConfig_iff] at hc₀ ⊢
  intro r₀
  obtain ⟨u, hu⟩ := hdeg r₀
  let d₀ : G.Dart := ⟨(r₀, u), hu⟩
  exact (robberFirstCaptures_fst_aux (hc₀ d₀)).1

/-- **Lemma 4.4** for connected graphs on at least two vertices:
`G.copNumber ≤ (cliqueSubstitution G).copNumber`. -/
theorem lemma_4_4_cliqueSub_copNumber_of_connected {V : Type*} [Nontrivial V]
    {G : SimpleGraph V} (hconn : G.Connected) :
    G.copNumber ≤ (cliqueSubstitution G).copNumber := by
  refine lemma_4_4_cliqueSub_copNumber fun v ↦ ?_
  obtain ⟨w, hvw⟩ := exists_ne v
  obtain ⟨p⟩ := hconn.preconnected v w
  cases p with
  | nil => exact (hvw rfl).elim
  | cons hadj _ => exact ⟨_, hadj⟩

end Lemma4_4

/-! ### 5. Theorem 1.3: Path-to-Claw Reduction -/

section Theorem1_3

universe u

private lemma isInducedSubgraphFree_of_subsingleton {V W : Type*} [Subsingleton V] [Nontrivial W]
    (G : SimpleGraph V) (F : SimpleGraph W) : G.IsInducedSubgraphFree F := by
  rw [SimpleGraph.isInducedSubgraphFree_iff]
  refine ⟨fun emb ↦ ?_⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne W
  exact hab (emb.injective (Subsingleton.elim _ _))

/-- **Theorem 1.3** (`\label{Thm: path to claw reduction}`): if `G` is a finite connected graph
with longest path order `p` and `G.copNumber ≥ t`, then there exists a finite connected
`(P_{2p+1}, claw, butterfly, C_4, C_5)`-free graph `H` with `H.copNumber ≥ t`. -/
theorem theorem_1_3_path_to_claw_reduction {V : Type u} [Finite V] {G : SimpleGraph V}
    {p t : ℕ} (hconn : G.Connected) (hp : G.longestPathOrder = p)
    (ht : (t : ℕ∞) ≤ G.copNumber) :
    ∃ (W : Type u) (_ : Finite W) (H : SimpleGraph W),
      H.Connected ∧
      H.IsInducedSubgraphFree (pathGraph (2 * p + 1)) ∧
      H.IsInducedSubgraphFree clawGraph ∧
      H.IsInducedSubgraphFree butterflyGraph ∧
      H.IsInducedSubgraphFree (cycleGraph 4) ∧
      H.IsInducedSubgraphFree (cycleGraph 5) ∧
      (t : ℕ∞) ≤ H.copNumber := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · have h1 : G.HasPathOfOrder 1 :=
      SimpleGraph.hasPathOfOrder_one_iff.mpr hconn.nonempty
    have hp1 : 1 ≤ p := hp ▸ h1.le_longestPathOrder
    have hnt_path : Nontrivial (Fin (2 * p + 1)) :=
      ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
    exact ⟨V, inferInstance, G, hconn,
      isInducedSubgraphFree_of_subsingleton G (pathGraph (2 * p + 1)),
      isInducedSubgraphFree_of_subsingleton G clawGraph,
      isInducedSubgraphFree_of_subsingleton G butterflyGraph,
      isInducedSubgraphFree_of_subsingleton G (cycleGraph 4),
      isInducedSubgraphFree_of_subsingleton G (cycleGraph 5),
      ht⟩
  · have hfin_dart : Finite G.Dart :=
      Finite.of_injective (fun d : G.Dart ↦ d.toProd) (fun a b h ↦ Dart.ext a b h)
    exact ⟨G.Dart, hfin_dart, cliqueSubstitution G,
      cliqueSubstitution_connected hconn,
      lemma_4_3_cliqueSub_induced_paths hp,
      cliqueSubstitution_clawFree G,
      cliqueSubstitution_butterflyFree G,
      lemma_4_2_cliqueSub_c4_free G,
      lemma_4_2_cliqueSub_c5_free G,
      ht.trans (lemma_4_4_cliqueSub_copNumber_of_connected hconn)⟩

end Theorem1_3

end Papers.arxiv_2509_10941
