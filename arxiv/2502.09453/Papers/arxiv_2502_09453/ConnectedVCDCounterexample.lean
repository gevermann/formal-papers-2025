module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans U. Simon, "RTD-Conjecture and Concept
   Classes Induced by Graphs", arXiv:2502.09453, https://arxiv.org/abs/2502.09453. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09453.ConnectedVCD
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Counterexample to Lemma `lem:con-vcd` (3) $\implies$ (1)

Constructs the 9-vertex 1-subdivision `subdivDoubleK3` of the doubled triangle $2K_3$ and proves
`not_lemConVcd_3_to_1_subdivDoubleK3`: `subdivDoubleK3` is connected with $\ell = 5$ and
$\mathrm{VCD}(\mathcal{C}_{\mathrm{con}}) = 6 = \ell + 1$, yet no 5-leaf spanning tree $T^*$
has an interior vertex $u$ satisfying condition (1) of Lemma `lem:con-vcd` (`main.tex:1005-1015`).
-/

public section

namespace Papers.arxiv_2502_09453

section LemmaConVCDCounterexample

/-- The 9-vertex 1-subdivision of the doubled triangle $2K_3$ on `Fin 9`:
hubs `0, 1, 2` and degree-2 subdivision vertices `3, 4` (between `0, 1`), `5, 6` (between `0, 2`),
and `7, 8` (between `1, 2`). Refutes Lemma `lem:con-vcd` `(3) → (1)` (`main.tex:1005-1015`). -/
@[expose]
def subdivDoubleK3 : SimpleGraph (Fin 9) where
  Adj u v :=
    (u = 0 ∧ (v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6)) ∨
    (u = 1 ∧ (v = 3 ∨ v = 4 ∨ v = 7 ∨ v = 8)) ∨
    (u = 2 ∧ (v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8)) ∨
    ((u = 3 ∨ u = 4) ∧ (v = 0 ∨ v = 1)) ∨
    ((u = 5 ∨ u = 6) ∧ (v = 0 ∨ v = 2)) ∨
    ((u = 7 ∨ u = 8) ∧ (v = 1 ∨ v = 2))
  symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp_all⟩

private theorem subdivDoubleK3_adj_iff_hub {u v : Fin 9} (h : subdivDoubleK3.Adj u v) :
    (u.val < 3 ∧ 3 ≤ v.val) ∨ (3 ≤ u.val ∧ v.val < 3) := by
  fin_cases u <;> fin_cases v <;> simp [subdivDoubleK3] at h ⊢

private theorem subdivDoubleK3_nonhub_neighbors (x : Fin 9) :
    (x = 3 ∨ x = 4 → openNeighborhood subdivDoubleK3 x = {0, 1}) ∧
    (x = 5 ∨ x = 6 → openNeighborhood subdivDoubleK3 x = {0, 2}) ∧
    (x = 7 ∨ x = 8 → openNeighborhood subdivDoubleK3 x = {1, 2}) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with rfl | rfl <;>
      (ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [subdivDoubleK3])
  · rcases h with rfl | rfl <;>
      (ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [subdivDoubleK3])
  · rcases h with rfl | rfl <;>
      (ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [subdivDoubleK3])

/-- Helper: every pair of distinct hubs in `subdivDoubleK3` has two parallel degree-2 vertices. -/
private theorem subdivDoubleK3_exists_pair {a b : Fin 9} (ha : a.val < 3) (hb : b.val < 3)
    (hab : a ≠ b) :
    ∃ p1 p2 : Fin 9, p1 ≠ p2 ∧
      openNeighborhood subdivDoubleK3 p1 = {a, b} ∧
      openNeighborhood subdivDoubleK3 p2 = {a, b} := by
  fin_cases a <;> fin_cases b
  all_goals first
    | (simp at ha; done)
    | (simp at hb; done)
    | exact (hab rfl).elim
    | exact ⟨3, 4, by decide, (subdivDoubleK3_nonhub_neighbors 3).1 (Or.inl rfl),
        (subdivDoubleK3_nonhub_neighbors 4).1 (Or.inr rfl)⟩
    | exact ⟨5, 6, by decide, (subdivDoubleK3_nonhub_neighbors 5).2.1 (Or.inl rfl),
        (subdivDoubleK3_nonhub_neighbors 6).2.1 (Or.inr rfl)⟩
    | exact ⟨3, 4, by decide,
        (subdivDoubleK3_nonhub_neighbors 3).1 (Or.inl rfl) |>.trans (Finset.pair_comm 0 1),
        (subdivDoubleK3_nonhub_neighbors 4).1 (Or.inr rfl) |>.trans (Finset.pair_comm 0 1)⟩
    | exact ⟨7, 8, by decide, (subdivDoubleK3_nonhub_neighbors 7).2.2 (Or.inl rfl),
        (subdivDoubleK3_nonhub_neighbors 8).2.2 (Or.inr rfl)⟩
    | exact ⟨5, 6, by decide,
        (subdivDoubleK3_nonhub_neighbors 5).2.1 (Or.inl rfl) |>.trans (Finset.pair_comm 0 2),
        (subdivDoubleK3_nonhub_neighbors 6).2.1 (Or.inr rfl) |>.trans (Finset.pair_comm 0 2)⟩
    | exact ⟨7, 8, by decide,
        (subdivDoubleK3_nonhub_neighbors 7).2.2 (Or.inl rfl) |>.trans (Finset.pair_comm 1 2),
        (subdivDoubleK3_nonhub_neighbors 8).2.2 (Or.inr rfl) |>.trans (Finset.pair_comm 1 2)⟩

/-- Helper: any two distinct hubs in `subdivDoubleK3` share at most `2` common neighbors. -/
private theorem subdivDoubleK3_card_inter_le_two {a b : Fin 9} (ha : a.val < 3) (hb : b.val < 3)
    (hab : a ≠ b) :
    (openNeighborhood subdivDoubleK3 a ∩ openNeighborhood subdivDoubleK3 b).card ≤ 2 := by
  have hcase : ∀ (x y : Fin 9) (S : Finset (Fin 9)), S.card ≤ 2 →
      (∀ w : Fin 9, (subdivDoubleK3.Adj x w ∧ subdivDoubleK3.Adj y w) ↔ w ∈ S) →
      (openNeighborhood subdivDoubleK3 x ∩ openNeighborhood subdivDoubleK3 y).card ≤ 2 := by
    intro x y S hSc hiff
    have hEq : openNeighborhood subdivDoubleK3 x ∩ openNeighborhood subdivDoubleK3 y = S := by
      ext w
      rw [Finset.mem_inter, mem_openNeighborhood, mem_openNeighborhood]
      exact hiff w
    rw [hEq]; exact hSc
  fin_cases a <;> fin_cases b
  all_goals first
    | (simp at ha; done)
    | (simp at hb; done)
    | exact (hab rfl).elim
    | (refine hcase _ _ {3, 4} (by decide) fun w ↦ ?_; fin_cases w <;> simp [subdivDoubleK3]; done)
    | (refine hcase _ _ {5, 6} (by decide) fun w ↦ ?_; fin_cases w <;> simp [subdivDoubleK3]; done)
    | (refine hcase _ _ {7, 8} (by decide) fun w ↦ ?_; fin_cases w <;> simp [subdivDoubleK3])

/-- Explicit 5-leaf spanning tree of `subdivDoubleK3` with edges
`0-3, 3-1, 0-4, 0-5, 5-2, 0-6, 1-7, 1-8`. -/
private def subdivDoubleK3SpanTree : SimpleGraph (Fin 9) where
  Adj u v :=
    (u = 0 ∧ (v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6)) ∨
    (u = 1 ∧ (v = 3 ∨ v = 7 ∨ v = 8)) ∨
    (u = 2 ∧ v = 5) ∨
    (u = 3 ∧ (v = 0 ∨ v = 1)) ∨
    (u = 4 ∧ v = 0) ∨
    (u = 5 ∧ (v = 0 ∨ v = 2)) ∨
    (u = 6 ∧ v = 0) ∨
    (u = 7 ∧ v = 1) ∨
    (u = 8 ∧ v = 1)
  symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp_all⟩

private theorem subdivDoubleK3SpanTree_le : subdivDoubleK3SpanTree ≤ subdivDoubleK3 := by
  intro u v h
  fin_cases u <;> fin_cases v <;> simp_all [subdivDoubleK3SpanTree, subdivDoubleK3]

/-- Helper: every spanning tree of `subdivDoubleK3` has at least `2` non-hub interior vertices
(vertices of degree `2` in `{3, ..., 8}`), because the 3 hubs `{0, 1, 2}` form an independent set
and must be connected through `{3, ..., 8}`. -/
private theorem two_le_card_nonhub_interior_subdivDoubleK3 {T : SimpleGraph (Fin 9)}
    (hTG : T ≤ subdivDoubleK3) (hT : T.IsTree) :
    2 ≤ ((Finset.univ \ treeLeaves T).filter fun x : Fin 9 ↦ 3 ≤ x.val).card := by
  classical
  let M : Finset (Fin 9) := (Finset.univ \ treeLeaves T).filter fun x : Fin 9 ↦ 3 ≤ x.val
  by_contra hlt
  have hle1 : M.card ≤ 1 := by
    change ¬ 2 ≤ M.card at hlt
    omega
  -- If `M.card ≤ 1`, then at most one vertex in `{3..8}` has degree ≥ 2 in `T`, so all vertices
  -- in `{0, 1, 2}` reachable from each other in `T` must be the two neighbors of that single
  -- vertex in `M` — leaving the 3rd hub unreachable!
  have hM_sub : ∃ hbad : Fin 9, hbad.val < 3 ∧ ∀ x ∈ M, ¬ subdivDoubleK3.Adj hbad x := by
    rcases M.eq_empty_or_nonempty with hMe | ⟨x₀, hx₀M⟩
    · exact ⟨0, by decide, fun x hx ↦ (Finset.notMem_empty x (hMe ▸ hx)).elim⟩
    · have hMeq : M = {x₀} := Finset.card_le_one.1 hle1 |> fun h ↦
        Finset.eq_singleton_iff_unique_mem.2 ⟨hx₀M, fun y hy ↦ h y hy x₀ hx₀M⟩
      have hx₀3 : 3 ≤ x₀.val := (Finset.mem_filter.1 hx₀M).2
      have hex_h : ∃ hbad : Fin 9, hbad.val < 3 ∧ ¬ subdivDoubleK3.Adj hbad x₀ := by
        fin_cases x₀
        · simp at hx₀3
        · simp at hx₀3
        · simp at hx₀3
        · exact ⟨2, by decide, by simp [subdivDoubleK3]⟩
        · exact ⟨2, by decide, by simp [subdivDoubleK3]⟩
        · exact ⟨1, by decide, by simp [subdivDoubleK3]⟩
        · exact ⟨1, by decide, by simp [subdivDoubleK3]⟩
        · exact ⟨0, by decide, by simp [subdivDoubleK3]⟩
        · exact ⟨0, by decide, by simp [subdivDoubleK3]⟩
      obtain ⟨hbad, hbad3, hnotadj⟩ := hex_h
      exact ⟨hbad, hbad3, fun x hx ↦ (Finset.mem_singleton.1 (hMeq ▸ hx)) ▸ hnotadj⟩
  obtain ⟨hbad, hbad3, hnoM⟩ := hM_sub
  obtain ⟨hother, hother3, hne⟩ : ∃ hother : Fin 9, hother.val < 3 ∧ hother ≠ hbad := by
    fin_cases hbad
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    all_goals simp at hbad3
  obtain ⟨p, hp⟩ := (SimpleGraph.isTree_iff_existsUnique_path.1 hT).2 hbad hother
  cases p with
  | nil => exact hne rfl
  | @cons _ x _ hax r =>
    have hx3 : 3 ≤ x.val := by
      rcases subdivDoubleK3_adj_iff_hub (hTG hax) with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · omega
    cases r with
    | nil => omega
    | @cons _ c _ hxc r' =>
      have hac : hbad ≠ c := by
        have hnodup := hp.1.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnodup
        exact fun h ↦ hnodup.1 (Or.inr (h ▸ SimpleGraph.Walk.start_mem_support r'))
      have hxM : x ∈ M := by
        refine Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ x, ?_⟩, hx3⟩
        rw [mem_treeLeaves_iff_card]
        have hsub : ({hbad, c} : Finset (Fin 9)) ⊆ openNeighborhood T x := by
          intro z hz
          rw [mem_openNeighborhood]
          rcases Finset.mem_insert.1 hz with rfl | hz'
          · exact hax.symm
          · rw [Finset.mem_singleton.1 hz']; exact hxc
        have h2 := Finset.card_le_card hsub
        rw [Finset.card_pair hac] at h2
        omega
      exact hnoM x hxM (hTG hax)

/-- Public disproof of Lemma `lem:con-vcd` `(3) → (1)` (`main.tex:1005-1015`) on `subdivDoubleK3`:
- `subdivDoubleK3` is connected,
- $\ell(\mathrm{subdivDoubleK3}) = 5$,
- $\mathrm{VCD}(\mathcal{C}_{\mathrm{con}}(\mathrm{subdivDoubleK3})) = 6 = \ell + 1$ (condition (3)
  holds),
- yet for EVERY 5-leaf spanning tree `T*` of `subdivDoubleK3` and EVERY interior vertex `u` of
  `T*`, there exist distinct leaves `v, w` of `T*` such that EVERY walk between `v` and `w` in
  `subdivDoubleK3` visits either `u` or another leaf of `T*` (condition (1) fails). -/
theorem not_lemConVcd_3_to_1_subdivDoubleK3 :
    subdivDoubleK3.Connected ∧
    maxLeafConnected subdivDoubleK3 = 5 ∧
    (conConcepts subdivDoubleK3).vcDim = 6 ∧
    ∀ (Tstar : SimpleGraph (Fin 9)),
      Tstar ≤ subdivDoubleK3 → Tstar.IsTree →
      numTreeLeaves Tstar = maxLeafConnected subdivDoubleK3 →
      ∀ u : Fin 9, u ∉ treeLeaves Tstar →
        ∃ v w : Fin 9, v ∈ treeLeaves Tstar ∧ w ∈ treeLeaves Tstar ∧ v ≠ w ∧
          ∀ p : subdivDoubleK3.Walk v w,
            u ∈ p.support ∨ ∃ z ∈ treeLeaves Tstar, z ≠ v ∧ z ≠ w ∧ z ∈ p.support := by
  classical
  have hconn : subdivDoubleK3.Connected := by
    refine ⟨fun a b ↦ ?_⟩
    have h0 : ∀ x : Fin 9, subdivDoubleK3.Reachable 0 x := by
      intro x
      fin_cases x
      · exact SimpleGraph.Reachable.refl _
      · exact (SimpleGraph.Adj.reachable (v := (3 : Fin 9)) (by simp [subdivDoubleK3])).trans
          (SimpleGraph.Adj.reachable (by simp [subdivDoubleK3]))
      · exact (SimpleGraph.Adj.reachable (v := (5 : Fin 9)) (by simp [subdivDoubleK3])).trans
          (SimpleGraph.Adj.reachable (by simp [subdivDoubleK3]))
      · exact SimpleGraph.Adj.reachable (by simp [subdivDoubleK3])
      · exact SimpleGraph.Adj.reachable (by simp [subdivDoubleK3])
      · exact SimpleGraph.Adj.reachable (by simp [subdivDoubleK3])
      · exact SimpleGraph.Adj.reachable (by simp [subdivDoubleK3])
      · exact ((SimpleGraph.Adj.reachable (v := (3 : Fin 9)) (by simp [subdivDoubleK3])).trans
          (SimpleGraph.Adj.reachable (v := (1 : Fin 9)) (by simp [subdivDoubleK3]))).trans
          (SimpleGraph.Adj.reachable (by simp [subdivDoubleK3]))
      · exact ((SimpleGraph.Adj.reachable (v := (3 : Fin 9)) (by simp [subdivDoubleK3])).trans
          (SimpleGraph.Adj.reachable (v := (1 : Fin 9)) (by simp [subdivDoubleK3]))).trans
          (SimpleGraph.Adj.reachable (by simp [subdivDoubleK3]))
    exact (h0 a).symm.trans (h0 b)
  -- Helper: degree upper bounds in `subdivDoubleK3`.
  have hdeg_le : ∀ x : Fin 9,
      (openNeighborhood subdivDoubleK3 x).card ≤ if x.val < 3 then 4 else 2 := by
    intro x
    fin_cases x
    · have h : openNeighborhood subdivDoubleK3 0 = {3, 4, 5, 6} := by
        ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [subdivDoubleK3]
      change (openNeighborhood subdivDoubleK3 0).card ≤ _; rw [h]; decide
    · have h : openNeighborhood subdivDoubleK3 1 = {3, 4, 7, 8} := by
        ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [subdivDoubleK3]
      change (openNeighborhood subdivDoubleK3 1).card ≤ _; rw [h]; decide
    · have h : openNeighborhood subdivDoubleK3 2 = {5, 6, 7, 8} := by
        ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [subdivDoubleK3]
      change (openNeighborhood subdivDoubleK3 2).card ≤ _; rw [h]; decide
    · have h := (subdivDoubleK3_nonhub_neighbors 3).1 (Or.inl rfl)
      change (openNeighborhood subdivDoubleK3 3).card ≤ _; rw [h]; decide
    · have h := (subdivDoubleK3_nonhub_neighbors 4).1 (Or.inr rfl)
      change (openNeighborhood subdivDoubleK3 4).card ≤ _; rw [h]; decide
    · have h := (subdivDoubleK3_nonhub_neighbors 5).2.1 (Or.inl rfl)
      change (openNeighborhood subdivDoubleK3 5).card ≤ _; rw [h]; decide
    · have h := (subdivDoubleK3_nonhub_neighbors 6).2.1 (Or.inr rfl)
      change (openNeighborhood subdivDoubleK3 6).card ≤ _; rw [h]; decide
    · have h := (subdivDoubleK3_nonhub_neighbors 7).2.2 (Or.inl rfl)
      change (openNeighborhood subdivDoubleK3 7).card ≤ _; rw [h]; decide
    · have h := (subdivDoubleK3_nonhub_neighbors 8).2.2 (Or.inr rfl)
      change (openNeighborhood subdivDoubleK3 8).card ≤ _; rw [h]; decide
  -- Handshaking analysis for any spanning tree `T` of `subdivDoubleK3`:
  -- letting `H = (univ \ leaves).filter (x.val < 3)` and `M = (univ \ leaves).filter (3 ≤ x.val)`,
  -- we have `2 ≤ M.card`, `H.card ≤ 3`, and `16 ≤ (9 - H.card - M.card) + 4*H.card + 2*M.card`,
  -- so `7 ≤ 3*H.card + M.card` and `4 ≤ H.card + M.card`, hence `numTreeLeaves T ≤ 5`; and
  -- equality `numTreeLeaves T = 5` forces `H.card = 2` and `M.card = 2`.
  have htree_counts : ∀ (T : SimpleGraph (Fin 9)), T ≤ subdivDoubleK3 → T.IsTree →
      let H := (Finset.univ \ treeLeaves T).filter fun x : Fin 9 ↦ x.val < 3
      let M := (Finset.univ \ treeLeaves T).filter fun x : Fin 9 ↦ 3 ≤ x.val
      numTreeLeaves T ≤ 5 ∧ (numTreeLeaves T = 5 → H.card = 2 ∧ M.card = 2) := by
    intro T hTG hT
    let L := treeLeaves T
    let I := Finset.univ \ L
    let H := I.filter fun x : Fin 9 ↦ x.val < 3
    let M := I.filter fun x : Fin 9 ↦ 3 ≤ x.val
    have hM2 : 2 ≤ M.card := two_le_card_nonhub_interior_subdivDoubleK3 hTG hT
    have hH3 : H.card ≤ 3 := by
      have hsub : H ⊆ ({0, 1, 2} : Finset (Fin 9)) := by
        intro x hx
        have hlt := (Finset.mem_filter.1 hx).2
        fin_cases x <;> simp at hlt ⊢
      exact (Finset.card_le_card hsub).trans (by decide)
    have hHM_disj : Disjoint H M := by
      rw [Finset.disjoint_left]
      intro x hxH hxM
      have h1 := (Finset.mem_filter.1 hxH).2
      have h2 := (Finset.mem_filter.1 hxM).2
      omega
    have hHM_union : H ∪ M = I := by
      ext x
      simp only [Finset.mem_union, H, M, Finset.mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hxI
        by_cases h : x.val < 3
        · exact Or.inl ⟨hxI, h⟩
        · exact Or.inr ⟨hxI, by omega⟩
    have hI_card : H.card + M.card = I.card := by
      rw [← Finset.card_union_of_disjoint hHM_disj, hHM_union]
    have hLI_card : L.card + I.card = 9 := by
      have hsub : L ⊆ Finset.univ := Finset.subset_univ L
      have hsdiff : I.card = (Finset.univ : Finset (Fin 9)).card - L.card :=
        Finset.card_sdiff_of_subset hsub
      have hU : (Finset.univ : Finset (Fin 9)).card = 9 := by decide
      have hL9 : L.card ≤ 9 := by simpa [hU] using Finset.card_le_univ L
      omega
    have hsum : ∑ x : Fin 9, T.degree x = 16 := by
      rw [T.sum_degrees_eq_twice_card_edges]
      have hE := hT.card_edgeFinset
      have h9 : Fintype.card (Fin 9) = 9 := Fintype.card_fin 9
      omega
    have hsplit : ∑ x : Fin 9, T.degree x =
        (∑ x ∈ L, T.degree x) + (∑ x ∈ H, T.degree x) + (∑ x ∈ M, T.degree x) := by
      have h1 : ∑ x : Fin 9, T.degree x = (∑ x ∈ L, T.degree x) + (∑ x ∈ I, T.degree x) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff]
        congr 1; ext x; simp
      rw [h1, ← hHM_union, Finset.sum_union hHM_disj, add_assoc]
    have hsL : ∑ x ∈ L, T.degree x ≤ L.card := by
      calc ∑ x ∈ L, T.degree x ≤ ∑ _ ∈ L, (1 : ℕ) := Finset.sum_le_sum fun x hx ↦ by
            rw [← card_openNeighborhood]; exact mem_treeLeaves_iff_card.1 hx
        _ = L.card := by simp
    have hsH : ∑ x ∈ H, T.degree x ≤ 4 * H.card := by
      calc ∑ x ∈ H, T.degree x ≤ ∑ _ ∈ H, (4 : ℕ) := Finset.sum_le_sum fun x hx ↦ by
            rw [← card_openNeighborhood]
            have h1 : (openNeighborhood T x).card ≤ (openNeighborhood subdivDoubleK3 x).card :=
              Finset.card_le_card fun y hy ↦
                mem_openNeighborhood.2 (hTG (mem_openNeighborhood.1 hy))
            have h2 := hdeg_le x
            have hlt := (Finset.mem_filter.1 hx).2
            simp only [hlt, ↓reduceIte] at h2
            omega
        _ = 4 * H.card := by simp [mul_comm]
    have hsM : ∑ x ∈ M, T.degree x ≤ 2 * M.card := by
      calc ∑ x ∈ M, T.degree x ≤ ∑ _ ∈ M, (2 : ℕ) := Finset.sum_le_sum fun x hx ↦ by
            rw [← card_openNeighborhood]
            have h1 : (openNeighborhood T x).card ≤ (openNeighborhood subdivDoubleK3 x).card :=
              Finset.card_le_card fun y hy ↦
                mem_openNeighborhood.2 (hTG (mem_openNeighborhood.1 hy))
            have h2 := hdeg_le x
            have hge := (Finset.mem_filter.1 hx).2
            have hnot : ¬ x.val < 3 := by omega
            simp only [hnot, ↓reduceIte] at h2
            omega
        _ = 2 * M.card := by simp [mul_comm]
    rw [numTreeLeaves_eq_card]
    change L.card ≤ 5 ∧ (L.card = 5 → H.card = 2 ∧ M.card = 2)
    refine ⟨by omega, fun h5 ↦ ⟨by omega, by omega⟩⟩
  -- Explicit 5-leaf spanning tree `T₀ = subdivDoubleK3SpanTree`.
  let T₀ : SimpleGraph (Fin 9) := subdivDoubleK3SpanTree
  have hT₀_le : T₀ ≤ subdivDoubleK3 := subdivDoubleK3SpanTree_le
  have hT₀_conn : T₀.Connected := by
    refine ⟨fun a b ↦ ?_⟩
    have h0 : ∀ x : Fin 9, T₀.Reachable 0 x := by
      intro x
      fin_cases x
      · exact SimpleGraph.Reachable.refl _
      · exact (SimpleGraph.Adj.reachable (v := (3 : Fin 9))
          (by simp [T₀, subdivDoubleK3SpanTree])).trans
          (SimpleGraph.Adj.reachable (by simp [T₀, subdivDoubleK3SpanTree]))
      · exact (SimpleGraph.Adj.reachable (v := (5 : Fin 9))
          (by simp [T₀, subdivDoubleK3SpanTree])).trans
          (SimpleGraph.Adj.reachable (by simp [T₀, subdivDoubleK3SpanTree]))
      · exact SimpleGraph.Adj.reachable (by simp [T₀, subdivDoubleK3SpanTree])
      · exact SimpleGraph.Adj.reachable (by simp [T₀, subdivDoubleK3SpanTree])
      · exact SimpleGraph.Adj.reachable (by simp [T₀, subdivDoubleK3SpanTree])
      · exact SimpleGraph.Adj.reachable (by simp [T₀, subdivDoubleK3SpanTree])
      · exact ((SimpleGraph.Adj.reachable (v := (3 : Fin 9))
          (by simp [T₀, subdivDoubleK3SpanTree])).trans
          (SimpleGraph.Adj.reachable (v := (1 : Fin 9))
          (by simp [T₀, subdivDoubleK3SpanTree]))).trans
          (SimpleGraph.Adj.reachable (by simp [T₀, subdivDoubleK3SpanTree]))
      · exact ((SimpleGraph.Adj.reachable (v := (3 : Fin 9))
          (by simp [T₀, subdivDoubleK3SpanTree])).trans
          (SimpleGraph.Adj.reachable (v := (1 : Fin 9))
          (by simp [T₀, subdivDoubleK3SpanTree]))).trans
          (SimpleGraph.Adj.reachable (by simp [T₀, subdivDoubleK3SpanTree]))
    exact (h0 a).symm.trans (h0 b)
  have hT₀_deg : ∀ x : Fin 9,
      (openNeighborhood T₀ x).card =
        if x = 0 then 4 else if x = 1 then 3 else if x = 3 ∨ x = 5 then 2 else 1 := by
    intro x
    fin_cases x
    · have h : openNeighborhood T₀ 0 = {3, 4, 5, 6} := by
        ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [T₀, subdivDoubleK3SpanTree]
      change (openNeighborhood T₀ 0).card = _; rw [h]; decide
    · have h : openNeighborhood T₀ 1 = {3, 7, 8} := by
        ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [T₀, subdivDoubleK3SpanTree]
      change (openNeighborhood T₀ 1).card = _; rw [h]; decide
    · have h : openNeighborhood T₀ 2 = {5} := by
        ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [T₀, subdivDoubleK3SpanTree]
      change (openNeighborhood T₀ 2).card = _; rw [h]; decide
    · have h : openNeighborhood T₀ 3 = {0, 1} := by
        ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [T₀, subdivDoubleK3SpanTree]
      change (openNeighborhood T₀ 3).card = _; rw [h]; decide
    · have h : openNeighborhood T₀ 4 = {0} := by
        ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [T₀, subdivDoubleK3SpanTree]
      change (openNeighborhood T₀ 4).card = _; rw [h]; decide
    · have h : openNeighborhood T₀ 5 = {0, 2} := by
        ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [T₀, subdivDoubleK3SpanTree]
      change (openNeighborhood T₀ 5).card = _; rw [h]; decide
    · have h : openNeighborhood T₀ 6 = {0} := by
        ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [T₀, subdivDoubleK3SpanTree]
      change (openNeighborhood T₀ 6).card = _; rw [h]; decide
    · have h : openNeighborhood T₀ 7 = {1} := by
        ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [T₀, subdivDoubleK3SpanTree]
      change (openNeighborhood T₀ 7).card = _; rw [h]; decide
    · have h : openNeighborhood T₀ 8 = {1} := by
        ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [T₀, subdivDoubleK3SpanTree]
      change (openNeighborhood T₀ 8).card = _; rw [h]; decide
  have hT₀_tree : T₀.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hT₀_conn, ?_⟩
    have hsum : ∑ x : Fin 9, T₀.degree x = 16 := by
      have hEq : ∑ x : Fin 9, T₀.degree x =
          ∑ x : Fin 9, (if x = 0 then 4 else if x = 1 then 3 else if x = 3 ∨ x = 5 then 2 else 1) :=
        Finset.sum_congr rfl fun x _ ↦ by rw [← card_openNeighborhood, hT₀_deg x]
      rw [hEq]; decide
    have h2e := T₀.sum_degrees_eq_twice_card_edges
    have hcardE : T₀.edgeFinset.card = 8 := by omega
    have hnc : Nat.card T₀.edgeSet = T₀.edgeFinset.card := by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
      rfl
    rw [hnc, hcardE, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hT₀_leaves : numTreeLeaves T₀ = 5 := by
    rw [numTreeLeaves_eq_card]
    have hL : treeLeaves T₀ = {2, 4, 6, 7, 8} := by
      ext x
      rw [mem_treeLeaves_iff_card, hT₀_deg x]
      fin_cases x <;> decide
    rw [hL]; decide
  have hell : maxLeafConnected subdivDoubleK3 = 5 := by
    apply le_antisymm
    · rw [maxLeafConnected_le_iff]
      intro T hTG hT
      exact (htree_counts T hTG hT).1
    · exact hT₀_leaves ▸ numTreeLeaves_le_maxLeafConnected hT₀_le hT₀_tree
  -- Shattering `{3, 4, 5, 6, 7, 8}` (size 6 = 5 + 1).
  have hshat6 : (conConcepts subdivDoubleK3).Shatters ({3, 4, 5, 6, 7, 8} : Finset (Fin 9)) := by
    intro A hA
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · exact ⟨∅, empty_mem_conConcepts _, by simp⟩
    · have hstar_conn : ∀ (h : Fin 9), (∀ x ∈ A, subdivDoubleK3.Adj h x) →
          insert h A ∈ conConcepts subdivDoubleK3 := by
        intro h hadj
        rw [mem_conConcepts]
        have hh : h ∈ insert h A := Finset.mem_insert_self h A
        have hto : ∀ a : ((insert h A : Finset (Fin 9)) : Set (Fin 9)),
            (subdivDoubleK3.induce ((insert h A : Finset (Fin 9)) : Set (Fin 9))).Reachable
              a ⟨h, Finset.mem_coe.2 hh⟩ := by
          intro a
          rcases Finset.mem_insert.1 (Finset.mem_coe.1 a.2) with ha | haA
          · have : a = ⟨h, Finset.mem_coe.2 hh⟩ := Subtype.ext ha; rw [this]
          · exact SimpleGraph.Adj.reachable (hadj a.1 haA).symm
        exact fun a b ↦ (hto a).trans (hto b).symm
      by_cases h0 : A ⊆ {3, 4, 5, 6}
      · refine ⟨insert 0 A, hstar_conn 0 fun x hx ↦ ?_, ?_⟩
        · have := h0 hx; fin_cases x <;> simp [subdivDoubleK3] at this ⊢
        · ext x; rw [Finset.mem_inter]
          constructor
          · rintro ⟨hx6, hx⟩
            rcases Finset.mem_insert.1 hx with rfl | hxA
            · simp at hx6
            · exact hxA
          · intro hxA; exact ⟨hA hxA, Finset.mem_insert_of_mem hxA⟩
      · by_cases h1 : A ⊆ {3, 4, 7, 8}
        · refine ⟨insert 1 A, hstar_conn 1 fun x hx ↦ ?_, ?_⟩
          · have := h1 hx; fin_cases x <;> simp [subdivDoubleK3] at this ⊢
          · ext x; rw [Finset.mem_inter]
            constructor
            · rintro ⟨hx6, hx⟩
              rcases Finset.mem_insert.1 hx with rfl | hxA
              · simp at hx6
              · exact hxA
            · intro hxA; exact ⟨hA hxA, Finset.mem_insert_of_mem hxA⟩
        · by_cases h2 : A ⊆ {5, 6, 7, 8}
          · refine ⟨insert 2 A, hstar_conn 2 fun x hx ↦ ?_, ?_⟩
            · have := h2 hx; fin_cases x <;> simp [subdivDoubleK3] at this ⊢
            · ext x; rw [Finset.mem_inter]
              constructor
              · rintro ⟨hx6, hx⟩
                rcases Finset.mem_insert.1 hx with rfl | hxA
                · simp at hx6
                · exact hxA
              · intro hxA; exact ⟨hA hxA, Finset.mem_insert_of_mem hxA⟩
          · -- `A` hits all three pairs `{3, 4}`, `{5, 6}`, `{7, 8}`, so `{0, 1, 2} ∪ A` connects.
            obtain ⟨x78, hx78A, hx78⟩ : ∃ x ∈ A, x = 7 ∨ x = 8 := by
              obtain ⟨x, hxA, hxnot⟩ := Finset.not_subset.1 h0
              have hx6 := hA hxA
              refine ⟨x, hxA, ?_⟩
              fin_cases x <;> simp at hx6 hxnot ⊢
            obtain ⟨x56, hx56A, hx56⟩ : ∃ x ∈ A, x = 5 ∨ x = 6 := by
              obtain ⟨x, hxA, hxnot⟩ := Finset.not_subset.1 h1
              have hx6 := hA hxA
              refine ⟨x, hxA, ?_⟩
              fin_cases x <;> simp at hx6 hxnot ⊢
            obtain ⟨x34, hx34A, hx34⟩ : ∃ x ∈ A, x = 3 ∨ x = 4 := by
              obtain ⟨x, hxA, hxnot⟩ := Finset.not_subset.1 h2
              have hx6 := hA hxA
              refine ⟨x, hxA, ?_⟩
              fin_cases x <;> simp at hx6 hxnot ⊢
            let C : Finset (Fin 9) := {0, 1, 2} ∪ A
            have h0C : (0 : Fin 9) ∈ C := Finset.mem_union_left _ (by simp)
            have h1C : (1 : Fin 9) ∈ C := Finset.mem_union_left _ (by simp)
            have h2C : (2 : Fin 9) ∈ C := Finset.mem_union_left _ (by simp)
            have h01 : (subdivDoubleK3.induce (C : Set (Fin 9))).Reachable ⟨0, h0C⟩ ⟨1, h1C⟩ := by
              have h34C : x34 ∈ C := Finset.mem_union_right _ hx34A
              have ha0 : subdivDoubleK3.Adj 0 x34 := by
                rcases hx34 with rfl | rfl <;> simp [subdivDoubleK3]
              have ha1 : subdivDoubleK3.Adj x34 1 := by
                rcases hx34 with rfl | rfl <;> simp [subdivDoubleK3]
              exact (SimpleGraph.Adj.reachable (v := (⟨x34, h34C⟩ : (C : Set (Fin 9)))) ha0).trans
                (SimpleGraph.Adj.reachable ha1)
            have h02 : (subdivDoubleK3.induce (C : Set (Fin 9))).Reachable ⟨0, h0C⟩ ⟨2, h2C⟩ := by
              have h56C : x56 ∈ C := Finset.mem_union_right _ hx56A
              have ha0 : subdivDoubleK3.Adj 0 x56 := by
                rcases hx56 with rfl | rfl <;> simp [subdivDoubleK3]
              have ha2 : subdivDoubleK3.Adj x56 2 := by
                rcases hx56 with rfl | rfl <;> simp [subdivDoubleK3]
              exact (SimpleGraph.Adj.reachable (v := (⟨x56, h56C⟩ : (C : Set (Fin 9)))) ha0).trans
                (SimpleGraph.Adj.reachable ha2)
            have hCcon : C ∈ conConcepts subdivDoubleK3 := by
              rw [mem_conConcepts]
              have hto0 : ∀ x : (C : Set (Fin 9)),
                  (subdivDoubleK3.induce (C : Set (Fin 9))).Reachable x ⟨0, h0C⟩ := by
                intro x
                rcases Finset.mem_union.1 (Finset.mem_coe.1 x.2) with hxH | hxA
                · simp only [Finset.mem_insert, Finset.mem_singleton] at hxH
                  rcases hxH with hx0 | hx1 | hx2
                  · have : x = ⟨0, h0C⟩ := Subtype.ext hx0; rw [this]
                  · have : x = ⟨1, h1C⟩ := Subtype.ext hx1; rw [this]; exact h01.symm
                  · have : x = ⟨2, h2C⟩ := Subtype.ext hx2; rw [this]; exact h02.symm
                · have hx6 := hA hxA
                  have hx_adj : subdivDoubleK3.Adj x.1 0 ∨ subdivDoubleK3.Adj x.1 1 := by
                    rcases x with ⟨x, hxC⟩
                    fin_cases x <;> simp [subdivDoubleK3] at hx6 ⊢
                  rcases hx_adj with hxa0 | hxa1
                  · exact SimpleGraph.Adj.reachable hxa0
                  · exact (SimpleGraph.Adj.reachable
                      (v := (⟨1, h1C⟩ : (C : Set (Fin 9)))) hxa1).trans h01.symm
              exact fun a b ↦ (hto0 a).trans (hto0 b).symm
            refine ⟨C, hCcon, ?_⟩
            ext x
            rw [Finset.mem_inter]
            simp only [C, Finset.mem_union]
            constructor
            · rintro ⟨hx6, hxH | hxA⟩
              · exfalso
                simp only [Finset.mem_insert, Finset.mem_singleton] at hxH
                rcases hxH with rfl | rfl | rfl <;> simp at hx6
              · exact hxA
            · intro hxA; exact ⟨hA hxA, Or.inr hxA⟩
  have hvcd : (conConcepts subdivDoubleK3).vcDim = 6 := by
    apply le_antisymm
    · have hle := vcDim_conConcepts_le_maxLeafConnected_add_one hconn
      omega
    · have hcard6 : ({3, 4, 5, 6, 7, 8} : Finset (Fin 9)).card = 6 := by decide
      simpa [hcard6] using hshat6.card_le_vcDim
  refine ⟨hconn, hell, hvcd, fun Tstar hTG hT hleaves u hu_int ↦ ?_⟩
  rw [hell] at hleaves
  obtain ⟨hH2, hM2⟩ := (htree_counts Tstar hTG hT).2 hleaves
  -- Let `H` be the 2 interior hubs, `M` the 2 interior non-hubs, and `hc` the unique leaf hub!
  let L := treeLeaves Tstar
  let I := Finset.univ \ L
  let H := I.filter fun x : Fin 9 ↦ x.val < 3
  let M := I.filter fun x : Fin 9 ↦ 3 ≤ x.val
  have hLcard : L.card = 5 := by rwa [← numTreeLeaves_eq_card]
  -- Every vertex in `{0, 1, 2}` not in `H` is a leaf of `Tstar`; since `H.card = 2`, there is a
  -- unique leaf hub `hc ∈ {0, 1, 2}` and two interior hubs `ha, hb ∈ {0, 1, 2}`.
  have hH_sub : H ⊆ ({0, 1, 2} : Finset (Fin 9)) := fun x hx ↦ by
    have hlt := (Finset.mem_filter.1 hx).2; fin_cases x <;> simp at hlt ⊢
  have hex_hc : ∃ hc : Fin 9, hc.val < 3 ∧ hc ∈ L ∧ ∀ h : Fin 9, h.val < 3 → h ≠ hc → h ∈ H := by
    have hcard_sdiff : (({0, 1, 2} : Finset (Fin 9)) \ H).card = 1 := by
      rw [Finset.card_sdiff_of_subset hH_sub, hH2]; decide
    obtain ⟨hc, hhc_eq⟩ := Finset.card_eq_one.1 hcard_sdiff
    have hhc_in : hc ∈ ({0, 1, 2} : Finset (Fin 9)) \ H := hhc_eq ▸ Finset.mem_singleton_self hc
    rcases Finset.mem_sdiff.1 hhc_in with ⟨hhc3, hhcH⟩
    have hhc_lt : hc.val < 3 := by fin_cases hc <;> simp at hhc3 ⊢
    have hhcL : hc ∈ L := by
      by_contra hnl
      exact hhcH (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ hc, hnl⟩, hhc_lt⟩)
    refine ⟨hc, hhc_lt, hhcL, fun h h3 hne ↦ ?_⟩
    by_contra hhH
    have hmem : h ∈ ({0, 1, 2} : Finset (Fin 9)) \ H :=
      Finset.mem_sdiff.2 ⟨by fin_cases h <;> simp at h3 ⊢, hhH⟩
    rw [hhc_eq, Finset.mem_singleton] at hmem
    exact hne hmem
  obtain ⟨hc, hhc3, hhcL, hother_hub⟩ := hex_hc
  -- Helper: any non-hub `x ∈ M` has degree EXACTLY `2` in `Tstar`, hence is adjacent in `Tstar`
  -- to BOTH of its neighbors in `subdivDoubleK3`.
  have hM_adj_both : ∀ x ∈ M, ∀ y : Fin 9, subdivDoubleK3.Adj x y → Tstar.Adj x y := by
    intro x hxM y hxy
    have hxI : x ∉ L := (Finset.mem_sdiff.1 (Finset.mem_filter.1 hxM).1).2
    have hx3 : 3 ≤ x.val := (Finset.mem_filter.1 hxM).2
    rw [mem_treeLeaves_iff_card] at hxI
    have hsub : openNeighborhood Tstar x ⊆ openNeighborhood subdivDoubleK3 x := fun z hz ↦
      mem_openNeighborhood.2 (hTG (mem_openNeighborhood.1 hz))
    have hcard_G : (openNeighborhood subdivDoubleK3 x).card ≤ 2 := by
      have h := hdeg_le x
      have hnot : ¬ x.val < 3 := by omega
      simpa [hnot] using h
    have hEq : openNeighborhood Tstar x = openNeighborhood subdivDoubleK3 x :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    exact mem_openNeighborhood.1 (hEq.symm ▸ mem_openNeighborhood.2 hxy)
  -- No two non-hubs in `M` can share the same pair of hubs (else `Tstar` would contain a 4-cycle!).
  have hM_no_parallel : ∀ x y : Fin 9, x ∈ M → y ∈ M → x ≠ y →
      openNeighborhood subdivDoubleK3 x ≠ openNeighborhood subdivDoubleK3 y := by
    intro x y hxM hyM hxy hNeq
    have hx3 : 3 ≤ x.val := (Finset.mem_filter.1 hxM).2
    obtain ⟨h1, h2, h12, hh1x, hh2x⟩ :
        ∃ h1 h2 : Fin 9, h1 ≠ h2 ∧ subdivDoubleK3.Adj x h1 ∧ subdivDoubleK3.Adj x h2 := by
      fin_cases x
      · simp at hx3
      · simp at hx3
      · simp at hx3
      · exact ⟨0, 1, by decide, by simp [subdivDoubleK3], by simp [subdivDoubleK3]⟩
      · exact ⟨0, 1, by decide, by simp [subdivDoubleK3], by simp [subdivDoubleK3]⟩
      · exact ⟨0, 2, by decide, by simp [subdivDoubleK3], by simp [subdivDoubleK3]⟩
      · exact ⟨0, 2, by decide, by simp [subdivDoubleK3], by simp [subdivDoubleK3]⟩
      · exact ⟨1, 2, by decide, by simp [subdivDoubleK3], by simp [subdivDoubleK3]⟩
      · exact ⟨1, 2, by decide, by simp [subdivDoubleK3], by simp [subdivDoubleK3]⟩
    have hh1y : subdivDoubleK3.Adj y h1 :=
      mem_openNeighborhood.1 (hNeq ▸ mem_openNeighborhood.2 hh1x)
    have hh2y : subdivDoubleK3.Adj y h2 :=
      mem_openNeighborhood.1 (hNeq ▸ mem_openNeighborhood.2 hh2x)
    have e1 : Tstar.Adj x h1 := hM_adj_both x hxM h1 hh1x
    have e2 : Tstar.Adj h1 y := (hM_adj_both y hyM h1 hh1y).symm
    have e3 : Tstar.Adj y h2 := hM_adj_both y hyM h2 hh2y
    have e4 : Tstar.Adj h2 x := (hM_adj_both x hxM h2 hh2x).symm
    let p3 : Tstar.Walk h1 x :=
      SimpleGraph.Walk.cons e2
        (SimpleGraph.Walk.cons e3 (SimpleGraph.Walk.cons e4 SimpleGraph.Walk.nil))
    have hx_ne_h1 : x ≠ h1 := e1.ne
    have hx_ne_h2 : x ≠ h2 := e4.ne.symm
    have hy_ne_h1 : y ≠ h1 := e2.ne.symm
    have hy_ne_h2 : y ≠ h2 := e3.ne
    have hp3 : p3.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      simp [p3, h12, hx_ne_h1.symm, hx_ne_h2.symm, hy_ne_h1.symm, hy_ne_h2, hxy.symm]
    have hnot : s(x, h1) ∉ p3.edges := by
      simp only [p3, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false]
      rintro (h | h | h)
      · rcases Sym2.eq_iff.1 h with ⟨h1', _⟩ | ⟨h1', _⟩
        · exact hx_ne_h1 h1'
        · exact hxy h1'
      · rcases Sym2.eq_iff.1 h with ⟨h1', _⟩ | ⟨h1', _⟩
        · exact hxy h1'
        · exact hx_ne_h2 h1'
      · rcases Sym2.eq_iff.1 h with ⟨h1', _⟩ | ⟨_, h2'⟩
        · exact hx_ne_h2 h1'
        · exact h12 h2'
    exact hT.isAcyclic _ ((SimpleGraph.Walk.cons_isCycle_iff p3 e1).2 ⟨hp3, hnot⟩)
  -- Case split on whether `u` is one of the 2 interior hubs (`u.val < 3`) or one of the 2
  -- interior non-hubs (`3 ≤ u.val`).
  by_cases hu3 : u.val < 3
  · -- Case 1: `u` is an interior hub (`u ≠ hc`). Pick a leaf `p` among the 2 non-hubs between
    -- `u` and `hc`: since at most one of those 2 lies in `M`, the other is a leaf of `Tstar`!
    have huc : u ≠ hc := fun h ↦ hu_int (h ▸ hhcL)
    obtain ⟨p1, p2, hp12, hp1N, hp2N⟩ := subdivDoubleK3_exists_pair hu3 hhc3 huc
    have hex_pleaf : ∃ p : Fin 9, p ∈ L ∧ openNeighborhood subdivDoubleK3 p = {u, hc} := by
      by_cases h1 : p1 ∈ L
      · exact ⟨p1, h1, hp1N⟩
      · by_cases h2 : p2 ∈ L
        · exact ⟨p2, h2, hp2N⟩
        · exfalso
          have hp1_3 : 3 ≤ p1.val := by
            have : u ∈ openNeighborhood subdivDoubleK3 p1 := hp1N.symm ▸ Finset.mem_insert_self u _
            rcases subdivDoubleK3_adj_iff_hub (mem_openNeighborhood.1 this) with ⟨_, h⟩ | ⟨h, _⟩
            · omega
            · exact h
          have hp2_3 : 3 ≤ p2.val := by
            have : u ∈ openNeighborhood subdivDoubleK3 p2 := hp2N.symm ▸ Finset.mem_insert_self u _
            rcases subdivDoubleK3_adj_iff_hub (mem_openNeighborhood.1 this) with ⟨_, h⟩ | ⟨h, _⟩
            · omega
            · exact h
          have hp1M : p1 ∈ M := Finset.mem_filter.2
            ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h1⟩, hp1_3⟩
          have hp2M : p2 ∈ M := Finset.mem_filter.2
            ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h2⟩, hp2_3⟩
          exact hM_no_parallel p1 p2 hp1M hp2M hp12 (hp1N.trans hp2N.symm)
    obtain ⟨p, hpL, hpN⟩ := hex_pleaf
    have hpc : p ≠ hc := fun h ↦ by
      have hadj : subdivDoubleK3.Adj p hc := mem_openNeighborhood.1 (hpN.symm ▸ by simp)
      exact subdivDoubleK3.loopless.irrefl hc (h ▸ hadj)
    -- Pick a 3rd leaf `q ∈ L \ {p, hc}` (since `L.card = 5 > 2`).
    obtain ⟨q, hqL, hqnot⟩ : ∃ q ∈ L, q ∉ ({p, hc} : Finset (Fin 9)) :=
      Finset.exists_mem_notMem_of_card_lt_card (by
        have hle2 : ({p, hc} : Finset (Fin 9)).card ≤ 2 := Finset.card_le_two
        omega)
    have hqp : p ≠ q := fun h ↦ hqnot (h ▸ Finset.mem_insert_self p _)
    have hqc : hc ≠ q := fun h ↦ hqnot (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self hc))
    refine ⟨p, q, hpL, hqL, hqp, fun walk ↦ ?_⟩
    cases walk with
    | nil => exact (hqp rfl).elim
    | @cons _ b _ hpb _ =>
      have hb : b ∈ ({u, hc} : Finset (Fin 9)) := hpN ▸ mem_openNeighborhood.2 hpb
      rcases Finset.mem_insert.1 hb with rfl | hb2
      · left; exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
      · have hbEq : b = hc := Finset.mem_singleton.1 hb2
        right
        exact ⟨hc, hhcL, hpc.symm, hqc,
          hbEq ▸ List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)⟩
  · -- Case 2: `u ∈ M` (one of the 2 interior non-hubs).
    have huM : u ∈ M := Finset.mem_filter.2
      ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ u, hu_int⟩, by omega⟩
    by_cases huc : subdivDoubleK3.Adj u hc
    · -- Subcase 2a: `u` is adjacent to the leaf hub `hc`.
      -- Since `hc ∈ L` has degree 1 in `Tstar` and `Tstar.Adj u hc`, the OTHER interior non-hub
      -- `x₁ ∈ M \ {u}` CANNOT be adjacent to `hc`! Thus EVERY neighbor of `hc` other than `u`
      -- is a LEAF of `Tstar`!
      have hT_uhc : Tstar.Adj u hc := hM_adj_both u huM hc huc
      have hhc_nbr_leaf : ∀ y : Fin 9, subdivDoubleK3.Adj hc y → y ≠ u → y ∈ L := by
        intro y hy hyu
        by_contra hynl
        have hy3 : 3 ≤ y.val := by
          rcases subdivDoubleK3_adj_iff_hub hy with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · omega
        have hyM : y ∈ M := Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ y, hynl⟩, hy3⟩
        have hT_yhc : Tstar.Adj hc y := (hM_adj_both y hyM hc hy.symm).symm
        have hEq := Finset.card_le_one.1 (mem_treeLeaves_iff_card.1 hhcL)
          y (mem_openNeighborhood.2 hT_yhc) u (mem_openNeighborhood.2 hT_uhc.symm)
        exact hyu hEq
      -- Directly bound `(insert hc ((openNeighborhood subdivDoubleK3 hc).erase u)).card ≤ 4`.
      have hcard_forb : (insert hc ((openNeighborhood subdivDoubleK3 hc).erase u)).card ≤ 4 := by
        have hu_in_N : u ∈ openNeighborhood subdivDoubleK3 hc := mem_openNeighborhood.2 huc.symm
        have h4 : (openNeighborhood subdivDoubleK3 hc).card ≤ 4 := by
          have := hdeg_le hc; simpa [hhc3] using this
        have h3 : ((openNeighborhood subdivDoubleK3 hc).erase u).card ≤ 3 := by
          rw [Finset.card_erase_of_mem hu_in_N]; omega
        exact (Finset.card_insert_le _ _).trans (by omega)
      obtain ⟨q, hqL, hqnot⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega :
        (insert hc ((openNeighborhood subdivDoubleK3 hc).erase u)).card < L.card)
      have hq_ne_hc : hc ≠ q := fun h ↦ hqnot (h ▸ Finset.mem_insert_self hc _)
      have hq_not_adj : ¬ subdivDoubleK3.Adj hc q := fun hadj ↦ by
        have hqu : q ≠ u := fun h ↦ hu_int (h ▸ hqL)
        exact hqnot (Finset.mem_insert_of_mem
          (Finset.mem_erase.2 ⟨hqu, mem_openNeighborhood.2 hadj⟩))
      refine ⟨hc, q, hhcL, hqL, hq_ne_hc, fun walk ↦ ?_⟩
      cases walk with
      | nil => exact (hq_ne_hc rfl).elim
      | @cons _ b _ hcb _ =>
        by_cases hbu : b = u
        · left; exact hbu ▸ List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
        · right
          have hbL : b ∈ L := hhc_nbr_leaf b hcb hbu
          have hbq : b ≠ q := fun h ↦ hq_not_adj (h ▸ hcb)
          exact ⟨b, hbL, hcb.ne.symm, hbq,
            List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)⟩
    · -- Subcase 2b: `u` is NOT adjacent to `hc`, so `u` connects the two interior hubs `ha, hb`!
      -- Let `u'` be the parallel twin of `u` (the other non-hub between `ha, hb`), which must be
      -- a LEAF of `Tstar` (by `hM_no_parallel`). Pick a leaf `p` between `ha, hc` and a leaf `q`
      -- between `hb, hc`: deleting `{hc, u, u'}` disconnects `p` from `q`!
      obtain ⟨ha, hb, u', hha3, hhb3, hhab, hhac, hhbc, hu'ne, huN, hu'N⟩ :
          ∃ ha hb u' : Fin 9,
            ha.val < 3 ∧ hb.val < 3 ∧ ha ≠ hb ∧ ha ≠ hc ∧ hb ≠ hc ∧ u' ≠ u ∧
            openNeighborhood subdivDoubleK3 u = {ha, hb} ∧
            openNeighborhood subdivDoubleK3 u' = {ha, hb} := by
        have hu3' : 3 ≤ u.val := by omega
        fin_cases u
        · simp at hu3'
        · simp at hu3'
        · simp at hu3'
        · have hhc2 : hc = 2 := by fin_cases hc <;> simp [subdivDoubleK3] at huc hhc3 ⊢
          subst hhc2
          exact ⟨0, 1, 4, by decide, by decide, by decide, by decide, by decide, by decide,
            (subdivDoubleK3_nonhub_neighbors 3).1 (Or.inl rfl),
            (subdivDoubleK3_nonhub_neighbors 4).1 (Or.inr rfl)⟩
        · have hhc2 : hc = 2 := by fin_cases hc <;> simp [subdivDoubleK3] at huc hhc3 ⊢
          subst hhc2
          exact ⟨0, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide,
            (subdivDoubleK3_nonhub_neighbors 4).1 (Or.inr rfl),
            (subdivDoubleK3_nonhub_neighbors 3).1 (Or.inl rfl)⟩
        · have hhc1 : hc = 1 := by fin_cases hc <;> simp [subdivDoubleK3] at huc hhc3 ⊢
          subst hhc1
          exact ⟨0, 2, 6, by decide, by decide, by decide, by decide, by decide, by decide,
            (subdivDoubleK3_nonhub_neighbors 5).2.1 (Or.inl rfl),
            (subdivDoubleK3_nonhub_neighbors 6).2.1 (Or.inr rfl)⟩
        · have hhc1 : hc = 1 := by fin_cases hc <;> simp [subdivDoubleK3] at huc hhc3 ⊢
          subst hhc1
          exact ⟨0, 2, 5, by decide, by decide, by decide, by decide, by decide, by decide,
            (subdivDoubleK3_nonhub_neighbors 6).2.1 (Or.inr rfl),
            (subdivDoubleK3_nonhub_neighbors 5).2.1 (Or.inl rfl)⟩
        · have hhc0 : hc = 0 := by fin_cases hc <;> simp [subdivDoubleK3] at huc hhc3 ⊢
          subst hhc0
          exact ⟨1, 2, 8, by decide, by decide, by decide, by decide, by decide, by decide,
            (subdivDoubleK3_nonhub_neighbors 7).2.2 (Or.inl rfl),
            (subdivDoubleK3_nonhub_neighbors 8).2.2 (Or.inr rfl)⟩
        · have hhc0 : hc = 0 := by fin_cases hc <;> simp [subdivDoubleK3] at huc hhc3 ⊢
          subst hhc0
          exact ⟨1, 2, 7, by decide, by decide, by decide, by decide, by decide, by decide,
            (subdivDoubleK3_nonhub_neighbors 8).2.2 (Or.inr rfl),
            (subdivDoubleK3_nonhub_neighbors 7).2.2 (Or.inl rfl)⟩
      have hu'3 : 3 ≤ u'.val := by
        have : ha ∈ openNeighborhood subdivDoubleK3 u' := hu'N.symm ▸ Finset.mem_insert_self ha _
        rcases subdivDoubleK3_adj_iff_hub (mem_openNeighborhood.1 this) with ⟨_, h⟩ | ⟨h, _⟩
        · omega
        · exact h
      have hu'L : u' ∈ L := by
        by_contra hnl
        have hu'M : u' ∈ M :=
          Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ u', hnl⟩, hu'3⟩
        exact hM_no_parallel u' u hu'M huM hu'ne (hu'N.trans huN.symm)
      -- Helper to find a leaf non-hub between any interior hub `h ∈ {ha, hb}` and `hc`.
      have hex_leaf_between : ∀ h : Fin 9, h.val < 3 → h ≠ hc →
          ∃ p : Fin 9, p ∈ L ∧ openNeighborhood subdivDoubleK3 p = {h, hc} := by
        intro h hh3 hhc_ne
        obtain ⟨p1, p2, hp12, hp1N, hp2N⟩ := subdivDoubleK3_exists_pair hh3 hhc3 hhc_ne
        by_cases h1 : p1 ∈ L
        · exact ⟨p1, h1, hp1N⟩
        · by_cases h2 : p2 ∈ L
          · exact ⟨p2, h2, hp2N⟩
          · exfalso
            have hp1_3 : 3 ≤ p1.val := by
              have : h ∈ openNeighborhood subdivDoubleK3 p1 :=
                hp1N.symm ▸ Finset.mem_insert_self h _
              rcases subdivDoubleK3_adj_iff_hub (mem_openNeighborhood.1 this) with
                ⟨_, h'⟩ | ⟨h', _⟩
              · omega
              · exact h'
            have hp2_3 : 3 ≤ p2.val := by
              have : h ∈ openNeighborhood subdivDoubleK3 p2 :=
                hp2N.symm ▸ Finset.mem_insert_self h _
              rcases subdivDoubleK3_adj_iff_hub (mem_openNeighborhood.1 this) with
                ⟨_, h'⟩ | ⟨h', _⟩
              · omega
              · exact h'
            exact hM_no_parallel p1 p2
              (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h1⟩, hp1_3⟩)
              (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h2⟩, hp2_3⟩)
              hp12 (hp1N.trans hp2N.symm)
      obtain ⟨p, hpL, hpN⟩ := hex_leaf_between ha hha3 hhac
      obtain ⟨q, hqL, hqN⟩ := hex_leaf_between hb hhb3 hhbc
      have hpq : p ≠ q := fun h ↦ by
        have hEq : ({ha, hc} : Finset (Fin 9)) = {hb, hc} := hpN.symm.trans (h ▸ hqN)
        have hmem : ha ∈ ({hb, hc} : Finset (Fin 9)) := hEq ▸ Finset.mem_insert_self ha _
        rcases Finset.mem_insert.1 hmem with h1 | h2
        · exact hhab h1
        · exact hhac (Finset.mem_singleton.1 h2)
      -- Define the side `Sa`: `{ha} ∪ {x | openNeighborhood subdivDoubleK3 x = {ha, hc}}`.
      -- `p ∈ Sa`, `q ∉ Sa`, and every edge leaving `Sa` goes into `{hc, u, u'}`!
      let Sa : Finset (Fin 9) :=
        Finset.univ.filter fun x ↦ x = ha ∨ openNeighborhood subdivDoubleK3 x = {ha, hc}
      have hpSa : p ∈ Sa := Finset.mem_filter.2 ⟨Finset.mem_univ p, Or.inr hpN⟩
      have hqSa : q ∉ Sa := by
        intro hqS
        rcases (Finset.mem_filter.1 hqS).2 with hqha | hEq
        · have hqhb : subdivDoubleK3.Adj q hb :=
            mem_openNeighborhood.1 (hqN.symm ▸ Finset.mem_insert_self hb _)
          rcases subdivDoubleK3_adj_iff_hub hqhb with ⟨_, h1⟩ | ⟨h1, _⟩
          · omega
          · rw [hqha] at h1; omega
        · have hmem : ha ∈ ({hb, hc} : Finset (Fin 9)) :=
            (hEq.symm.trans hqN) ▸ Finset.mem_insert_self ha _
          rcases Finset.mem_insert.1 hmem with h1 | h2
          · exact hhab h1
          · exact hhac (Finset.mem_singleton.1 h2)
      have hcut : ∀ x ∈ Sa, ∀ y : Fin 9, subdivDoubleK3.Adj x y → y ∉ Sa →
          y = hc ∨ y = u ∨ y = u' := by
        intro x hxSa y hxy hySa
        rcases (Finset.mem_filter.1 hxSa).2 with hxha | hxN
        · rw [hxha] at hxy
          -- `x = ha`, so `y` is a non-hub adjacent to `ha`. Either `N(y) = {ha, hc}` (so `y ∈ Sa`)
          -- or `N(y) = {ha, hb}` (so `y = u` or `y = u'`)!
          have hy3 : 3 ≤ y.val := by
            rcases subdivDoubleK3_adj_iff_hub hxy with ⟨_, h⟩ | ⟨h, _⟩
            · exact h
            · omega
          have hy_cases : openNeighborhood subdivDoubleK3 y = {ha, hc} ∨
              openNeighborhood subdivDoubleK3 y = {ha, hb} := by
            have hha_in : ha ∈ openNeighborhood subdivDoubleK3 y := mem_openNeighborhood.2 hxy.symm
            have hother : ∀ t : Fin 9, t.val < 3 → t ≠ ha → t = hb ∨ t = hc := by
              intro t ht3 hta
              by_cases htb : t = hb
              · exact Or.inl htb
              · right
                apply Fin.ext
                have h1 : ha.val ≠ hb.val := fun h ↦ hhab (Fin.ext h)
                have h2 : ha.val ≠ hc.val := fun h ↦ hhac (Fin.ext h)
                have h3 : hb.val ≠ hc.val := fun h ↦ hhbc (Fin.ext h)
                have h4 : t.val ≠ ha.val := fun h ↦ hta (Fin.ext h)
                have h5 : t.val ≠ hb.val := fun h ↦ htb (Fin.ext h)
                omega
            have hpair_eq : ∀ u v : Fin 9, u ≠ v → u.val < 3 → v.val < 3 →
                openNeighborhood subdivDoubleK3 y = {u, v} →
                openNeighborhood subdivDoubleK3 y = {ha, hc} ∨
                  openNeighborhood subdivDoubleK3 y = {ha, hb} := by
              intro u v huv hu3' hv3' hNy
              have hha_uv : ha = u ∨ ha = v := by
                have := hNy ▸ hha_in
                simpa using this
              rcases hha_uv with rfl | rfl
              · rcases hother v hv3' huv.symm with rfl | rfl
                · exact Or.inr hNy
                · exact Or.inl hNy
              · rcases hother u hu3' huv with rfl | rfl
                · exact Or.inr (hNy.trans (Finset.pair_comm _ _))
                · exact Or.inl (hNy.trans (Finset.pair_comm _ _))
            have hyN := subdivDoubleK3_nonhub_neighbors y
            fin_cases y
            · simp at hy3
            · simp at hy3
            · simp at hy3
            · exact hpair_eq 0 1 (by decide) (by decide) (by decide) (hyN.1 (Or.inl rfl))
            · exact hpair_eq 0 1 (by decide) (by decide) (by decide) (hyN.1 (Or.inr rfl))
            · exact hpair_eq 0 2 (by decide) (by decide) (by decide) (hyN.2.1 (Or.inl rfl))
            · exact hpair_eq 0 2 (by decide) (by decide) (by decide) (hyN.2.1 (Or.inr rfl))
            · exact hpair_eq 1 2 (by decide) (by decide) (by decide) (hyN.2.2 (Or.inl rfl))
            · exact hpair_eq 1 2 (by decide) (by decide) (by decide) (hyN.2.2 (Or.inr rfl))
          rcases hy_cases with hyhc | hyhb
          · exact (hySa (Finset.mem_filter.2 ⟨Finset.mem_univ y, Or.inr hyhc⟩)).elim
          · -- `N(y) = {ha, hb} = N(u) = N(u')`; only 2 non-hubs have neighborhood `{ha, hb}`.
            have hyuu' : y = u ∨ y = u' := by
              have hpair_only : ∀ z : Fin 9, openNeighborhood subdivDoubleK3 z = {ha, hb} →
                  z = u ∨ z = u' := by
                intro z hzN
                by_contra hnot
                push Not at hnot
                -- `u, u', z` would be 3 distinct common neighbors of `ha` and `hb` — impossible!
                have hcard3 : ({u, u', z} : Finset (Fin 9)).card = 3 := by
                  rw [Finset.card_insert_of_notMem, Finset.card_pair]
                  · exact Ne.symm hnot.2
                  · simp [hu'ne.symm, Ne.symm hnot.1]
                have hsub : ({u, u', z} : Finset (Fin 9)) ⊆
                    openNeighborhood subdivDoubleK3 ha ∩ openNeighborhood subdivDoubleK3 hb := by
                  intro t ht
                  rw [Finset.mem_inter, mem_openNeighborhood, mem_openNeighborhood]
                  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                  rcases ht with rfl | rfl | rfl
                  · exact ⟨(mem_openNeighborhood.1 (huN.symm ▸ by simp)).symm,
                      (mem_openNeighborhood.1 (huN.symm ▸ by simp)).symm⟩
                  · exact ⟨(mem_openNeighborhood.1 (hu'N.symm ▸ by simp)).symm,
                      (mem_openNeighborhood.1 (hu'N.symm ▸ by simp)).symm⟩
                  · exact ⟨(mem_openNeighborhood.1 (hzN.symm ▸ by simp)).symm,
                      (mem_openNeighborhood.1 (hzN.symm ▸ by simp)).symm⟩
                have hinter_le2 := subdivDoubleK3_card_inter_le_two hha3 hhb3 hhab
                have := Finset.card_le_card hsub
                omega
              exact hpair_only y hyhb
            rcases hyuu' with rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
        · have hyin : y ∈ ({ha, hc} : Finset (Fin 9)) := hxN ▸ mem_openNeighborhood.2 hxy
          rcases Finset.mem_insert.1 hyin with rfl | hy2
          · exact (hySa (Finset.mem_filter.2 ⟨Finset.mem_univ y, Or.inl rfl⟩)).elim
          · exact Or.inl (Finset.mem_singleton.1 hy2)
      have hhc_ne_p : hc ≠ p := fun h ↦ by
        have hadj : subdivDoubleK3.Adj p hc := mem_openNeighborhood.1 (hpN.symm ▸ by simp)
        exact subdivDoubleK3.loopless.irrefl hc (h.symm ▸ hadj)
      have hhc_ne_q : hc ≠ q := fun h ↦ by
        have hadj : subdivDoubleK3.Adj q hc := mem_openNeighborhood.1 (hqN.symm ▸ by simp)
        exact subdivDoubleK3.loopless.irrefl hc (h.symm ▸ hadj)
      have hu'_ne_p : u' ≠ p := fun h ↦ by
        have hEq : ({ha, hb} : Finset (Fin 9)) = {ha, hc} := hu'N.symm.trans (h ▸ hpN)
        have hmem : hb ∈ ({ha, hc} : Finset (Fin 9)) := hEq ▸ by simp
        rcases Finset.mem_insert.1 hmem with h1 | h2
        · exact hhab h1.symm
        · exact hhbc (Finset.mem_singleton.1 h2)
      have hu'_ne_q : u' ≠ q := fun h ↦ by
        have hEq : ({ha, hb} : Finset (Fin 9)) = {hb, hc} := hu'N.symm.trans (h ▸ hqN)
        have hmem : ha ∈ ({hb, hc} : Finset (Fin 9)) := hEq ▸ by simp
        rcases Finset.mem_insert.1 hmem with h1 | h2
        · exact hhab h1
        · exact hhac (Finset.mem_singleton.1 h2)
      refine ⟨p, q, hpL, hqL, hpq, fun walk ↦ ?_⟩
      have hhit : ∀ {a b : Fin 9} (r : subdivDoubleK3.Walk a b), a ∈ Sa → b ∉ Sa →
          ∃ y ∈ r.support, y = hc ∨ y = u ∨ y = u' := by
        intro a b r
        induction r with
        | nil => intro ha hb; exact (hb ha).elim
        | @cons a b c hab _ ih =>
          intro ha hc'
          by_cases hb : b ∈ Sa
          · obtain ⟨y, hy, hcut'⟩ := ih hb hc'
            exact ⟨y, List.mem_cons_of_mem _ hy, hcut'⟩
          · exact ⟨b, List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _),
              hcut a ha b hab hb⟩
      obtain ⟨y, hy, hycut⟩ := hhit walk hpSa hqSa
      rcases hycut with hyc | hyu | hyu'
      · exact Or.inr ⟨hc, hhcL, hhc_ne_p, hhc_ne_q, hyc ▸ hy⟩
      · exact Or.inl (hyu ▸ hy)
      · exact Or.inr ⟨u', hu'L, hu'_ne_p, hu'_ne_q, hyu' ▸ hy⟩

end LemmaConVCDCounterexample

end Papers.arxiv_2502_09453
