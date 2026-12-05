module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Elvin, Hajrudin Fejzić, and
   Youngsu Kim, "On Wegner's 8-Coloring Theorem for Planar Graphs of Maximum Degree Three",
   arXiv:2511.09391v1 (wegner2025.tex), https://arxiv.org/abs/2511.09391.
   Original paper copyright (c) 2025 Gabriel Elvin, Hajrudin Fejzić, and Youngsu Kim, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2511_09391.Basic

/-!
# Partial Distance-2 Colorings and Induced-Cycle Chord Routing

Shared combinatorial and topological reduction machinery used in both the 4-cycle case (Section 2)
and the 5-cycle case (Section 3) of Elvin, Fejzić, and Kim (`arXiv:2511.09391v1`,
`wegner2025.tex`):

* partial distance-2 `8`-colorings on subsets of `V`, greedy single-vertex and triple-vertex
  recoloring extensions, and available-color bounds under repeated neighbor colors;
* induced-cycle neighborhood structure in subcubic graphs and recoloring of `x 0` and `y 1`;
* preservation of topological planarity and maximum degree at most `3` when deleting a vertex set
  `X` and adding a chord routed along an internally `X`-supported path in `G`.

## Main declarations

* `Papers.arxiv_2511_09391.IsPartialDist2Coloring`,
  `Papers.arxiv_2511_09391.IsPartialDist2Coloring.colorable_of_compl_triple`: partial distance-2
  `8`-colorings and sequential completion on three remaining vertices.
* `Papers.arxiv_2511_09391.exists_partialDist2Coloring_of_induce_sup_edge`,
  `Papers.arxiv_2511_09391.exists_step12_cycle`: lifting a coloring of the chord-reduced graph
  and performing the initial recoloring of `x 0` and `y 1`.
* `Papers.arxiv_2511_09391.isTopologicallyPlanar_induce_sup_edge`,
  `Papers.arxiv_2511_09391.ncard_neighborSet_induce_sup_edge_le_three`: topological planarity and
  subcubic degree bound for `(G - X) + ab`.

## Source correspondence

Corresponds to the shared cycle-deletion, chord-routing, and list/available-color counting steps in
Sections 2 and 3 of `wegner2025.tex` (`arXiv:2511.09391v1`, lines 270–361).
-/

public section

namespace Papers.arxiv_2511_09391

open Function Set SimpleGraph

section PartialColoringAndChordRouting

variable {V : Type*}

/-- Precomposing a map `f : β → V` with an equivalence `e : α ≃ β` preserves `Set.range`. -/
theorem range_comp_equiv {α β : Type*} (e : α ≃ β) (f : β → V) :
    Set.range (f ∘ e) = Set.range f := by
  ext v; simp only [Set.mem_range, Function.comp_apply]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨e i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨e.symm j, by simpa using hj⟩⟩

/-- Adjacent vertices in `G` are adjacent in `G.graphPower 2`. -/
theorem graphPower_two_adj_of_adj {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    (G.graphPower 2).Adj u v :=
  distTwoAdj_iff_graphPower_two_adj.mp (distTwoAdj_iff.mpr (Or.inl h))

/-- Distinct vertices sharing a common neighbor in `G` are adjacent in `G.graphPower 2`. -/
theorem graphPower_two_adj_of_adj_adj {G : SimpleGraph V} {u w v : V} (hne : u ≠ v)
    (huw : G.Adj u w) (hwv : G.Adj w v) : (G.graphPower 2).Adj u v :=
  distTwoAdj_iff_graphPower_two_adj.mp
    (distTwoAdj_iff.mpr (Or.inr (adjSecondOrder_iff.mpr ⟨hne, w, huw, hwv⟩)))

/-- Unpacks adjacency in `G.graphPower 2` into distinctness together with a 1-edge or 2-edge
witness in `G`. -/
theorem adj_or_exists_adj_adj_of_graphPower_two_adj {G : SimpleGraph V} {u v : V}
    (h : (G.graphPower 2).Adj u v) :
    u ≠ v ∧ (G.Adj u v ∨ ∃ w : V, G.Adj u w ∧ G.Adj w v) := by
  have hd := distTwoAdj_iff_graphPower_two_adj.mpr h
  rw [distTwoAdj_iff, adjSecondOrder_iff] at hd
  exact ⟨h.ne, hd.elim Or.inl fun ⟨_, w, huw, hwv⟩ ↦ Or.inr ⟨w, huw, hwv⟩⟩

/-- If `w` has two distinct distance-2 neighbors `u₁, u₂` outside `S` in a finite subcubic graph
`G`, then `w` has at most `7` distance-2 neighbors inside `S`. -/
theorem ncard_inter_le_seven_of_two_notMem [Finite V] {G : SimpleGraph V}
    (hdeg : ∀ u : V, (G.neighborSet u).ncard ≤ 3) {w u₁ u₂ : V} {S : Set V}
    (hu₁ : (G.graphPower 2).Adj w u₁) (hu₂ : (G.graphPower 2).Adj w u₂) (hne : u₁ ≠ u₂)
    (hnot₁ : u₁ ∉ S) (hnot₂ : u₂ ∉ S) :
    ((G.graphPower 2).neighborSet w ∩ S).ncard ≤ 7 := by
  have hsub : ((G.graphPower 2).neighborSet w ∩ S) ∪ {u₁, u₂} ⊆ (G.graphPower 2).neighborSet w := by
    rintro z (⟨hzN, _⟩ | rfl | rfl) <;> assumption
  have hdisj : Disjoint ((G.graphPower 2).neighborSet w ∩ S) ({u₁, u₂} : Set V) :=
    Set.disjoint_right.mpr fun _ hz ⟨_, hzS⟩ ↦ hz.elim (fun e ↦ hnot₁ (e ▸ hzS))
      (fun e ↦ hnot₂ (e ▸ hzS))
  have hunion := Set.ncard_union_eq hdisj
  have hpair : ({u₁, u₂} : Set V).ncard = 2 := Set.ncard_pair hne
  have hle := (Set.ncard_le_ncard hsub).trans (ncard_neighborSet_graphPower_two_le_nine hdeg w)
  omega

/-- `Finset` cardinality form of `ncard_inter_le_seven_of_two_notMem`. -/
theorem card_toFinset_inter_le_seven [Finite V] {G : SimpleGraph V}
    (hdeg : ∀ u : V, (G.neighborSet u).ncard ≤ 3) {w u₁ u₂ : V} {S : Set V}
    [Fintype ↑((G.graphPower 2).neighborSet w ∩ S)]
    (hu₁ : (G.graphPower 2).Adj w u₁) (hu₂ : (G.graphPower 2).Adj w u₂) (hne : u₁ ≠ u₂)
    (hnot₁ : u₁ ∉ S) (hnot₂ : u₂ ∉ S) :
    ((G.graphPower 2).neighborSet w ∩ S).toFinset.card ≤ 7 := by
  rw [← Set.ncard_eq_toFinset_card']
  exact ncard_inter_le_seven_of_two_notMem hdeg hu₁ hu₂ hne hnot₁ hnot₂

/-- A *partial distance-2 `8`-coloring* of `G` on `S ⊆ V` assigns distinct colors in `Fin 8` to
every pair of vertices in `S` that are adjacent in `G.graphPower 2`. -/
def IsPartialDist2Coloring (G : SimpleGraph V) (S : Set V) (c : V → Fin 8) : Prop :=
  ∀ ⦃u : V⦄, u ∈ S → ∀ ⦃v : V⦄, v ∈ S → (G.graphPower 2).Adj u v → c u ≠ c v

/-- Explicit unfolding of `IsPartialDist2Coloring`. -/
theorem isPartialDist2Coloring_def (G : SimpleGraph V) (S : Set V) (c : V → Fin 8) :
    IsPartialDist2Coloring G S c ↔
      ∀ ⦃u : V⦄, u ∈ S → ∀ ⦃v : V⦄, v ∈ S → (G.graphPower 2).Adj u v → c u ≠ c v := Iff.rfl

@[simp, grind =] theorem isPartialDist2Coloring_iff {G : SimpleGraph V} {S : Set V}
    {c : V → Fin 8} :
    IsPartialDist2Coloring G S c ↔
      ∀ ⦃u : V⦄, u ∈ S → ∀ ⦃v : V⦄, v ∈ S → (G.graphPower 2).Adj u v → c u ≠ c v := Iff.rfl

/-- Restricting a partial distance-2 `8`-coloring to a subset `T ⊆ S`. -/
theorem IsPartialDist2Coloring.mono {G : SimpleGraph V} {S T : Set V} {c : V → Fin 8}
    (hc : IsPartialDist2Coloring G S c) (hTS : T ⊆ S) : IsPartialDist2Coloring G T c :=
  fun _ hu _ hv hadj ↦ hc (hTS hu) (hTS hv) hadj

/-- Extending a partial distance-2 `8`-coloring to `insert w S` by assigning an admissible color `k`
to `w ∉ S`. -/
theorem IsPartialDist2Coloring.insert_of_forall_ne [DecidableEq V] {G : SimpleGraph V}
    {S : Set V} {c : V → Fin 8} {w : V} {k : Fin 8} (hc : IsPartialDist2Coloring G S c)
    (hw : w ∉ S) (hk : ∀ v ∈ S, (G.graphPower 2).Adj w v → k ≠ c v) :
    IsPartialDist2Coloring G (insert w S) (Function.update c w k) := fun u hu v hv hadj ↦ by
  rcases Set.mem_insert_iff.mp hu with rfl | huS <;> rcases Set.mem_insert_iff.mp hv with rfl | hvS
  · exact (hadj.ne rfl).elim
  · rw [Function.update_self, Function.update_of_ne (by rintro rfl; exact hw hvS)]
    exact hk v hvS hadj
  · rw [Function.update_self, Function.update_of_ne (by rintro rfl; exact hw huS)]
    exact (hk u huS hadj.symm).symm
  · simpa [Function.update_of_ne (fun (h : u = w) ↦ hw (h ▸ huS)),
      Function.update_of_ne (fun (h : v = w) ↦ hw (h ▸ hvS))] using hc huS hvS hadj

/-- Greedy extension of a partial distance-2 `8`-coloring when all colors forbidden at `w` lie in a
`Finset` of cardinality strictly less than `8`. -/
theorem IsPartialDist2Coloring.exists_insert_of_finset {G : SimpleGraph V}
    {S : Set V} {c : V → Fin 8} (w : V) {F : Finset (Fin 8)} (hc : IsPartialDist2Coloring G S c)
    (hw : w ∉ S) (hF_card : F.card < 8) (hF : ∀ v ∈ S, (G.graphPower 2).Adj w v → c v ∈ F) :
    ∃ (k : Fin 8) (c' : V → Fin 8), IsPartialDist2Coloring G (insert w S) c' ∧
      c' w = k ∧ ∀ u ∈ S, c' u = c u := by
  classical
  have hlt : F.card < (Finset.univ : Finset (Fin 8)).card := by simp [hF_card]
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨k, Function.update c w k, hc.insert_of_forall_ne hw fun v hv hadj hkeq ↦
    hk (hkeq ▸ hF v hv hadj), Function.update_self w k c,
    fun u hu ↦ Function.update_of_ne (fun (h : u = w) ↦ hw (h ▸ hu)) k c⟩

/-- Greedy extension of a partial distance-2 `8`-coloring to `insert w S` when `w` has fewer than
`8` colored distance-2 neighbors in `S`. -/
theorem IsPartialDist2Coloring.exists_insert_of_ncard_lt [Finite V] {G : SimpleGraph V}
    {S : Set V} {c : V → Fin 8} {w : V} (hc : IsPartialDist2Coloring G S c) (hw : w ∉ S)
    (hlt : ((G.graphPower 2).neighborSet w ∩ S).ncard < 8) :
    ∃ c' : V → Fin 8, IsPartialDist2Coloring G (insert w S) c' ∧ ∀ u ∈ S, c' u = c u := by
  classical
  cases nonempty_fintype V
  let T : Finset V := ((G.graphPower 2).neighborSet w ∩ S).toFinset
  have hT : (T.image c).card < 8 := Finset.card_image_le.trans_lt
    (by simpa [T, Set.ncard_eq_toFinset_card'] using hlt)
  obtain ⟨_, c', hc', _, heq⟩ := hc.exists_insert_of_finset w hw hT fun v hv hadj ↦
    Finset.mem_image.mpr ⟨v, Set.mem_toFinset.mpr ⟨hadj, hv⟩, rfl⟩
  exact ⟨c', hc', heq⟩

/-- At most `7` vertices in `T` among which two distinct vertices `a ≠ b` share a color span at most
`6` distinct colors. -/
theorem card_image_le_six_of_eq {T : Finset V} {c : V → Fin 8} {a b : V}
    (hT : T.card ≤ 7) (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) (hc : c a = c b) :
    (T.image c).card ≤ 6 := by
  classical
  have himg : T.image c = (T.erase a).image c := by
    ext k; simp only [Finset.mem_image, Finset.mem_erase]
    refine ⟨?_, fun ⟨z, ⟨_, hz⟩, hzk⟩ ↦ ⟨z, hz, hzk⟩⟩
    rintro ⟨z, hz, rfl⟩
    exact if hza : z = a then ⟨b, ⟨hab.symm, hb⟩, hza ▸ hc.symm⟩ else ⟨z, ⟨hza, hz⟩, rfl⟩
  rw [himg]
  have herase : (T.erase a).card = T.card - 1 := Finset.card_erase_of_mem ha
  have hle := Finset.card_image_le (f := c) (s := T.erase a)
  have hpos : 1 ≤ T.card := Finset.one_le_card.mpr ⟨a, ha⟩; omega

/-- At most `7` vertices in `T` with two independent equal-color pairs `(a₁, b₁)` and `(a₂, b₂)`
span at most `5` distinct colors. -/
theorem card_image_le_five_of_two_eq {T : Finset V} {c : V → Fin 8}
    {a₁ b₁ a₂ b₂ : V} (hT : T.card ≤ 7) (ha₁ : a₁ ∈ T) (hb₁ : b₁ ∈ T) (ha₂ : a₂ ∈ T)
    (hb₂ : b₂ ∈ T) (ha : a₁ ≠ a₂) (hb₁_not : b₁ ∉ ({a₁, a₂} : Set V))
    (hb₂_not : b₂ ∉ ({a₁, a₂} : Set V)) (hc₁ : c a₁ = c b₁) (hc₂ : c a₂ = c b₂) :
    (T.image c).card ≤ 5 := by
  classical
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hb₁_not hb₂_not
  have himg : T.image c = ((T.erase a₁).erase a₂).image c := by
    ext k; simp only [Finset.mem_image, Finset.mem_erase]
    refine ⟨?_, fun ⟨z, ⟨_, _, hz⟩, hzk⟩ ↦ ⟨z, hz, hzk⟩⟩
    rintro ⟨z, hz, rfl⟩
    exact if hz₁ : z = a₁ then ⟨b₁, ⟨hb₁_not.2, hb₁_not.1, hb₁⟩, hz₁ ▸ hc₁.symm⟩
      else if hz₂ : z = a₂ then ⟨b₂, ⟨hb₂_not.2, hb₂_not.1, hb₂⟩, hz₂ ▸ hc₂.symm⟩
      else ⟨z, ⟨hz₂, hz₁, hz⟩, rfl⟩
  rw [himg]
  have ha₂_mem : a₂ ∈ T.erase a₁ := Finset.mem_erase.mpr ⟨ha.symm, ha₂⟩
  have hc_e1 : (T.erase a₁).card = T.card - 1 := Finset.card_erase_of_mem ha₁
  have hc_e2 : ((T.erase a₁).erase a₂).card = (T.erase a₁).card - 1 :=
    Finset.card_erase_of_mem ha₂_mem
  have hpos1 : 1 ≤ T.card := Finset.one_le_card.mpr ⟨a₁, ha₁⟩
  have hpos2 : 1 ≤ (T.erase a₁).card := Finset.one_le_card.mpr ⟨a₂, ha₂_mem⟩
  have hle := Finset.card_image_le (f := c) (s := (T.erase a₁).erase a₂); omega

/-- Completing a partial distance-2 `8`-coloring defined outside `{u₁, u₂, u₃}` when `u₁, u₂, u₃`
see at most `7, 6, 5` forbidden colors respectively in `{u₁, u₂, u₃}ᶜ`. -/
theorem IsPartialDist2Coloring.colorable_of_compl_triple {G : SimpleGraph V}
    {u₁ u₂ u₃ : V} {c : V → Fin 8} (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (hc : IsPartialDist2Coloring G ({u₁, u₂, u₃}ᶜ : Set V) c) {F₁ F₂ F₃ : Finset (Fin 8)}
    (hF₁ : ∀ v ∈ ({u₁, u₂, u₃}ᶜ : Set V), (G.graphPower 2).Adj u₁ v → c v ∈ F₁)
    (hF₂ : ∀ v ∈ ({u₁, u₂, u₃}ᶜ : Set V), (G.graphPower 2).Adj u₂ v → c v ∈ F₂)
    (hF₃ : ∀ v ∈ ({u₁, u₂, u₃}ᶜ : Set V), (G.graphPower 2).Adj u₃ v → c v ∈ F₃)
    (hc₁ : F₁.card ≤ 7) (hc₂ : F₂.card ≤ 6) (hc₃ : F₃.card ≤ 5) :
    (G.graphPower 2).Colorable 8 := by
  let S₀ : Set V := ({u₁, u₂, u₃}ᶜ : Set V)
  obtain ⟨k₁, c₁, hc_s1, hk₁_eq, heq₁⟩ :=
    hc.exists_insert_of_finset u₁ (by simp) (Nat.lt_succ_of_le hc₁) hF₁
  have h2_lt : (insert k₁ F₂).card < 8 := by have h := Finset.card_insert_le k₁ F₂; omega
  obtain ⟨k₂, c₂, hc_s2, hk₂_eq, heq₂⟩ := hc_s1.exists_insert_of_finset u₂
    (by simp [h12.symm]) h2_lt fun v hv hadj ↦ by
      rcases Set.mem_insert_iff.mp hv with rfl | hv₀
      · simp [hk₁_eq]
      · rw [heq₁ v hv₀]; exact Finset.mem_insert_of_mem (hF₂ v hv₀ hadj)
  have h3_lt : (insert k₂ (insert k₁ F₃)).card < 8 := by
    have ha := Finset.card_insert_le k₁ F₃
    have hb := Finset.card_insert_le k₂ (insert k₁ F₃); omega
  obtain ⟨_, c₃, hc_s3, _, _⟩ := hc_s2.exists_insert_of_finset u₃
    (by simp [h13.symm, h23.symm]) h3_lt fun v hv hadj ↦ by
      rcases Set.mem_insert_iff.mp hv with rfl | rfl | hv₀
      · simp [hk₂_eq]
      · rw [heq₂ v (Set.mem_insert _ _), hk₁_eq]; simp
      · rw [heq₂ v (Set.mem_insert_of_mem _ hv₀), heq₁ v hv₀]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hF₃ v hv₀ hadj))
  have huniv : ∀ v : V, v ∈ insert u₃ (insert u₂ (insert u₁ S₀)) := fun v ↦ by
    by_cases hv3 : v = u₃; · subst hv3; exact Set.mem_insert _ _
    by_cases hv2 : v = u₂; · subst hv2; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    by_cases hv1 : v = u₁; · subst hv1; exact by simp
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (by simp [S₀, hv1, hv2, hv3])))
  exact ⟨Coloring.mk c₃ fun {a b} hadj ↦ hc_s3 (huniv a) (huniv b) hadj⟩

/-- Exact open neighborhood of each vertex `x i` on an induced cycle with external neighbors `y i`
in a finite subcubic graph. -/
theorem neighborSet_cycle_eq [Finite V] {ι : Type*} [AddCommGroup ι] [One ι]
    {G : SimpleGraph V} {x y : ι → V} (h2 : ∀ i : ι, i - 1 ≠ i + 1)
    (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ 3) (hx_inj : Function.Injective x)
    (hx_adj : ∀ i j : ι, G.Adj (x i) (x j) ↔ j = i + 1 ∨ i = j + 1)
    (hy_disj : ∀ i j : ι, y i ≠ x j) (hy_adj : ∀ i : ι, G.Adj (x i) (y i)) (i : ι) :
    G.neighborSet (x i) = {x (i - 1), x (i + 1), y i} := by
  have hsub : ({x (i - 1), x (i + 1), y i} : Set V) ⊆ G.neighborSet (x i) := by
    rintro z (rfl | rfl | rfl)
    · exact (hx_adj i (i - 1)).mpr (Or.inr (sub_add_cancel i 1).symm)
    · exact (hx_adj i (i + 1)).mpr (Or.inl rfl)
    · exact hy_adj i
  have hcard : ({x (i - 1), x (i + 1), y i} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_pair (hy_disj i (i + 1)).symm]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hx_inj.ne (h2 i), (hy_disj i (i - 1)).symm⟩
  exact (Set.eq_of_subset_of_ncard_le hsub (hcard ▸ hdeg (x i)) (Set.toFinite _)).symm

private lemma eq_y_of_adj_x_of_notMem_range [Finite V] {ι : Type*} [AddCommGroup ι] [One ι]
    {G : SimpleGraph V} {x y : ι → V} (h2 : ∀ i : ι, i - 1 ≠ i + 1)
    (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ 3) (hx_inj : Function.Injective x)
    (hx_adj : ∀ i j : ι, G.Adj (x i) (x j) ↔ j = i + 1 ∨ i = j + 1)
    (hy_disj : ∀ i j : ι, y i ≠ x j) (hy_adj : ∀ i : ι, G.Adj (x i) (y i))
    {i : ι} {w : V} (hadj : G.Adj (x i) w) (hw : w ∉ Set.range x) : w = y i := by
  have hmem : w ∈ G.neighborSet (x i) := hadj
  rw [neighborSet_cycle_eq h2 hdeg hx_inj hx_adj hy_disj hy_adj i] at hmem
  exact hmem.elim (fun h ↦ (hw ⟨i - 1, h.symm⟩).elim) fun h ↦
    h.elim (fun h' ↦ (hw ⟨i + 1, h'.symm⟩).elim) id

/-- Extracts from a distance-2 `8`-coloring of `(G - range x) + y_{i₀} y_{i₁}` a partial distance-2
`8`-coloring of `G` outside `Set.range x` together with the extra chord-separation constraints. -/
theorem exists_partialDist2Coloring_of_induce_sup_edge [Finite V] {ι : Type*}
    [AddCommGroup ι] [One ι] {G : SimpleGraph V} {x y : ι → V}
    (h2 : ∀ i : ι, i - 1 ≠ i + 1) (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ 3)
    (hx_inj : Function.Injective x)
    (hx_adj : ∀ i j : ι, G.Adj (x i) (x j) ↔ j = i + 1 ∨ i = j + 1)
    (hy_disj : ∀ i j : ι, y i ≠ x j) (hy_adj : ∀ i : ι, G.Adj (x i) (y i))
    {i₀ i₁ : ι} (hy₀ : y i₀ ∉ Set.range x) (hy₁ : y i₁ ∉ Set.range x)
    (hne_y : y i₀ ≠ y i₁) (hnadj_y : ¬ G.Adj (y i₀) (y i₁))
    (hcol : ((G.induce {v : V | v ∉ Set.range x} ⊔
      SimpleGraph.fromEdgeSet {s(⟨y i₀, hy₀⟩, ⟨y i₁, hy₁⟩)}).graphPower 2).Colorable 8) :
    ∃ c₀ : V → Fin 8,
      IsPartialDist2Coloring G {v : V | v ∉ Set.range x} c₀ ∧ c₀ (y i₀) ≠ c₀ (y i₁) ∧
        (∀ z : V, z ∉ Set.range x → G.Adj (y i₀) z → c₀ z ≠ c₀ (y i₁)) ∧
        (∀ z : V, z ∉ Set.range x → G.Adj (y i₁) z → c₀ z ≠ c₀ (y i₀)) := by
  classical
  obtain ⟨C⟩ := hcol
  let H : SimpleGraph ({v : V | v ∉ Set.range x} : Set V) :=
    G.induce {v : V | v ∉ Set.range x} ⊔ SimpleGraph.fromEdgeSet {s(⟨y i₀, hy₀⟩, ⟨y i₁, hy₁⟩)}
  let c₀ : V → Fin 8 := fun v ↦ if hv : v ∉ Set.range x then C ⟨v, hv⟩ else 0
  have hc₀_eval : ∀ (v : V) (hv : v ∉ Set.range x), c₀ v = C ⟨v, hv⟩ := fun v hv ↦ by
    dsimp only [c₀]; split_ifs; rfl
  have hH_chord : H.Adj ⟨y i₀, hy₀⟩ ⟨y i₁, hy₁⟩ :=
    Or.inr ⟨rfl, fun heq ↦ hne_y (congrArg Subtype.val heq)⟩
  have hside : ∀ {a b : ({v : V | v ∉ Set.range x} : Set V)}, H.Adj a b → ¬ G.Adj a.1 b.1 →
      ∀ z (hz : z ∉ Set.range x), G.Adj a.1 z → c₀ z ≠ c₀ b.1 := fun {a b} hch hna z hz hadj_z ↦ by
    rw [hc₀_eval z hz, hc₀_eval b.1 b.2]
    refine C.valid (graphPower_two_adj_of_adj_adj (G := H) (w := a) (fun heq ↦ ?_)
      (Or.inl hadj_z.symm) hch)
    have hzb : z = b.1 := congrArg Subtype.val heq; rw [hzb] at hadj_z; exact hna hadj_z
  refine ⟨c₀, ?_, ?_, hside hH_chord hnadj_y, hside hH_chord.symm fun h ↦ hnadj_y h.symm⟩
  · intro u hu v hv hadj
    rw [hc₀_eval u hu, hc₀_eval v hv]
    obtain ⟨hne, hG_adj | ⟨w, huw, hwv⟩⟩ := adj_or_exists_adj_adj_of_graphPower_two_adj hadj
    · exact C.valid (graphPower_two_adj_of_adj (G := H) (Or.inl hG_adj))
    · have hw : w ∉ Set.range x := by
        rintro ⟨i, rfl⟩
        have hu_y := eq_y_of_adj_x_of_notMem_range h2 hdeg hx_inj hx_adj hy_disj hy_adj huw.symm hu
        have hv_y := eq_y_of_adj_x_of_notMem_range h2 hdeg hx_inj hx_adj hy_disj hy_adj hwv hv
        exact hne (hu_y.trans hv_y.symm)
      exact C.valid (graphPower_two_adj_of_adj_adj (G := H) (w := ⟨w, hw⟩)
        (fun heq ↦ hne (congrArg Subtype.val heq)) (Or.inl huw) (Or.inl hwv))
  · rw [hc₀_eval (y i₀) hy₀, hc₀_eval (y i₁) hy₁]
    exact C.valid (graphPower_two_adj_of_adj (G := H) hH_chord)

/-- Shared initial recoloring step in both the 4-cycle and 5-cycle cases: colors `x 0` with
`c₀ (y k)` after uncoloring `y 1` (and `y 2` in the 5-cycle case), then greedily recolors `y 1`. -/
theorem exists_step12_cycle [Finite V] {ι : Type*} [AddCommGroup ι] [One ι]
    {G : SimpleGraph V} {x y : ι → V} {U₀ : Set V} {k : ι} {c₀ : V → Fin 8}
    (h2 : ∀ i : ι, i - 1 ≠ i + 1) (h01 : (1 : ι) ≠ 0) (h02 : (1 + 1 : ι) ≠ 0)
    (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ 3) (hx_inj : Function.Injective x)
    (hx_adj : ∀ i j : ι, G.Adj (x i) (x j) ↔ j = i + 1 ∨ i = j + 1)
    (hy_disj : ∀ i j : ι, y i ≠ x j) (hy_adj : ∀ i : ι, G.Adj (x i) (y i))
    (hU₀_sub : ∀ w ∈ U₀, w ∉ Set.range x ∧ w ≠ y 1)
    (hc₀_U₀ : IsPartialDist2Coloring G U₀ c₀) (h0k : c₀ (y 0) ≠ c₀ (y k))
    (hk_prev : c₀ (y k) ≠ c₀ (y (0 - 1)))
    (hz0 : ∀ z : V, z ∉ Set.range x → G.Adj (y 0) z → c₀ z ≠ c₀ (y k)) :
    ∃ c₂ : V → Fin 8, IsPartialDist2Coloring G (insert (y 1) (insert (x 0) U₀)) c₂ ∧
      (∀ w ∈ U₀, c₂ w = c₀ w) ∧ c₂ (x 0) = c₀ (y k) := by
  classical
  have hN := neighborSet_cycle_eq h2 hdeg hx_inj hx_adj hy_disj hy_adj
  have hx0_not : x 0 ∉ U₀ := fun hv ↦ (hU₀_sub _ hv).1 ⟨0, rfl⟩
  let U₁ : Set V := insert (x 0) U₀
  let c₁ : V → Fin 8 := Function.update c₀ (x 0) (c₀ (y k))
  have hc₁ : IsPartialDist2Coloring G U₁ c₁ := by
    refine hc₀_U₀.insert_of_forall_ne hx0_not fun w hw hadj ↦ ?_
    obtain ⟨hw_rng, hw_y1⟩ := hU₀_sub w hw
    obtain ⟨_, h1 | ⟨z, hxz, hzw⟩⟩ := adj_or_exists_adj_adj_of_graphPower_two_adj hadj
    · obtain rfl := eq_y_of_adj_x_of_notMem_range h2 hdeg hx_inj hx_adj hy_disj hy_adj h1 hw_rng
      exact h0k.symm
    · have hz_mem : z ∈ G.neighborSet (x 0) := hxz; rw [hN 0] at hz_mem
      rcases hz_mem with rfl | rfl | rfl
      · obtain rfl := eq_y_of_adj_x_of_notMem_range h2 hdeg hx_inj hx_adj hy_disj hy_adj hzw hw_rng
        exact hk_prev
      · obtain rfl := eq_y_of_adj_x_of_notMem_range h2 hdeg hx_inj hx_adj hy_disj hy_adj hzw hw_rng
        rw [zero_add] at hw_y1; exact (hw_y1 rfl).elim
      · exact (hz0 w hw_rng hzw).symm
  have hy1_not_U₁ : y 1 ∉ U₁ := fun h ↦ h.elim (hy_disj 1 0) fun h' ↦ (hU₀_sub _ h').2 rfl
  have h12_ne : (1 : ι) ≠ 1 + 1 := fun h ↦ h01 <| by
    have hs := congrArg (· - 1) h.symm; rwa [add_sub_cancel_right, sub_self] at hs
  have hy1_le7 : ((G.graphPower 2).neighborSet (y 1) ∩ U₁).ncard ≤ 7 :=
    ncard_inter_le_seven_of_two_notMem hdeg (graphPower_two_adj_of_adj (hy_adj 1).symm)
      (graphPower_two_adj_of_adj_adj (hy_disj 1 (1 + 1)) (hy_adj 1).symm
        ((hx_adj 1 (1 + 1)).mpr (Or.inl rfl))) (hx_inj.ne h12_ne)
      (fun h ↦ h.elim (hx_inj.ne h01) fun h' ↦ (hU₀_sub _ h').1 ⟨1, rfl⟩)
      (fun h ↦ h.elim (hx_inj.ne h02) fun h' ↦ (hU₀_sub _ h').1 ⟨1 + 1, rfl⟩)
  obtain ⟨c₂, hc₂, hc₂_eq⟩ :=
    hc₁.exists_insert_of_ncard_lt hy1_not_U₁ (Nat.lt_succ_of_le hy1_le7)
  refine ⟨c₂, hc₂, fun w hw ↦ (hc₂_eq w (Set.mem_insert_of_mem _ hw)).trans
    (Function.update_of_ne (fun (h : w = x 0) ↦ hx0_not (h ▸ hw)) _ _), ?_⟩
  rw [hc₂_eq (x 0) (Set.mem_insert _ _)]; simp [c₁]

/-- Builds a simple 4-edge path `a - u₁ - u₂ - u₃ - b` with all internal vertices in `X`. -/
theorem exists_four_edge_path {G : SimpleGraph V} {X : Set V} {a u₁ u₂ u₃ b : V}
    (ha : a ∉ X) (hb : b ∉ X) (hab : a ≠ b) (hu₁ : u₁ ∈ X) (hu₂ : u₂ ∈ X) (hu₃ : u₃ ∈ X)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (h01 : G.Adj a u₁) (h12_adj : G.Adj u₁ u₂) (h23_adj : G.Adj u₂ u₃) (h3b : G.Adj u₃ b) :
    ∃ P : G.Walk a b, P.IsPath ∧ ∀ z ∈ P.support, z ≠ a → z ≠ b → z ∈ X := by
  let P : G.Walk a b := Walk.cons h01 (Walk.cons h12_adj (Walk.cons h23_adj (Walk.cons h3b .nil)))
  refine ⟨P, ?_, fun z hz hza hzb ↦ ?_⟩
  · rw [Walk.isPath_def]
    simp only [P, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    exact ⟨⟨fun h ↦ ha (h ▸ hu₁), fun h ↦ ha (h ▸ hu₂), fun h ↦ ha (h ▸ hu₃), hab⟩,
      ⟨h12, h13, fun h ↦ hb (h ▸ hu₁)⟩, ⟨h23, fun h ↦ hb (h ▸ hu₂)⟩, ⟨fun h ↦ hb (h ▸ hu₃), id⟩⟩
  · simp only [P, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hz
    exact hz.elim (fun h ↦ (hza h).elim) fun h ↦ h.elim (· ▸ hu₁) fun h ↦
      h.elim (· ▸ hu₂) fun h ↦ h.elim (· ▸ hu₃) fun h ↦ (hzb h).elim

private lemma chord_endpoints_of_not_adj {G : SimpleGraph V} {X : Set V} {a b : V}
    {ha : a ∉ X} {hb : b ∉ X} {u v : ({v : V | v ∉ X} : Set V)}
    (h : (G.induce {v : V | v ∉ X} ⊔ SimpleGraph.fromEdgeSet {s(⟨a, ha⟩, ⟨b, hb⟩)}).Adj u v)
    (hnadj : ¬ G.Adj u.1 v.1) : (u.1 = a ∧ v.1 = b) ∨ (u.1 = b ∧ v.1 = a) := by
  rcases h with h1 | ⟨hs, _⟩
  · exact (hnadj h1).elim
  · rcases Sym2.eq_iff.mp hs with ⟨hua, hvb⟩ | ⟨hub, hva⟩
    · exact Or.inl ⟨congrArg Subtype.val hua, congrArg Subtype.val hvb⟩
    · exact Or.inr ⟨congrArg Subtype.val hub, congrArg Subtype.val hva⟩

/-- Deleting `X` from a topologically planar graph `G` and adding one chord `s(a, b)` preserves
topological planarity whenever `a` and `b` are connected in `G` by a simple path whose internal
vertices all lie in `X`. -/
theorem isTopologicallyPlanar_induce_sup_edge {G : SimpleGraph V} {X : Set V} {a b : V}
    (ha : a ∉ X) (hb : b ∉ X) (hplan : G.IsTopologicallyPlanar)
    (hP : a ≠ b → ∃ P : G.Walk a b, P.IsPath ∧ ∀ z ∈ P.support, z ≠ a → z ≠ b → z ∈ X) :
    (G.induce {v : V | v ∉ X} ⊔
      SimpleGraph.fromEdgeSet {s(⟨a, ha⟩, ⟨b, hb⟩)}).IsTopologicallyPlanar := by
  by_cases htriv : a = b ∨ G.Adj a b
  · have hH_eq : G.induce {v : V | v ∉ X} ⊔ SimpleGraph.fromEdgeSet {s(⟨a, ha⟩, ⟨b, hb⟩)} =
        G.induce {v : V | v ∉ X} := by
      ext u v
      simp only [sup_adj, induce_adj, fromEdgeSet_adj, Set.mem_singleton_iff, or_iff_left_iff_imp]
      rintro ⟨hs, hne⟩
      rcases htriv with hab_eq | hab_adj
      · have hab' : (⟨a, ha⟩ : {v : V | v ∉ X}) = ⟨b, hb⟩ := Subtype.ext hab_eq
        rw [hab', Sym2.eq_iff] at hs
        rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact (hne rfl).elim
      · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hab_adj
        · exact hab_adj.symm
    rw [hH_eq]; exact hplan.induce _
  · classical
    push Not at htriv; rcases htriv with ⟨hab_eq, hab_adj⟩
    let W := ({v : V | v ∉ X} : Set V)
    let H : SimpleGraph W :=
      G.induce {v : V | v ∉ X} ⊔ SimpleGraph.fromEdgeSet {s(⟨a, ha⟩, ⟨b, hb⟩)}
    obtain ⟨P, hP_path, hP_int⟩ := hP hab_eq
    obtain ⟨ν, γ, hD⟩ := isTopologicallyPlanar_iff.mp hplan
    have hP_end {z : V} (hzX : z ∉ X) (hzP : z ∈ P.support) : z = a ∨ z = b := by
      by_contra hnot; push Not at hnot; exact hzX (hP_int z hzP hnot.1 hnot.2)
    have hP_no_compl_edge : ∀ u v : W, s(u.1, v.1) ∉ P.edges := fun u v hmem ↦ by
      have hadj_uv : G.Adj u.1 v.1 := P.edges_subset_edgeSet hmem
      rcases hP_end u.2 (P.fst_mem_support_of_mem_edges hmem) with heq1 | heq1 <;>
        rcases hP_end v.2 (P.snd_mem_support_of_mem_edges hmem) with heq2 | heq2
      · exact hadj_uv.ne (heq1.trans heq2.symm)
      · exact hab_adj (heq1 ▸ heq2 ▸ hadj_uv)
      · exact hab_adj (heq1 ▸ heq2 ▸ hadj_uv).symm
      · exact hadj_uv.ne (heq1.trans heq2.symm)
    let Q : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk u.1 v.1 := fun u v h ↦
      if hadj : G.Adj u.1 v.1 then Walk.cons hadj .nil
      else if hu : u.1 = a then
        P.copy hu.symm ((chord_endpoints_of_not_adj h hadj).elim And.right
          fun hba ↦ (hab_eq (hu.symm.trans hba.1)).elim).symm
      else
        have hba := (chord_endpoints_of_not_adj h hadj).resolve_left fun h1 ↦ hu h1.1
        P.reverse.copy hba.1.symm hba.2.symm
    have hQ : ∀ ⦃u v : W⦄ (h : H.Adj u v), (Q h).IsPath ∧
        (∀ z ∈ (Q h).support, z ≠ u.1 → z ≠ v.1 → ¬ G.Adj u.1 v.1 ∧ z ∈ X) ∧
        ∀ e ∈ (Q h).edges, (G.Adj u.1 v.1 ∧ e = s(u.1, v.1)) ∨ (¬ G.Adj u.1 v.1 ∧ e ∈ P.edges) := by
      intro u v h; dsimp only [Q]; split_ifs with hadj hu
      · refine ⟨(Walk.isPath_def _).mpr (by simp [hadj.ne]), fun z hz hzu hzv ↦ ?_,
          fun e he ↦ Or.inl ⟨hadj, by simpa using he⟩⟩
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz
        exact hz.elim (fun e ↦ (hzu e).elim) (fun e ↦ (hzv e).elim)
      · have hv := (chord_endpoints_of_not_adj h hadj).elim And.right
          fun hba ↦ (hab_eq (hu.symm.trans hba.1)).elim
        refine ⟨(Walk.isPath_copy _ _ _).mpr hP_path, fun z hz hzu hzv ↦ ?_, fun e he ↦ ?_⟩
        · rw [Walk.support_copy] at hz; exact ⟨hadj, hP_int z hz (hu ▸ hzu) (hv ▸ hzv)⟩
        · rw [Walk.edges_copy] at he; exact Or.inr ⟨hadj, he⟩
      · have hba := (chord_endpoints_of_not_adj h hadj).resolve_left fun h1 ↦ hu h1.1
        refine ⟨(Walk.isPath_copy _ _ _).mpr hP_path.reverse, fun z hz hzu hzv ↦ ?_, fun e he ↦ ?_⟩
        · rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at hz
          exact ⟨hadj, hP_int z hz (hba.2 ▸ hzv) (hba.1 ▸ hzu)⟩
        · rw [Walk.edges_copy, Walk.edges_reverse, List.mem_reverse] at he; exact Or.inr ⟨hadj, he⟩
    refine IsPlanarDrawing.of_unsymmetrized (G := H) (ν := ν ∘ Subtype.val)
      (hD.injective_vertex.comp Subtype.val_injective) (fun _ _ h ↦ walkPath γ (Q h))
      (fun _ _ h ↦ hD.injective_walkPath (hQ h).1 (Subtype.coe_ne_coe.mpr h.ne)) ?_ ?_
    · intro u v h w
      rw [hD.mem_walkPath_image_Ioo_iff (hQ h).1 (Subtype.coe_ne_coe.mpr h.ne)]
      rintro (⟨z, hz, hzu, hzv, heq⟩ | ⟨x₁, x₂, hx, _, hioo⟩)
      · obtain rfl := hD.injective_vertex heq; exact w.2 ((hQ h).2.1 w.1 hz hzu hzv).2
      · exact hD.vertex_notMem_image_Ioo hx w.1 hioo
    · intro u₁ v₁ u₂ v₂ h₁ h₂ hne
      refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
      rw [hD.mem_walkPath_image_Ioo_iff (hQ h₁).1 (Subtype.coe_ne_coe.mpr h₁.ne)] at hz₁
      rw [hD.mem_walkPath_image_Ioo_iff (hQ h₂).1 (Subtype.coe_ne_coe.mpr h₂.ne)] at hz₂
      have hnot_both : ¬ (¬ G.Adj u₁.1 v₁.1 ∧ ¬ G.Adj u₂.1 v₂.1) := fun ⟨hn₁, hn₂⟩ ↦
        hne ((h₁.resolve_left hn₁).1.trans (h₂.resolve_left hn₂).1.symm)
      rcases hz₁ with ⟨z₁, hz₁_s, hz₁u, hz₁v, rfl⟩ | ⟨p₁, q₁, hpq₁, he₁, hioo₁⟩
      · rcases hz₂ with ⟨z₂, hz₂_s, hz₂u, hz₂v, _⟩ | ⟨p₂, q₂, hpq₂, _, hioo₂⟩
        · exact hnot_both ⟨((hQ h₁).2.1 z₁ hz₁_s hz₁u hz₁v).1, ((hQ h₂).2.1 z₂ hz₂_s hz₂u hz₂v).1⟩
        · exact hD.vertex_notMem_image_Ioo hpq₂ z₁ hioo₂
      · rcases hz₂ with ⟨z₂, _, _, _, rfl⟩ | ⟨p₂, q₂, hpq₂, he₂, hioo₂⟩
        · exact hD.vertex_notMem_image_Ioo hpq₁ z₂ hioo₁
        · refine Set.disjoint_left.mp (hD.disjoint_image_Ioo hpq₁ hpq₂ fun heq_e ↦ ?_) hioo₁ hioo₂
          rcases (hQ h₁).2.2 _ he₁ with ⟨_, hs₁⟩ | ⟨hn₁, hp₁⟩ <;>
            rcases (hQ h₂).2.2 _ he₂ with ⟨_, hs₂⟩ | ⟨hn₂, hp₂⟩
          · rcases Sym2.eq_iff.mp (hs₁.symm.trans (heq_e.trans hs₂)) with ⟨hA, hB⟩ | ⟨hA, hB⟩
            · exact hne (by rw [Subtype.ext hA, Subtype.ext hB])
            · exact hne (by rw [Subtype.ext hA, Subtype.ext hB, Sym2.eq_swap])
          · exact hP_no_compl_edge u₁ v₁ (hs₁ ▸ heq_e ▸ hp₂)
          · exact hP_no_compl_edge u₂ v₂ (hs₂ ▸ heq_e.symm ▸ hp₁)
          · exact hnot_both ⟨hn₁, hn₂⟩

/-- Deleting `X` from a finite subcubic graph `G` and adding one chord `s(a, b)` preserves maximum
degree at most `3` whenever `a` and `b` each had an adjacent neighbor inside `X`. -/
theorem ncard_neighborSet_induce_sup_edge_le_three [Finite V] {G : SimpleGraph V}
    {X : Set V} {a b xa xb : V} (ha : a ∉ X) (hb : b ∉ X) (hxa : xa ∈ X) (hxb : xb ∈ X)
    (hada : G.Adj xa a) (hadb : G.Adj xb b) (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ 3)
    (u : ({v : V | v ∉ X} : Set V)) :
    (((G.induce {v : V | v ∉ X} ⊔
      SimpleGraph.fromEdgeSet {s(⟨a, ha⟩, ⟨b, hb⟩)}).neighborSet u)).ncard ≤ 3 := by
  let W := ({v : V | v ∉ X} : Set V)
  let H : SimpleGraph W := G.induce {v : V | v ∉ X} ⊔ SimpleGraph.fromEdgeSet {s(⟨a, ha⟩, ⟨b, hb⟩)}
  rw [← Set.ncard_image_of_injective (H.neighborSet u) Subtype.val_injective]
  have hend {p q xp : V} (hp : p ∉ X) (hq : q ∉ X) (hxp : xp ∈ X) (hadp : G.Adj xp p)
      (hsym : s((⟨a, ha⟩ : W), ⟨b, hb⟩) = s(⟨p, hp⟩, ⟨q, hq⟩)) (hup : u.1 = p) :
      (Subtype.val '' H.neighborSet u).ncard ≤ 3 := by
    have hsub : Subtype.val '' H.neighborSet u ⊆ (G.neighborSet p \ {xp}) ∪ {q} := by
      rintro z ⟨v, hv, rfl⟩; rcases hv with hG | ⟨hs, hne⟩
      · exact Set.mem_union_left _ ⟨hup ▸ hG, fun hvxp ↦ v.2 (hvxp ▸ hxp)⟩
      · rcases Sym2.eq_iff.mp (hs.trans hsym) with ⟨_, hvq⟩ | ⟨_, hvp⟩
        · exact Set.mem_union_right _ (congrArg Subtype.val hvq)
        · exact (hne (Subtype.ext (hup.trans (congrArg Subtype.val hvp).symm))).elim
    exact (Set.ncard_le_ncard hsub).trans ((Set.ncard_union_le _ _).trans
      (add_le_add (ncard_neighborSet_sdiff_singleton_le_two hdeg hadp.symm)
        (Set.ncard_singleton q).le))
  by_cases hua : u.1 = a
  · exact hend ha hb hxa hada rfl hua
  · by_cases hub : u.1 = b
    · exact hend hb ha hxb hadb Sym2.eq_swap hub
    · refine (Set.ncard_le_ncard ?_).trans (hdeg u.1)
      rintro z ⟨v, hG | ⟨hs, _⟩, rfl⟩
      · exact hG
      · exact (Sym2.eq_iff.mp hs).elim (fun h ↦ (hua (congrArg Subtype.val h.1)).elim)
          (fun h ↦ (hub (congrArg Subtype.val h.1)).elim)

end PartialColoringAndChordRouting

end Papers.arxiv_2511_09391

end
