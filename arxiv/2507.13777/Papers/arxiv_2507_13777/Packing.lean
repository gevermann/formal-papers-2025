module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Ghalavand, Sandi Klavžar, Xueliang Li,
   "Intertwining local (adjacency) metric dimension with the clique number of a graph",
   arXiv:2507.13777 (v1), https://arxiv.org/abs/2507.13777v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2507_13777.Defs

/-!
# Greedy `(2ω - 1)`-Stage Induced-Subgraph Packing (`arXiv:2507.13777`)

This module formalizes the induced `P_3` characterization and the `(2 * ω(G) - 1)`-stage maximum
vertex-disjoint induced subgraph decomposition `K_1(G), ..., K_{2ω(G)-1}(G)` from Section 2
(lines 215–229) of Ali Ghalavand, Sandi Klavžar, and Xueliang Li,
*"Intertwining local (adjacency) metric dimension with the clique number of a graph"*
(`arXiv:2507.13777v1`).

## Main declarations

* `Papers.arxiv_2507_13777.nonempty_pathGraph_three_iso_induce_iff`.
* `Papers.arxiv_2507_13777.IsStageBlock`, `Papers.arxiv_2507_13777.IsStagePacking`,
  `Papers.arxiv_2507_13777.remVerts`, `Papers.arxiv_2507_13777.stageBlocks`,
  `Papers.arxiv_2507_13777.stageVerts`, `Papers.arxiv_2507_13777.starBlockEmb`,
  `Papers.arxiv_2507_13777.starVertex`.
* `Papers.arxiv_2507_13777.biUnion_stageVerts_eq_univ`,
  `Papers.arxiv_2507_13777.not_adj_of_mem_remVerts_last`.

## Source correspondence

* `metric-dimension-GKL__18_7_2025_.tex` (`arXiv:2507.13777v1`),
  Section 2, lines 215–229: `stageBlocks`, `remVerts`, `stageVerts`, `starBlockEmb`, `starVertex`,
  `biUnion_stageVerts_eq_univ`, `not_adj_of_mem_remVerts_last`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_13777

open SimpleGraph

/-! ### Induced `P_3` characterization -/

/-- For pairwise distinct vertices `u, y₁, y₂` with `G.Adj y₁ y₂`, the induced subgraph on
`{u, y₁, y₂}` is isomorphic to `pathGraph 3` if and only if `u` is adjacent to `y₁` and `y₂`
asymmetrically (`G.Adj u y₁ ↔ ¬ G.Adj u y₂`). -/
theorem nonempty_pathGraph_three_iso_induce_iff {V : Type*} {G : SimpleGraph V}
    {u y₁ y₂ : V} (huy₁ : u ≠ y₁) (huy₂ : u ≠ y₂) (hy₁₂ : y₁ ≠ y₂) (hadj : G.Adj y₁ y₂) :
    Nonempty (pathGraph 3 ≃g G.induce ({u, y₁, y₂} : Set V)) ↔
      (G.Adj u y₁ ↔ ¬ G.Adj u y₂) := by
  classical
  let S : Set V := {u, y₁, y₂}
  have huS : u ∈ S := by simp [S]
  have hy₁S : y₁ ∈ S := by simp [S]
  have hy₂S : y₂ ∈ S := by simp [S]
  constructor
  · rintro ⟨f⟩
    by_cases h1 : G.Adj u y₁ <;> by_cases h2 : G.Adj u y₂
    · exfalso
      have hn02 : ¬ (pathGraph 3).Adj 0 2 := by simp [pathGraph_adj]
      have hne02 : f 0 ≠ f 2 := f.injective.ne (by decide)
      have hadj02 : (G.induce S).Adj (f 0) (f 2) := by
        change G.Adj (f 0).1 (f 2).1
        have hm0 : (f 0).1 ∈ S := (f 0).2
        have hm2 : (f 2).1 ∈ S := (f 2).2
        simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hm0 hm2
        rcases hm0 with h0 | h0 | h0 <;> rcases hm2 with h2' | h2' | h2' <;> rw [h0, h2']
        · exact (hne02 (Subtype.ext (h0.trans h2'.symm))).elim
        · exact h1
        · exact h2
        · exact h1.symm
        · exact (hne02 (Subtype.ext (h0.trans h2'.symm))).elim
        · exact hadj
        · exact h2.symm
        · exact hadj.symm
        · exact (hne02 (Subtype.ext (h0.trans h2'.symm))).elim
      exact hn02 (f.map_adj_iff.mp hadj02)
    · exact iff_of_true h1 h2
    · exact iff_of_false h1 (not_not.mpr h2)
    · exfalso
      obtain ⟨iu, hiu⟩ : ∃ iu : Fin 3, f iu = ⟨u, huS⟩ := ⟨f.symm ⟨u, huS⟩, f.apply_symm_apply _⟩
      have hnbr : ∃ j : Fin 3, (pathGraph 3).Adj iu j := by
        fin_cases iu
        · exact ⟨1, by simp [pathGraph_adj]⟩
        · exact ⟨0, by simp [pathGraph_adj]⟩
        · exact ⟨1, by simp [pathGraph_adj]⟩
      obtain ⟨j, hij⟩ := hnbr
      have hadj_u : (G.induce S).Adj (f iu) (f j) := f.map_adj_iff.mpr hij
      rw [hiu] at hadj_u
      change G.Adj u (f j).1 at hadj_u
      have hmj : (f j).1 ∈ S := (f j).2
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hmj
      rcases hmj with hj | hj | hj <;> rw [hj] at hadj_u
      · exact G.loopless.irrefl u hadj_u
      · exact h1 hadj_u
      · exact h2 hadj_u
  · intro hiff
    have build_iso : ∀ (a b c : V) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S),
        a ≠ b → a ≠ c → b ≠ c → G.Adj a b → G.Adj b c → ¬ G.Adj a c →
        Nonempty (pathGraph 3 ≃g G.induce S) := by
      intro a b c ha hb hc hab hac hbc hab_adj hbc_adj hac_not
      let toF : Fin 3 → S
        | 0 => ⟨a, ha⟩
        | 1 => ⟨b, hb⟩
        | 2 => ⟨c, hc⟩
      have hsurj : Function.Surjective toF := by
        rintro ⟨x, hx⟩
        have hx' : x = a ∨ x = b ∨ x = c := by
          have haS : a ∈ ({u, y₁, y₂} : Set V) := ha
          have hbS : b ∈ ({u, y₁, y₂} : Set V) := hb
          have hcS : c ∈ ({u, y₁, y₂} : Set V) := hc
          have hsub : ({a, b, c} : Finset V) ⊆ {u, y₁, y₂} := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at haS hbS hcS
            rcases hz with rfl | rfl | rfl <;> assumption
          have hcard1 : ({a, b, c} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
              Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
          have hcard2 : ({u, y₁, y₂} : Finset V).card ≤ 3 := by
            refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
            exact (Finset.card_insert_le _ _).trans (by simp)
          have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
          have hmem : x ∈ ({u, y₁, y₂} : Finset V) := by
            have hxS : x ∈ ({u, y₁, y₂} : Set V) := hx
            simpa using hxS
          rw [← heq] at hmem
          simpa using hmem
        rcases hx' with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      have hinj : Function.Injective toF := by
        intro i j hij
        fin_cases i <;> fin_cases j <;>
          simp [toF, hab, hac, hbc, hab.symm, hac.symm, hbc.symm] at hij ⊢
      refine ⟨{
        toEquiv := Equiv.ofBijective toF ⟨hinj, hsurj⟩
        map_rel_iff' := by
          intro i j
          change (G.induce S).Adj (toF i) (toF j) ↔ (pathGraph 3).Adj i j
          fin_cases i <;> fin_cases j <;>
            simp [toF, pathGraph_adj, hab_adj, hab_adj.symm, hbc_adj, hbc_adj.symm, hac_not,
              show ¬ G.Adj c a from fun h ↦ hac_not h.symm]
      }⟩
    by_cases h1 : G.Adj u y₁
    · exact build_iso u y₁ y₂ huS hy₁S hy₂S huy₁ huy₂ hy₁₂ h1 hadj (hiff.mp h1)
    · have h2 : G.Adj u y₂ := by tauto
      exact build_iso u y₂ y₁ huS hy₂S hy₁S huy₂ huy₁ hy₁₂.symm h2 hadj.symm h1

/-! ### Stage blocks and packings -/

section StageBlockDefs

variable {V : Type*}

/-- A finite vertex subset `X` of `G` is a stage-`s` block (`IsStageBlock G s X`) if:
* for `s < G.cliqueNum`, `X` is the vertex image of an induced embedding
  `completeSubStar (G.cliqueNum + 1) s ↪g G` (isomorphic to `K_{ω(G)+1}^{-s}`);
* for `G.cliqueNum ≤ s`, `X` is a clique in `G` of cardinality `2 * G.cliqueNum - s`
  (isomorphic to `K_{2ω(G) - s}`). -/
def IsStageBlock (G : SimpleGraph V) (s : ℕ) (X : Finset V) : Prop :=
  if s < G.cliqueNum then
    ∃ f : completeSubStar (G.cliqueNum + 1) s ↪g G,
      Finset.univ.map f.toEmbedding = X
  else
    X.card = 2 * G.cliqueNum - s ∧ G.IsClique (X : Set V)

/-- Definitional expansion of `IsStageBlock`. -/
theorem isStageBlock_def (G : SimpleGraph V) (s : ℕ) (X : Finset V) :
    IsStageBlock G s X ↔
      if s < G.cliqueNum then
        ∃ f : completeSubStar (G.cliqueNum + 1) s ↪g G,
          Finset.univ.map f.toEmbedding = X
      else
        X.card = 2 * G.cliqueNum - s ∧ G.IsClique (X : Set V) := by
  rfl

theorem isStageBlock_of_lt {G : SimpleGraph V} {s : ℕ} {X : Finset V} (hs : s < G.cliqueNum) :
    IsStageBlock G s X ↔
      ∃ f : completeSubStar (G.cliqueNum + 1) s ↪g G,
        Finset.univ.map f.toEmbedding = X := by
  simp [IsStageBlock, hs]

theorem isStageBlock_of_ge {G : SimpleGraph V} {s : ℕ} {X : Finset V} (hs : G.cliqueNum ≤ s) :
    IsStageBlock G s X ↔ X.card = 2 * G.cliqueNum - s ∧ G.IsClique (X : Set V) := by
  have hnot : ¬ s < G.cliqueNum := not_lt.mpr hs
  simp [IsStageBlock, hnot]

/-- Equivalence between `IsStageBlock G s X` (`s < G.cliqueNum`) and existence of a graph
isomorphism `completeSubStar (G.cliqueNum + 1) s ≃g G.induce (X : Set V)`. -/
theorem isStageBlock_iff_iso_completeSubStar {G : SimpleGraph V} {s : ℕ} {X : Finset V}
    (hs : s < G.cliqueNum) :
    IsStageBlock G s X ↔
      Nonempty (completeSubStar (G.cliqueNum + 1) s ≃g G.induce (X : Set V)) := by
  rw [isStageBlock_of_lt hs]
  constructor
  · rintro ⟨f, rfl⟩
    let toF : Fin (G.cliqueNum + 1) → (Finset.univ.map f.toEmbedding : Set V) :=
      fun i ↦ ⟨f i, Finset.mem_coe.mpr (Finset.mem_map_of_mem f.toEmbedding (Finset.mem_univ i))⟩
    have hinj : Function.Injective toF := fun _ _ h ↦ f.injective (congrArg Subtype.val h)
    have hsurj : Function.Surjective toF := by
      rintro ⟨v, hv⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
      exact ⟨i, rfl⟩
    exact ⟨{ toEquiv := Equiv.ofBijective toF ⟨hinj, hsurj⟩, map_rel_iff' := f.map_rel_iff }⟩
  · rintro ⟨iso⟩
    let f : completeSubStar (G.cliqueNum + 1) s ↪g G := {
      toFun := fun i ↦ (iso i).1
      inj' := fun _ _ h ↦ iso.injective (Subtype.ext h)
      map_rel_iff' := iso.map_rel_iff
    }
    refine ⟨f, ?_⟩
    ext v
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ Finset.mem_coe.mp (iso i).2,
      fun hv ↦ ⟨iso.symm ⟨v, hv⟩, congrArg Subtype.val (iso.apply_symm_apply ⟨v, hv⟩)⟩⟩

/-- Cardinality of any stage-`s` block. -/
theorem IsStageBlock.card_eq {G : SimpleGraph V} {s : ℕ} {X : Finset V}
    (hX : IsStageBlock G s X) :
    X.card = if s < G.cliqueNum then G.cliqueNum + 1 else 2 * G.cliqueNum - s := by
  by_cases hs : s < G.cliqueNum
  · obtain ⟨f, rfl⟩ := (isStageBlock_of_lt hs).mp hX
    simp [hs]
  · simp [hs, ((isStageBlock_of_ge (not_lt.mp hs)).mp hX).1]

/-- Every stage-`s` block for `s ≤ 2 * G.cliqueNum - 1` (`1 ≤ G.cliqueNum`) is nonempty. -/
theorem IsStageBlock.nonempty {G : SimpleGraph V} {s : ℕ} {X : Finset V}
    (hω : 1 ≤ G.cliqueNum) (hs : s ≤ 2 * G.cliqueNum - 1) (hX : IsStageBlock G s X) :
    X.Nonempty := by
  refine Finset.card_pos.mp ?_
  rw [hX.card_eq]
  split_ifs <;> omega

/-- A family `K` of vertex subsets inside `R` is a valid stage-`s` packing if every `X ∈ K` lies
in `R`, satisfies `IsStageBlock G s X`, and `K` is pairwise vertex-disjoint. -/
def IsStagePacking (G : SimpleGraph V) (s : ℕ) (R : Finset V) (K : Finset (Finset V)) : Prop :=
  (∀ X ∈ K, X ⊆ R ∧ IsStageBlock G s X) ∧ (K : Set (Finset V)).PairwiseDisjoint id

@[simp] theorem isStagePacking_empty (G : SimpleGraph V) (s : ℕ) (R : Finset V) :
    IsStagePacking G s R ∅ :=
  ⟨fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp⟩

/-- `G` has no `(G.cliqueNum + 1)`-cliques. -/
theorem cliqueFree_cliqueNum_add_one [Finite V] (G : SimpleGraph V) :
    G.CliqueFree (G.cliqueNum + 1) := by
  intro S hS
  have hle := hS.isClique.card_le_cliqueNum
  rw [hS.card_eq] at hle
  omega

private noncomputable def chooseMaxPacking (G : SimpleGraph V) (s : ℕ) (R : Finset V) :
    Finset (Finset V) := by
  classical
  let fam : Finset (Finset (Finset V)) := R.powerset.powerset.filter (IsStagePacking G s R)
  have hne : fam.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨by simp, isStagePacking_empty G s R⟩⟩
  exact (Finset.exists_max_image fam Finset.card hne).choose

private lemma chooseMaxPacking_spec (G : SimpleGraph V) (s : ℕ) (R : Finset V) :
    IsStagePacking G s R (chooseMaxPacking G s R) ∧
      ∀ K : Finset (Finset V), IsStagePacking G s R K →
        K.card ≤ (chooseMaxPacking G s R).card := by
  classical
  let fam : Finset (Finset (Finset V)) := R.powerset.powerset.filter (IsStagePacking G s R)
  have hne : fam.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨by simp, isStagePacking_empty G s R⟩⟩
  have hspec := (Finset.exists_max_image fam Finset.card hne).choose_spec
  have hEq : chooseMaxPacking G s R =
      (Finset.exists_max_image fam Finset.card hne).choose := rfl
  rw [← hEq] at hspec
  refine ⟨(Finset.mem_filter.mp hspec.1).2, fun K hK ↦ hspec.2 K (Finset.mem_filter.mpr ⟨?_, hK⟩)⟩
  rw [Finset.mem_powerset]
  intro X hX
  exact Finset.mem_powerset.mpr (hK.1 X hX).1

private lemma not_isStageBlock_of_subset_sdiff_chooseMaxPacking [DecidableEq V]
    {G : SimpleGraph V} {s : ℕ} {R X : Finset V}
    (hne : X.Nonempty) (hsub : X ⊆ R \ (chooseMaxPacking G s R).biUnion id) :
    ¬ IsStageBlock G s X := by
  intro hblk
  obtain ⟨hp, hmax⟩ := chooseMaxPacking_spec G s R
  let K := chooseMaxPacking G s R
  have hXR : X ⊆ R := fun x hx ↦ (Finset.mem_sdiff.mp (hsub hx)).1
  have hdisj_all : ∀ Y ∈ K, Disjoint X Y := by
    intro Y hY
    rw [Finset.disjoint_left]
    intro x hxX hxY
    exact (Finset.mem_sdiff.mp (hsub hxX)).2 (Finset.mem_biUnion.mpr ⟨Y, hY, hxY⟩)
  have hnotMem : X ∉ K := by
    intro hXK
    obtain ⟨x, hx⟩ := hne
    exact Finset.disjoint_left.mp (hdisj_all X hXK) hx hx
  have hins : IsStagePacking G s R (insert X K) := by
    refine ⟨fun Y hY ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hY with rfl | hYK
      · exact ⟨hXR, hblk⟩
      · exact hp.1 Y hYK
    · rw [Finset.coe_insert]
      exact hp.2.insert fun Y hYK _ ↦ hdisj_all Y hYK
  have hle := hmax (insert X K) hins
  rw [Finset.card_insert_of_notMem hnotMem] at hle
  dsimp only [K] at hle
  omega

end StageBlockDefs

/-! ### Greedy `(2ω - 1)`-stage decomposition on finite graphs -/

section GreedyDecomposition

variable {V : Type*} [Fintype V]

/-- Remaining vertex set `V(G_s)` at stage `s ≥ 1` (`remVerts G 1 = Finset.univ`, and
`remVerts G (s + 1) = remVerts G s \ stageVerts G s`). -/
noncomputable def remVerts (G : SimpleGraph V) : ℕ → Finset V
  | 0 => Finset.univ
  | 1 => Finset.univ
  | s + 2 => by
      classical
      let R := remVerts G (s + 1)
      exact R \ (chooseMaxPacking G (s + 1) R).biUnion id

/-- Maximum vertex-disjoint stage-`s` block family `K_s(G)` inside `G_s`. -/
noncomputable def stageBlocks (G : SimpleGraph V) (s : ℕ) : Finset (Finset V) :=
  chooseMaxPacking G s (remVerts G s)

/-- Union of vertices `V_s = \bigcup_{X ∈ K_s(G)} V(X)` extracted at stage `s`. -/
noncomputable def stageVerts (G : SimpleGraph V) (s : ℕ) : Finset V :=
  @Finset.biUnion (Finset V) V (Classical.decEq V) (stageBlocks G s) id

@[simp] theorem remVerts_one (G : SimpleGraph V) : remVerts G 1 = Finset.univ := by rfl

theorem stageVerts_def [DecidableEq V] (G : SimpleGraph V) (s : ℕ) :
    stageVerts G s = (stageBlocks G s).biUnion id := by
  simp only [stageVerts]
  congr!

theorem remVerts_add_one [DecidableEq V] (G : SimpleGraph V) {s : ℕ} (hs : 1 ≤ s) :
    remVerts G (s + 1) = remVerts G s \ stageVerts G s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs
  rw [stageVerts_def, stageBlocks, remVerts]
  congr!

theorem isStagePacking_stageBlocks (G : SimpleGraph V) (s : ℕ) :
    IsStagePacking G s (remVerts G s) (stageBlocks G s) :=
  (chooseMaxPacking_spec G s (remVerts G s)).1

theorem subset_remVerts_of_mem_stageBlocks {G : SimpleGraph V} {s : ℕ} {X : Finset V}
    (hX : X ∈ stageBlocks G s) : X ⊆ remVerts G s :=
  ((isStagePacking_stageBlocks G s).1 X hX).1

theorem isStageBlock_of_mem_stageBlocks {G : SimpleGraph V} {s : ℕ} {X : Finset V}
    (hX : X ∈ stageBlocks G s) : IsStageBlock G s X :=
  ((isStagePacking_stageBlocks G s).1 X hX).2

theorem pairwiseDisjoint_stageBlocks (G : SimpleGraph V) (s : ℕ) :
    (stageBlocks G s : Set (Finset V)).PairwiseDisjoint id :=
  (isStagePacking_stageBlocks G s).2

theorem disjoint_of_mem_stageBlocks {G : SimpleGraph V} {s : ℕ} {X Y : Finset V}
    (hX : X ∈ stageBlocks G s) (hY : Y ∈ stageBlocks G s) (hne : X ≠ Y) :
    Disjoint X Y :=
  pairwiseDisjoint_stageBlocks G s hX hY hne

theorem mem_stageVerts_iff {G : SimpleGraph V} {s : ℕ} {v : V} :
    v ∈ stageVerts G s ↔ ∃ X ∈ stageBlocks G s, v ∈ X := by
  classical
  rw [stageVerts_def, Finset.mem_biUnion]
  rfl

theorem stageVerts_subset_remVerts (G : SimpleGraph V) (s : ℕ) :
    stageVerts G s ⊆ remVerts G s := by
  intro v hv
  obtain ⟨X, hX, hvX⟩ := mem_stageVerts_iff.mp hv
  exact subset_remVerts_of_mem_stageBlocks hX hvX

/-- Monotonicity of remaining vertex sets `V(G_t) ⊆ V(G_s)` for `1 ≤ s ≤ t`. -/
theorem remVerts_anti (G : SimpleGraph V) {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) :
    remVerts G t ⊆ remVerts G s := by
  classical
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
  induction d with
  | zero => exact Finset.Subset.refl _
  | succ d ih =>
    rw [Nat.add_succ, remVerts_add_one G (by omega)]
    exact Finset.sdiff_subset.trans (ih (Nat.le_add_right s d))

/-- Vertex sets `V_s` and `V_t` from distinct stages `1 ≤ s < t` are disjoint. -/
theorem disjoint_stageVerts_of_lt (G : SimpleGraph V) {s t : ℕ} (hs : 1 ≤ s) (hlt : s < t) :
    Disjoint (stageVerts G s) (stageVerts G t) := by
  classical
  rw [Finset.disjoint_left]
  intro x hxS hxT
  have hxRem : x ∈ remVerts G (s + 1) :=
    remVerts_anti G (by omega) hlt (stageVerts_subset_remVerts G t hxT)
  rw [remVerts_add_one G hs] at hxRem
  exact (Finset.mem_sdiff.mp hxRem).2 hxS

theorem disjoint_of_mem_stageBlocks_of_lt {G : SimpleGraph V} {s t : ℕ} {X Y : Finset V}
    (hs : 1 ≤ s) (hlt : s < t) (hX : X ∈ stageBlocks G s) (hY : Y ∈ stageBlocks G t) :
    Disjoint X Y := by
  refine Disjoint.mono ?_ ?_ (disjoint_stageVerts_of_lt G hs hlt)
  · intro x hx; exact mem_stageVerts_iff.mpr ⟨X, hX, hx⟩
  · intro y hy; exact mem_stageVerts_iff.mpr ⟨Y, hY, hy⟩

/-- Maximality at stage `s`: no nonempty `X ⊆ remVerts G (s + 1)` can satisfy
`IsStageBlock G s X`. -/
theorem not_isStageBlock_of_subset_remVerts_succ {G : SimpleGraph V} {s : ℕ} {X : Finset V}
    (hs : 1 ≤ s) (hne : X.Nonempty) (hsub : X ⊆ remVerts G (s + 1)) :
    ¬ IsStageBlock G s X := by
  classical
  rw [remVerts_add_one G hs, stageVerts_def] at hsub
  exact not_isStageBlock_of_subset_sdiff_chooseMaxPacking hne hsub

/-- At the final stage `2 * G.cliqueNum - 1` (`1 ≤ G.cliqueNum`), every remaining vertex forms a
singleton `K_1` block, exhausting `remVerts G (2 * G.cliqueNum - 1)`. -/
theorem stageVerts_last_eq_remVerts {G : SimpleGraph V} (hω : 1 ≤ G.cliqueNum) :
    stageVerts G (2 * G.cliqueNum - 1) = remVerts G (2 * G.cliqueNum - 1) := by
  classical
  refine Finset.Subset.antisymm (stageVerts_subset_remVerts G _) fun v hv ↦ ?_
  by_contra hv_not
  have hsub : ({v} : Finset V) ⊆ remVerts G (2 * G.cliqueNum - 1 + 1) := by
    rw [remVerts_add_one G (by omega)]
    intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact Finset.mem_sdiff.mpr ⟨hv, hv_not⟩
  have hblk : IsStageBlock G (2 * G.cliqueNum - 1) {v} := by
    rw [isStageBlock_of_ge (by omega)]
    exact ⟨by simp; omega, by simp⟩
  exact not_isStageBlock_of_subset_remVerts_succ (by omega) (Finset.singleton_nonempty v) hsub hblk

/-- The sets `V_1, ..., V_{2 * G.cliqueNum - 1}` partition `V(G)` (`1 ≤ G.cliqueNum`). -/
theorem biUnion_stageVerts_eq_univ [DecidableEq V] {G : SimpleGraph V}
    (hω : 1 ≤ G.cliqueNum) :
    (Finset.Icc 1 (2 * G.cliqueNum - 1)).biUnion (stageVerts G) = Finset.univ := by
  have hstep : ∀ k : ℕ, 1 ≤ k →
      (Finset.Icc 1 k).biUnion (stageVerts G) ∪ remVerts G (k + 1) = Finset.univ := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero =>
      have hIcc : Finset.Icc 1 1 = {1} := by decide
      rw [hIcc, Finset.singleton_biUnion, remVerts_add_one G (le_refl 1),
        Finset.union_sdiff_of_subset (stageVerts_subset_remVerts G 1), remVerts_one]
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1 + 1) = insert (m + 1 + 1) (Finset.Icc 1 (m + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.biUnion_insert, remVerts_add_one G (by omega),
        Finset.union_comm (stageVerts G _), Finset.union_assoc,
        Finset.union_sdiff_of_subset (stageVerts_subset_remVerts G _)]
      exact ih (by omega)
  have hlast := hstep (2 * G.cliqueNum - 1) (by omega)
  have hempty : remVerts G (2 * G.cliqueNum - 1 + 1) = ∅ := by
    rw [remVerts_add_one G (by omega), stageVerts_last_eq_remVerts hω, Finset.sdiff_self]
  rw [hempty, Finset.union_empty] at hlast
  exact hlast

/-- Pairwise disjointness of `stageVerts G` across `Finset.Icc 1 (2 * G.cliqueNum - 1)`. -/
theorem pairwiseDisjoint_stageVerts (G : SimpleGraph V) :
    (Finset.Icc 1 (2 * G.cliqueNum - 1) : Set ℕ).PairwiseDisjoint (stageVerts G) := by
  intro s hs t ht hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact disjoint_stageVerts_of_lt G (Finset.mem_Icc.mp hs).1 hlt
  · exact (disjoint_stageVerts_of_lt G (Finset.mem_Icc.mp ht).1 hgt).symm

/-- `G_{2ω - 1}` is edgeless (`2 ≤ G.cliqueNum`, Section 2 line 223): no two vertices in
`remVerts G (2 * G.cliqueNum - 1)` are adjacent in `G`. -/
theorem not_adj_of_mem_remVerts_last {G : SimpleGraph V} (hω : 2 ≤ G.cliqueNum) {u v : V}
    (hu : u ∈ remVerts G (2 * G.cliqueNum - 1)) (hv : v ∈ remVerts G (2 * G.cliqueNum - 1)) :
    ¬ G.Adj u v := by
  classical
  intro hadj
  have hsub : ({u, v} : Finset V) ⊆ remVerts G (2 * G.cliqueNum - 2 + 1) := by
    have heq : 2 * G.cliqueNum - 2 + 1 = 2 * G.cliqueNum - 1 := by omega
    rw [heq]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxv
    · exact hu
    · exact Finset.mem_singleton.mp hxv ▸ hv
  have hblk : IsStageBlock G (2 * G.cliqueNum - 2) {u, v} := by
    rw [isStageBlock_of_ge (by omega)]
    refine ⟨by rw [Finset.card_pair hadj.ne]; omega, ?_⟩
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact hadj
    · exact hadj.symm
    · exact (hab rfl).elim
  exact not_isStageBlock_of_subset_remVerts_succ (by omega) ⟨u, by simp⟩ hsub hblk

/-! ### Canonical vertex indexing on star blocks (`1 ≤ s < ω(G)`) -/

/-- Selected embedding `completeSubStar (G.cliqueNum + 1) s ↪g G` for a block `X ∈ stageBlocks G s`
with `s < G.cliqueNum`. -/
noncomputable def starBlockEmb {G : SimpleGraph V} {s : ℕ} {X : Finset V}
    (hX : X ∈ stageBlocks G s) (hs : s < G.cliqueNum) :
    completeSubStar (G.cliqueNum + 1) s ↪g G :=
  ((isStageBlock_of_lt hs).mp (isStageBlock_of_mem_stageBlocks hX)).choose

@[simp] theorem starBlockEmb_map {G : SimpleGraph V} {s : ℕ} {X : Finset V}
    (hX : X ∈ stageBlocks G s) (hs : s < G.cliqueNum) :
    Finset.univ.map (starBlockEmb hX hs).toEmbedding = X :=
  ((isStageBlock_of_lt hs).mp (isStageBlock_of_mem_stageBlocks hX)).choose_spec

/-- Canonical `l`-th vertex `x^s_{X, l}` (`l : Fin (G.cliqueNum + 1)`) of a star block
`X ∈ stageBlocks G s` (`s < G.cliqueNum`, Section 2 line 227). -/
noncomputable def starVertex {G : SimpleGraph V} {s : ℕ} {X : Finset V}
    (hX : X ∈ stageBlocks G s) (hs : s < G.cliqueNum) (l : Fin (G.cliqueNum + 1)) : V :=
  starBlockEmb hX hs l

theorem starVertex_def {G : SimpleGraph V} {s : ℕ} {X : Finset V}
    (hX : X ∈ stageBlocks G s) (hs : s < G.cliqueNum) (l : Fin (G.cliqueNum + 1)) :
    starVertex hX hs l = starBlockEmb hX hs l := by rfl

theorem starVertex_mem {G : SimpleGraph V} {s : ℕ} {X : Finset V}
    (hX : X ∈ stageBlocks G s) (hs : s < G.cliqueNum) (l : Fin (G.cliqueNum + 1)) :
    starVertex hX hs l ∈ X := by
  have hmem : starBlockEmb hX hs l ∈ Finset.univ.map (starBlockEmb hX hs).toEmbedding :=
    Finset.mem_map_of_mem _ (Finset.mem_univ l)
  rwa [starBlockEmb_map hX hs] at hmem

theorem starVertex_injective {G : SimpleGraph V} {s : ℕ} {X : Finset V}
    (hX : X ∈ stageBlocks G s) (hs : s < G.cliqueNum) :
    Function.Injective (starVertex hX hs) :=
  (starBlockEmb hX hs).injective

@[simp] theorem starVertex_adj_iff {G : SimpleGraph V} {s : ℕ} {X : Finset V}
    (hX : X ∈ stageBlocks G s) (hs : s < G.cliqueNum) (l₁ l₂ : Fin (G.cliqueNum + 1)) :
    G.Adj (starVertex hX hs l₁) (starVertex hX hs l₂) ↔
      (completeSubStar (G.cliqueNum + 1) s).Adj l₁ l₂ :=
  (starBlockEmb hX hs).map_rel_iff

theorem exists_starVertex_eq {G : SimpleGraph V} {s : ℕ} {X : Finset V}
    (hX : X ∈ stageBlocks G s) (hs : s < G.cliqueNum) {v : V} (hv : v ∈ X) :
    ∃ l : Fin (G.cliqueNum + 1), starVertex hX hs l = v := by
  have hv' : v ∈ Finset.univ.map (starBlockEmb hX hs).toEmbedding := by
    rwa [starBlockEmb_map hX hs]
  obtain ⟨l, -, rfl⟩ := Finset.mem_map.mp hv'
  exact ⟨l, rfl⟩

end GreedyDecomposition

end Papers.arxiv_2507_13777
