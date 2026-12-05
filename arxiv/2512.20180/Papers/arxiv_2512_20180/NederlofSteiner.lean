module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, Anael Vaknin, "Approximation
   and parameterized algorithms for covering disjointness-compliable set families",
   arXiv:2512.20180, https://arxiv.org/abs/2512.20180. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_20180.SteinerDP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nederlof's `O*(2^k)` Inclusion-Exclusion Branching-Walk Steiner Tree Algorithm

Self-contained Lean 4 formalization of Nederlof's polynomial-space `O*(2^|K|)` inclusion-exclusion
Steiner tree algorithm (`[Ned]`, cited in `main.tex:959` and `main.tex:1124-1126`) for nonnegative
integer edge weights `w : Sym2 V → ℕ`, enabling the `O*(2^{p + τ})` exact Steiner Forest algorithm
(Corollary 3, `main.tex:1119-1127`).

## Main definitions

* `BWalk`: ordered rooted branching walks (homomorphic images of rooted ordered trees in `G`).
* `bwFinset`: exact finite set of valid branching walks on allowed vertex set `allow` with `m`
  edges, total weight `c`, and root `u`.
* `countBW`: computable dynamic programming table counting branching walks by `(m, c, u)` inside
  `allow`.
* `nederlofIE`: inclusion-exclusion alternating sum over subsets `X ⊆ K \ {r}` counting branching
  walks rooted at `r` that visit every terminal in `K`.
* `nederlofOps`: total DP state count across all `2^{|K| - 1}` subsets `X ⊆ K \ {r}`.

## Main results

* `card_bwFinset_eq_countBW`: `countBW` computes `(bwFinset ...).card` exactly.
* `nederlofIE_eq_card_covering`: inclusion-exclusion identity equating `nederlofIE` to the exact
  count of valid branching walks covering `K`.
* `nederlofIE_pos_iff`: `∃ m < |V|, ∃ c ≤ W, 0 < nederlofIE G w K r m c` iff there exists a
  Steiner spanning subgraph of `K` in `G` with integer edge weight at most `W`.
* `nederlof_ops_bound`: `nederlofOps ≤ 2 ^ K.card * |V|^4 * (W + 1)^2`.
-/

namespace Papers.arxiv_2512_20180

public section

section NederlofBranchingWalks

variable {V : Type*}

/-- Ordered rooted branching walk with vertex labels in `V` (`[Ned]`). -/
inductive BWalk (V : Type*)
  | leaf (v : V) : BWalk V
  | node (u : V) (b₁ b₂ : BWalk V) : BWalk V
  deriving DecidableEq

/-- Root vertex of a branching walk. -/
def BWalk.root : BWalk V → V
  | .leaf v => v
  | .node u _ _ => u

/-- Number of edges (with multiplicity) in a branching walk. -/
def BWalk.numEdges : BWalk V → ℕ
  | .leaf _ => 0
  | .node _ b₁ b₂ => b₁.numEdges + b₂.numEdges + 1

/-- Total integer edge weight (with multiplicity) of a branching walk. -/
def BWalk.weight (w : Sym2 V → ℕ) : BWalk V → ℕ
  | .leaf _ => 0
  | .node u b₁ b₂ => b₁.weight w + b₂.weight w + w s(u, b₁.root)

/-- Set of vertices visited by a branching walk. -/
def BWalk.verts [DecidableEq V] : BWalk V → Finset V
  | .leaf v => {v}
  | .node u b₁ b₂ => insert u (b₁.verts ∪ b₂.verts)

/-- Set of undirected edges traversed by a branching walk. -/
def BWalk.edgeSet [DecidableEq V] : BWalk V → Finset (Sym2 V)
  | .leaf _ => ∅
  | .node u b₁ b₂ => insert s(u, b₁.root) (b₁.edgeSet ∪ b₂.edgeSet)

/-- Validity of a branching walk in a simple graph `G`: every branch edge lies in `G`, and the
right sibling subtree is rooted at the same vertex `u`. -/
def BWalk.IsValid (G : SimpleGraph V) : BWalk V → Prop
  | .leaf _ => True
  | .node u b₁ b₂ => G.Adj u b₁.root ∧ b₂.root = u ∧ b₁.IsValid G ∧ b₂.IsValid G

theorem BWalk.root_mem_verts [DecidableEq V] (b : BWalk V) : b.root ∈ b.verts := by
  cases b with
  | leaf v => exact Finset.mem_singleton_self v
  | node u _ _ => exact Finset.mem_insert_self u _

theorem BWalk.edgeSet_subset_graph [DecidableEq V] {G : SimpleGraph V} {b : BWalk V}
    (hb : b.IsValid G) : ∀ e ∈ b.edgeSet, e ∈ G.edgeSet := by
  induction b with
  | leaf _ => intro e he; exact (Finset.notMem_empty e he).elim
  | node u b₁ b₂ ih₁ ih₂ =>
    obtain ⟨hadj, _, hv₁, hv₂⟩ := hb
    intro e he
    rcases Finset.mem_insert.mp he with rfl | heu
    · exact G.mem_edgeSet.mpr hadj
    · rcases Finset.mem_union.mp heu with h1 | h2
      · exact ih₁ hv₁ e h1
      · exact ih₂ hv₂ e h2

theorem BWalk.reachable_of_mem_verts [DecidableEq V] {G : SimpleGraph V} {b : BWalk V}
    (hb : b.IsValid G) : ∀ v ∈ b.verts, (edgeGraph b.edgeSet).Reachable b.root v := by
  induction b with
  | leaf u =>
    intro v hv
    rw [BWalk.verts, Finset.mem_singleton] at hv
    subst hv; exact SimpleGraph.Reachable.refl _
  | node u b₁ b₂ ih₁ ih₂ =>
    obtain ⟨hadj, hr₂, hv₁, hv₂⟩ := hb
    have hreach_sub : ∀ {A B : Finset (Sym2 V)}, A ⊆ B →
        ∀ {x y : V}, (edgeGraph A).Reachable x y → (edgeGraph B).Reachable x y := by
      intro A B hAB x y ⟨p⟩
      exact ⟨p.map (SimpleGraph.Hom.ofLE (fun a b hab =>
        edgeGraph_adj_iff.mpr ⟨hAB (edgeGraph_adj_iff.mp hab).1, hab.ne⟩))⟩
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hvu
    · exact SimpleGraph.Reachable.refl _
    · rcases Finset.mem_union.mp hvu with h1 | h2
      · have hstep : (edgeGraph (BWalk.node u b₁ b₂).edgeSet).Adj u b₁.root :=
          edgeGraph_adj_iff.mpr ⟨Finset.mem_insert_self _ _, hadj.ne⟩
        have hsub : b₁.edgeSet ⊆ (BWalk.node u b₁ b₂).edgeSet :=
          Finset.subset_union_left.trans (Finset.subset_insert _ _)
        exact hstep.reachable.trans (hreach_sub hsub (ih₁ hv₁ v h1))
      · have hsub : b₂.edgeSet ⊆ (BWalk.node u b₁ b₂).edgeSet :=
          Finset.subset_union_right.trans (Finset.subset_insert _ _)
        rw [BWalk.root]
        exact hr₂ ▸ hreach_sub hsub (ih₂ hv₂ v h2)

theorem BWalk.sum_edgeSet_le_weight [DecidableEq V] (w : Sym2 V → ℕ) (b : BWalk V) :
    ∑ e ∈ b.edgeSet, w e ≤ b.weight w := by
  induction b with
  | leaf _ => simp [BWalk.edgeSet, BWalk.weight]
  | node u b₁ b₂ ih₁ ih₂ =>
    simp only [BWalk.edgeSet, BWalk.weight]
    have h1 : ∑ e ∈ insert s(u, b₁.root) (b₁.edgeSet ∪ b₂.edgeSet), w e ≤
        w s(u, b₁.root) + ∑ e ∈ b₁.edgeSet ∪ b₂.edgeSet, w e := by
      by_cases hmem : s(u, b₁.root) ∈ b₁.edgeSet ∪ b₂.edgeSet
      · rw [Finset.insert_eq_of_mem hmem]; omega
      · rw [Finset.sum_insert hmem]
    have h2 : ∑ e ∈ b₁.edgeSet ∪ b₂.edgeSet, w e ≤
        (∑ e ∈ b₁.edgeSet, w e) + (∑ e ∈ b₂.edgeSet, w e) := by
      have := Finset.sum_union_inter (s₁ := b₁.edgeSet) (s₂ := b₂.edgeSet) (f := w)
      omega
    omega

/-- Exact finite set of valid branching walks in `G` with all vertices in `allow`, `m` edges,
total weight `c`, and root `u`. -/
noncomputable def bwFinset [DecidableEq V] (G : SimpleGraph V) (w : Sym2 V → ℕ)
    (allow : Finset V) : ℕ → ℕ → V → Finset (BWalk V)
  | 0, c, u => if u ∈ allow ∧ c = 0 then {BWalk.leaf u} else ∅
  | m + 1, c, u =>
    let _ : DecidablePred (G.Adj u) := Classical.decPred _
    if u ∈ allow then
      allow.biUnion fun v =>
        if G.Adj u v ∧ w s(u, v) ≤ c then
          (Finset.univ : Finset (Fin (m + 1))).biUnion fun m₁ =>
            (Finset.range (c - w s(u, v) + 1)).biUnion fun c₁ =>
              (bwFinset G w allow m₁.1 c₁ v).biUnion fun b₁ =>
                (bwFinset G w allow (m - m₁.1) (c - w s(u, v) - c₁) u).image fun b₂ =>
                  BWalk.node u b₁ b₂
        else ∅
    else ∅
termination_by m => m
decreasing_by
  · exact m₁.isLt
  · omega

/-- Computable DP table counting branching walks in `G` with vertices in `allow`, `m` edges,
total weight `c`, and root `u`. -/
noncomputable def countBW [DecidableEq V] (G : SimpleGraph V) (w : Sym2 V → ℕ)
    (allow : Finset V) : ℕ → ℕ → V → ℕ
  | 0, c, u => if u ∈ allow ∧ c = 0 then 1 else 0
  | m + 1, c, u =>
    let _ : DecidablePred (G.Adj u) := Classical.decPred _
    if u ∈ allow then
      ∑ v ∈ allow,
        if G.Adj u v ∧ w s(u, v) ≤ c then
          ∑ m₁ : Fin (m + 1),
            ∑ c₁ ∈ Finset.range (c - w s(u, v) + 1),
              countBW G w allow m₁.1 c₁ v *
                countBW G w allow (m - m₁.1) (c - w s(u, v) - c₁) u
        else 0
    else 0
termination_by m => m
decreasing_by
  · exact m₁.isLt
  · omega

theorem mem_bwFinset_iff [DecidableEq V] {G : SimpleGraph V} {w : Sym2 V → ℕ}
    {allow : Finset V} :
    ∀ {m c : ℕ} {u : V} {b : BWalk V},
      b ∈ bwFinset G w allow m c u ↔
        b.IsValid G ∧ b.root = u ∧ b.numEdges = m ∧ b.weight w = c ∧ b.verts ⊆ allow := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro c u b
    cases m with
    | zero =>
      simp only [bwFinset]
      cases b with
      | leaf v =>
        simp only [BWalk.IsValid, BWalk.root, BWalk.numEdges, BWalk.weight, BWalk.verts,
          Finset.singleton_subset_iff, true_and]
        split_ifs with h
        · simp only [Finset.mem_singleton, BWalk.leaf.injEq]
          constructor
          · rintro rfl; exact ⟨rfl, h.2.symm, h.1⟩
          · rintro ⟨rfl, _, _⟩; rfl
        · simp only [Finset.notMem_empty, false_iff, not_and]
          rintro rfl hc0 hv
          exact h ⟨hv, hc0.symm⟩
      | node x b₁ b₂ =>
        simp only [BWalk.numEdges]
        split_ifs <;> simp
    | succ m =>
      classical
      simp only [bwFinset]
      cases b with
      | leaf v =>
        simp only [BWalk.numEdges]
        constructor
        · intro h
          split_ifs at h with hu
          · obtain ⟨v', _, hv'⟩ := Finset.mem_biUnion.mp h
            split_ifs at hv' with hadj
            · simp only [Finset.mem_biUnion, Finset.mem_image] at hv'
              obtain ⟨_, _, _, _, _, _, _, _, hEq⟩ := hv'
              cases hEq
            · exact (Finset.notMem_empty _ hv').elim
          · exact (Finset.notMem_empty _ h).elim
        · rintro ⟨_, _, h0, _, _⟩; omega
      | node x b₁ b₂ =>
        constructor
        · intro hmem
          split_ifs at hmem with hu
          · obtain ⟨v, hv_all, hv_mem⟩ := Finset.mem_biUnion.mp hmem
            split_ifs at hv_mem with hadj
            · obtain ⟨m₁, _, hm₁_mem⟩ := Finset.mem_biUnion.mp hv_mem
              obtain ⟨c₁, hc₁, hc₁_mem⟩ := Finset.mem_biUnion.mp hm₁_mem
              obtain ⟨b₁', hb₁', hb₁'_mem⟩ := Finset.mem_biUnion.mp hc₁_mem
              obtain ⟨b₂', hb₂', hEq⟩ := Finset.mem_image.mp hb₁'_mem
              injection hEq with hx hb1 hb2
              subst hx; subst hb1; subst hb2
              rw [Finset.mem_range] at hc₁
              have h1 := (ih m₁.1 m₁.isLt).mp hb₁'
              have h2 := (ih (m - m₁.1) (by omega)).mp hb₂'
              refine ⟨⟨h1.2.1.symm ▸ hadj.1, h2.2.1, h1.1, h2.1⟩, rfl, ?_, ?_, ?_⟩
              · simp only [BWalk.numEdges, h1.2.2.1, h2.2.2.1]; omega
              · simp only [BWalk.weight, h1.2.2.2.1, h2.2.2.2.1, h1.2.1]; omega
              · simp only [BWalk.verts]
                exact Finset.insert_subset hu (Finset.union_subset h1.2.2.2.2 h2.2.2.2.2)
            · exact (Finset.notMem_empty _ hv_mem).elim
          · exact (Finset.notMem_empty _ hmem).elim
        · rintro ⟨⟨hadj, hr₂, hv₁, hv₂⟩, rfl, hne, hwt, hsub⟩
          simp only [BWalk.verts] at hsub
          have hu : x ∈ allow := hsub (Finset.mem_insert_self x _)
          have hsub₁ : b₁.verts ⊆ allow :=
            (Finset.subset_union_left.trans (Finset.subset_insert _ _)).trans hsub
          have hsub₂ : b₂.verts ⊆ allow :=
            (Finset.subset_union_right.trans (Finset.subset_insert _ _)).trans hsub
          have hv_all : b₁.root ∈ allow := hsub₁ b₁.root_mem_verts
          simp only [BWalk.numEdges] at hne
          simp only [BWalk.weight] at hwt
          simp only [BWalk.root, hu, ↓reduceIte]
          refine Finset.mem_biUnion.mpr ⟨b₁.root, hv_all, ?_⟩
          have hcond : G.Adj x b₁.root ∧ w s(x, b₁.root) ≤ c := ⟨hadj, by omega⟩
          simp only [hcond]
          refine Finset.mem_biUnion.mpr ⟨⟨b₁.numEdges, by omega⟩, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨b₁.weight w, Finset.mem_range.mpr (by omega),
              Finset.mem_biUnion.mpr ⟨b₁, (ih b₁.numEdges (by omega)).mpr
                ⟨hv₁, rfl, rfl, rfl, hsub₁⟩,
                Finset.mem_image.mpr ⟨b₂, (ih (m - b₁.numEdges) (by omega)).mpr
                  ⟨hv₂, hr₂, by omega, by omega, hsub₂⟩, rfl⟩⟩⟩⟩

theorem card_bwFinset_eq_countBW [DecidableEq V] (G : SimpleGraph V) (w : Sym2 V → ℕ)
    (allow : Finset V) :
    ∀ (m c : ℕ) (u : V), (bwFinset G w allow m c u).card = countBW G w allow m c u := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro c u
    cases m with
    | zero =>
      simp only [bwFinset, countBW]
      split_ifs <;> simp
    | succ m =>
      classical
      simp only [bwFinset, countBW]
      split_ifs with hu
      · rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun v _ => ?_
          split_ifs with hcond
          · rw [Finset.card_biUnion]
            · refine Finset.sum_congr rfl fun m₁ _ => ?_
              rw [Finset.card_biUnion]
              · refine Finset.sum_congr rfl fun c₁ _ => ?_
                rw [Finset.card_biUnion]
                · have hsum : ∑ b₁ ∈ bwFinset G w allow m₁.1 c₁ v,
                      ((bwFinset G w allow (m - m₁.1) (c - w s(u, v) - c₁) u).image
                        (fun b₂ => BWalk.node u b₁ b₂)).card =
                      ∑ _b₁ ∈ bwFinset G w allow m₁.1 c₁ v,
                        (bwFinset G w allow (m - m₁.1) (c - w s(u, v) - c₁) u).card := by
                    refine Finset.sum_congr rfl fun b₁ _ =>
                      Finset.card_image_of_injective _ (fun a b h => by injection h)
                  rw [hsum, Finset.sum_const, smul_eq_mul, ih m₁.1 m₁.isLt,
                    ih (m - m₁.1) (by omega)]
                · intro b₁ _ b₁' _ hne
                  dsimp only [Function.onFun]
                  rw [Finset.disjoint_left]
                  intro x hx₁ hx₂
                  obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx₁
                  obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hx₂
                  injection hEq with _ h1 _; exact hne h1.symm
              · intro c₁ _ c₁' _ hne
                dsimp only [Function.onFun]
                rw [Finset.disjoint_left]
                intro x hx₁ hx₂
                obtain ⟨b₁, hb₁, h1⟩ := Finset.mem_biUnion.mp hx₁
                obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
                obtain ⟨b₁', hb₁', h2⟩ := Finset.mem_biUnion.mp hx₂
                obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h2
                injection hEq with _ heq _
                subst heq
                exact hne ((mem_bwFinset_iff.mp hb₁).2.2.2.1.symm.trans
                  (mem_bwFinset_iff.mp hb₁').2.2.2.1)
            · intro m₁ _ m₁' _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro x hx₁ hx₂
              obtain ⟨c₁, _, h1⟩ := Finset.mem_biUnion.mp hx₁
              obtain ⟨b₁, hb₁, h1'⟩ := Finset.mem_biUnion.mp h1
              obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1'
              obtain ⟨c₁', _, h2⟩ := Finset.mem_biUnion.mp hx₂
              obtain ⟨b₁', hb₁', h2'⟩ := Finset.mem_biUnion.mp h2
              obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h2'
              injection hEq with _ heq _
              subst heq
              exact hne (Fin.ext ((mem_bwFinset_iff.mp hb₁).2.2.1.symm.trans
                (mem_bwFinset_iff.mp hb₁').2.2.1))
          · simp
        · intro v₁ _ v₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          split_ifs at hx₁ with hc₁
          · split_ifs at hx₂ with hc₂
            · obtain ⟨_, _, h1⟩ := Finset.mem_biUnion.mp hx₁
              obtain ⟨_, _, h1'⟩ := Finset.mem_biUnion.mp h1
              obtain ⟨b₁, hb₁, h1''⟩ := Finset.mem_biUnion.mp h1'
              obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1''
              obtain ⟨_, _, h2⟩ := Finset.mem_biUnion.mp hx₂
              obtain ⟨_, _, h2'⟩ := Finset.mem_biUnion.mp h2
              obtain ⟨b₁', hb₁', h2''⟩ := Finset.mem_biUnion.mp h2'
              obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h2''
              injection hEq with _ heq _
              subst heq
              exact hne ((mem_bwFinset_iff.mp hb₁).2.1.symm.trans
                (mem_bwFinset_iff.mp hb₁').2.1)
            · exact (Finset.notMem_empty _ hx₂).elim
          · exact (Finset.notMem_empty _ hx₁).elim
      · simp

/-- **Nederlof inclusion-exclusion sum** (`[Ned]`): alternating sum over forbidden terminal subsets
`X ⊆ K \ {r}` counting valid branching walks of `m` edges and weight `c` rooted at `r` that cover
all of `K`. -/
noncomputable def nederlofIE [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : Sym2 V → ℕ)
    (K : Finset V) (r : V) (m c : ℕ) : ℤ :=
  ∑ X ∈ (K.erase r).powerset, (-1 : ℤ) ^ X.card * (countBW G w (Finset.univ \ X) m c r : ℤ)

private theorem sum_powerset_neg_one_pow_card {α : Type*} [DecidableEq α] (s : Finset α) :
    ∑ X ∈ s.powerset, (-1 : ℤ) ^ X.card = if s = ∅ then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hne : insert a t ≠ ∅ := Finset.insert_ne_empty a t
    simp only [hne, ↓reduceIte]
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have hneg : ∑ X ∈ t.powerset, (-1 : ℤ) ^ (insert a X).card =
            - ∑ X ∈ t.powerset, (-1 : ℤ) ^ X.card := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun X hX => ?_
          have haX : a ∉ X := fun h => ha (Finset.mem_powerset.mp hX h)
          rw [Finset.card_insert_of_notMem haX, pow_succ]
          ring
        rw [hneg]; ring
      · intro X hX Y hY hEq
        have haX : a ∉ X := fun h => ha (Finset.mem_powerset.mp hX h)
        have haY : a ∉ Y := fun h => ha (Finset.mem_powerset.mp hY h)
        have := congrArg (fun u => u.erase a) hEq
        simpa [Finset.erase_insert haX, Finset.erase_insert haY] using this
    · rw [Finset.disjoint_left]
      intro X hX₁ hX₂
      obtain ⟨Y, _, rfl⟩ := Finset.mem_image.mp hX₂
      exact ha (Finset.mem_powerset.mp hX₁ (Finset.mem_insert_self a Y))

/-- **Inclusion-exclusion identity**: `nederlofIE G w K r m c` equals the exact number of valid
branching walks in `G` with `m` edges, weight `c`, root `r`, and `K.erase r ⊆ b.verts`. -/
theorem nederlofIE_eq_card_covering [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : Sym2 V → ℕ)
    (K : Finset V) (r : V) (m c : ℕ) :
    nederlofIE G w K r m c =
      (((bwFinset G w Finset.univ m c r).filter (fun b => K.erase r ⊆ b.verts)).card : ℤ) := by
  classical
  let allBW := bwFinset G w Finset.univ m c r
  have hfilt : ∀ X : Finset V,
      bwFinset G w (Finset.univ \ X) m c r = allBW.filter (fun b => Disjoint b.verts X) := by
    intro X
    ext b
    simp only [allBW, Finset.mem_filter, mem_bwFinset_iff, Finset.subset_univ, and_true,
      Finset.subset_sdiff, true_and, and_assoc]
  unfold nederlofIE
  have h1 : ∀ X ∈ (K.erase r).powerset,
      (-1 : ℤ) ^ X.card * (countBW G w (Finset.univ \ X) m c r : ℤ) =
        ∑ b ∈ allBW, if Disjoint b.verts X then (-1 : ℤ) ^ X.card else 0 := by
    intro X _
    rw [← card_bwFinset_eq_countBW, hfilt X, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      mul_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ b ∈ allBW,
      ∑ X ∈ (K.erase r).powerset, (if Disjoint b.verts X then (-1 : ℤ) ^ X.card else 0) =
        if K.erase r ⊆ b.verts then 1 else 0 := by
    intro b _
    rw [← Finset.sum_filter]
    have hpow_eq : (K.erase r).powerset.filter (fun X => Disjoint b.verts X) =
        ((K.erase r) \ b.verts).powerset := by
      ext X
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff]
      exact ⟨fun ⟨hsub, hdisj⟩ => ⟨hsub, hdisj.symm⟩, fun ⟨hsub, hdisj⟩ => ⟨hsub, hdisj.symm⟩⟩
    rw [hpow_eq, sum_powerset_neg_one_pow_card]
    simp only [Finset.sdiff_eq_empty_iff_subset]
  rw [Finset.sum_congr rfl h2, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

private def liftWalkErase [DecidableEq V] {H : Finset (Sym2 V)} {e₀ : Sym2 V} {C : Finset V}
    (hC_step : ∀ {x y : V}, (edgeGraph H).Adj x y → x ∈ C → y ∈ C) :
    ∀ {a b : V}, (edgeGraph (H.erase e₀)).Walk a b → (ha : a ∈ C) → (hb : b ∈ C) →
      ((edgeGraph H).induce (C : Set V)).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, _, _ => .nil
  | x, _, .cons hxy r', hx, hz =>
    let hxyH : (edgeGraph H).Adj x _ :=
      edgeGraph_adj_iff.mpr ⟨Finset.mem_of_mem_erase (edgeGraph_adj_iff.mp hxy).1, hxy.ne⟩
    .cons (SimpleGraph.induce_adj.mpr hxyH) (liftWalkErase hC_step r' (hC_step hxyH hx) hz)

private theorem liftWalkErase_support [DecidableEq V] {H : Finset (Sym2 V)} {e₀ : Sym2 V}
    {C : Finset V} (hC_step : ∀ {x y : V}, (edgeGraph H).Adj x y → x ∈ C → y ∈ C) :
    ∀ {a b : V} (t : (edgeGraph (H.erase e₀)).Walk a b) (ha : a ∈ C) (hb : b ∈ C),
      (liftWalkErase hC_step t ha hb).support.map Subtype.val = t.support
  | _, _, .nil, _, _ => rfl
  | _, _, .cons _ r', hx, hz => by
    dsimp only [liftWalkErase]
    rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons, List.map_cons,
      liftWalkErase_support hC_step r' _ hz]

private theorem liftWalkErase_edges [DecidableEq V] {H : Finset (Sym2 V)} {e₀ : Sym2 V}
    {C : Finset V} (hC_step : ∀ {x y : V}, (edgeGraph H).Adj x y → x ∈ C → y ∈ C) :
    ∀ {a b : V} (t : (edgeGraph (H.erase e₀)).Walk a b) (ha : a ∈ C) (hb : b ∈ C),
      (liftWalkErase hC_step t ha hb).edges.map (Sym2.map Subtype.val) = t.edges
  | _, _, .nil, _, _ => rfl
  | _, _, .cons _ r', hx, hz => by
    dsimp only [liftWalkErase]
    rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_cons, List.map_cons,
      liftWalkErase_edges hC_step r' _ hz]
    rfl

/-- Every finite tree `H` spanning a vertex set `C ∋ r` in `G` can be oriented from `r` into a
valid branching walk `b` with `b.numEdges = H.card`, `b.weight w = ∑ e ∈ H, w e`, and
`C ⊆ b.verts`. -/
private theorem exists_bwalk_of_tree [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (w : Sym2 V → ℕ) :
    ∀ {m : ℕ} {H : Finset (Sym2 V)} {r : V}, H.card = m →
      (∀ e ∈ H, e ∈ G.edgeSet) →
      (∀ e ∈ H, ∀ x ∈ e, x ∈ compVerts H ((edgeGraph H).connectedComponentMk r)) →
      ((edgeGraph H).induce (compVerts H ((edgeGraph H).connectedComponentMk r) : Set V)).IsTree →
      ∃ b : BWalk V,
        b.IsValid G ∧ b.root = r ∧ b.numEdges = H.card ∧ b.weight w = ∑ e ∈ H, w e ∧
        compVerts H ((edgeGraph H).connectedComponentMk r) ⊆ b.verts := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro H r hcard hHG hEdgeInC hTree
    let C := compVerts H ((edgeGraph H).connectedComponentMk r)
    by_cases hHemp : H = ∅
    · subst hHemp
      refine ⟨BWalk.leaf r, trivial, rfl, rfl, by simp [BWalk.weight], ?_⟩
      intro x hx
      have hr : (edgeGraph (∅ : Finset (Sym2 V))).Reachable x r :=
        SimpleGraph.ConnectedComponent.exact (mem_compVerts_iff.mp hx)
      obtain ⟨p⟩ := hr
      cases p with
      | nil => exact Finset.mem_singleton_self r
      | cons hab _ => exact (Finset.notMem_empty _ (edgeGraph_adj_iff.mp hab).1).elim
    · have hHne : H.Nonempty := Finset.nonempty_iff_ne_empty.mpr hHemp
      -- Since `H.Nonempty` and all edge endpoints lie in `C`, `2 ≤ C.card`
      obtain ⟨e₀, he₀H⟩ := hHne
      have hcard_C : 2 ≤ C.card := by
        induction e₀ using Sym2.ind with
        | _ a b =>
          have hab_ne : a ≠ b := G.ne_of_adj (hHG s(a, b) he₀H)
          have hsub : ({a, b} : Finset V) ⊆ C := by
            intro x hx
            rcases Finset.mem_insert.mp hx with hxa | hx
            · rw [hxa]; exact hEdgeInC s(a, b) he₀H a (Sym2.mem_mk_left a b)
            · rw [Finset.mem_singleton.mp hx]
              exact hEdgeInC s(a, b) he₀H b (Sym2.mem_mk_right a b)
          have hpair : ({a, b} : Finset V).card = 2 := Finset.card_pair hab_ne
          exact hpair ▸ Finset.card_le_card hsub
      obtain ⟨v₀, hv₀C, hv₀r⟩ : ∃ v₀ ∈ C, v₀ ≠ r := by
        have hrC : r ∈ C := mem_compVerts_iff.mpr rfl
        have hpos : 0 < (C.erase r).card := by
          rw [Finset.card_erase_of_mem hrC]; omega
        obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hpos
        exact ⟨v₀, Finset.mem_of_mem_erase hv₀, (Finset.mem_erase.mp hv₀).1⟩
      have hreach_rv : (edgeGraph H).Reachable r v₀ :=
        (SimpleGraph.ConnectedComponent.exact (mem_compVerts_iff.mp hv₀C)).symm
      obtain ⟨p⟩ := hreach_rv
      obtain ⟨w₁, hw₁_adj⟩ : ∃ w₁, (edgeGraph H).Adj r w₁ := by
        cases p with
        | nil => exact (hv₀r rfl).elim
        | cons hab _ => exact ⟨_, hab⟩
      have he₁H : s(r, w₁) ∈ H := (edgeGraph_adj_iff.mp hw₁_adj).1
      have hrw₁_G : G.Adj r w₁ := G.mem_edgeSet.mp (hHG s(r, w₁) he₁H)
      let H' := H.erase s(r, w₁)
      -- Bridge property from acyclicity of `hTree`
      have hnot_reach : ¬ (edgeGraph H').Reachable r w₁ := by
        intro hr'
        obtain ⟨q, hq⟩ := hr'.exists_isPath
        have hC_step : ∀ {x y : V}, (edgeGraph H).Adj x y → x ∈ C → y ∈ C := fun hxy hx =>
          mem_compVerts_iff.mpr
            ((SimpleGraph.ConnectedComponent.eq.mpr hxy.reachable).symm.trans
              (mem_compVerts_iff.mp hx))
        have hrC : r ∈ C := mem_compVerts_iff.mpr rfl
        have hw₁C : w₁ ∈ C := hEdgeInC s(r, w₁) he₁H w₁ (Sym2.mem_mk_right r w₁)
        let hq_K := liftWalkErase (H := H) (e₀ := s(r, w₁)) hC_step q hrC hw₁C
        have hq_K_isPath : hq_K.IsPath := by
          rw [SimpleGraph.Walk.isPath_def]
          exact List.Nodup.of_map Subtype.val
            (by rw [liftWalkErase_support]; exact hq.support_nodup)
        have hne_edge : s(⟨r, hrC⟩, ⟨w₁, hw₁C⟩) ∉ hq_K.edges := by
          intro hmem
          have hmem' : s(r, w₁) ∈ q.edges := by
            rw [← liftWalkErase_edges hC_step q hrC hw₁C]
            exact List.mem_map.mpr ⟨s(⟨r, hrC⟩, ⟨w₁, hw₁C⟩), hmem, rfl⟩
          exact (Finset.mem_erase.mp (edgeGraph_adj_iff.mp (q.edges_subset_edgeSet hmem')).1).1 rfl
        let cyc : ((edgeGraph H).induce (C : Set V)).Walk ⟨w₁, hw₁C⟩ ⟨w₁, hw₁C⟩ :=
          SimpleGraph.Walk.cons (SimpleGraph.induce_adj.mpr hw₁_adj.symm) hq_K
        have hcyc : cyc.IsCycle := by
          refine ⟨⟨⟨?_⟩, fun h => by dsimp only [cyc] at h; cases h⟩, ?_⟩
          · dsimp only [cyc]
            rw [SimpleGraph.Walk.edges_cons, List.nodup_cons]
            exact ⟨by simpa [Sym2.eq_swap] using hne_edge, hq_K_isPath.edges_nodup⟩
          · dsimp only [cyc]
            rw [SimpleGraph.Walk.support_cons, List.tail_cons]
            exact hq_K_isPath.support_nodup
        exact hTree.isAcyclic cyc hcyc
      let C₁ := compVerts H' ((edgeGraph H').connectedComponentMk w₁)
      let C₂ := compVerts H' ((edgeGraph H').connectedComponentMk r)
      have hdisjC : Disjoint C₁ C₂ := by
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        exact hnot_reach
          ((SimpleGraph.ConnectedComponent.exact (mem_compVerts_iff.mp hx₂)).symm.trans
            (SimpleGraph.ConnectedComponent.exact (mem_compVerts_iff.mp hx₁)))
      have hCsub : C ⊆ C₁ ∪ C₂ := by
        intro x hx
        obtain ⟨q⟩ := (SimpleGraph.ConnectedComponent.exact (mem_compVerts_iff.mp hx)).symm
        have haux : ∀ {a b : V} (t : (edgeGraph H).Walk a b),
            (edgeGraph H').Reachable r a ∨ (edgeGraph H').Reachable w₁ a →
            (edgeGraph H').Reachable r b ∨ (edgeGraph H').Reachable w₁ b := by
          intro a b t
          induction t with
          | nil => exact id
          | @cons x₁ y₁ z₁ hxy _ iht =>
            intro hs
            apply iht
            by_cases hEq : s(x₁, y₁) = s(r, w₁)
            · rw [Sym2.eq_iff] at hEq
              rcases hEq with ⟨_, hy⟩ | ⟨_, hy⟩
              · rw [hy]; exact Or.inr (SimpleGraph.Reachable.refl w₁)
              · rw [hy]; exact Or.inl (SimpleGraph.Reachable.refl r)
            · have hadj' : (edgeGraph H').Adj x₁ y₁ :=
                edgeGraph_adj_iff.mpr ⟨Finset.mem_erase.mpr
                  ⟨hEq, (edgeGraph_adj_iff.mp hxy).1⟩, hxy.ne⟩
              exact hs.imp (fun h => h.trans hadj'.reachable) (fun h => h.trans hadj'.reachable)
        rcases haux q (Or.inl (SimpleGraph.Reachable.refl r)) with hrx | hw₁x
        · exact Finset.mem_union_right _ (mem_compVerts_iff.mpr
            (SimpleGraph.ConnectedComponent.eq.mpr hrx.symm))
        · exact Finset.mem_union_left _ (mem_compVerts_iff.mpr
            (SimpleGraph.ConnectedComponent.eq.mpr hw₁x.symm))
      let H₁ := H'.filter (fun e => ∀ x ∈ e, x ∈ C₁)
      let H₂ := H'.filter (fun e => ∀ x ∈ e, x ∈ C₂)
      have hpartH' : ∀ e ∈ H', (∀ x ∈ e, x ∈ C₁) ∨ (∀ x ∈ e, x ∈ C₂) := by
        intro e he'
        have heH := Finset.mem_of_mem_erase he'
        induction e using Sym2.ind with
        | _ a b =>
          have haC := hEdgeInC s(a, b) heH a (Sym2.mem_mk_left a b)
          have hab' : (edgeGraph H').Adj a b :=
            edgeGraph_adj_iff.mpr ⟨he', G.ne_of_adj (hHG s(a, b) heH)⟩
          rcases Finset.mem_union.mp (hCsub haC) with ha₁ | ha₂
          · left; intro x hx; rcases Sym2.mem_iff.mp hx with rfl | rfl
            · exact ha₁
            · exact mem_compVerts_iff.mpr
                ((SimpleGraph.ConnectedComponent.eq.mpr hab'.reachable).symm.trans
                  (mem_compVerts_iff.mp ha₁))
          · right; intro x hx; rcases Sym2.mem_iff.mp hx with rfl | rfl
            · exact ha₂
            · exact mem_compVerts_iff.mpr
                ((SimpleGraph.ConnectedComponent.eq.mpr hab'.reachable).symm.trans
                  (mem_compVerts_iff.mp ha₂))
      have hdisjH : Disjoint H₁ H₂ := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        induction e using Sym2.ind with
        | _ a b =>
          exact Finset.disjoint_left.mp hdisjC
            ((Finset.mem_filter.mp h1).2 a (Sym2.mem_mk_left a b))
            ((Finset.mem_filter.mp h2).2 a (Sym2.mem_mk_left a b))
      have hunionH' : H₁ ∪ H₂ = H' := by
        ext e
        simp only [H₁, H₂, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => h.elim And.left And.left,
          fun he' => (hpartH' e he').imp (fun h => ⟨he', h⟩) (fun h => ⟨he', h⟩)⟩
      have hH_eq : insert s(r, w₁) (H₁ ∪ H₂) = H := by
        rw [hunionH']; exact Finset.insert_erase he₁H
      have hnot_in : s(r, w₁) ∉ H₁ ∪ H₂ := by rw [hunionH']; exact Finset.notMem_erase _ _
      have hcard_sum : H₁.card + H₂.card + 1 = H.card := by
        have := Finset.card_insert_of_notMem hnot_in
        rw [hH_eq, Finset.card_union_of_disjoint hdisjH] at this
        omega
      have hwt_sum : (∑ e ∈ H₁, w e) + (∑ e ∈ H₂, w e) + w s(r, w₁) = ∑ e ∈ H, w e := by
        have := Finset.sum_insert (f := w) hnot_in
        rw [hH_eq, Finset.sum_union hdisjH] at this
        omega
      -- Helper showing each piece `(Hᵢ, rootᵢ)` is a tree on `Cᵢ`
      have hpiece : ∀ (Hi : Finset (Sym2 V)) (ri : V) (Ci : Finset V),
          Ci = compVerts H' ((edgeGraph H').connectedComponentMk ri) →
          Hi = H'.filter (fun e => ∀ x ∈ e, x ∈ Ci) →
          Ci ⊆ C →
          compVerts Hi ((edgeGraph Hi).connectedComponentMk ri) = Ci ∧
          (∀ e ∈ Hi, e ∈ G.edgeSet) ∧
          (∀ e ∈ Hi, ∀ x ∈ e, x ∈ compVerts Hi ((edgeGraph Hi).connectedComponentMk ri)) ∧
          ((edgeGraph Hi).induce
            (compVerts Hi ((edgeGraph Hi).connectedComponentMk ri) : Set V)).IsTree := by
        intro Hi ri Ci hCi_def hHi_def hCi_sub
        have hHi_sub_H' : Hi ⊆ H' := by rw [hHi_def]; exact Finset.filter_subset _ _
        have hHi_sub_H : Hi ⊆ H := hHi_sub_H'.trans (Finset.erase_subset _ _)
        have hcomp_eq : compVerts Hi ((edgeGraph Hi).connectedComponentMk ri) = Ci := by
          ext x
          rw [mem_compVerts_iff, hCi_def, mem_compVerts_iff]
          constructor
          · intro hEq
            obtain ⟨t⟩ := SimpleGraph.ConnectedComponent.exact hEq
            exact SimpleGraph.ConnectedComponent.eq.mpr
              ⟨t.map (SimpleGraph.Hom.ofLE (fun a b hab =>
                edgeGraph_adj_iff.mpr ⟨hHi_sub_H' (edgeGraph_adj_iff.mp hab).1, hab.ne⟩))⟩
          · intro hEq
            obtain ⟨t⟩ := (SimpleGraph.ConnectedComponent.exact hEq).symm
            have hwalk : ∀ {a b : V} (q : (edgeGraph H').Walk a b), a ∈ Ci →
                (edgeGraph Hi).Reachable a b := by
              intro a b q
              induction q with
              | nil => intro _; exact SimpleGraph.Reachable.refl _
              | @cons x₁ y₁ z₁ hxy _ ihq =>
                intro hx₁
                have hy₁ : y₁ ∈ Ci := by
                  rw [hCi_def, mem_compVerts_iff] at hx₁ ⊢
                  exact (SimpleGraph.ConnectedComponent.eq.mpr hxy.reachable).symm.trans hx₁
                have hmem_Hi : s(x₁, y₁) ∈ Hi := by
                  rw [hHi_def]
                  refine Finset.mem_filter.mpr ⟨(edgeGraph_adj_iff.mp hxy).1, fun z hz => ?_⟩
                  rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
                exact (edgeGraph_adj_iff.mpr ⟨hmem_Hi, hxy.ne⟩).reachable.trans (ihq hy₁)
            exact (SimpleGraph.ConnectedComponent.eq.mpr
              (hwalk t (hCi_def ▸ mem_compVerts_iff.mpr rfl))).symm
        refine ⟨hcomp_eq, fun e he => hHG e (hHi_sub_H he), fun e he x hxe => ?_, ?_⟩
        · rw [hcomp_eq]; rw [hHi_def] at he; exact (Finset.mem_filter.mp he).2 x hxe
        · let _ : Nonempty (compVerts Hi ((edgeGraph Hi).connectedComponentMk ri) : Set V) :=
            ⟨⟨ri, mem_compVerts_iff.mpr rfl⟩⟩
          refine ⟨SimpleGraph.Connected.mk fun a b => ?_, fun a p hp => ?_⟩
          · obtain ⟨t⟩ := SimpleGraph.ConnectedComponent.exact
              ((mem_compVerts_iff.mp a.2).trans (mem_compVerts_iff.mp b.2).symm)
            have hlift : ∀ {x y : V} (q : (edgeGraph Hi).Walk x y)
                (hx : x ∈ compVerts Hi ((edgeGraph Hi).connectedComponentMk ri))
                (hy : y ∈ compVerts Hi ((edgeGraph Hi).connectedComponentMk ri)),
                ((edgeGraph Hi).induce _).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
              intro x y q
              induction q with
              | nil => intro hx hy; exact SimpleGraph.Reachable.refl _
              | @cons x₁ y₁ z₁ hxy _ ihq =>
                intro hx₁ hz₁
                have hy₁ := mem_compVerts_iff.mpr
                  ((SimpleGraph.ConnectedComponent.eq.mpr hxy.reachable).symm.trans
                    (mem_compVerts_iff.mp hx₁))
                have hadjI : ((edgeGraph Hi).induce
                    (compVerts Hi ((edgeGraph Hi).connectedComponentMk ri) : Set V)).Adj
                    ⟨x₁, hx₁⟩ ⟨y₁, hy₁⟩ := hxy
                exact hadjI.reachable.trans (ihq hy₁ hz₁)
            exact hlift t a.2 b.2
          · -- Embed cycle in `Hi` into `K` (contradicting `hTree.isAcyclic`)
            let f : (compVerts Hi ((edgeGraph Hi).connectedComponentMk ri) : Set V) →
                (C : Set V) :=
              fun x => ⟨x.1, hCi_sub (hcomp_eq ▸ x.2)⟩
            let hhom : ((edgeGraph Hi).induce _ →g (edgeGraph H).induce (C : Set V)) :=
              { toFun := f
                map_rel' := fun hab =>
                  SimpleGraph.induce_adj.mpr
                    (edgeGraph_adj_iff.mpr
                      ⟨hHi_sub_H (edgeGraph_adj_iff.mp (SimpleGraph.induce_adj.mp hab)).1,
                        (SimpleGraph.induce_adj.mp hab).ne⟩) }
            have hinj : Function.Injective hhom := fun x y h =>
              Subtype.ext (congrArg (fun z : (C : Set V) => z.1) h)
            exact hTree.isAcyclic (p.map hhom) (hp.map hinj)
      have hC₁_sub : C₁ ⊆ C := fun x hx => by
        have hr1 : (edgeGraph H).Reachable w₁ x := by
          obtain ⟨q⟩ := (SimpleGraph.ConnectedComponent.exact (mem_compVerts_iff.mp hx)).symm
          exact ⟨q.map (SimpleGraph.Hom.ofLE (fun a b hab =>
            edgeGraph_adj_iff.mpr ⟨Finset.mem_of_mem_erase (edgeGraph_adj_iff.mp hab).1, hab.ne⟩))⟩
        exact mem_compVerts_iff.mpr
          (SimpleGraph.ConnectedComponent.eq.mpr (hw₁_adj.reachable.trans hr1).symm)
      have hC₂_sub : C₂ ⊆ C := fun x hx => by
        have hr2 : (edgeGraph H).Reachable r x := by
          obtain ⟨q⟩ := (SimpleGraph.ConnectedComponent.exact (mem_compVerts_iff.mp hx)).symm
          exact ⟨q.map (SimpleGraph.Hom.ofLE (fun a b hab =>
            edgeGraph_adj_iff.mpr ⟨Finset.mem_of_mem_erase (edgeGraph_adj_iff.mp hab).1, hab.ne⟩))⟩
        exact mem_compVerts_iff.mpr (SimpleGraph.ConnectedComponent.eq.mpr hr2.symm)
      obtain ⟨hcomp₁, hG₁, hedg₁, hT₁⟩ := hpiece H₁ w₁ C₁ rfl rfl hC₁_sub
      obtain ⟨hcomp₂, hG₂, hedg₂, hT₂⟩ := hpiece H₂ r C₂ rfl rfl hC₂_sub
      obtain ⟨b₁, hb₁_val, hb₁_root, hb₁_edges, hb₁_wt, hb₁_verts⟩ :=
        ih H₁.card (by omega) rfl hG₁ hedg₁ hT₁
      obtain ⟨b₂, hb₂_val, hb₂_root, hb₂_edges, hb₂_wt, hb₂_verts⟩ :=
        ih H₂.card (by omega) rfl hG₂ hedg₂ hT₂
      rw [hcomp₁] at hb₁_verts
      rw [hcomp₂] at hb₂_verts
      refine ⟨BWalk.node r b₁ b₂, ⟨hb₁_root.symm ▸ hrw₁_G, hb₂_root, hb₁_val, hb₂_val⟩,
        rfl, ?_, ?_, ?_⟩
      · simp only [BWalk.numEdges, hb₁_edges, hb₂_edges]; omega
      · simp only [BWalk.weight, hb₁_wt, hb₂_wt, hb₁_root]; omega
      · intro x hx
        rcases Finset.mem_union.mp (hCsub hx) with hx₁ | hx₂
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hb₁_verts hx₁))
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (hb₂_verts hx₂))

/-- **Exactness of Nederlof's inclusion-exclusion Steiner tree algorithm (`[Ned]`)**:
for nonnegative integer edge weights `w : Sym2 V → ℕ`, budget `W : ℕ`, and terminal set `K ∋ r`,
there exists a Steiner spanning subgraph of `K` in `G` of total weight `≤ W` iff
`0 < nederlofIE G w K r m c` for some `m < |V|` and `c ≤ W`. -/
theorem nederlofIE_pos_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V} {w : Sym2 V → ℕ}
    {K : Finset V} {r : V} (hr : r ∈ K) (W : ℕ) :
    (∃ m < Fintype.card V, ∃ c ≤ W, 0 < nederlofIE G w K r m c) ↔
      ∃ H : Finset (Sym2 V), IsSteinerSpanning G K H ∧ ∑ e ∈ H, w e ≤ W := by
  constructor
  · rintro ⟨m, _, c, hcW, hpos⟩
    rw [nederlofIE_eq_card_covering] at hpos
    have hcard_pos : 0 < ((bwFinset G w Finset.univ m c r).filter
        (fun b => K.erase r ⊆ b.verts)).card := by omega
    obtain ⟨b, hb_filt⟩ := Finset.card_pos.mp hcard_pos
    have hb_mem := (Finset.mem_filter.mp hb_filt).1
    have hb_cov := (Finset.mem_filter.mp hb_filt).2
    obtain ⟨hval, hroot, _, hwt, _⟩ := mem_bwFinset_iff.mp hb_mem
    have hK_sub : K ⊆ b.verts := by
      intro x hx
      by_cases hxr : x = r
      · subst hxr; exact hroot ▸ b.root_mem_verts
      · exact hb_cov (Finset.mem_erase.mpr ⟨hxr, hx⟩)
    refine ⟨b.edgeSet, isSteinerSpanning_iff.mpr ⟨b.edgeSet_subset_graph hval, fun u hu v hv => ?_⟩,
      ?_⟩
    · exact (b.reachable_of_mem_verts hval u (hK_sub hu)).symm.trans
        (b.reachable_of_mem_verts hval v (hK_sub hv))
    · exact (b.sum_edgeSet_le_weight w).trans (hwt ▸ hcW)
  · rintro ⟨H, hHsp, hHwt⟩
    let cR : Sym2 V → ℝ := fun e => (w e : ℝ)
    have hcR : ∀ e, 0 ≤ cR e := fun e => Nat.cast_nonneg (w e)
    obtain ⟨H₀, hsub, hmin, _⟩ := exists_minimal_subset_steinerSpanning hcR hHsp
    obtain ⟨hEdgeInC, hTree, hcard_eq⟩ := minimal_steinerSpanning_isTree hmin hr
    have hH₀_sp := isSteinerSpanning_iff.mp (isMinimalSteinerSpanning_iff.mp hmin).1
    have hH₀_wt : ∑ e ∈ H₀, w e ≤ W :=
      (Finset.sum_le_sum_of_subset hsub).trans hHwt
    have hC_le : (compVerts H₀ ((edgeGraph H₀).connectedComponentMk r)).card ≤ Fintype.card V :=
      Finset.card_le_univ _
    obtain ⟨b, hb_val, hb_root, hb_edges, hb_wt, hb_verts⟩ :=
      exists_bwalk_of_tree w rfl hH₀_sp.1 hEdgeInC hTree
    have hK_sub : K.erase r ⊆ b.verts := by
      intro x hx
      have hxK : x ∈ K := Finset.mem_of_mem_erase hx
      have hxC : x ∈ compVerts H₀ ((edgeGraph H₀).connectedComponentMk r) :=
        mem_compVerts_iff.mpr (SimpleGraph.ConnectedComponent.eq.mpr (hH₀_sp.2 x hxK r hr))
      exact hb_verts hxC
    refine ⟨H₀.card, by omega, ∑ e ∈ H₀, w e, hH₀_wt, ?_⟩
    rw [nederlofIE_eq_card_covering]
    have hb_in : b ∈ (bwFinset G w Finset.univ H₀.card (∑ e ∈ H₀, w e) r).filter
        (fun b => K.erase r ⊆ b.verts) :=
      Finset.mem_filter.mpr ⟨mem_bwFinset_iff.mpr
        ⟨hb_val, hb_root, hb_edges, hb_wt, Finset.subset_univ _⟩, hK_sub⟩
    have hpos : 0 < ((bwFinset G w Finset.univ H₀.card (∑ e ∈ H₀, w e) r).filter
        (fun b => K.erase r ⊆ b.verts)).card := Finset.card_pos.mpr ⟨b, hb_in⟩
    omega

/-- Total DP state-transition count of Nederlof's algorithm (`[Ned]`) over all subsets
`X ⊆ K \ {r}`, edge counts `m < |V|`, weights `c ≤ W`, and vertices `u ∈ V`. -/
def nederlofTotalOps [Fintype V] [DecidableEq V] (K : Finset V) (r : V) (W : ℕ) : ℕ :=
  (K.erase r).powerset.card * (Fintype.card V * (W + 1) * Fintype.card V) *
    (Fintype.card V * Fintype.card V * (W + 1))

/-- **Operation-count bound for Nederlof's `O*(2^|K|)` algorithm**:
`nederlofTotalOps K r W ≤ 2 ^ K.card * |V|^4 * (W + 1)^2`. -/
theorem nederlof_ops_bound [Fintype V] [DecidableEq V] (K : Finset V) (r : V) (W : ℕ) :
    nederlofTotalOps K r W ≤ 2 ^ K.card * (Fintype.card V) ^ 4 * (W + 1) ^ 2 := by
  unfold nederlofTotalOps
  rw [Finset.card_powerset]
  have hpow : 2 ^ (K.erase r).card ≤ 2 ^ K.card :=
    Nat.pow_le_pow_right (by norm_num) (Finset.card_le_card (Finset.erase_subset r K))
  have hEq : 2 ^ (K.erase r).card * (Fintype.card V * (W + 1) * Fintype.card V) *
      (Fintype.card V * Fintype.card V * (W + 1)) =
      2 ^ (K.erase r).card * ((Fintype.card V) ^ 4 * (W + 1) ^ 2) := by ring
  rw [hEq, mul_assoc]
  exact Nat.mul_le_mul_right _ hpow

end NederlofBranchingWalks

end

end Papers.arxiv_2512_20180
