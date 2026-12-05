module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtás, Vesna Iršič Chenoweth, Sandi
   Klavžar, Gang Zhang, "Revisiting d-distance (independent) domination in trees and in
   bipartite graphs", arXiv:2508.12804, https://arxiv.org/abs/2508.12804, DOI:
   https://doi.org/10.1016/j.disc.2025.114972. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.HereditaryGraph.SubdividedStar
public import PaperLib.Combinatorics.SimpleGraph.DistanceDomination
public import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Graph Constructions and Extremal Tree Families for $d$-Distance Domination

Definitions and basic structural API for the graph constructions and extremal families studied in
Csilla Bujtás, Vesna Iršič Chenoweth, Sandi Klavžar, and Gang Zhang,
*"Revisiting $d$-distance (independent) domination in trees and in bipartite graphs"*
(`arXiv:2508.12804`).

## Main declarations

- **Clique with attached paths (`cliquePathGraph`)**: $G_{n, k, d}$, formed from $K_n$ by attaching
  $k$ disjoint copies of $P_d$ to every vertex.
- **$P_d$-corona (`pathCorona`) & extremal families**: $H \circ P_d$ together with
  `IsBipartitePathCorona` ($\mathcal{B}_d$) and `IsPathCoronaTree` ($\mathcal{T}_d$).
- **Ma–Chen tree family (`maChenStep`, `IsMaChenFin`, `IsMaChenTree`)**: the recursive family
  $\zeta_1$ characterizing trees with $\gamma_1^1(T) = n / 2$.
- **Leaf-extremal tree families (`IsExtremalLeafTree`, `IsExtremalDomLeafTree`)**: $\mathcal{F}_d$
  and $\mathcal{F}_d'$.
- **Pendant path supports & subdivided double stars**: `IsAttachedPath`, `IsPathSupportVertex`
  ($P_k$-support vertices), `IsDoublePathSupportVertex` ($(P_i, P_j)$-support vertices), and
  `subdividedDoubleStar`.

## Source correspondence

Corresponds to `d-distance-bipartite.tex` (`arXiv:2508.12804`):
- Section 2 (`L174`): `cliquePathGraph` ($G_{n, k, d}$).
- Section 3 (`L182`, `fig:path-corona`, `L268`, `L283–287`, `fig:zeta-graph`, `L383`, `L387`,
  `L400`): `pathCorona`, `IsBipartitePathCorona`, `IsPathCoronaTree`, `maChenStep`,
  `IsMaChenFin`, `IsMaChenTree`, `IsAttachedPath`, `IsPathSupportVertex`,
  `IsDoublePathSupportVertex`, `subdividedDoubleStar`.
- Section 4 (`L516–518`, `L678–679`): `IsExtremalLeafTree`, `IsExtremalDomLeafTree`.

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2508_12804

open SimpleGraph

/-! ### Private bridge helper -/

private lemma isBridge_of_mem_cut {V : Type*} {G : SimpleGraph V} {u v : V} (S : Set V)
    (hu : u ∈ S) (hv : v ∉ S)
    (hcross : ∀ a ∈ S, ∀ b ∉ S, G.Adj a b → a = u ∧ b = v) :
    G.IsBridge s(u, v) := by
  rw [isBridge_iff]
  rintro ⟨w⟩
  suffices ∀ {x y : V}, (G.deleteEdges {s(u, v)}).Walk x y → (x ∈ S ↔ y ∈ S) from
    hv ((this w).mp hu)
  intro x y q
  induction q with
  | nil => exact Iff.rfl
  | @cons a b _ hstep _ ih =>
      obtain ⟨hab, hne⟩ := deleteEdges_adj.mp hstep
      have hiff : a ∈ S ↔ b ∈ S := by
        by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
        · simp [ha, hb]
        · obtain ⟨rfl, rfl⟩ := hcross a ha b hb hab
          exact absurd rfl hne
        · obtain ⟨rfl, rfl⟩ := hcross b hb a ha hab.symm
          exact absurd Sym2.eq_swap hne
        · simp [ha, hb]
      exact hiff.trans ih

private lemma isBridge_of_adj_isLeaf' {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) (hv : G.IsLeaf v) : G.IsBridge s(u, v) := by
  rw [Sym2.eq_swap]
  exact isBridge_of_mem_cut {v} rfl huv.ne fun a ha b _ hab ↦ by
    obtain rfl : a = v := ha
    exact ⟨rfl, hv.eq_of_adj hab huv.symm⟩

/-! ### 1. Clique with Attached Paths $G_{n, k, d}$ -/

section CliquePathGraph

/-- The graph $G_{n, k, d}$ obtained from $K_n$ by attaching $k$ disjoint copies of $P_d$ to each
vertex of $K_n$, encoded on `Fin n ⊕ (Fin n × Fin k × Fin d)`. Each pendant path $P_d$ attaches at
its index-`0` vertex to its base vertex `.inl a`. -/
def cliquePathGraph (n k d : ℕ) : SimpleGraph (Fin n ⊕ (Fin n × Fin k × Fin d)) where
  Adj x y := match x, y with
    | .inl a, .inl b => a ≠ b
    | .inl a, .inr (b, _, j) => a = b ∧ j.val = 0
    | .inr (a, _, i), .inl b => a = b ∧ i.val = 0
    | .inr (a, p₁, i), .inr (b, p₂, j) => a = b ∧ p₁ = p₂ ∧ (pathGraph d).Adj i j
  symm.symm x y h := by
    rcases x with a | ⟨a, p₁, i⟩ <;> rcases y with b | ⟨b, p₂, j⟩
    · exact h.symm
    · exact ⟨h.1.symm, h.2⟩
    · exact ⟨h.1.symm, h.2⟩
    · exact ⟨h.1.symm, h.2.1.symm, (pathGraph d).adj_symm h.2.2⟩
  loopless.irrefl x h := by
    rcases x with a | ⟨a, p, i⟩
    · exact h rfl
    · exact (pathGraph d).loopless.irrefl i h.2.2

@[simp, grind =]
lemma cliquePathGraph_adj_inl_inl {n k d : ℕ} {a b : Fin n} :
    (cliquePathGraph n k d).Adj (.inl a) (.inl b) ↔ a ≠ b := Iff.rfl

@[simp, grind =]
lemma cliquePathGraph_adj_inl_inr {n k d : ℕ} {a b : Fin n} {p : Fin k} {j : Fin d} :
    (cliquePathGraph n k d).Adj (.inl a) (.inr (b, p, j)) ↔ a = b ∧ j.val = 0 := Iff.rfl

@[simp, grind =]
lemma cliquePathGraph_adj_inr_inl {n k d : ℕ} {a b : Fin n} {p : Fin k} {i : Fin d} :
    (cliquePathGraph n k d).Adj (.inr (a, p, i)) (.inl b) ↔ a = b ∧ i.val = 0 := Iff.rfl

@[simp, grind =]
lemma cliquePathGraph_adj_inr_inr {n k d : ℕ} {a b : Fin n} {p₁ p₂ : Fin k} {i j : Fin d} :
    (cliquePathGraph n k d).Adj (.inr (a, p₁, i)) (.inr (b, p₂, j)) ↔
      a = b ∧ p₁ = p₂ ∧ (pathGraph d).Adj i j := Iff.rfl

/-- Adjacency in `cliquePathGraph n k d` is decidable. -/
scoped instance instDecidableRelCliquePathGraphAdj (n k d : ℕ) :
    DecidableRel (cliquePathGraph n k d).Adj
  | .inl a, .inl b => inferInstanceAs (Decidable (a ≠ b))
  | .inl a, .inr (b, _, j) => inferInstanceAs (Decidable (a = b ∧ j.val = 0))
  | .inr (a, _, i), .inl b => inferInstanceAs (Decidable (a = b ∧ i.val = 0))
  | .inr (a, p₁, i), .inr (b, p₂, j) =>
      inferInstanceAs (Decidable (a = b ∧ p₁ = p₂ ∧ (pathGraph d).Adj i j))

/-- The order of $G_{n, k, d}$ is $n(dk + 1)$. -/
theorem card_cliquePathGraph (n k d : ℕ) :
    Fintype.card (Fin n ⊕ (Fin n × Fin k × Fin d)) = n * (d * k + 1) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

end CliquePathGraph

/-! ### 2. $P_d$-Corona $H \circ P_d$ and Families $\mathcal{B}_d$, $\mathcal{T}_d$ -/

section PathCorona

variable {V W : Type*}

/-- The $P_d$-corona $H \circ P_d$ of a simple graph `H : SimpleGraph V`, obtained by attaching a
disjoint copy of `pathGraph d` at its index-`0` vertex to each `u : V`. -/
def pathCorona (H : SimpleGraph V) (d : ℕ) : SimpleGraph (V ⊕ (V × Fin d)) where
  Adj x y := match x, y with
    | .inl u, .inl v => H.Adj u v
    | .inl u, .inr (v, j) => u = v ∧ j.val = 0
    | .inr (u, i), .inl v => u = v ∧ i.val = 0
    | .inr (u, i), .inr (v, j) => u = v ∧ (pathGraph d).Adj i j
  symm.symm x y h := by
    rcases x with u | ⟨u, i⟩ <;> rcases y with v | ⟨v, j⟩
    · exact H.adj_symm h
    · exact ⟨h.1.symm, h.2⟩
    · exact ⟨h.1.symm, h.2⟩
    · exact ⟨h.1.symm, (pathGraph d).adj_symm h.2⟩
  loopless.irrefl x h := by
    rcases x with u | ⟨u, i⟩
    · exact H.loopless.irrefl u h
    · exact (pathGraph d).loopless.irrefl i h.2

@[simp, grind =]
lemma pathCorona_adj_inl_inl {H : SimpleGraph V} {d : ℕ} {u v : V} :
    (pathCorona H d).Adj (.inl u) (.inl v) ↔ H.Adj u v := Iff.rfl

@[simp, grind =]
lemma pathCorona_adj_inl_inr {H : SimpleGraph V} {d : ℕ} {u v : V} {j : Fin d} :
    (pathCorona H d).Adj (.inl u) (.inr (v, j)) ↔ u = v ∧ j.val = 0 := Iff.rfl

@[simp, grind =]
lemma pathCorona_adj_inr_inl {H : SimpleGraph V} {d : ℕ} {u v : V} {i : Fin d} :
    (pathCorona H d).Adj (.inr (u, i)) (.inl v) ↔ u = v ∧ i.val = 0 := Iff.rfl

@[simp, grind =]
lemma pathCorona_adj_inr_inr {H : SimpleGraph V} {d : ℕ} {u v : V} {i j : Fin d} :
    (pathCorona H d).Adj (.inr (u, i)) (.inr (v, j)) ↔ u = v ∧ (pathGraph d).Adj i j := Iff.rfl

/-- Adjacency in `pathCorona H d` is decidable. -/
scoped instance instDecidableRelPathCoronaAdj (H : SimpleGraph V) (d : ℕ)
    [DecidableEq V] [DecidableRel H.Adj] : DecidableRel (pathCorona H d).Adj
  | .inl u, .inl v => inferInstanceAs (Decidable (H.Adj u v))
  | .inl u, .inr (v, j) => inferInstanceAs (Decidable (u = v ∧ j.val = 0))
  | .inr (u, i), .inl v => inferInstanceAs (Decidable (u = v ∧ i.val = 0))
  | .inr (u, i), .inr (v, j) => inferInstanceAs (Decidable (u = v ∧ (pathGraph d).Adj i j))

/-- Graph isomorphism between base graphs induces an isomorphism between their $P_d$-coronas. -/
def pathCoronaCongr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (d : ℕ) :
    pathCorona G d ≃g pathCorona H d where
  toEquiv := Equiv.sumCongr e.toEquiv (Equiv.prodCongr e.toEquiv (Equiv.refl (Fin d)))
  map_rel_iff' {x y} := by
    rcases x with u | ⟨u, i⟩ <;> rcases y with v | ⟨v, j⟩ <;>
      simp [e.map_adj_iff, e.injective.eq_iff]

@[simp]
lemma pathCoronaCongr_apply_inl {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (d : ℕ)
    (u : V) : pathCoronaCongr e d (.inl u) = .inl (e u) := by
  unfold pathCoronaCongr; rfl

@[simp]
lemma pathCoronaCongr_apply_inr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (d : ℕ)
    (u : V) (i : Fin d) : pathCoronaCongr e d (.inr (u, i)) = .inr (e u, i) := by
  unfold pathCoronaCongr; rfl

/-- When $d = 1$, $H \circ P_1$ is canonically isomorphic to `H.coronaK1`
(which coincides with `H.corona (⊥ : SimpleGraph Unit)`). -/
def pathCoronaOneIsoCoronaBot (H : SimpleGraph V) :
    pathCorona H 1 ≃g H.corona (⊥ : SimpleGraph Unit) where
  toFun
    | .inl u => .inl u
    | .inr (u, _) => .inr (u, ())
  invFun
    | .inl u => .inl u
    | .inr (u, _) => .inr (u, 0)
  left_inv
    | .inl _ => rfl
    | .inr (u, i) => by rw [Fin.eq_zero i]
  right_inv
    | .inl _ | .inr (_, ()) => rfl
  map_rel_iff' {x y} := by
    rcases x with u | ⟨u, i⟩ <;> rcases y with v | ⟨v, j⟩
    · simp
    · simp [Fin.eq_zero j]
    · simp [Fin.eq_zero i]
    · simp [Fin.eq_zero i, Fin.eq_zero j]

/-- For `H = pathGraph 1`, `pathCorona (pathGraph 1) d` is isomorphic to `pathGraph (d + 1)`. -/
def pathCoronaPathGraphOneIso (d : ℕ) :
    pathCorona (pathGraph 1) d ≃g pathGraph (d + 1) where
  toFun
    | .inl _ => ⟨0, Nat.succ_pos d⟩
    | .inr (_, i) => ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
  invFun x := match x with
    | ⟨0, _⟩ => .inl 0
    | ⟨k + 1, hk⟩ => .inr (0, ⟨k, Nat.lt_of_succ_lt_succ hk⟩)
  left_inv
    | .inl u => by rw [Fin.eq_zero u]
    | .inr (u, _) => by rw [Fin.eq_zero u]
  right_inv
    | ⟨0, _⟩ | ⟨_ + 1, _⟩ => rfl
  map_rel_iff' {x y} := by
    rcases x with u | ⟨u, i⟩ <;> rcases y with v | ⟨v, j⟩
    · simp [Fin.eq_zero u, Fin.eq_zero v]
    · simp only [Equiv.coe_fn_mk, pathGraph_adj, Fin.eq_zero u, Fin.eq_zero v,
        pathCorona_adj_inl_inr, true_and]
      omega
    · simp only [Equiv.coe_fn_mk, pathGraph_adj, Fin.eq_zero u, Fin.eq_zero v,
        pathCorona_adj_inr_inl, true_and]
      omega
    · simp [Fin.eq_zero u, Fin.eq_zero v, pathGraph_adj]

/-- For finite `V`, the order of `pathCorona H d` is `(d + 1) * Fintype.card V`. -/
theorem card_pathCorona [Fintype V] (d : ℕ) :
    Fintype.card (V ⊕ (V × Fin d)) = (d + 1) * Fintype.card V := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- The $P_d$-corona of any bipartite graph is bipartite. -/
theorem isBipartite_pathCorona {H : SimpleGraph V} (hH : H.IsBipartite) (d : ℕ) :
    (pathCorona H d).IsBipartite := by
  obtain ⟨c, hc⟩ := hH
  refine ⟨Coloring.mk (fun x ↦ match x with
    | .inl u => c u
    | .inr (u, i) => c u + ⟨(i.val + 1) % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
  intro x y hxy hcol
  rcases x with u | ⟨u, i⟩ <;> rcases y with v | ⟨v, j⟩
  · exact hc (pathCorona_adj_inl_inl.mp hxy) hcol
  · obtain ⟨rfl, hj⟩ := pathCorona_adj_inl_inr.mp hxy
    dsimp only at hcol
    simp only [hj, zero_add, Nat.one_mod] at hcol
    have h1 : (⟨1, by decide⟩ : Fin 2) = 0 :=
      add_left_cancel (a := c u) (hcol.symm.trans (add_zero _).symm)
    exact absurd h1 (by decide)
  · obtain ⟨rfl, hi⟩ := pathCorona_adj_inr_inl.mp hxy
    dsimp only at hcol
    simp only [hi, zero_add, Nat.one_mod] at hcol
    have h1 : (⟨1, by decide⟩ : Fin 2) = 0 :=
      add_left_cancel (a := c u) (hcol.trans (add_zero _).symm)
    exact absurd h1 (by decide)
  · obtain ⟨rfl, hij⟩ := pathCorona_adj_inr_inr.mp hxy
    dsimp only at hcol
    have hfin : (⟨(i.val + 1) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) =
        ⟨(j.val + 1) % 2, Nat.mod_lt _ (by decide)⟩ := add_left_cancel (a := c u) hcol
    have hval := congrArg Fin.val hfin
    dsimp only at hval
    rw [pathGraph_adj] at hij
    omega

private lemma reachable_pathCorona_inl_inr (H : SimpleGraph V) {d : ℕ} (u : V) :
    ∀ (k : ℕ) (hk : k < d), (pathCorona H d).Reachable (.inl u) (.inr (u, ⟨k, hk⟩))
  | 0, _ => Adj.reachable (pathCorona_adj_inl_inr.mpr ⟨rfl, rfl⟩)
  | k + 1, hk =>
      (reachable_pathCorona_inl_inr H u k (Nat.lt_of_succ_lt hk)).trans <|
        Adj.reachable (pathCorona_adj_inr_inr.mpr ⟨rfl, pathGraph_adj.mpr (Or.inl rfl)⟩)

/-- The $P_d$-corona of any connected graph is connected. -/
theorem connected_pathCorona {H : SimpleGraph V} (hH : H.Connected) (d : ℕ) :
    (pathCorona H d).Connected := by
  have hreach_inl : ∀ a b : V, (pathCorona H d).Reachable (.inl a) (.inl b) := fun a b ↦
    (hH a b).map ⟨Sum.inl, fun h ↦ pathCorona_adj_inl_inl.mpr h⟩
  have hback : ∀ x : V ⊕ (V × Fin d),
      ∃ u : V, (pathCorona H d).Reachable x (.inl u) := fun x ↦ by
    rcases x with u | ⟨u, i⟩
    · exact ⟨u, .refl _⟩
    · exact ⟨u, (reachable_pathCorona_inl_inr H u i.val i.isLt).symm⟩
  refine (connected_iff _).mpr ⟨fun x y ↦ ?_, hH.nonempty.map Sum.inl⟩
  obtain ⟨a, ha⟩ := hback x
  obtain ⟨b, hb⟩ := hback y
  exact (ha.trans (hreach_inl a b)).trans hb.symm

/-- The $P_d$-corona of any acyclic graph is acyclic. -/
theorem isAcyclic_pathCorona {H : SimpleGraph V} (hH : H.IsAcyclic) (d : ℕ) :
    (pathCorona H d).IsAcyclic := by
  rw [isAcyclic_iff_forall_adj_isBridge]
  rintro (u | ⟨u, i⟩) (v | ⟨v, j⟩) hadj
  · have hbr := isAcyclic_iff_forall_adj_isBridge.mp hH (pathCorona_adj_inl_inl.mp hadj)
    rw [isBridge_iff]; rintro ⟨w⟩; apply (isBridge_iff.mp hbr)
    suffices ∀ {a b : V ⊕ (V × Fin d)}
        (q : ((pathCorona H d).deleteEdges {s(.inl u, .inl v)}).Walk a b),
        (H.deleteEdges {s(u, v)}).Reachable (Sum.elim id Prod.fst a) (Sum.elim id Prod.fst b)
        from this w
    intro a b q
    induction q with
    | nil => exact .refl _
    | @cons x y _ hstep _ ih =>
        obtain ⟨hadj', hne'⟩ := deleteEdges_adj.mp hstep
        rcases x with u' | ⟨u', _⟩ <;> rcases y with v' | ⟨v', _⟩
        · have hne'' : s(u', v') ∉ ({s(u, v)} : Set (Sym2 V)) := fun heq ↦ hne' <| by
            rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq ⊢
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
          exact (Adj.reachable (deleteEdges_adj.mpr ⟨pathCorona_adj_inl_inl.mp hadj', hne''⟩)).trans
            ih
        · obtain rfl := (pathCorona_adj_inl_inr.mp hadj').1; exact ih
        · obtain rfl := (pathCorona_adj_inr_inl.mp hadj').1; exact ih
        · obtain rfl := (pathCorona_adj_inr_inr.mp hadj').1; exact ih
  · obtain ⟨rfl, hj⟩ := pathCorona_adj_inl_inr.mp hadj
    rw [Sym2.eq_swap]
    exact isBridge_of_mem_cut {x : V ⊕ (V × Fin d) | ∃ k, x = .inr (u, k)}
      ⟨j, rfl⟩ (by rintro ⟨k, hk⟩; simp at hk) fun a ha b hb hab ↦ by
        rcases ha with ⟨k, rfl⟩
        rcases b with b' | ⟨b', k'⟩
        · obtain ⟨rfl, hk0⟩ := pathCorona_adj_inr_inl.mp hab
          exact ⟨congrArg Sum.inr (Prod.ext rfl (Fin.ext (hk0.trans hj.symm))), rfl⟩
        · obtain ⟨rfl, _⟩ := pathCorona_adj_inr_inr.mp hab
          exact absurd ⟨k', rfl⟩ hb
  · obtain ⟨rfl, hi⟩ := pathCorona_adj_inr_inl.mp hadj
    exact isBridge_of_mem_cut {x : V ⊕ (V × Fin d) | ∃ k, x = .inr (u, k)}
      ⟨i, rfl⟩ (by rintro ⟨k, hk⟩; simp at hk) fun a ha b hb hab ↦ by
        rcases ha with ⟨k, rfl⟩
        rcases b with b' | ⟨b', k'⟩
        · obtain ⟨rfl, hk0⟩ := pathCorona_adj_inr_inl.mp hab
          exact ⟨congrArg Sum.inr (Prod.ext rfl (Fin.ext (hk0.trans hi.symm))), rfl⟩
        · obtain ⟨rfl, _⟩ := pathCorona_adj_inr_inr.mp hab
          exact absurd ⟨k', rfl⟩ hb
  · obtain ⟨rfl, hij⟩ := pathCorona_adj_inr_inr.mp hadj
    rcases pathGraph_adj.mp hij with hlt | hgt
    · rw [Sym2.eq_swap]
      exact isBridge_of_mem_cut {x : V ⊕ (V × Fin d) | ∃ k : Fin d, x = .inr (u, k) ∧ j.val ≤ k.val}
        ⟨j, rfl, le_rfl⟩ (by rintro ⟨k, hk, hjk⟩; cases hk; omega) fun a ha b hb hab ↦ by
          rcases ha with ⟨k₁, rfl, hk₁⟩
          rcases b with b' | ⟨b', k₂⟩
          · obtain ⟨rfl, hk₁0⟩ := pathCorona_adj_inr_inl.mp hab; omega
          · obtain ⟨rfl, h12⟩ := pathCorona_adj_inr_inr.mp hab
            rw [pathGraph_adj] at h12
            have hk₂ : ¬ j.val ≤ k₂.val := fun hle ↦ hb ⟨k₂, rfl, hle⟩
            have hi_eq : k₁ = j := Fin.ext (by omega)
            have hj_eq : k₂ = i := Fin.ext (by omega)
            exact ⟨by rw [hi_eq], by rw [hj_eq]⟩
    · exact isBridge_of_mem_cut {x : V ⊕ (V × Fin d) | ∃ k : Fin d, x = .inr (u, k) ∧ i.val ≤ k.val}
        ⟨i, rfl, le_rfl⟩ (by rintro ⟨k, hk, hik⟩; cases hk; omega) fun a ha b hb hab ↦ by
          rcases ha with ⟨k₁, rfl, hk₁⟩
          rcases b with b' | ⟨b', k₂⟩
          · obtain ⟨rfl, hk₁0⟩ := pathCorona_adj_inr_inl.mp hab; omega
          · obtain ⟨rfl, h12⟩ := pathCorona_adj_inr_inr.mp hab
            rw [pathGraph_adj] at h12
            have hk₂ : ¬ i.val ≤ k₂.val := fun hle ↦ hb ⟨k₂, rfl, hle⟩
            have hi_eq : k₁ = i := Fin.ext (by omega)
            have hj_eq : k₂ = j := Fin.ext (by omega)
            exact ⟨by rw [hi_eq], by rw [hj_eq]⟩

/-- The $P_d$-corona of any tree is a tree. -/
theorem isTree_pathCorona {H : SimpleGraph V} (hH : H.IsTree) (d : ℕ) :
    (pathCorona H d).IsTree :=
  ⟨connected_pathCorona hH.connected d, isAcyclic_pathCorona hH.isAcyclic d⟩

/-- Every far endpoint `.inr (u, ⟨d - 1, _⟩)` in `pathCorona H d` (`1 ≤ d`) is a leaf. -/
theorem isLeaf_pathCorona_last (H : SimpleGraph V) {d : ℕ} (hd : 1 ≤ d) (u : V) :
    (pathCorona H d).IsLeaf (.inr (u, ⟨d - 1, by omega⟩)) := by
  rcases Nat.eq_or_lt_of_le hd with rfl | hd2
  · refine ⟨.inl u, pathCorona_adj_inr_inl.mpr ⟨rfl, rfl⟩, fun y hy ↦ ?_⟩
    rcases y with v | ⟨v, j⟩
    · obtain ⟨rfl, _⟩ := pathCorona_adj_inr_inl.mp hy; rfl
    · obtain ⟨_, hij⟩ := pathCorona_adj_inr_inr.mp hy; rw [pathGraph_adj] at hij; omega
  · refine ⟨.inr (u, ⟨d - 2, by omega⟩),
        pathCorona_adj_inr_inr.mpr ⟨rfl, pathGraph_adj.mpr (Or.inr (by dsimp; omega))⟩,
        fun y hy ↦ ?_⟩
    rcases y with v | ⟨v, j⟩
    · obtain ⟨_, h0⟩ := pathCorona_adj_inr_inl.mp hy; dsimp at h0; omega
    · obtain ⟨rfl, hij⟩ := pathCorona_adj_inr_inr.mp hy
      rw [pathGraph_adj] at hij
      exact congrArg Sum.inr (Prod.ext rfl (Fin.ext (by dsimp at hij ⊢; omega)))

/-- A graph `G` belongs to $\mathcal{B}_d$ (`IsBipartitePathCorona G d`) if $d \ge 2$ and
$G \cong H \circ P_d$ for some finite bipartite graph $H$. -/
def IsBipartitePathCorona (G : SimpleGraph V) (d : ℕ) : Prop :=
  2 ≤ d ∧ ∃ (m : ℕ) (H : SimpleGraph (Fin m)), H.IsBipartite ∧ Nonempty (G ≃g pathCorona H d)

@[simp, grind =]
lemma isBipartitePathCorona_iff {G : SimpleGraph V} {d : ℕ} :
    IsBipartitePathCorona G d ↔
      2 ≤ d ∧ ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
        H.IsBipartite ∧ Nonempty (G ≃g pathCorona H d) := by
  unfold IsBipartitePathCorona; rfl

theorem iso_isBipartitePathCorona_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (d : ℕ) : IsBipartitePathCorona G d ↔ IsBipartitePathCorona H d := by
  simp only [isBipartitePathCorona_iff]
  refine and_congr_right fun _ ↦
    exists₂_congr fun m B ↦ and_congr_right fun _ ↦ ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, ?_⟩
  rintro ⟨f⟩; exact ⟨e.trans f⟩

theorem isBipartitePathCorona_of_finite [Finite W] {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}
    (hd : 2 ≤ d) (hH : H.IsBipartite) (e : G ≃g pathCorona H d) :
    IsBipartitePathCorona G d := by
  classical
  have : Fintype W := Fintype.ofFinite W
  let φ := Fintype.equivFin W
  let H' : SimpleGraph (Fin (Fintype.card W)) := H.comap φ.symm
  have hiso : H ≃g H' := { toEquiv := φ, map_rel_iff' := fun {a b} ↦ by simp [H'] }
  have hbip : H'.IsBipartite := let ⟨c⟩ := hH; ⟨c.comp hiso.symm.toHom⟩
  exact ⟨hd, Fintype.card W, H', hbip, ⟨e.trans (pathCoronaCongr hiso d)⟩⟩

/-- A graph `T` belongs to $\mathcal{T}_d$ (`IsPathCoronaTree T d`) if $d \ge 1$ and
$T \cong T^* \circ P_d$ for some nontrivial finite tree $T^*$. -/
def IsPathCoronaTree (T : SimpleGraph V) (d : ℕ) : Prop :=
  1 ≤ d ∧ ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
    2 ≤ m ∧ H.IsTree ∧ Nonempty (T ≃g pathCorona H d)

@[simp, grind =]
lemma isPathCoronaTree_iff {T : SimpleGraph V} {d : ℕ} :
    IsPathCoronaTree T d ↔
      1 ≤ d ∧ ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
        2 ≤ m ∧ H.IsTree ∧ Nonempty (T ≃g pathCorona H d) := by
  unfold IsPathCoronaTree; rfl

theorem iso_isPathCoronaTree_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (d : ℕ) : IsPathCoronaTree G d ↔ IsPathCoronaTree H d := by
  simp only [isPathCoronaTree_iff]
  refine and_congr_right fun _ ↦
    exists₂_congr fun m B ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩

theorem isPathCoronaTree_of_finite [Finite W] [Nontrivial W] {T : SimpleGraph V}
    {H : SimpleGraph W} {d : ℕ} (hd : 1 ≤ d) (hH : H.IsTree) (e : T ≃g pathCorona H d) :
    IsPathCoronaTree T d := by
  classical
  have : Fintype W := Fintype.ofFinite W
  let φ := Fintype.equivFin W
  let H' : SimpleGraph (Fin (Fintype.card W)) := H.comap φ.symm
  have hiso : H ≃g H' := { toEquiv := φ, map_rel_iff' := fun {a b} ↦ by simp [H'] }
  have htree : H'.IsTree := hiso.isTree_iff.mp hH
  exact ⟨hd, Fintype.card W, H', Fintype.one_lt_card, htree, ⟨e.trans (pathCoronaCongr hiso d)⟩⟩

/-- For $d \ge 2$, every tree in $\mathcal{T}_d$ belongs to $\mathcal{B}_d$. -/
theorem IsPathCoronaTree.isBipartitePathCorona {T : SimpleGraph V} {d : ℕ}
    (hT : IsPathCoronaTree T d) (hd : 2 ≤ d) : IsBipartitePathCorona T d := by
  obtain ⟨_, m, H, _, hH, ⟨e⟩⟩ := hT
  exact ⟨hd, m, H, hH.isBipartite, ⟨e⟩⟩

/-- Every graph in $\mathcal{T}_d$ is a tree. -/
theorem IsPathCoronaTree.isTree {T : SimpleGraph V} {d : ℕ} (hT : IsPathCoronaTree T d) :
    T.IsTree := by
  obtain ⟨_, _, _, _, hH, ⟨e⟩⟩ := hT
  exact e.symm.isTree_iff.mp (isTree_pathCorona hH _)

end PathCorona

/-! ### 3. Ma–Chen Tree Family $\zeta_1$ and Extremal Families $\mathcal{F}_d, \mathcal{F}_d'$ -/

section MaChenAndLeafFamilies

/-- The recursive step building a tree in $\zeta_1$ from `T'` and a support vertex `v`:
joins the center `.inr (.inr none)` of a new $K_{1, t}$ to `.inl v`, and adds $t - 1$ new pendant
leaves `.inr (.inl j)` adjacent to `.inl v`. -/
def maChenStep {W : Type*} (T : SimpleGraph W) (v : W) (t : ℕ) :
    SimpleGraph (W ⊕ (Fin (t - 1) ⊕ Option (Fin t))) where
  Adj x y := match x, y with
    | .inl a, .inl b => T.Adj a b
    | .inl a, .inr (.inl _) => a = v
    | .inr (.inl _), .inl b => b = v
    | .inl a, .inr (.inr none) => a = v
    | .inr (.inr none), .inl b => b = v
    | .inr (.inr none), .inr (.inr (some _)) => True
    | .inr (.inr (some _)), .inr (.inr none) => True
    | _, _ => False
  symm.symm x y h := by
    rcases x with a | (i | (_ | j)) <;> rcases y with b | (i' | (_ | j'))
    all_goals first | exact T.adj_symm h | exact h
  loopless.irrefl x h := by
    rcases x with a | (i | (_ | j))
    · exact T.loopless.irrefl a h
    all_goals exact False.elim h

@[simp]
lemma maChenStep_adj_inl_inl {W : Type*} {T : SimpleGraph W} {v : W} {t : ℕ} {a b : W} :
    (maChenStep T v t).Adj (.inl a) (.inl b) ↔ T.Adj a b := Iff.rfl

@[simp]
lemma maChenStep_adj_inl_inr_inl {W : Type*} {T : SimpleGraph W} {v : W} {t : ℕ} {a : W}
    {j : Fin (t - 1)} :
    (maChenStep T v t).Adj (.inl a) (.inr (.inl j)) ↔ a = v := Iff.rfl

@[simp]
lemma maChenStep_adj_inr_inl_inl {W : Type*} {T : SimpleGraph W} {v : W} {t : ℕ}
    {i : Fin (t - 1)} {b : W} :
    (maChenStep T v t).Adj (.inr (.inl i)) (.inl b) ↔ b = v := Iff.rfl

@[simp]
lemma maChenStep_adj_inl_center {W : Type*} {T : SimpleGraph W} {v : W} {t : ℕ} {a : W} :
    (maChenStep T v t).Adj (.inl a) (.inr (.inr (none : Option (Fin t)))) ↔ a = v := Iff.rfl

@[simp]
lemma maChenStep_adj_center_inl {W : Type*} {T : SimpleGraph W} {v : W} {t : ℕ} {b : W} :
    (maChenStep T v t).Adj (.inr (.inr (none : Option (Fin t)))) (.inl b) ↔ b = v := Iff.rfl

@[simp]
lemma maChenStep_adj_center_some {W : Type*} {T : SimpleGraph W} {v : W} {t : ℕ} (k : Fin t) :
    (maChenStep T v t).Adj (.inr (.inr none)) (.inr (.inr (some k))) := trivial

@[simp]
lemma maChenStep_adj_some_center {W : Type*} {T : SimpleGraph W} {v : W} {t : ℕ} (k : Fin t) :
    (maChenStep T v t).Adj (.inr (.inr (some k))) (.inr (.inr none)) := trivial

@[simp]
lemma maChenStep_adj_inl_some {W : Type*} {T : SimpleGraph W} {v : W} {t : ℕ} (a : W) (k : Fin t) :
    ¬ (maChenStep T v t).Adj (.inl a) (.inr (.inr (some k))) := id

@[simp]
lemma maChenStep_adj_some_inl {W : Type*} {T : SimpleGraph W} {v : W} {t : ℕ} (k : Fin t) (b : W) :
    ¬ (maChenStep T v t).Adj (.inr (.inr (some k))) (.inl b) := id

@[simp]
lemma maChenStep_adj_inr_inr_false {W : Type*} {T : SimpleGraph W} {v : W} {t : ℕ}
    (i j : Fin (t - 1)) : ¬ (maChenStep T v t).Adj (.inr (.inl i)) (.inr (.inl j)) := id

@[simp]
lemma maChenStep_adj_inr_inl_center {W : Type*} {T : SimpleGraph W} {v : W} {t : ℕ}
    (i : Fin (t - 1)) :
    ¬ (maChenStep T v t).Adj (.inr (.inl i)) (.inr (.inr (none : Option (Fin t)))) := id

@[simp]
lemma maChenStep_adj_center_inr_inl {W : Type*} {T : SimpleGraph W} {v : W} {t : ℕ}
    (j : Fin (t - 1)) :
    ¬ (maChenStep T v t).Adj (.inr (.inr (none : Option (Fin t)))) (.inr (.inl j)) := id

@[simp]
lemma maChenStep_adj_inr_inl_some {W : Type*} {T : SimpleGraph W} {v : W} {t : ℕ}
    (i : Fin (t - 1)) (k : Fin t) :
    ¬ (maChenStep T v t).Adj (.inr (.inl i)) (.inr (.inr (some k))) := id

@[simp]
lemma maChenStep_adj_some_inr_inl {W : Type*} {T : SimpleGraph W} {v : W} {t : ℕ}
    (k : Fin t) (j : Fin (t - 1)) :
    ¬ (maChenStep T v t).Adj (.inr (.inr (some k))) (.inr (.inl j)) := id

lemma maChenStep_adj_center_center {W : Type*} {T : SimpleGraph W} {v : W} {t : ℕ} :
    ¬ (maChenStep T v t).Adj (.inr (.inr (none : Option (Fin t))))
      (.inr (.inr (none : Option (Fin t)))) := id

@[simp]
lemma maChenStep_adj_some_some {W : Type*} {T : SimpleGraph W} {v : W} {t : ℕ}
    (k₁ k₂ : Fin t) :
    ¬ (maChenStep T v t).Adj (.inr (.inr (some k₁))) (.inr (.inr (some k₂))) := id

lemma isLeaf_maChenStep_inr_inl {W : Type*} (T : SimpleGraph W) (v : W) (t : ℕ)
    (j : Fin (t - 1)) : (maChenStep T v t).IsLeaf (.inr (.inl j)) := by
  refine ⟨.inl v, rfl, fun y hy ↦ ?_⟩
  rcases y with b | (i' | (_ | k))
  · exact congrArg Sum.inl hy
  all_goals exact False.elim hy

lemma isLeaf_maChenStep_some {W : Type*} (T : SimpleGraph W) (v : W) (t : ℕ) (k : Fin t) :
    (maChenStep T v t).IsLeaf (.inr (.inr (some k))) := by
  refine ⟨.inr (.inr none), trivial, fun y hy ↦ ?_⟩
  rcases y with b | (i' | (_ | k'))
  · exact False.elim hy
  · exact False.elim hy
  · rfl
  · exact False.elim hy

theorem maChenStep_isTree {W : Type*} {T : SimpleGraph W} (hT : T.IsTree) (v : W) (t : ℕ) :
    (maChenStep T v t).IsTree := by
  have hreach_inl : ∀ a b : W, (maChenStep T v t).Reachable (.inl a) (.inl b) := fun a b ↦
    (hT.connected a b).map ⟨Sum.inl, fun h ↦ maChenStep_adj_inl_inl.mpr h⟩
  have hback : ∀ x : W ⊕ (Fin (t - 1) ⊕ Option (Fin t)),
      (maChenStep T v t).Reachable x (.inl v)
    | .inl a => hreach_inl a v
    | .inr (.inl _) => Adj.reachable rfl
    | .inr (.inr none) => Adj.reachable rfl
    | .inr (.inr (some k)) =>
        (Adj.reachable (maChenStep_adj_some_center k)).trans (Adj.reachable rfl)
  refine ⟨(connected_iff _).mpr ⟨fun x y ↦ (hback x).trans (hback y).symm, ⟨.inl v⟩⟩, ?_⟩
  rw [isAcyclic_iff_forall_adj_isBridge]
  rintro (a | (i | (_ | k))) (b | (i' | (_ | k'))) hadj
  · have hbr := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic (maChenStep_adj_inl_inl.mp hadj)
    rw [isBridge_iff]; rintro ⟨w⟩; apply (isBridge_iff.mp hbr)
    suffices ∀ {x y : W ⊕ (Fin (t - 1) ⊕ Option (Fin t))}
        (q : ((maChenStep T v t).deleteEdges {s(.inl a, .inl b)}).Walk x y),
        (T.deleteEdges {s(a, b)}).Reachable
          (Sum.elim id (fun _ ↦ v) x) (Sum.elim id (fun _ ↦ v) y) from this w
    intro x y q
    induction q with
    | nil => exact .refl _
    | @cons p₁ p₂ _ hstep _ ih =>
        obtain ⟨hadj', hne'⟩ := deleteEdges_adj.mp hstep
        rcases p₁ with a₁ | (j₁ | (_ | _)) <;> rcases p₂ with a₂ | (j₂ | (_ | _))
        · have hne'' : s(a₁, a₂) ∉ ({s(a, b)} : Set (Sym2 W)) := fun heq ↦ hne' <| by
            rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq ⊢
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
          exact (Adj.reachable (deleteEdges_adj.mpr
            ⟨maChenStep_adj_inl_inl.mp hadj', hne''⟩)).trans ih
        · obtain rfl : a₁ = v := hadj'; exact ih
        · obtain rfl : a₁ = v := hadj'; exact ih
        · exact False.elim hadj'
        · obtain rfl : a₂ = v := hadj'; exact ih
        · exact ih
        · exact ih
        · exact ih
        · obtain rfl : a₂ = v := hadj'; exact ih
        · exact ih
        · exact ih
        · exact ih
        · exact False.elim hadj'
        · exact ih
        · exact ih
        · exact ih
  · obtain rfl : a = v := hadj
    exact isBridge_of_adj_isLeaf' rfl (isLeaf_maChenStep_inr_inl T a t i')
  · obtain rfl : a = v := hadj
    rw [Sym2.eq_swap]
    exact isBridge_of_mem_cut {x : W ⊕ (Fin (t - 1) ⊕ Option (Fin t)) | ∃ r, x = .inr (.inr r)}
      ⟨none, rfl⟩ (by rintro ⟨r, hr⟩; simp at hr) fun x hx y hy hxy ↦ by
        rcases hx with ⟨_ | k, rfl⟩
        · rcases y with b' | (_ | (_ | k'))
          · obtain rfl : b' = a := hxy; exact ⟨rfl, rfl⟩
          · exact False.elim hxy
          · exact absurd ⟨none, rfl⟩ hy
          · exact absurd ⟨some k', rfl⟩ hy
        · rcases y with _ | (_ | (_ | _))
          · exact False.elim hxy
          · exact False.elim hxy
          · exact absurd ⟨none, rfl⟩ hy
          · exact False.elim hxy
  · exact False.elim hadj
  · obtain rfl : b = v := hadj
    rw [Sym2.eq_swap]
    exact isBridge_of_adj_isLeaf' rfl (isLeaf_maChenStep_inr_inl T b t i)
  · exact False.elim hadj
  · exact False.elim hadj
  · exact False.elim hadj
  · obtain rfl : b = v := hadj
    exact isBridge_of_mem_cut {x : W ⊕ (Fin (t - 1) ⊕ Option (Fin t)) | ∃ r, x = .inr (.inr r)}
      ⟨none, rfl⟩ (by rintro ⟨r, hr⟩; simp at hr) fun x hx y hy hxy ↦ by
        rcases hx with ⟨_ | k, rfl⟩
        · rcases y with b' | (_ | (_ | k'))
          · obtain rfl : b' = b := hxy; exact ⟨rfl, rfl⟩
          · exact False.elim hxy
          · exact absurd ⟨none, rfl⟩ hy
          · exact absurd ⟨some k', rfl⟩ hy
        · rcases y with _ | (_ | (_ | _))
          · exact False.elim hxy
          · exact False.elim hxy
          · exact absurd ⟨none, rfl⟩ hy
          · exact False.elim hxy
  · exact False.elim hadj
  · exact False.elim hadj
  · exact isBridge_of_adj_isLeaf' (maChenStep_adj_center_some k') (isLeaf_maChenStep_some T v t k')
  · exact False.elim hadj
  · exact False.elim hadj
  · rw [Sym2.eq_swap]
    exact isBridge_of_adj_isLeaf' (maChenStep_adj_center_some k) (isLeaf_maChenStep_some T v t k)
  · exact False.elim hadj

/-- The finite-type recursive Ma–Chen tree family $\zeta_1$ on `Fin n`. -/
inductive IsMaChenFin : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop
  | base {T : SimpleGraph (Fin 2)} : Nonempty (T ≃g pathGraph 2) → IsMaChenFin T
  | step {n m : ℕ} {T' : SimpleGraph (Fin n)} {T : SimpleGraph (Fin m)}
      (hT' : IsMaChenFin T') (v : Fin n) (hv : T'.IsSupportVertex v) (t : ℕ) (ht : 1 ≤ t)
      (hiso : Nonempty (T ≃g maChenStep T' v t)) : IsMaChenFin T

lemma IsMaChenFin.congr {n m : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    (hG : IsMaChenFin G) (e : G ≃g H) : IsMaChenFin H := by
  cases hG with
  | base h =>
      have hm : m = 2 := by simpa using Fintype.card_congr e.toEquiv.symm
      subst hm
      exact IsMaChenFin.base ⟨e.symm.trans h.some⟩
  | step hT' v hv t ht hiso => exact IsMaChenFin.step hT' v hv t ht ⟨e.symm.trans hiso.some⟩

lemma IsMaChenFin.isTree {n : ℕ} {T : SimpleGraph (Fin n)} (hT : IsMaChenFin T) : T.IsTree := by
  induction hT with
  | base h => exact h.some.symm.isTree_iff.mp (isTree_pathGraph.mpr (by decide))
  | step _ _ _ _ _ hiso ih => exact hiso.some.symm.isTree_iff.mp (maChenStep_isTree ih _ _)

/-- A simple graph `T` belongs to the Ma–Chen tree family $\zeta_1$ (`IsMaChenTree T`). -/
def IsMaChenTree {V : Type*} (T : SimpleGraph V) : Prop :=
  ∃ (n : ℕ) (T₀ : SimpleGraph (Fin n)), IsMaChenFin T₀ ∧ Nonempty (T ≃g T₀)

@[simp, grind =]
lemma isMaChenTree_iff {V : Type*} (T : SimpleGraph V) :
    IsMaChenTree T ↔ ∃ (n : ℕ) (T₀ : SimpleGraph (Fin n)), IsMaChenFin T₀ ∧ Nonempty (T ≃g T₀) :=
  by unfold IsMaChenTree; rfl

theorem iso_isMaChenTree_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsMaChenTree G ↔ IsMaChenTree H :=
  ⟨fun ⟨n, T₀, hT₀, ⟨f⟩⟩ ↦ ⟨n, T₀, hT₀, ⟨e.symm.trans f⟩⟩,
    fun ⟨n, T₀, hT₀, ⟨f⟩⟩ ↦ ⟨n, T₀, hT₀, ⟨e.trans f⟩⟩⟩

theorem isMaChenTree_of_maChenFin {n : ℕ} {T : SimpleGraph (Fin n)} (hT : IsMaChenFin T) :
    IsMaChenTree T := ⟨n, T, hT, ⟨Iso.refl⟩⟩

theorem IsMaChenTree.isTree {V : Type*} {T : SimpleGraph V} (hT : IsMaChenTree T) : T.IsTree := by
  obtain ⟨_, _, hT₀, ⟨e⟩⟩ := hT
  exact e.symm.isTree_iff.mp hT₀.isTree

/-- Lifting an `IsMaChenTree` step along a support vertex `v`. -/
theorem isMaChenTree_maChenStep {W : Type*} {T : SimpleGraph W} (hT : IsMaChenTree T)
    {v : W} (hv : T.IsSupportVertex v) {t : ℕ} (ht : 1 ≤ t) :
    IsMaChenTree (maChenStep T v t) := by
  classical
  obtain ⟨n, T₀, hT₀, ⟨e⟩⟩ := hT
  let φ : maChenStep T v t ≃g maChenStep T₀ (e v) t :=
    { toEquiv := Equiv.sumCongr e.toEquiv (Equiv.refl _)
      map_rel_iff' := fun {x y} ↦ by
        rcases x with a | (i | (_ | k)) <;> rcases y with b | (i' | (_ | k'))
        all_goals dsimp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply,
          maChenStep]
        all_goals simp [e.map_adj_iff, e.injective.eq_iff] }
  have hv₀ : T₀.IsSupportVertex (e v) := (e.isSupportVertex_iff v).mp hv
  let ψ := Fintype.equivFin (Fin n ⊕ (Fin (t - 1) ⊕ Option (Fin t)))
  let M : SimpleGraph (Fin (Fintype.card _)) := (maChenStep T₀ (e v) t).comap ψ.symm
  have hψ : maChenStep T₀ (e v) t ≃g M :=
    { toEquiv := ψ, map_rel_iff' := fun {a b} ↦ by simp [M] }
  exact ⟨_, M, IsMaChenFin.step hT₀ (e v) hv₀ t ht ⟨hψ.symm⟩, ⟨φ.trans hψ⟩⟩

/-- The extremal tree family $\mathcal{F}_d$ ($d \ge 2$) for $\gamma_d^1(T) \le (n - \ell) / d$. -/
def IsExtremalLeafTree {V : Type*} (T : SimpleGraph V) (d : ℕ) : Prop :=
  Finite V ∧ T.IsTree ∧
    if d = 2 then IsMaChenTree (T.induce T.leafSetᶜ)
    else 3 ≤ d ∧ ((T.induce T.leafSetᶜ).IsTree ∧ Nat.card (T.leafSetᶜ : Set V) = d ∨
      IsPathCoronaTree (T.induce T.leafSetᶜ) (d - 1))

lemma isExtremalLeafTree_iff {V : Type*} (T : SimpleGraph V) (d : ℕ) :
    IsExtremalLeafTree T d ↔ (Finite V ∧ T.IsTree ∧
      if d = 2 then IsMaChenTree (T.induce T.leafSetᶜ)
      else 3 ≤ d ∧ ((T.induce T.leafSetᶜ).IsTree ∧ Nat.card (T.leafSetᶜ : Set V) = d ∨
        IsPathCoronaTree (T.induce T.leafSetᶜ) (d - 1))) := by
  unfold IsExtremalLeafTree; rfl

theorem iso_isExtremalLeafTree_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (d : ℕ) : IsExtremalLeafTree G d ↔ IsExtremalLeafTree H d := by
  simp only [isExtremalLeafTree_iff]
  let e' : G.induce G.leafSetᶜ ≃g H.induce H.leafSetᶜ :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨e x, fun h ↦ hx ((e.isLeaf_iff x).mpr h)⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨e.symm y, fun h ↦ hy (by simpa using (e.isLeaf_iff _).mp h)⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.apply_symm_apply y)
      map_rel_iff' := fun {a b} ↦ e.map_adj_iff }
  have hfin : Finite V ↔ Finite W :=
    ⟨fun _ ↦ Finite.of_equiv V e.toEquiv, fun _ ↦ Finite.of_equiv W e.symm.toEquiv⟩
  have hcard : Nat.card (G.leafSetᶜ : Set V) = Nat.card (H.leafSetᶜ : Set W) :=
    Nat.card_congr e'.toEquiv
  refine and_congr hfin (and_congr e.isTree_iff ?_)
  split_ifs
  · exact iso_isMaChenTree_iff e'
  · refine and_congr_right fun _ ↦ or_congr (and_congr e'.isTree_iff (by rw [hcard]))
      (iso_isPathCoronaTree_iff e' (d - 1))

/-- The extremal tree family $\mathcal{F}_d'$ ($d \ge 2$) for $\gamma_d(T) \le (n - \ell) / d$. -/
def IsExtremalDomLeafTree {V : Type*} (T : SimpleGraph V) (d : ℕ) : Prop :=
  Finite V ∧ T.IsTree ∧
    if d = 2 then
      Nonempty (T.induce T.leafSetᶜ ≃g pathGraph 2) ∨
        IsPathCoronaTree (T.induce T.leafSetᶜ) 1
    else IsExtremalLeafTree T d

lemma isExtremalDomLeafTree_iff {V : Type*} (T : SimpleGraph V) (d : ℕ) :
    IsExtremalDomLeafTree T d ↔ (Finite V ∧ T.IsTree ∧
      if d = 2 then
        Nonempty (T.induce T.leafSetᶜ ≃g pathGraph 2) ∨
          IsPathCoronaTree (T.induce T.leafSetᶜ) 1
      else IsExtremalLeafTree T d) := by
  unfold IsExtremalDomLeafTree; rfl

end MaChenAndLeafFamilies

/-! ### 4. Pendant Path Support Vertices and Subdivided Double Stars -/

section PathSupport

variable {V : Type*}

/-- A neighbor `u` of `v` in `T` realizes a pendant path $P_k$ ($1 \le k$) attached to `v` if
the bridge branch `T.bridgeReachSet u v` induces a copy of `pathGraph k` sending `u` to endpoint
`0`. -/
def IsAttachedPath (T : SimpleGraph V) (v u : V) (k : ℕ) : Prop :=
  1 ≤ k ∧ T.Adj v u ∧
    ∃ e : T.induce (T.bridgeReachSet u v) ≃g pathGraph k,
      (e ⟨u, T.self_mem_bridgeReachSet u v⟩).val = 0

lemma isAttachedPath_iff (T : SimpleGraph V) (v u : V) (k : ℕ) :
    IsAttachedPath T v u k ↔ (1 ≤ k ∧ T.Adj v u ∧
      ∃ e : T.induce (T.bridgeReachSet u v) ≃g pathGraph k,
        (e ⟨u, T.self_mem_bridgeReachSet u v⟩).val = 0) := by
  unfold IsAttachedPath; rfl

/-- Vertex `v` is a **$P_k$-support vertex** of `T` if some pendant path $P_k$ is attached to
`v`. -/
def IsPathSupportVertex (T : SimpleGraph V) (k : ℕ) (v : V) : Prop :=
  ∃ u : V, IsAttachedPath T v u k

lemma isPathSupportVertex_iff (T : SimpleGraph V) (k : ℕ) (v : V) :
    IsPathSupportVertex T k v ↔ ∃ u : V, IsAttachedPath T v u k := by
  unfold IsPathSupportVertex; rfl

/-- Vertex `v` is a **$(P_i, P_j)$-support vertex** of `T` if two distinct neighbors of `v` host
attached pendant paths of orders `i` and `j`. -/
def IsDoublePathSupportVertex (T : SimpleGraph V) (i j : ℕ) (v : V) : Prop :=
  ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ IsAttachedPath T v u₁ i ∧ IsAttachedPath T v u₂ j

lemma isDoublePathSupportVertex_iff (T : SimpleGraph V) (i j : ℕ) (v : V) :
    IsDoublePathSupportVertex T i j v ↔
      ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ IsAttachedPath T v u₁ i ∧ IsAttachedPath T v u₂ j := by
  unfold IsDoublePathSupportVertex; rfl

/-- `IsPathSupportVertex T 1 v` coincides with the standard `T.IsSupportVertex v`. -/
theorem isPathSupportVertex_one_iff_isSupportVertex (T : SimpleGraph V) (v : V) :
    IsPathSupportVertex T 1 v ↔ T.IsSupportVertex v := by
  simp only [isPathSupportVertex_iff, isAttachedPath_iff, isSupportVertex_iff]
  refine ⟨fun ⟨u, _, hvu, ⟨e, _⟩⟩ ↦ ⟨u, hvu, ?_⟩, fun ⟨u, hvu, hu⟩ ↦ ?_⟩
  · refine ⟨v, hvu.symm, fun w hw ↦ ?_⟩
    by_contra hwv
    have hmem : w ∈ T.bridgeReachSet u v := mem_bridgeReachSet.mpr <|
      reachable_deleteEdges_iff_exists_walk.mpr ⟨Walk.cons hw Walk.nil, by
        simp [Ne.symm hwv, hvu.ne]⟩
    have heq : (⟨w, hmem⟩ : T.bridgeReachSet u v) = ⟨u, T.self_mem_bridgeReachSet u v⟩ :=
      e.injective (Subsingleton.elim _ _)
    exact hw.ne.symm (congrArg Subtype.val heq)
  · have hbr_set : T.bridgeReachSet u v = {u} := Set.ext fun w ↦ by
      refine ⟨fun hw ↦ ?_, fun h ↦ h ▸ T.self_mem_bridgeReachSet u v⟩
      obtain ⟨p, hp⟩ := reachable_deleteEdges_iff_exists_walk.mp (mem_bridgeReachSet.mp hw)
      cases p with
      | nil => rfl
      | @cons _ w' _ hadj _ =>
          have hw' : w' = v := hu.eq_of_adj hadj hvu.symm
          subst hw'
          exact False.elim (hp (by simp))
    let e : T.induce (T.bridgeReachSet u v) ≃g pathGraph 1 :=
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ ⟨u, T.self_mem_bridgeReachSet u v⟩
        left_inv := fun ⟨w, hw⟩ ↦ Subtype.ext (by rw [hbr_set] at hw; exact hw.symm)
        right_inv := fun j ↦ (Fin.eq_zero j).symm
        map_rel_iff' := fun {a b} ↦ by
          have ha : a.1 = u := by simpa [hbr_set] using a.2
          have hb : b.1 = u := by simpa [hbr_set] using b.2
          change (pathGraph 1).Adj 0 0 ↔ T.Adj a.1 b.1
          rw [ha, hb]
          simp }
    exact ⟨u, le_rfl, hvu, ⟨e, rfl⟩⟩

/-- Joining the centers `.inl none` and `.inr none` of two uniform subdivided stars
`uniformSubdividedStar t₁ d` and `uniformSubdividedStar t₂ d` by an edge. -/
def subdividedDoubleStar (t₁ t₂ d : ℕ) :
    SimpleGraph (Option (Σ _ : Fin t₁, Fin d) ⊕ Option (Σ _ : Fin t₂, Fin d)) where
  Adj x y := match x, y with
    | .inl a, .inl b => (uniformSubdividedStar t₁ d).Adj a b
    | .inr a, .inr b => (uniformSubdividedStar t₂ d).Adj a b
    | .inl a, .inr b => a = none ∧ b = none
    | .inr a, .inl b => a = none ∧ b = none
  symm.symm x y h := by
    rcases x with a | a <;> rcases y with b | b
    · exact (uniformSubdividedStar t₁ d).adj_symm h
    · exact ⟨h.2, h.1⟩
    · exact ⟨h.2, h.1⟩
    · exact (uniformSubdividedStar t₂ d).adj_symm h
  loopless.irrefl x h := by
    rcases x with a | a
    · exact (uniformSubdividedStar t₁ d).loopless.irrefl a h
    · exact (uniformSubdividedStar t₂ d).loopless.irrefl a h

@[simp]
lemma subdividedDoubleStar_adj_inl_inl {t₁ t₂ d : ℕ} {a b : Option (Σ _ : Fin t₁, Fin d)} :
    (subdividedDoubleStar t₁ t₂ d).Adj (.inl a) (.inl b) ↔
      (uniformSubdividedStar t₁ d).Adj a b := Iff.rfl

@[simp]
lemma subdividedDoubleStar_adj_inr_inr {t₁ t₂ d : ℕ} {a b : Option (Σ _ : Fin t₂, Fin d)} :
    (subdividedDoubleStar t₁ t₂ d).Adj (.inr a) (.inr b) ↔
      (uniformSubdividedStar t₂ d).Adj a b := Iff.rfl

@[simp]
lemma subdividedDoubleStar_adj_inl_inr {t₁ t₂ d : ℕ} {a : Option (Σ _ : Fin t₁, Fin d)}
    {b : Option (Σ _ : Fin t₂, Fin d)} :
    (subdividedDoubleStar t₁ t₂ d).Adj (.inl a) (.inr b) ↔ a = none ∧ b = none := Iff.rfl

@[simp]
lemma subdividedDoubleStar_adj_inr_inl {t₁ t₂ d : ℕ} {a : Option (Σ _ : Fin t₂, Fin d)}
    {b : Option (Σ _ : Fin t₁, Fin d)} :
    (subdividedDoubleStar t₁ t₂ d).Adj (.inr a) (.inl b) ↔ a = none ∧ b = none := Iff.rfl

/-- The order of `subdividedDoubleStar t₁ t₂ d` is $d(t_1 + t_2) + 2$. -/
theorem card_subdividedDoubleStar (t₁ t₂ d : ℕ) :
    Fintype.card (Option (Σ _ : Fin t₁, Fin d) ⊕ Option (Σ _ : Fin t₂, Fin d)) =
      d * (t₁ + t₂) + 2 := by
  simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_sigma, Fintype.card_fin,
    Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

/-- `subdividedDoubleStar t₁ t₂ d` is a tree. -/
theorem isTree_subdividedDoubleStar (t₁ t₂ d : ℕ) : (subdividedDoubleStar t₁ t₂ d).IsTree := by
  have ht1 := isTree_subdividedStar t₁ (fun _ ↦ d)
  have ht2 := isTree_subdividedStar t₂ (fun _ ↦ d)
  have hreach_l : ∀ a, (subdividedDoubleStar t₁ t₂ d).Reachable (.inl a) (.inl none) := fun a ↦
    (ht1.connected a none).map ⟨Sum.inl, fun h ↦ subdividedDoubleStar_adj_inl_inl.mpr h⟩
  have hreach_r : ∀ b, (subdividedDoubleStar t₁ t₂ d).Reachable (.inr b) (.inr none) := fun b ↦
    (ht2.connected b none).map ⟨Sum.inr, fun h ↦ subdividedDoubleStar_adj_inr_inr.mpr h⟩
  have hmid : (subdividedDoubleStar t₁ t₂ d).Reachable (.inl none) (.inr none) :=
    Adj.reachable (subdividedDoubleStar_adj_inl_inr.mpr ⟨rfl, rfl⟩)
  refine ⟨(connected_iff _).mpr ⟨fun x y ↦ ?_, ⟨.inl none⟩⟩, ?_⟩
  · rcases x with a | a <;> rcases y with b | b
    · exact (hreach_l a).trans (hreach_l b).symm
    · exact ((hreach_l a).trans hmid).trans (hreach_r b).symm
    · exact ((hreach_r a).trans hmid.symm).trans (hreach_l b).symm
    · exact (hreach_r a).trans (hreach_r b).symm
  · rw [isAcyclic_iff_forall_adj_isBridge]
    rintro (a | a) (b | b) hab
    · have hbr := isAcyclic_iff_forall_adj_isBridge.mp ht1.isAcyclic hab
      rw [isBridge_iff]; rintro ⟨w⟩; apply (isBridge_iff.mp hbr)
      suffices ∀ {x y : Option (Σ _ : Fin t₁, Fin d) ⊕ Option (Σ _ : Fin t₂, Fin d)}
          (q : ((subdividedDoubleStar t₁ t₂ d).deleteEdges {s(.inl a, .inl b)}).Walk x y),
          ((uniformSubdividedStar t₁ d).deleteEdges {s(a, b)}).Reachable
            (Sum.elim id (fun _ ↦ none) x) (Sum.elim id (fun _ ↦ none) y) from this w
      intro x y q
      induction q with
      | nil => exact .refl _
      | @cons p₁ p₂ _ hstep _ ih =>
          obtain ⟨hadj', hne'⟩ := deleteEdges_adj.mp hstep
          rcases p₁ with a₁ | _ <;> rcases p₂ with a₂ | _
          · have hne'' : s(a₁, a₂) ∉ ({s(a, b)} : Set (Sym2 _)) := fun heq ↦ hne' <| by
              rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq ⊢
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
            exact (Adj.reachable (deleteEdges_adj.mpr
              ⟨subdividedDoubleStar_adj_inl_inl.mp hadj', hne''⟩)).trans ih
          · obtain ⟨rfl, _⟩ := hadj'; exact ih
          · obtain ⟨_, rfl⟩ := hadj'; exact ih
          · exact ih
    · obtain ⟨rfl, rfl⟩ := hab
      exact isBridge_of_mem_cut
        {x : Option (Σ _ : Fin t₁, Fin d) ⊕ Option (Σ _ : Fin t₂, Fin d) | x.isLeft}
        rfl (by simp) fun x hx y hy hxy ↦ by
        rcases x with a' | _ <;> rcases y with _ | b' <;> simp_all
    · obtain ⟨rfl, rfl⟩ := hab
      rw [Sym2.eq_swap]
      exact isBridge_of_mem_cut
        {x : Option (Σ _ : Fin t₁, Fin d) ⊕ Option (Σ _ : Fin t₂, Fin d) | x.isLeft}
        rfl (by simp) fun x hx y hy hxy ↦ by
        rcases x with a' | _ <;> rcases y with _ | b' <;> simp_all
    · have hbr := isAcyclic_iff_forall_adj_isBridge.mp ht2.isAcyclic hab
      rw [isBridge_iff]; rintro ⟨w⟩; apply (isBridge_iff.mp hbr)
      suffices ∀ {x y : Option (Σ _ : Fin t₁, Fin d) ⊕ Option (Σ _ : Fin t₂, Fin d)}
          (q : ((subdividedDoubleStar t₁ t₂ d).deleteEdges {s(.inr a, .inr b)}).Walk x y),
          ((uniformSubdividedStar t₂ d).deleteEdges {s(a, b)}).Reachable
            (Sum.elim (fun _ ↦ none) id x) (Sum.elim (fun _ ↦ none) id y) from this w
      intro x y q
      induction q with
      | nil => exact .refl _
      | @cons p₁ p₂ _ hstep _ ih =>
          obtain ⟨hadj', hne'⟩ := deleteEdges_adj.mp hstep
          rcases p₁ with _ | a₁ <;> rcases p₂ with _ | a₂
          · exact ih
          · obtain ⟨_, rfl⟩ := hadj'; exact ih
          · obtain ⟨rfl, _⟩ := hadj'; exact ih
          · have hne'' : s(a₁, a₂) ∉ ({s(a, b)} : Set (Sym2 _)) := fun heq ↦ hne' <| by
              rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq ⊢
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
            exact (Adj.reachable (deleteEdges_adj.mpr
              ⟨subdividedDoubleStar_adj_inr_inr.mp hadj', hne''⟩)).trans ih

end PathSupport

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

/-- Positive witness: `pathGraph 4` belongs to $\mathcal{T}_1$ (as $P_2 \circ P_1$). -/
theorem witness_pathGraph_four_in_T1 : IsPathCoronaTree (pathGraph 4) 1 := by
  refine ⟨le_rfl, 2, pathGraph 2, le_rfl, isTree_pathGraph.mpr (by decide), ⟨?_⟩⟩
  refine { toFun := fun
            | 0 => .inr (0, 0) | 1 => .inl 0 | 2 => .inl 1 | 3 => .inr (1, 0)
           invFun := fun
            | .inl 0 => 1 | .inl 1 => 2 | .inr (0, _) => 0 | .inr (1, _) => 3
           left_inv := fun i ↦ by fin_cases i <;> rfl
           right_inv := fun
            | .inl 0 | .inl 1 => rfl
            | .inr (0, k) | .inr (1, k) => by rw [Fin.eq_zero k]
           map_rel_iff' := fun {a b} ↦ by fin_cases a <;> fin_cases b <;> simp [pathGraph_adj] }

/-- Negative witness: `pathGraph 2` is NOT in $\mathcal{T}_d$ for any $d \ge 1$. -/
theorem witness_pathGraph_two_not_in_Td (d : ℕ) : ¬ IsPathCoronaTree (pathGraph 2) d := by
  rintro ⟨hd, m, H, hm, _, ⟨e⟩⟩
  have hcard : Fintype.card (Fin 2) = Fintype.card (Fin m ⊕ (Fin m × Fin d)) :=
    Fintype.card_congr e.toEquiv
  rw [Fintype.card_fin, card_pathCorona, Fintype.card_fin] at hcard
  nlinarith

/-- Positive witness: `pathCorona (pathGraph 2) 2` (which is $P_6$) belongs to $\mathcal{B}_2$. -/
theorem witness_pathCorona_two_two_in_B2 : IsBipartitePathCorona (pathCorona (pathGraph 2) 2) 2 :=
  ⟨le_rfl, 2, pathGraph 2, (isTree_pathGraph.mpr (by decide)).isBipartite, ⟨Iso.refl⟩⟩

end Witnesses

end Papers.arxiv_2508_12804
