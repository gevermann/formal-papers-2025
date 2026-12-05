module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Keevash, Peleg Michaeli, "A
   generalised Ramsey--Turán problem for matchings", arXiv:2509.10679 (v1),
   https://arxiv.org/abs/2509.10679. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10679.Defs

import Mathlib.Tactic.FinCases

/-!
# Clique-Cone Graphs and Extremal Constructions

This module formalizes clique-cone graphs $G_{n,x,y}$, their $K_\ell$ copy-count polynomial
$\varphi_{\ell,n}(x,y)$, their exact matching number, and the sparse and dense lower-bound
constructions from Section 1 of Peter Keevash and Peleg Michaeli, *"A generalised Ramsey–Turán
problem for matchings"* (`arXiv:2509.10679v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2509.10679».IsCliqueConeGraph`, `Papers.«arxiv-2509.10679».cliqueConeGraph`:
  abstract clique-cone predicate and canonical $n$-vertex clique-cone graph $G_{n,x,y}$.
* `Papers.«arxiv-2509.10679».cliqueConeGraphIsoExtremalJoinClique`: isomorphism with
  `SimpleGraph.extremalJoinClique`.
* `Papers.«arxiv-2509.10679».cliqueConePhi`,
  `Papers.«arxiv-2509.10679».copyCount_cliqueConeGraph_eq_cliqueConePhi`: $\varphi_{\ell,n}(x,y)$
  and equation `(eq:phi)`.
* `Papers.«arxiv-2509.10679».maxMatchingSize_cliqueConeGraph`: exact matching number
  $\nu(G_{n,x,y}) = \min(y + \lfloor x/2 \rfloor, \lfloor n/2 \rfloor)$.
* `Papers.«arxiv-2509.10679».not_isEdgeRamsey_cliqueConeGraph_sparse`,
  `Papers.«arxiv-2509.10679».not_isEdgeRamsey_cliqueConeGraph_dense`: sparse and dense
  $\mathbf{t} K_2$-free colourings.

## Source correspondence

* `monomatch.tex:443-460` (`\label{eq:phi}`) — $G_{n,x,y}$ and $\varphi_{\ell,n}(x,y)$.
* `monomatch.tex:530-562` — sparse and dense extremal lower-bound constructions.
* `monomatch.tex:2556` (proof of Claim 4.1) — exact matching number
  `maxMatchingSize_cliqueConeGraph` proves $\nu(G_{n,x,y}) = \min(y + \lfloor x/2 \rfloor,
  \lfloor n/2 \rfloor)$, equalling $y + \lfloor x/2 \rfloor$ when
  $2(y + \lfloor x/2 \rfloor) \le n$. See `Papers/arxiv-2509.10679/README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2509_10679

open SimpleGraph
open scoped BigOperators

/-! ### Clique-Cone Graphs $G_{n,x,y}$ and Copy-Count Polynomial $\varphi_{\ell,n}(x,y)$ -/

/-- A graph $G$ is a **clique-cone graph** with clique set $X$ and cone set $Y$ if $X$ and $Y$ are
disjoint and $\{u, v\}$ is an edge of $G$ iff $u \neq v$ and either $u, v \in X$ or
$\{u, v\} \cap Y \neq \varnothing$. -/
def IsCliqueConeGraph {V : Type*} (G : SimpleGraph V) (X Y : Finset V) : Prop :=
  Disjoint X Y ∧ ∀ u v : V, G.Adj u v ↔ u ≠ v ∧ ((u ∈ X ∧ v ∈ X) ∨ u ∈ Y ∨ v ∈ Y)

@[simp, grind =]
theorem isCliqueConeGraph_iff {V : Type*} {G : SimpleGraph V} {X Y : Finset V} :
    IsCliqueConeGraph G X Y ↔
      Disjoint X Y ∧ ∀ u v : V, G.Adj u v ↔ u ≠ v ∧ ((u ∈ X ∧ v ∈ X) ∨ u ∈ Y ∨ v ∈ Y) := by
  rw [IsCliqueConeGraph]

/-- The canonical $n$-vertex clique-cone graph $G_{n,x,y}$ on `Fin n`, with cone set
$\{0, \dots, y-1\}$, clique set $\{y, \dots, y+x-1\}$, and isolated vertices
$\{y+x, \dots, n-1\}$. -/
def cliqueConeGraph (n x y : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u.1 < y + x ∧ v.1 < y + x ∧ y ≤ u.1 ∧ y ≤ v.1) ∨ u.1 < y ∨ v.1 < y)
  symm := ⟨fun u v ↦ by
    rintro ⟨hne, ⟨hu1, hv1, hu2, hv2⟩ | hu | hv⟩
    · exact ⟨hne.symm, Or.inl ⟨hv1, hu1, hv2, hu2⟩⟩
    · exact ⟨hne.symm, Or.inr (Or.inr hu)⟩
    · exact ⟨hne.symm, Or.inr (Or.inl hv)⟩⟩
  loopless := ⟨fun u h ↦ h.1 rfl⟩

theorem cliqueConeGraph_def (n x y : ℕ) :
    (cliqueConeGraph n x y).Adj = fun u v ↦
      u ≠ v ∧ ((u.1 < y + x ∧ v.1 < y + x ∧ y ≤ u.1 ∧ y ≤ v.1) ∨ u.1 < y ∨ v.1 < y) := by
  rw [cliqueConeGraph]

@[simp, grind =]
theorem cliqueConeGraph_adj {n x y : ℕ} {u v : Fin n} :
    (cliqueConeGraph n x y).Adj u v ↔
      u ≠ v ∧ ((u.1 < y + x ∧ v.1 < y + x ∧ y ≤ u.1 ∧ y ≤ v.1) ∨ u.1 < y ∨ v.1 < y) := by
  rw [cliqueConeGraph]

instance instDecidableRelCliqueConeGraphAdj (n x y : ℕ) :
    DecidableRel (cliqueConeGraph n x y).Adj := fun u v ↦ by
  rw [cliqueConeGraph_adj]; infer_instance

/-- The clique vertex set $\{y, \dots, y + x - 1\}$ of `cliqueConeGraph n x y`. -/
def cliqueConeCliqueSet (n x y : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun u : Fin n ↦ y ≤ u.1 ∧ u.1 < y + x

/-- The cone vertex set $\{0, \dots, y - 1\}$ of `cliqueConeGraph n x y`. -/
def cliqueConeConeSet (n y : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun u : Fin n ↦ u.1 < y

@[simp, grind =]
theorem mem_cliqueConeCliqueSet {n x y : ℕ} {u : Fin n} :
    u ∈ cliqueConeCliqueSet n x y ↔ y ≤ u.1 ∧ u.1 < y + x := by
  simp [cliqueConeCliqueSet]

@[simp, grind =]
theorem mem_cliqueConeConeSet {n y : ℕ} {u : Fin n} :
    u ∈ cliqueConeConeSet n y ↔ u.1 < y := by
  simp [cliqueConeConeSet]

theorem card_cliqueConeConeSet {n y : ℕ} (hy : y ≤ n) :
    (cliqueConeConeSet n y).card = y := by
  have hbij : (cliqueConeConeSet n y).card = (Finset.univ : Finset (Fin y)).card := by
    refine Finset.card_bij (fun (u : Fin n) (hu : u ∈ cliqueConeConeSet n y) ↦
      (⟨u.1, mem_cliqueConeConeSet.mp hu⟩ : Fin y))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) ?_
    intro i _
    exact ⟨⟨i.1, i.2.trans_le hy⟩, mem_cliqueConeConeSet.mpr i.2, rfl⟩
  rw [hbij, Finset.card_fin]

theorem card_cliqueConeCliqueSet {n x y : ℕ} (hxy : x + y ≤ n) :
    (cliqueConeCliqueSet n x y).card = x := by
  have hbij : (cliqueConeCliqueSet n x y).card = (Finset.univ : Finset (Fin x)).card := by
    refine Finset.card_bij (fun (u : Fin n) (hu : u ∈ cliqueConeCliqueSet n x y) ↦
      (⟨u.1 - y, by have := mem_cliqueConeCliqueSet.mp hu; omega⟩ : Fin x))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun u₁ hu₁ u₂ hu₂ h ↦ ?_) ?_
    · have h1 := mem_cliqueConeCliqueSet.mp hu₁
      have h2 := mem_cliqueConeCliqueSet.mp hu₂
      have hm := Fin.mk.inj h
      exact Fin.ext (by omega)
    · intro i _
      refine ⟨⟨y + i.1, by omega⟩,
        mem_cliqueConeCliqueSet.mpr (by dsimp only; exact ⟨by omega, by omega⟩), ?_⟩
      exact Fin.ext (by dsimp; omega)
  rw [hbij, Finset.card_fin]

theorem isCliqueConeGraph_cliqueConeGraph (n x y : ℕ) :
    IsCliqueConeGraph (cliqueConeGraph n x y)
      (cliqueConeCliqueSet n x y) (cliqueConeConeSet n y) := by
  rw [isCliqueConeGraph_iff]
  refine ⟨Finset.disjoint_left.mpr fun u hu1 hu2 ↦ ?_, fun u v ↦ ?_⟩
  · rw [mem_cliqueConeCliqueSet] at hu1
    rw [mem_cliqueConeConeSet] at hu2
    omega
  · simp only [cliqueConeGraph_adj, mem_cliqueConeCliqueSet, mem_cliqueConeConeSet]
    tauto

/-- Every finite graph satisfying `IsCliqueConeGraph G X Y` is isomorphic to
`cliqueConeGraph (Fintype.card V) X.card Y.card`. -/
noncomputable def isoCliqueConeGraphOfIsCliqueConeGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} {X Y : Finset V} (hG : IsCliqueConeGraph G X Y) :
    G ≃g cliqueConeGraph (Fintype.card V) X.card Y.card := by
  classical
  rw [isCliqueConeGraph_iff] at hG
  let Z : Finset V := Finset.univ \ (X ∪ Y)
  have hXY : Disjoint X Y := hG.1
  have hcard : Y.card + X.card + Z.card = Fintype.card V := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (X ∪ Y))
    rw [Finset.card_univ, Finset.card_union_of_disjoint hXY] at h1
    dsimp only [Z] at h1 ⊢
    omega
  let eY : Y ≃ Fin Y.card := Y.equivFin
  let eX : X ≃ Fin X.card := X.equivFin
  let eZ : Z ≃ Fin Z.card := Z.equivFin
  let toFin : V → Fin (Fintype.card V) := fun u ↦
    if huY : u ∈ Y then
      ⟨(eY ⟨u, huY⟩).1, by have := (eY ⟨u, huY⟩).2; omega⟩
    else if huX : u ∈ X then
      ⟨Y.card + (eX ⟨u, huX⟩).1, by have := (eX ⟨u, huX⟩).2; omega⟩
    else
      have huZ : u ∈ Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, by simp [huX, huY]⟩
      ⟨Y.card + X.card + (eZ ⟨u, huZ⟩).1, by have := (eZ ⟨u, huZ⟩).2; omega⟩
  have hbij : Function.Bijective toFin := by
    refine (Fintype.bijective_iff_injective_and_card toFin).mpr ⟨?_, (Fintype.card_fin _).symm⟩
    intro u v huv
    dsimp only [toFin] at huv
    split_ifs at huv with huY hvY hvX huX hvY' hvX' hvY'' hvX''
    · exact congrArg Subtype.val (eY.injective (Fin.ext (Fin.mk.inj huv)))
    · have := (eY ⟨u, huY⟩).2; exfalso; have := Fin.mk.inj huv; omega
    · have := (eY ⟨u, huY⟩).2; exfalso; have := Fin.mk.inj huv; omega
    · have := (eY ⟨v, hvY'⟩).2; exfalso; have := Fin.mk.inj huv; omega
    · have h1 : (eX ⟨u, huX⟩).1 = (eX ⟨v, hvX'⟩).1 := by have := Fin.mk.inj huv; omega
      exact congrArg Subtype.val (eX.injective (Fin.ext h1))
    · have := (eX ⟨u, huX⟩).2; exfalso; have := Fin.mk.inj huv; omega
    · have := (eY ⟨v, hvY''⟩).2; exfalso; have := Fin.mk.inj huv; omega
    · have := (eX ⟨v, hvX''⟩).2; exfalso; have := Fin.mk.inj huv; omega
    · have huZ : u ∈ Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, by simp [huX, huY]⟩
      have hvZ : v ∈ Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, by simp [hvX'', hvY'']⟩
      have h1 : (eZ ⟨u, huZ⟩).1 = (eZ ⟨v, hvZ⟩).1 := by have := Fin.mk.inj huv; omega
      exact congrArg Subtype.val (eZ.injective (Fin.ext h1))
  refine ⟨Equiv.ofBijective toFin hbij, ?_⟩
  intro u v
  rw [hG.2, cliqueConeGraph_adj]
  simp only [Equiv.ofBijective_apply]
  have hYiff : ∀ w : V, (toFin w).1 < Y.card ↔ w ∈ Y := by
    intro w; dsimp only [toFin]
    split_ifs with hwY hwX
    · simp [(eY ⟨w, hwY⟩).2, hwY]
    · simp [hwY]
    · simp only [hwY, iff_false]; omega
  have hXiff : ∀ w : V, (Y.card ≤ (toFin w).1 ∧ (toFin w).1 < Y.card + X.card) ↔ w ∈ X := by
    intro w; dsimp only [toFin]
    split_ifs with hwY hwX
    · have hnotX : w ∉ X := Finset.disjoint_right.mp hXY hwY
      have := (eY ⟨w, hwY⟩).2
      simp only [hnotX, iff_false, not_and]
      omega
    · have := (eX ⟨w, hwX⟩).2
      simp only [hwX, iff_true]
      exact ⟨by omega, by omega⟩
    · simp only [hwX, iff_false, not_and]
      omega
  rw [hbij.1.ne_iff]
  constructor
  · rintro ⟨hne, (⟨hu1, hv1, hu2, hv2⟩ | hu | hv)⟩
    · exact ⟨hne, Or.inl ⟨(hXiff u).mp ⟨hu2, hu1⟩, (hXiff v).mp ⟨hv2, hv1⟩⟩⟩
    · exact ⟨hne, Or.inr (Or.inl ((hYiff u).mp hu))⟩
    · exact ⟨hne, Or.inr (Or.inr ((hYiff v).mp hv))⟩
  · rintro ⟨hne, (⟨huX, hvX⟩ | huY | hvY)⟩
    · obtain ⟨hu2, hu1⟩ := (hXiff u).mpr huX
      obtain ⟨hv2, hv1⟩ := (hXiff v).mpr hvX
      exact ⟨hne, Or.inl ⟨hu1, hv1, hu2, hv2⟩⟩
    · exact ⟨hne, Or.inr (Or.inl ((hYiff u).mpr huY))⟩
    · exact ⟨hne, Or.inr (Or.inr ((hYiff v).mpr hvY))⟩

/-- Canonical isomorphism between `cliqueConeGraph n x y` (for $x + y \le n$) and the shared
carrier `SimpleGraph.extremalJoinClique y x (n - x - y) 1`. -/
def cliqueConeGraphIsoExtremalJoinClique {n x y : ℕ} (hxy : x + y ≤ n) :
    cliqueConeGraph n x y ≃g SimpleGraph.extremalJoinClique y x (n - x - y) 1 := by
  let invF : Fin y ⊕ (Fin x ⊕ Σ _ : Fin (n - x - y), Fin 1) → Fin n := fun p ↦
    match p with
    | .inl i => ⟨i.1, by omega⟩
    | .inr (.inl j) => ⟨y + j.1, by omega⟩
    | .inr (.inr ⟨k, _⟩) => ⟨y + x + k.1, by omega⟩
  let toF : Fin n → Fin y ⊕ (Fin x ⊕ Σ _ : Fin (n - x - y), Fin 1) := fun u ↦
    if h1 : u.1 < y then .inl ⟨u.1, h1⟩
    else if h2 : u.1 < y + x then .inr (.inl ⟨u.1 - y, by omega⟩)
    else .inr (.inr ⟨⟨u.1 - y - x, by omega⟩, 0⟩)
  have hleft : Function.LeftInverse invF toF := by
    intro u; dsimp only [toF, invF]
    split_ifs with h1 h2
    · exact Fin.ext rfl
    · exact Fin.ext (by dsimp; omega)
    · exact Fin.ext (by dsimp; omega)
  have hright : Function.RightInverse invF toF := by
    rintro (i | (j | ⟨k, b⟩))
    · dsimp only [invF, toF]
      split_ifs with h1 h2
      · rfl
      · exact absurd i.2 h1
      · exact absurd i.2 h1
    · dsimp only [invF, toF]
      split_ifs with h1 h2
      · omega
      · congr 2; exact Fin.ext (by dsimp; omega)
      · omega
    · fin_cases b
      dsimp only [invF, toF]
      split_ifs with h1 h2
      · omega
      · omega
      · congr 2
        exact congrArg (fun k' ↦ (⟨k', 0⟩ : Σ _ : Fin (n - x - y), Fin 1))
          (Fin.ext (by dsimp; omega))
  have hadj : ∀ p q,
      (cliqueConeGraph n x y).Adj (invF p) (invF q) ↔
        (SimpleGraph.extremalJoinClique y x (n - x - y) 1).Adj p q := by
    rintro (i₁ | (j₁ | ⟨k₁, b₁⟩)) (i₂ | (j₂ | ⟨k₂, b₂⟩))
    · rw [extremalJoinClique_adj_inl, cliqueConeGraph_adj]
      dsimp only [invF]
      refine ⟨fun h he ↦ h.1 (by subst he; rfl),
        fun h ↦ ⟨fun he ↦ h (Fin.ext (Fin.mk.inj he)), Or.inr (Or.inl i₁.2)⟩⟩
    · simp only [extremalJoinClique_adj_inl_inr, cliqueConeGraph_adj, invF, iff_true]
      exact ⟨fun h ↦ by have := Fin.mk.inj h; omega, Or.inr (Or.inl i₁.2)⟩
    · simp only [extremalJoinClique_adj_inl_inr, cliqueConeGraph_adj, invF, iff_true]
      exact ⟨fun h ↦ by have := Fin.mk.inj h; omega, Or.inr (Or.inl i₁.2)⟩
    · simp only [extremalJoinClique_adj_inr_inl, cliqueConeGraph_adj, invF, iff_true]
      exact ⟨fun h ↦ by have := Fin.mk.inj h; omega, Or.inr (Or.inr i₂.2)⟩
    · rw [extremalJoinClique_adj_inr_inl_inr_inl, cliqueConeGraph_adj]
      dsimp only [invF]
      refine ⟨fun h heq ↦ h.1 (by subst heq; rfl),
        fun h ↦ ⟨fun he ↦ h (Fin.ext (by have := Fin.mk.inj he; omega)),
          Or.inl ⟨by omega, by omega, by omega, by omega⟩⟩⟩
    · simp only [not_extremalJoinClique_adj_inr_inl_inr_inr, cliqueConeGraph_adj, invF, iff_false]
      rintro ⟨_, ⟨_, hv1, _, _⟩ | hu | hv⟩ <;> omega
    · simp only [extremalJoinClique_adj_inr_inl, cliqueConeGraph_adj, invF, iff_true]
      exact ⟨fun h ↦ by have := Fin.mk.inj h; omega, Or.inr (Or.inr i₂.2)⟩
    · simp only [not_extremalJoinClique_adj_inr_inr_inr_inl, cliqueConeGraph_adj, invF, iff_false]
      rintro ⟨_, ⟨hu1, _, _, _⟩ | hu | hv⟩ <;> omega
    · fin_cases b₁; fin_cases b₂
      rw [extremalJoinClique_adj_inr_inr_inr_inr, cliqueConeGraph_adj]
      dsimp only [invF]
      constructor
      · rintro ⟨_, ⟨hu1, _, _, _⟩ | hu | hv⟩ <;> omega
      · rintro ⟨hne, hfst⟩
        exact absurd (congrArg (fun k' ↦ (⟨k', 0⟩ : Σ _ : Fin (n - x - y), Fin 1)) hfst) hne
  exact ({ toEquiv := ⟨invF, toF, hright, hleft⟩
           map_rel_iff' := fun {p q} ↦ hadj p q } :
    SimpleGraph.extremalJoinClique y x (n - x - y) 1 ≃g cliqueConeGraph n x y).symm

/-- The $K_\ell$ copy-count polynomial $\varphi_{\ell,n}(x,y) = \binom{x+y}{\ell} +
\binom{y}{\ell-1}(n - x - y)$. -/
def cliqueConePhi (ℓ n x y : ℕ) : ℕ :=
  (x + y).choose ℓ + y.choose (ℓ - 1) * (n - x - y)

theorem cliqueConePhi_def (ℓ n x y : ℕ) :
    cliqueConePhi ℓ n x y = (x + y).choose ℓ + y.choose (ℓ - 1) * (n - x - y) := by
  rw [cliqueConePhi]

@[simp, grind =]
theorem cliqueConePhi_apply (ℓ n x y : ℕ) :
    cliqueConePhi ℓ n x y = (x + y).choose ℓ + y.choose (ℓ - 1) * (n - x - y) := by
  rw [cliqueConePhi]

/-- For $\ell \ge 1$ and $x + y \le n$, the unlabelled $K_\ell$ copy count of $G_{n,x,y}$ equals
$\varphi_{\ell,n}(x,y)$. -/
theorem copyCount_cliqueConeGraph_eq_cliqueConePhi {ℓ n x y : ℕ} (hℓ : 1 ≤ ℓ)
    (hxy : x + y ≤ n) :
    (cliqueConeGraph n x y).copyCount (⊤ : SimpleGraph (Fin ℓ)) = cliqueConePhi ℓ n x y := by
  classical
  rw [copyCount_top_eq_card_cliqueFinset, cliqueConePhi_def]
  let X : Finset (Fin n) := cliqueConeCliqueSet n x y
  let Y : Finset (Fin n) := cliqueConeConeSet n y
  let XY : Finset (Fin n) := X ∪ Y
  let Z : Finset (Fin n) := Finset.univ \ XY
  have hXY_disj : Disjoint X Y :=
    (isCliqueConeGraph_iff.mp (isCliqueConeGraph_cliqueConeGraph n x y)).1
  have hXY_card : XY.card = x + y := by
    rw [Finset.card_union_of_disjoint hXY_disj, card_cliqueConeCliqueSet hxy,
      card_cliqueConeConeSet (by omega)]
  have hY_card : Y.card = y := card_cliqueConeConeSet (by omega)
  have hZ_card : Z.card = n - x - y := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ XY)
    rw [Finset.card_fin, hXY_card] at h1
    dsimp only [Z]; omega
  let A : Finset (Finset (Fin n)) := XY.powersetCard ℓ
  let PZ : Finset (Finset (Fin n) × Fin n) := Y.powersetCard (ℓ - 1) ×ˢ Z
  let B : Finset (Finset (Fin n)) := PZ.image fun p ↦ insert p.2 p.1
  have hY_sub_XY : Y ⊆ XY := Finset.subset_union_right
  have hAB_disj : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun s hsA hsB ↦ ?_
    rcases Finset.mem_image.mp hsB with ⟨⟨t, z⟩, htz, rfl⟩
    have hzZ : z ∈ Z := (Finset.mem_product.mp htz).2
    have hzXY : z ∈ XY := (Finset.mem_powersetCard.mp hsA).1 (Finset.mem_insert_self z t)
    exact (Finset.mem_sdiff.mp hzZ).2 hzXY
  have hEq : (cliqueConeGraph n x y).cliqueFinset ℓ = A ∪ B := by
    ext s
    rw [mem_cliqueFinset_iff, isNClique_iff]
    constructor
    · rintro ⟨hcl, hscard⟩
      by_cases hsXY : s ⊆ XY
      · exact Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨hsXY, hscard⟩)
      · obtain ⟨z, hzs, hznotXY⟩ := Finset.not_subset.mp hsXY
        have hzZ : z ∈ Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hznotXY⟩
        have hzge : y + x ≤ z.1 := by
          simp only [XY, X, Y, Finset.mem_union, mem_cliqueConeCliqueSet,
            mem_cliqueConeConeSet] at hznotXY
          omega
        have hsubY : s.erase z ⊆ Y := by
          intro u hu
          obtain ⟨huz, hus⟩ := Finset.mem_erase.mp hu
          have hadj := hcl hus hzs huz
          rw [cliqueConeGraph_adj] at hadj
          rcases hadj.2 with ⟨_, h2, _, _⟩ | huY | hzY
          · omega
          · exact mem_cliqueConeConeSet.mpr huY
          · omega
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨s.erase z, z⟩, ?_, ?_⟩)
        · refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsubY, ?_⟩, hzZ⟩
          rw [Finset.card_erase_of_mem hzs, hscard]
        · exact Finset.insert_erase hzs
    · intro hs
      rcases Finset.mem_union.mp hs with hsA | hsB
      · obtain ⟨hsXY, hscard⟩ := Finset.mem_powersetCard.mp hsA
        refine ⟨fun u hu v hv huv ↦ ?_, hscard⟩
        have hu' := hsXY hu; have hv' := hsXY hv
        simp only [XY, X, Y, Finset.mem_union, mem_cliqueConeCliqueSet,
          mem_cliqueConeConeSet] at hu' hv'
        rw [cliqueConeGraph_adj]
        refine ⟨huv, ?_⟩
        rcases hu' with ⟨h1, h2⟩ | h1
        · rcases hv' with ⟨h3, h4⟩ | h3
          · exact Or.inl ⟨h2, h4, h1, h3⟩
          · exact Or.inr (Or.inr h3)
        · exact Or.inr (Or.inl h1)
      · rcases Finset.mem_image.mp hsB with ⟨⟨t, z⟩, htz, rfl⟩
        obtain ⟨htY, hzZ⟩ := Finset.mem_product.mp htz
        obtain ⟨htsub, htcard⟩ := Finset.mem_powersetCard.mp htY
        have hznotY : z ∉ Y := fun h ↦ (Finset.mem_sdiff.mp hzZ).2 (hY_sub_XY h)
        have hznott : z ∉ t := fun h ↦ hznotY (htsub h)
        refine ⟨fun u hu v hv huv ↦ ?_, ?_⟩
        · rw [cliqueConeGraph_adj]
          refine ⟨huv, ?_⟩
          rcases Finset.mem_insert.mp hu with rfl | hut
          · rcases Finset.mem_insert.mp hv with rfl | hvt
            · exact absurd rfl huv
            · exact Or.inr (Or.inr (mem_cliqueConeConeSet.mp (htsub hvt)))
          · exact Or.inr (Or.inl (mem_cliqueConeConeSet.mp (htsub hut)))
        · rw [Finset.card_insert_of_notMem hznott, htcard]
          omega
  have hB_card : B.card = y.choose (ℓ - 1) * (n - x - y) := by
    have hinj : Set.InjOn (fun p : Finset (Fin n) × Fin n ↦ insert p.2 p.1)
        (PZ : Set (Finset (Fin n) × Fin n)) := by
      rintro ⟨t₁, z₁⟩ h₁ ⟨t₂, z₂⟩ h₂ heq
      dsimp only at heq
      obtain ⟨ht₁, hz₁⟩ := Finset.mem_product.mp (Finset.mem_coe.mp h₁)
      obtain ⟨ht₂, hz₂⟩ := Finset.mem_product.mp (Finset.mem_coe.mp h₂)
      have ht₁sub := (Finset.mem_powersetCard.mp ht₁).1
      have ht₂sub := (Finset.mem_powersetCard.mp ht₂).1
      have hz₁notY : z₁ ∉ Y := fun h ↦ (Finset.mem_sdiff.mp hz₁).2 (hY_sub_XY h)
      have hz₂notY : z₂ ∉ Y := fun h ↦ (Finset.mem_sdiff.mp hz₂).2 (hY_sub_XY h)
      have hz₁mem : z₁ ∈ insert z₂ t₂ := heq ▸ Finset.mem_insert_self z₁ t₁
      have hz₁₂ : z₁ = z₂ := by
        rcases Finset.mem_insert.mp hz₁mem with h | h
        · exact h
        · exact absurd (ht₂sub h) hz₁notY
      subst hz₁₂
      have hnt₁ : z₁ ∉ t₁ := fun h ↦ hz₁notY (ht₁sub h)
      have hnt₂ : z₁ ∉ t₂ := fun h ↦ hz₂notY (ht₂sub h)
      have heq' : (insert z₁ t₁).erase z₁ = (insert z₁ t₂).erase z₁ := congrArg (·.erase z₁) heq
      rw [Finset.erase_insert hnt₁, Finset.erase_insert hnt₂] at heq'
      exact Prod.ext heq' rfl
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_powersetCard,
      hY_card, hZ_card]
  have hA_card : A.card = (x + y).choose ℓ := by
    rw [Finset.card_powersetCard, hXY_card]
  rw [hEq, Finset.card_union_of_disjoint hAB_disj, hA_card, hB_card]

/-- Any finite graph satisfying `IsCliqueConeGraph G X Y` has $K_\ell$ copy count
$\varphi_{\ell, |V|}(|X|, |Y|)$ for $\ell \ge 1$. -/
theorem copyCount_eq_cliqueConePhi_of_isCliqueConeGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} {X Y : Finset V} (hG : IsCliqueConeGraph G X Y)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    G.copyCount (⊤ : SimpleGraph (Fin ℓ)) =
      cliqueConePhi ℓ (Fintype.card V) X.card Y.card := by
  classical
  have hxy : X.card + Y.card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint (isCliqueConeGraph_iff.mp hG).1]
    exact Finset.card_le_univ _
  rw [copyCount_iso_congr (isoCliqueConeGraphOfIsCliqueConeGraph hG) Iso.refl,
    copyCount_cliqueConeGraph_eq_cliqueConePhi hℓ hxy]

/-- Exact maximum matching size of $G_{n,x,y}$ for $x + y \le n$:
$\nu(G_{n,x,y}) = \min(y + \lfloor x/2 \rfloor, \lfloor n/2 \rfloor)$. -/
theorem maxMatchingSize_cliqueConeGraph {n x y : ℕ} (hxy : x + y ≤ n) :
    (cliqueConeGraph n x y).maxMatchingSize = min (y + x / 2) (n / 2) := by
  classical
  let X := cliqueConeCliqueSet n x y
  let Y := cliqueConeConeSet n y
  refine le_antisymm ?_ ?_
  · rw [Nat.le_min]
    refine ⟨?_, ?_⟩
    · rw [maxMatchingSize_le_iff]
      intro M hM
      let MY := M.filter fun e ↦ ∃ u ∈ Y, u ∈ e
      let MX := M \ MY
      have hsplit : MX.card + MY.card = M.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ M)
      have hMY_le : MY.card ≤ y := by
        let pickY : ∀ e : MY, Fin n := fun e ↦
          Classical.choose (Finset.mem_filter.mp e.2).2
        have hpick_mem : ∀ e : MY, pickY e ∈ Y ∧ pickY e ∈ e.1 := fun e ↦
          Classical.choose_spec (Finset.mem_filter.mp e.2).2
        have hinj : Function.Injective fun e : MY ↦ (⟨pickY e, (hpick_mem e).1⟩ : Y) := by
          intro e₁ e₂ heq
          have hv : pickY e₁ = pickY e₂ := congrArg Subtype.val heq
          have hm₂ : pickY e₁ ∈ e₂.1 := by rw [hv]; exact (hpick_mem e₂).2
          have heq_e := hM.eq_of_mem (Finset.mem_filter.mp e₁.2).1
            (Finset.mem_filter.mp e₂.2).1 (hpick_mem e₁).2 hm₂
          exact Subtype.ext heq_e
        have hcard := Fintype.card_le_of_injective _ hinj
        rw [Fintype.card_coe, Fintype.card_coe, card_cliqueConeConeSet (by omega)] at hcard
        exact hcard
      have hMX_le : MX.card ≤ x / 2 := by
        have hM_X : (cliqueConeGraph n x y).IsMatchingSet (MX : Set (Sym2 (Fin n))) :=
          hM.mono (Finset.coe_subset.mpr Finset.sdiff_subset)
        have hsubX : edgeMatchingVerts MX ⊆ X := by
          intro w hw
          rcases mem_edgeMatchingVerts_iff.mp hw with ⟨e, heMX, hwe⟩
          obtain ⟨heM, henotY⟩ := Finset.mem_sdiff.mp heMX
          have heG : e ∈ (cliqueConeGraph n x y).edgeSet := hM.1 heM
          induction e using Sym2.ind with | _ a b =>
          have hadj : (cliqueConeGraph n x y).Adj a b := heG
          have haY : a ∉ Y := fun ha ↦
            henotY (Finset.mem_filter.mpr ⟨heM, a, ha, Sym2.mem_mk_left a b⟩)
          have hbY : b ∉ Y := fun hb ↦
            henotY (Finset.mem_filter.mpr ⟨heM, b, hb, Sym2.mem_mk_right a b⟩)
          rw [mem_cliqueConeConeSet] at haY hbY
          rw [cliqueConeGraph_adj] at hadj
          rcases hadj.2 with ⟨ha1, hb1, ha2, hb2⟩ | ha | hb
          · rcases Sym2.mem_iff.mp hwe with rfl | rfl
            · exact mem_cliqueConeCliqueSet.mpr ⟨ha2, ha1⟩
            · exact mem_cliqueConeCliqueSet.mpr ⟨hb2, hb1⟩
          · exact absurd ha haY
          · exact absurd hb hbY
        have h2 := (hM_X.card_edgeMatchingVerts).symm.trans_le
          ((Finset.card_le_card hsubX).trans_eq (card_cliqueConeCliqueSet hxy))
        omega
      omega
    · have h2 := (cliqueConeGraph n x y).two_mul_maxMatchingSize_le_card
      rw [Fintype.card_fin] at h2
      omega
  · set k := min (y + x / 2) (n / 2)
    have hk1 : k ≤ y + x / 2 := Nat.min_le_left _ _
    have hk2 : 2 * k ≤ n := by have : k ≤ n / 2 := Nat.min_le_right _ _; omega
    set a := min y k
    set b := k - a
    have ha_le_y : a ≤ y := Nat.min_le_left y k
    have ha_le_k : a ≤ k := Nat.min_le_right y k
    have hab : a + b = k := by omega
    have hb_two : 2 * b ≤ x := by
      by_cases hky : k ≤ y
      · have : a = k := Nat.min_eq_right hky
        omega
      · have : a = y := Nat.min_eq_left (by omega)
        omega
    let fA : Fin a → Sym2 (Fin n) := fun j ↦
      s(⟨j.1, by have := j.2; omega⟩, ⟨n - 1 - j.1, by have := j.2; omega⟩)
    let fB : Fin b → Sym2 (Fin n) := fun r ↦
      s(⟨y + 2 * r.1, by have := r.2; omega⟩, ⟨y + 2 * r.1 + 1, by have := r.2; omega⟩)
    let MA : Finset (Sym2 (Fin n)) := Finset.univ.image fA
    let MB : Finset (Sym2 (Fin n)) := Finset.univ.image fB
    have hfA_mem : ∀ (j : Fin a) (v : Fin n), v ∈ fA j ↔ v.1 = j.1 ∨ v.1 = n - 1 - j.1 := by
      intro j v; simp [fA, Sym2.mem_iff, Fin.ext_iff]
    have hfB_mem : ∀ (r : Fin b) (v : Fin n),
        v ∈ fB r ↔ v.1 = y + 2 * r.1 ∨ v.1 = y + 2 * r.1 + 1 := by
      intro r v; simp [fB, Sym2.mem_iff, Fin.ext_iff]
    have hdisj_AB : ∀ (j : Fin a) (r : Fin b) (v : Fin n), v ∈ fA j → v ∈ fB r → False := by
      intro j r v hvA hvB
      have hj : j.1 < a := j.2
      have hr : r.1 < b := r.2
      have hay : a = y := by
        by_cases hky : k ≤ y
        · have : a = k := Nat.min_eq_right hky; omega
        · exact Nat.min_eq_left (by omega)
      rw [hfA_mem] at hvA; rw [hfB_mem] at hvB
      omega
    have hinjA : Function.Injective fA := by
      intro j₁ j₂ heq
      have hj1 := j₁.2; have hj2 := j₂.2
      have hm : (⟨j₁.1, by omega⟩ : Fin n) ∈ fA j₂ := by
        rw [← heq]; exact Sym2.mem_mk_left _ _
      rw [hfA_mem] at hm; dsimp only at hm; exact Fin.ext (by omega)
    have hinjB : Function.Injective fB := by
      intro r₁ r₂ heq
      have hr1 := r₁.2; have hr2 := r₂.2
      have hm : (⟨y + 2 * r₁.1, by omega⟩ : Fin n) ∈ fB r₂ := by
        rw [← heq]; exact Sym2.mem_mk_left _ _
      rw [hfB_mem] at hm; dsimp only at hm; exact Fin.ext (by omega)
    have hMAB_disj : Disjoint MA MB := by
      refine Finset.disjoint_left.mpr fun e heA heB ↦ ?_
      rcases Finset.mem_image.mp heA with ⟨j, _, rfl⟩
      rcases Finset.mem_image.mp heB with ⟨r, _, heq⟩
      have hmB : (⟨j.1, by have := j.2; omega⟩ : Fin n) ∈ fB r := by
        rw [heq]; exact Sym2.mem_mk_left _ _
      exact hdisj_AB j r ⟨j.1, by have := j.2; omega⟩ (Sym2.mem_mk_left _ _) hmB
    have hcardM : (MA ∪ MB).card = k := by
      rw [Finset.card_union_of_disjoint hMAB_disj, Finset.card_image_of_injective _ hinjA,
        Finset.card_image_of_injective _ hinjB, Finset.card_fin, Finset.card_fin, hab]
    have hMatch : (cliqueConeGraph n x y).IsMatchingSet
        ((MA ∪ MB : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) := by
      rw [isMatchingSet_iff]
      refine ⟨?_, ?_⟩
      · intro e he
        rcases Finset.mem_union.mp (Finset.mem_coe.mp he) with heA | heB
        · rcases Finset.mem_image.mp heA with ⟨j, _, rfl⟩
          have hj := j.2
          change (cliqueConeGraph n x y).Adj ⟨j.1, _⟩ ⟨n - 1 - j.1, _⟩
          rw [cliqueConeGraph_adj]
          dsimp only
          refine ⟨fun h ↦ by have := Fin.mk.inj h; omega, Or.inr (Or.inl (by omega))⟩
        · rcases Finset.mem_image.mp heB with ⟨r, _, rfl⟩
          have hr := r.2
          change (cliqueConeGraph n x y).Adj ⟨y + 2 * r.1, _⟩ ⟨y + 2 * r.1 + 1, _⟩
          rw [cliqueConeGraph_adj]
          dsimp only
          refine ⟨fun h ↦ by have := Fin.mk.inj h; omega,
            Or.inl ⟨by omega, by omega, by omega, by omega⟩⟩
      · intro e₁ he₁ e₂ he₂ hne
        rw [Set.disjoint_left]
        intro v hv₁ hv₂
        rw [SetLike.mem_coe] at hv₁ hv₂
        rcases Finset.mem_union.mp (Finset.mem_coe.mp he₁) with h1A | h1B <;>
          rcases Finset.mem_union.mp (Finset.mem_coe.mp he₂) with h2A | h2B
        · rcases Finset.mem_image.mp h1A with ⟨j₁, _, rfl⟩
          rcases Finset.mem_image.mp h2A with ⟨j₂, _, rfl⟩
          have hj1 := j₁.2; have hj2 := j₂.2
          rw [hfA_mem] at hv₁ hv₂
          have hj12 : j₁ = j₂ := Fin.ext (by omega)
          exact hne (congrArg fA hj12)
        · rcases Finset.mem_image.mp h1A with ⟨j₁, _, rfl⟩
          rcases Finset.mem_image.mp h2B with ⟨r₂, _, rfl⟩
          exact hdisj_AB j₁ r₂ v hv₁ hv₂
        · rcases Finset.mem_image.mp h1B with ⟨r₁, _, rfl⟩
          rcases Finset.mem_image.mp h2A with ⟨j₂, _, rfl⟩
          exact hdisj_AB j₂ r₁ v hv₂ hv₁
        · rcases Finset.mem_image.mp h1B with ⟨r₁, _, rfl⟩
          rcases Finset.mem_image.mp h2B with ⟨r₂, _, rfl⟩
          have hr1 := r₁.2; have hr2 := r₂.2
          rw [hfB_mem] at hv₁ hv₂
          have hr12 : r₁ = r₂ := Fin.ext (by omega)
          exact hne (congrArg fB hr12)
    rw [← hcardM]
    exact hMatch.card_le_maxMatchingSize

/-- When $2(y + \lfloor x/2 \rfloor) \le n$, $\nu(G_{n,x,y}) = y + \lfloor x/2 \rfloor$. -/
theorem maxMatchingSize_cliqueConeGraph_of_two_mul_le {n x y : ℕ} (hxy : x + y ≤ n)
    (h2 : 2 * (y + x / 2) ≤ n) :
    (cliqueConeGraph n x y).maxMatchingSize = y + x / 2 := by
  rw [maxMatchingSize_cliqueConeGraph hxy]
  omega

/-! ### Sparse and Dense Extremal Constructions -/

/-- **Sparse construction**: for $q \ge 1$, $\mathbf{t} \in \mathbb{N}_+^q$, and
$n \ge 1 + \Lambda_{\mathbf{t}}$, $G_{n, 1, \Lambda_{\mathbf{t}}} \not\to \mathbf{t} K_2$. -/
theorem not_isEdgeRamsey_cliqueConeGraph_sparse {q n : ℕ} (hq : 1 ≤ q)
    {t : Fin q → ℕ} (ht : ∀ i, 1 ≤ t i) (hn : 1 + matchingTargetExcess t ≤ n) :
    ¬ (cliqueConeGraph n 1 (matchingTargetExcess t)).IsEdgeRamsey (matchingTargetFam t) := by
  classical
  rw [not_isEdgeRamsey_matchingTargetFam_iff hq ht]
  let Λ := matchingTargetExcess t
  let G := cliqueConeGraph n 1 Λ
  let Y := cliqueConeConeSet n Λ
  have hYcard : Y.card ≤ ∑ i : Fin q, (t i - 1) := by
    rw [card_cliqueConeConeSet (by omega), ← matchingTargetExcess_def]
  obtain ⟨P, _, hYcov, hPcard⟩ := exists_finset_cover_card_le Y (fun i ↦ t i - 1) hYcard
  let c : Fin q → SimpleGraph (Fin n) := fun i ↦
    { Adj u v := G.Adj u v ∧ (u ∈ P i ∨ v ∈ P i)
      symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
      loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩ }
  refine ⟨c, ?_, fun i ↦ ?_⟩
  · rw [isMultiColoring_iff_adj]
    intro u v
    refine ⟨fun hadj ↦ ?_, fun ⟨i, hi⟩ ↦ hi.1⟩
    obtain ⟨hne, ⟨hu1, hv1, hu2, hv2⟩ | huY | hvY⟩ := cliqueConeGraph_adj.mp hadj
    · exact absurd (Fin.ext (by omega : u.1 = v.1)) hne
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (hYcov (mem_cliqueConeConeSet.mpr huY))
      exact ⟨i, hadj, Or.inl hi⟩
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (hYcov (mem_cliqueConeConeSet.mpr hvY))
      exact ⟨i, hadj, Or.inr hi⟩
  · refine (maxMatchingSize_le_card_of_isVertexCover (S := P i) ?_).trans (hPcard i)
    intro u v huv; exact huv.2

/-- **Dense construction**: for $q \ge 1$, $\mathbf{t} \in \mathbb{N}_+^q$, and
$n \ge \|\mathbf{t}\|_\infty + \Lambda_{\mathbf{t}}$,
$G_{n, 2\|\mathbf{t}\|_\infty - 1, \Lambda_{\mathbf{t}} - \|\mathbf{t}\|_\infty + 1}
\not\to \mathbf{t} K_2$. -/
theorem not_isEdgeRamsey_cliqueConeGraph_dense {q n : ℕ} (hq : 1 ≤ q)
    {t : Fin q → ℕ} (ht : ∀ i, 1 ≤ t i)
    (hn : matchingTargetMax t + matchingTargetExcess t ≤ n) :
    ¬ (cliqueConeGraph n (2 * matchingTargetMax t - 1)
        (matchingTargetExcess t + 1 - matchingTargetMax t)).IsEdgeRamsey
        (matchingTargetFam t) := by
  classical
  rw [not_isEdgeRamsey_matchingTargetFam_iff hq ht]
  obtain ⟨i₀, hi₀⟩ := exists_eq_matchingTargetMax hq t
  have hM1 : 1 ≤ matchingTargetMax t := one_le_matchingTargetMax hq ht
  have hMΛ : matchingTargetMax t - 1 ≤ matchingTargetExcess t :=
    matchingTargetMax_sub_one_le_matchingTargetExcess hq t
  set x := 2 * matchingTargetMax t - 1
  set y := matchingTargetExcess t + 1 - matchingTargetMax t
  have hxy : x + y ≤ n := by omega
  set G := cliqueConeGraph n x y
  set X := cliqueConeCliqueSet n x y
  set Y := cliqueConeConeSet n y
  let s : Fin q → ℕ := fun i ↦ if i = i₀ then 0 else t i - 1
  have hs_sum : Y.card ≤ ∑ i : Fin q, s i := by
    rw [card_cliqueConeConeSet (by omega)]
    have hsum : (∑ i : Fin q, s i) + (t i₀ - 1) = matchingTargetExcess t := by
      rw [matchingTargetExcess_def,
        ← Finset.sum_erase_add (Finset.univ : Finset (Fin q)) (fun i ↦ t i - 1)
          (Finset.mem_univ i₀),
        ← Finset.sum_erase_add (Finset.univ : Finset (Fin q)) s (Finset.mem_univ i₀)]
      simp only [s, ↓reduceIte, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [Finset.ne_of_mem_erase hj]
    rw [hi₀] at hsum; omega
  obtain ⟨P, _, hYcov, hPcard⟩ := exists_finset_cover_card_le Y s hs_sum
  let c : Fin q → SimpleGraph (Fin n) := fun i ↦
    if i = i₀ then
      { Adj u v := G.Adj u v ∧ u ∈ X ∧ v ∈ X
        symm := ⟨fun _ _ ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h3, h2⟩⟩
        loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩ }
    else
      { Adj u v := G.Adj u v ∧ (u ∈ P i ∨ v ∈ P i)
        symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
        loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩ }
  refine ⟨c, ?_, fun i ↦ ?_⟩
  · rw [isMultiColoring_iff_adj]
    intro u v
    refine ⟨fun hadj ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · obtain ⟨_, ⟨hu1, hv1, hu2, hv2⟩ | huY | hvY⟩ := cliqueConeGraph_adj.mp hadj
      · refine ⟨i₀, ?_⟩
        simp only [c, ↓reduceIte]
        exact ⟨hadj, mem_cliqueConeCliqueSet.mpr ⟨hu2, hu1⟩,
          mem_cliqueConeCliqueSet.mpr ⟨hv2, hv1⟩⟩
      · obtain ⟨i, _, hiP⟩ := Finset.mem_biUnion.mp (hYcov (mem_cliqueConeConeSet.mpr huY))
        have hii₀ : i ≠ i₀ := by
          intro h; subst h
          have hc0 : (P i).card ≤ 0 := by simpa [s] using hPcard i
          exact Finset.notMem_empty u (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc0) ▸ hiP)
        refine ⟨i, ?_⟩
        simp only [c, hii₀, ↓reduceIte]
        exact ⟨hadj, Or.inl hiP⟩
      · obtain ⟨i, _, hiP⟩ := Finset.mem_biUnion.mp (hYcov (mem_cliqueConeConeSet.mpr hvY))
        have hii₀ : i ≠ i₀ := by
          intro h; subst h
          have hc0 : (P i).card ≤ 0 := by simpa [s] using hPcard i
          exact Finset.notMem_empty v (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc0) ▸ hiP)
        refine ⟨i, ?_⟩
        simp only [c, hii₀, ↓reduceIte]
        exact ⟨hadj, Or.inr hiP⟩
    · dsimp only [c] at hi
      split_ifs at hi with h <;> exact hi.1
  · by_cases hii₀ : i = i₀
    · subst hii₀
      have hle : (c i).maxMatchingSize ≤ X.card / 2 :=
        maxMatchingSize_le_half_of_adj_mem fun u v huv ↦ by
          simp only [c, ↓reduceIte] at huv; exact huv.2
      rw [card_cliqueConeCliqueSet hxy] at hle
      rw [hi₀]; omega
    · have hle : (c i).maxMatchingSize ≤ (P i).card :=
        maxMatchingSize_le_card_of_isVertexCover (S := P i) fun u v huv ↦ by
          simp only [c, hii₀, ↓reduceIte] at huv; exact huv.2
      have hPs : (P i).card ≤ t i - 1 := by simpa [s, hii₀] using hPcard i
      exact hle.trans hPs

/-- For any $n \le \|\mathbf{t}\|_\infty + \Lambda_{\mathbf{t}}$ (with $q \ge 1$ and
$\mathbf{t} \in \mathbb{N}_+^q$), the complete graph $K_n$ satisfies
$K_n \not\to \mathbf{t} K_2$. -/
theorem not_isEdgeRamsey_top_of_le {q n : ℕ} (hq : 1 ≤ q) {t : Fin q → ℕ}
    (ht : ∀ i, 1 ≤ t i) (hn : n ≤ matchingTargetMax t + matchingTargetExcess t) :
    ¬ (⊤ : SimpleGraph (Fin n)).IsEdgeRamsey (matchingTargetFam t) := by
  let N := matchingTargetMax t + matchingTargetExcess t
  have hM1 : 1 ≤ matchingTargetMax t := one_le_matchingTargetMax hq ht
  have hMΛ : matchingTargetMax t - 1 ≤ matchingTargetExcess t :=
    matchingTargetMax_sub_one_le_matchingTargetExcess hq t
  have hdense := not_isEdgeRamsey_cliqueConeGraph_dense hq ht (le_refl N)
  have hTop : cliqueConeGraph N (2 * matchingTargetMax t - 1)
      (matchingTargetExcess t + 1 - matchingTargetMax t) = ⊤ := by
    ext u v
    rw [cliqueConeGraph_adj, top_adj]
    refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ?_⟩⟩
    have hu := u.2; have hv := v.2
    omega
  rw [hTop] at hdense
  intro hR
  have emb : Fin n ↪ Fin N := ⟨fun i ↦ ⟨i.1, i.2.trans_le hn⟩,
    fun i j h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hcont : (⊤ : SimpleGraph (Fin n)) ⊑ (⊤ : SimpleGraph (Fin N)) :=
    ⟨⟨⟨emb, fun {_ _} hne ↦ emb.injective.ne hne⟩, emb.injective⟩⟩
  exact hdense (hcont.isEdgeRamsey hR)

end Papers.arxiv_2509_10679
