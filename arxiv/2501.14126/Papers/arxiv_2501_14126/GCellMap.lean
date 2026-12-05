module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Islas, Benjamín A. Itzá Ortiz, Rocío
   Leonel, "Generalized cell maps", arXiv:2501.14126, https://arxiv.org/abs/2501.14126. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14126.WeakGCellMap

/-!
# g-Cell Maps (`arXiv:2501.14126`, Section 3)

This module formalizes Section 3 ("g-cell maps") of Carlos Islas, Benjamín A. Itzá-Ortiz, and
Rocío Leonel, *Generalized cell maps* (`main.tex`,
`arXiv:2501.14126`):

- `IsGCellMap`: set-valued g-cell maps `f : (Σ n, G.graph n) → Set (Σ k, H.graph k)`
  satisfying axioms (1)–(4) (`\label{def:gcellmap}`).
- `IsGCellMap.closeCells_of_same`: Lemma `\label{closecells}` (1a) showing that if
  `(x i, y i) ∈ r_i`, `a ∈ f ⟨i, x i⟩`, and `b ∈ f ⟨i, y i⟩`, then `a` and `b` are close.
- `IsGCellMap.closeCells_of_closeCells_nonempty`: sharp repaired version of Lemma
  `\label{closecells}` (1b) (`x_i` close to `y_j` with `i ≤ j` implies `a ∈ f x_i` and `b ∈ f y_j`
  are close provided `(f ⟨i, y i⟩ ∩ H_k).Nonempty`); the unguarded literal statement is refuted in
  `Papers.«arxiv-2501.14126».Examples`.
- `gcellMapOfLevelMaps` and `isGCellMap_gcellMapOfLevelMaps`: Proposition (lines 734–788),
  constructing a g-cell map `f(x) = ⋃ m ≤ i, {h_m^i(f_i(x))}` from a compatible sequence of
  relation-preserving level maps `f_i : G_i → H_i` (with 0-based `ℕ` indexing).
- `IsGCellMap.exists_weakGCellMap`, `IsGCellMap.exists_quotMap`, `IsGCellMap.inducedThread`,
  and `IsGCellMap.isWeakGCellMap_inducedThread_of_levelTrans`: Proposition `\label{prop:gcellmap}`
  (lines 790–890) and Corollary (lines 895–928). While existential weak g-cell map realization
  (`exists_weakGCellMap`) holds unconditionally and the paper's thread-selection `inducedThread`
  is a weak g-cell map whenever each level relation `(H.graph k).rel` is transitive (or diagonal
  slices are singletons), `Papers.«arxiv-2501.14126».Examples` shows that without levelwise
  transitivity `inducedThread` need not preserve `limitRel`.
- `IsGCellMap.continuous_inducedThread_and_quotMap`: Theorem (lines 962–1008), proving that an
  `UpperHemicontinuous` g-cell map with singleton slices `f(x_i) ∩ H_i` induces a continuous weak
  g-cell map $\overline{f}$ and hence a continuous quotient map $\widehat{\overline{f}}$.
- `quotMapLiftGCellMap` and `isGCellMap_quotMapLiftGCellMap`: sharp repaired realization of Theorem
  `\label{thm:last}` (lines 1012–1071) under projection surjectivity and the simplex-refinement
  hypothesis guaranteeing nonempty compact Hausdorff simplex slices (needed because the literal
  statement fails, as proved in `Papers.«arxiv-2501.14126».Examples`).

## Main declarations

* `Papers.«arxiv-2501.14126».IsGCellMap`, `isGCellMap_def`.
* `Papers.«arxiv-2501.14126».IsGCellMap.closeCells_of_same`,
  `IsGCellMap.closeCells_of_closeCells_nonempty`.
* `Papers.«arxiv-2501.14126».gcellMapOfLevelMaps`, `isGCellMap_gcellMapOfLevelMaps`.
* `Papers.«arxiv-2501.14126».IsGCellMap.exists_weakGCellMap`, `IsGCellMap.exists_quotMap`,
  `IsGCellMap.inducedThread`, `IsGCellMap.isWeakGCellMap_inducedThread_of_levelTrans`.
* `Papers.«arxiv-2501.14126».IsGCellMap.continuous_of_upperHemicontinuous_singleton`,
  `IsGCellMap.continuous_inducedThread_and_quotMap`.
* `Papers.«arxiv-2501.14126».quotMapLiftGCellMap`, `isGCellMap_quotMapLiftGCellMap`,
  `quotMapLiftGCellMap_inducedThread_quotMap_eq`.

## Source correspondence

* `main.tex` (`arXiv:2501.14126`):
  - Section 3 Definition (`\label{def:gcellmap}`, lines 648–697): `IsGCellMap`.
  - Section 3 Lemma (`\label{closecells}`, lines 702–730): `IsGCellMap.closeCells_of_same` (1a)
    and `IsGCellMap.closeCells_of_closeCells_nonempty` (repaired 1b).
  - Section 3 Proposition (lines 734–788): `gcellMapOfLevelMaps`,
    `isGCellMap_gcellMapOfLevelMaps`.
  - Section 3 Proposition (`\label{prop:gcellmap}`, lines 790–890) & Corollary (lines 895–928):
    `IsGCellMap.exists_weakGCellMap`, `IsGCellMap.exists_quotMap`, `IsGCellMap.inducedThread`,
    `IsGCellMap.isWeakGCellMap_inducedThread_of_levelTrans`.
  - Section 3 Theorem (lines 962–1008): `IsGCellMap.continuous_of_upperHemicontinuous_singleton`,
    `IsGCellMap.continuous_inducedThread_and_quotMap`.
  - Section 3 Theorem (`\label{thm:last}`, lines 1012–1071): `quotMapLiftGCellMap`,
    `isGCellMap_quotMapLiftGCellMap`, `quotMapLiftGCellMap_inducedThread_quotMap_eq`.
-/

@[expose] public section

open Filter Set

namespace Papers.arxiv_2501_14126

open Topology

universe u v

section GCellMapDef

/-- A set-valued g-cell map `f : (Σ n, G.graph n) → Set (Σ k, H.graph k)` between two inverse
sequences of cellular graphs:
1. Bonding preservation: `h_i^j` maps `f(x) ∩ H_j` into `f(x) ∩ H_i` for `i ≤ j`.
2. Refinement monotonicity along `G`: for `i ≤ j` and `x : G_j`, if `f ⟨i, g_i^j x⟩ ∩ H_k` is
   nonempty, then `f ⟨j, x⟩ ∩ H_k` is nonempty and contained in it.
3. Edge preservation: for `(x, y) ∈ r_i`, elements of `f ⟨i, x⟩ ∩ H_k` and `f ⟨i, y⟩ ∩ H_k` are
   `s_k`-related.
4. Compact nonempty thread slices: for every thread `x̄ ∈ G_∞` and every `k : ℕ`, there exists
   `i : ℕ` such that the `k`-slice of `f ⟨i, x̄ i⟩` is compact, Hausdorff, and nonempty. -/
structure IsGCellMap (G : CellularInverseSeq.{u}) (H : CellularInverseSeq.{v})
    (f : (Σ n, G.graph n) → Set (Σ k, H.graph k)) : Prop where
  /-- Axiom (1): bonding preservation `h_i^j(f(x) ∩ H_j) ⊆ f(x) ∩ H_i` for `i ≤ j`. -/
  bond_maps_slice : ∀ (x : Σ n, G.graph n) {i j : ℕ} (hij : i ≤ j) {y : H.graph j},
    ⟨j, y⟩ ∈ f x → ⟨i, H.bondingMap i j hij y⟩ ∈ f x
  /-- Axiom (2): if `f(g_i^j x) ∩ H_k ≠ ∅` (`i ≤ j`), then `∅ ≠ f(x) ∩ H_k ⊆ f(g_i^j x) ∩ H_k`. -/
  slice_nonempty_of_bond : ∀ {i j : ℕ} (hij : i ≤ j) (x : G.graph j) (k : ℕ),
    ({ a : H.graph k | ⟨k, a⟩ ∈ f ⟨i, G.bondingMap i j hij x⟩ }).Nonempty →
      ({ a : H.graph k | ⟨k, a⟩ ∈ f ⟨j, x⟩ }).Nonempty ∧
      { a : H.graph k | ⟨k, a⟩ ∈ f ⟨j, x⟩ } ⊆
        { a : H.graph k | ⟨k, a⟩ ∈ f ⟨i, G.bondingMap i j hij x⟩ }
  /-- Axiom (3): `r_i`-related inputs yield `s_k`-related outputs in each `H_k`. -/
  rel_of_mem_slice : ∀ {i k : ℕ} {x y : G.graph i} {a b : H.graph k},
    (G.graph i).rel x y → ⟨k, a⟩ ∈ f ⟨i, x⟩ → ⟨k, b⟩ ∈ f ⟨i, y⟩ → (H.graph k).rel a b
  /-- Axiom (4): for every thread `x̄ ∈ G_∞` and `k : ℕ`, some `i : ℕ` makes the `k`-slice of
  `f ⟨i, x̄ i⟩` compact, Hausdorff (in the subspace topology), and nonempty. -/
  exists_compact_t2_nonempty_slice : ∀ (x : InverseLimit G.toInverseSeq) (k : ℕ),
    ∃ i : ℕ,
      let S : Set (H.graph k) := { a : H.graph k | ⟨k, a⟩ ∈ f ⟨i, x i⟩ }
      IsCompact S ∧ T2Space S ∧ S.Nonempty

/-- Definitional unfolding of `IsGCellMap`. -/
lemma isGCellMap_def (G : CellularInverseSeq.{u}) (H : CellularInverseSeq.{v})
    (f : (Σ n, G.graph n) → Set (Σ k, H.graph k)) :
    IsGCellMap G H f ↔
      (∀ (x : Σ n, G.graph n) {i j : ℕ} (hij : i ≤ j) {y : H.graph j},
        ⟨j, y⟩ ∈ f x → ⟨i, H.bondingMap i j hij y⟩ ∈ f x) ∧
      (∀ {i j : ℕ} (hij : i ≤ j) (x : G.graph j) (k : ℕ),
        ({ a : H.graph k | ⟨k, a⟩ ∈ f ⟨i, G.bondingMap i j hij x⟩ }).Nonempty →
          ({ a : H.graph k | ⟨k, a⟩ ∈ f ⟨j, x⟩ }).Nonempty ∧
          { a : H.graph k | ⟨k, a⟩ ∈ f ⟨j, x⟩ } ⊆
            { a : H.graph k | ⟨k, a⟩ ∈ f ⟨i, G.bondingMap i j hij x⟩ }) ∧
      (∀ {i k : ℕ} {x y : G.graph i} {a b : H.graph k},
        (G.graph i).rel x y → ⟨k, a⟩ ∈ f ⟨i, x⟩ → ⟨k, b⟩ ∈ f ⟨i, y⟩ → (H.graph k).rel a b) ∧
      (∀ (x : InverseLimit G.toInverseSeq) (k : ℕ),
        ∃ i : ℕ,
          let S : Set (H.graph k) := { a : H.graph k | ⟨k, a⟩ ∈ f ⟨i, x i⟩ }
          IsCompact S ∧ T2Space S ∧ S.Nonempty) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

end GCellMapDef

namespace IsGCellMap

section CloseCellsLemmas

variable {G : CellularInverseSeq.{u}} {H : CellularInverseSeq.{v}}
variable {f : (Σ n, G.graph n) → Set (Σ k, H.graph k)}

/-- If `x_i, y_i ∈ G_i` satisfy `(x_i, y_i) ∈ r_i`, then any `a ∈ f ⟨i, x_i⟩` and
`b ∈ f ⟨i, y_i⟩` are close in `H`. -/
theorem closeCells_of_same (hf : IsGCellMap G H f)
    {i : ℕ} {x y : G.graph i} (hxy : (G.graph i).rel x y)
    {a b : Σ k, H.graph k} (ha : a ∈ f ⟨i, x⟩) (hb : b ∈ f ⟨i, y⟩) :
    H.CloseCells a.2 b.2 := by
  rcases a with ⟨j, a⟩
  rcases b with ⟨k, b⟩
  by_cases hjk : j ≤ k
  · rw [H.closeCells_iff_of_le hjk]
    exact hf.rel_of_mem_slice hxy ha (hf.bond_maps_slice ⟨i, y⟩ hjk hb)
  · have hkj : k ≤ j := Nat.le_of_not_le hjk
    rw [H.closeCells_iff_of_ge hkj]
    exact hf.rel_of_mem_slice hxy (hf.bond_maps_slice ⟨i, x⟩ hkj ha) hb

/-- If `i ≤ j`, `x_i` and `y_j` are close in `G`, `a ∈ f ⟨i, x_i⟩`, `b ∈ f ⟨j, y_j⟩`, and
`{ c : H_{b.1} | ⟨b.1, c⟩ ∈ f ⟨i, y_i⟩ }` is nonempty, then `a` and `b` are close in `H`. -/
theorem closeCells_of_closeCells_nonempty (hf : IsGCellMap G H f)
    {x y : InverseLimit G.toInverseSeq} {i j : ℕ} (hij : i ≤ j)
    (hclose : G.CloseCells (x i) (y j))
    {a b : Σ k, H.graph k} (ha : a ∈ f ⟨i, x i⟩) (hb : b ∈ f ⟨j, y j⟩)
    (hne : ({ c : H.graph b.1 | ⟨b.1, c⟩ ∈ f ⟨i, y i⟩ }).Nonempty) :
    H.CloseCells a.2 b.2 := by
  have hxy_i : (G.graph i).rel (x i) (y i) := by
    rw [G.closeCells_iff_of_le hij (x i) (y j)] at hclose
    simpa [G.bondingMap_def, InverseLimit.bondingMap_proj y hij] using hclose
  have hb_yi : b ∈ f ⟨i, y i⟩ := by
    have hne' : ({ c : H.graph b.1 | ⟨b.1, c⟩ ∈ f ⟨i, G.bondingMap i j hij (y j)⟩ }).Nonempty := by
      simpa [G.bondingMap_def, InverseLimit.bondingMap_proj y hij] using hne
    have hsub := (hf.slice_nonempty_of_bond hij (y j) b.1 hne').2
    have hb_slice : b.2 ∈ { c : H.graph b.1 | ⟨b.1, c⟩ ∈ f ⟨j, y j⟩ } := hb
    have hb' := hsub hb_slice
    simpa [G.bondingMap_def, InverseLimit.bondingMap_proj y hij] using hb'
  exact hf.closeCells_of_same hxy_i ha hb_yi

end CloseCellsLemmas

section InducedFromLevelMaps

/-- A family of relation-preserving level maps `f i : G_i → H_i` commuting with single-step
bonding maps induces `gcellMapOfLevelMaps G H f ⟨i, x⟩ = { ⟨m, h_m^i(f i x)⟩ | m ≤ i }`. -/
def gcellMapOfLevelMaps (G : CellularInverseSeq.{u}) (H : CellularInverseSeq.{v})
    (f : ∀ i : ℕ, G.graph i → H.graph i) (x : Σ i, G.graph i) : Set (Σ k, H.graph k) :=
  { p | ∃ h : p.1 ≤ x.1, p.2 = H.bondingMap p.1 x.1 h (f x.1 x.2) }

/-- Definitional unfolding of `gcellMapOfLevelMaps`. -/
lemma gcellMapOfLevelMaps_def (G : CellularInverseSeq.{u}) (H : CellularInverseSeq.{v})
    (f : ∀ i : ℕ, G.graph i → H.graph i) (x : Σ i, G.graph i) :
    gcellMapOfLevelMaps G H f x =
      { p | ∃ h : p.1 ≤ x.1, p.2 = H.bondingMap p.1 x.1 h (f x.1 x.2) } := rfl

/-- Membership characterization for `gcellMapOfLevelMaps`. -/
@[simp, grind =]
lemma mem_gcellMapOfLevelMaps_iff (G : CellularInverseSeq.{u}) (H : CellularInverseSeq.{v})
    (f : ∀ i : ℕ, G.graph i → H.graph i) (x : Σ i, G.graph i) (p : Σ k, H.graph k) :
    p ∈ gcellMapOfLevelMaps G H f x ↔ ∃ h : p.1 ≤ x.1, p.2 = H.bondingMap p.1 x.1 h (f x.1 x.2) :=
  Iff.rfl

private lemma levelMap_comm_bondingMap {G : CellularInverseSeq.{u}} {H : CellularInverseSeq.{v}}
    (f : ∀ i : ℕ, G.graph i → H.graph i)
    (hcomm : ∀ i : ℕ, f i ∘ G.bond i = H.bond i ∘ f (i + 1))
    {i j : ℕ} (hij : i ≤ j) (x : G.graph j) :
    f i (G.bondingMap i j hij x) = H.bondingMap i j hij (f j x) := by
  induction hij with
  | refl => simp
  | @step k hik ih =>
    rw [G.bondingMap_succ_right hik x, H.bondingMap_succ_right hik (f (k + 1) x)]
    have hstep := congrFun (hcomm k) x
    dsimp [Function.comp] at hstep
    rw [ih (G.bond k x), hstep]

/-- `gcellMapOfLevelMaps G H f` is a g-cell map whenever each `f i` preserves `r_i → s_i` and
commutes with the single-step bonding maps. -/
theorem isGCellMap_gcellMapOfLevelMaps (G : CellularInverseSeq.{u}) (H : CellularInverseSeq.{v})
    (f : ∀ i : ℕ, G.graph i → H.graph i)
    (hcomm : ∀ i : ℕ, f i ∘ G.bond i = H.bond i ∘ f (i + 1))
    (hrel : ∀ (i : ℕ) {x y : G.graph i},
      (G.graph i).rel x y → (H.graph i).rel (f i x) (f i y)) :
    IsGCellMap G H (gcellMapOfLevelMaps G H f) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨n, x⟩ i j hij y ⟨hjn, hy⟩
    refine ⟨le_trans hij hjn, ?_⟩
    dsimp only at hy ⊢
    rw [hy, H.bondingMap_comp hij hjn]
  · intro i j hij x k ⟨y, hki, hy⟩
    have hkj : k ≤ j := le_trans hki hij
    refine ⟨⟨H.bondingMap k j hkj (f j x), hkj, rfl⟩, fun z ⟨hkj', hz⟩ ↦ ?_⟩
    refine ⟨hki, ?_⟩
    dsimp only at hz ⊢
    rw [hz, levelMap_comm_bondingMap f hcomm hij x, H.bondingMap_comp hki hij]
  · rintro i k x y a b hxy ⟨hki, ha⟩ ⟨hki', hb⟩
    dsimp only at ha hb
    rw [ha, hb]
    exact H.map_rel_bondingMap hki (hrel i hxy)
  · intro x k
    refine ⟨k, ?_⟩
    have hslice : { a : H.graph k | ⟨k, a⟩ ∈ gcellMapOfLevelMaps G H f ⟨k, x k⟩ } =
        {f k (x k)} := by
      ext y
      simp [gcellMapOfLevelMaps]
    dsimp only
    rw [hslice]
    exact ⟨isCompact_singleton, inferInstance, Set.singleton_nonempty _⟩

end InducedFromLevelMaps

section InducedWeakFromGCellMap

variable {G : CellularInverseSeq.{u}} {H : CellularInverseSeq.{v}}
variable {f : (Σ n, G.graph n) → Set (Σ k, H.graph k)}

private lemma exists_strictMono_comp_monotone (α : ℕ → ℕ) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ Monotone (α ∘ k) := by
  classical
  by_cases hub : ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ M ≤ α n
  · let step : ℕ → ℕ := fun prev ↦ (hub (max prev (α prev) + 1)).choose
    have hstep_lt : ∀ prev, prev < step prev := fun prev ↦ by
      have h := (hub (max prev (α prev) + 1)).choose_spec
      exact lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left _ _)) h.1
    have hstep_val : ∀ prev, α prev < α (step prev) := fun prev ↦ by
      have h := (hub (max prev (α prev) + 1)).choose_spec
      exact lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_right _ _)) h.2
    let k : ℕ → ℕ := Nat.rec (step 0) (fun _ prev ↦ step prev)
    refine ⟨k, strictMono_nat_of_lt_succ fun n ↦ hstep_lt (k n),
      monotone_nat_of_le_succ fun n ↦ (hstep_val (k n)).le⟩
  · push Not at hub
    rcases hub with ⟨M, hM⟩
    have hlt : ∀ n ≥ M, α n < M := fun n hn ↦ hM n hn
    have hpigeon : ∃ c < M, Set.Infinite { n : ℕ | M ≤ n ∧ α n = c } := by
      by_contra hall
      push Not at hall
      have hfin : (⋃ c : Fin M, { n : ℕ | M ≤ n ∧ α n = c.1 }).Finite :=
        Set.finite_iUnion fun c ↦ hall c.1 c.2
      have hsub : Set.Ici M ⊆ ⋃ c : Fin M, { n : ℕ | M ≤ n ∧ α n = c.1 } :=
        fun n hn ↦ Set.mem_iUnion.mpr ⟨⟨α n, hlt n hn⟩, hn, rfl⟩
      have hici_fin : (Set.Ici M).Finite := hfin.subset hsub
      rcases hici_fin.bddAbove with ⟨B, hB⟩
      have hle : max M (B + 1) ≤ B := hB (le_max_left M (B + 1))
      omega
    rcases hpigeon with ⟨c, _, hinf⟩
    let next : ℕ → ℕ := fun n ↦ (hinf.exists_gt n).choose
    have hnext_spec : ∀ n, M ≤ next n ∧ α (next n) = c ∧ n < next n := fun n ↦ by
      have h := (hinf.exists_gt n).choose_spec
      exact ⟨h.1.1, h.1.2, h.2⟩
    let k : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next prev)
    refine ⟨k, strictMono_nat_of_lt_succ fun n ↦ (hnext_spec (k n)).2.2,
      monotone_nat_of_le_succ fun n ↦ ?_⟩
    have ha : ∀ r, α (k r) = c := fun r ↦ by
      cases r with
      | zero => exact (hnext_spec 0).2.1
      | succ r => exact (hnext_spec (k r)).2.1
    change α (k n) ≤ α (k (n + 1))
    rw [ha n, ha (n + 1)]

/-- Helper extracting an inverse-limit thread `y ∈ H_∞` from `IsGCellMap` via Eilenberg–Steenrod
compactness along a non-decreasing subsequence of witnessing indices `α_k`. Whenever every
diagonal slice `{ a : H_n | ⟨n, a⟩ ∈ f ⟨n, x n⟩ }` is already compact Hausdorff nonempty,
`k = id` and `m = id`. -/
theorem exists_thread_subseq_of_isGCellMap (hf : IsGCellMap G H f)
    (x : InverseLimit G.toInverseSeq) :
    ∃ (k m : ℕ → ℕ) (_ : StrictMono k) (_ : Monotone m) (y : InverseLimit H.toInverseSeq),
      (∀ r n, n ≤ r → ⟨n, y n⟩ ∈ f ⟨m r, x (m r)⟩) ∧
      ((∀ n : ℕ,
        let S : Set (H.graph n) := { a : H.graph n | ⟨n, a⟩ ∈ f ⟨n, x n⟩ }
        IsCompact S ∧ T2Space S ∧ S.Nonempty) → ∀ n : ℕ, ⟨n, y n⟩ ∈ f ⟨n, x n⟩) := by
  classical
  by_cases hself : ∀ n : ℕ,
      let S : Set (H.graph n) := { a : H.graph n | ⟨n, a⟩ ∈ f ⟨n, x n⟩ }
      IsCompact S ∧ T2Space S ∧ S.Nonempty
  · let K : InverseSeq.{v} :=
      { obj r := { a : H.graph r // ⟨r, a⟩ ∈ f ⟨r, x r⟩ }
        bond r z := by
          refine ⟨H.bond r z.1, ?_⟩
          have h1 : ⟨r, H.bondingMap r (r + 1) (Nat.le_succ r) z.1⟩ ∈ f ⟨r + 1, x (r + 1)⟩ :=
            hf.bond_maps_slice ⟨r + 1, x (r + 1)⟩ (Nat.le_succ r) z.2
          rw [H.bondingMap_succ] at h1
          have hproj : G.bondingMap r (r + 1) (Nat.le_succ r) (x (r + 1)) = x r :=
            InverseLimit.bondingMap_proj x (Nat.le_succ r)
          have hne_r : ({ a : H.graph r |
              ⟨r, a⟩ ∈ f ⟨r, G.bondingMap r (r + 1) (Nat.le_succ r) (x (r + 1))⟩ }).Nonempty := by
            rw [hproj]
            exact (hself r).2.2
          have h2 := (hf.slice_nonempty_of_bond (Nat.le_succ r) (x (r + 1)) r hne_r).2 h1
          rw [hproj] at h2
          exact h2 }
    have hcomp : ∀ r, CompactSpace (K.obj r) := fun r ↦
      isCompact_iff_compactSpace.mp (hself r).1
    have ht2 : ∀ r, T2Space (K.obj r) := fun r ↦ (hself r).2.1
    have hne : ∀ r, Nonempty (K.obj r) := fun r ↦ (hself r).2.2.coe_sort
    have hcont : ∀ r, Continuous (K.bond r) := fun r ↦
      ((H.continuous_bond r).comp continuous_subtype_val).subtype_mk _
    obtain ⟨z⟩ := InverseLimit.nonempty_of_compact_t2 hcont
    let y : InverseLimit H.toInverseSeq :=
      ⟨fun n ↦ (z n).1, fun n ↦ congrArg Subtype.val (InverseLimit.bond_proj z n)⟩
    refine ⟨id, id, strictMono_id, monotone_id, y, ?_, ?_⟩
    · intro r n hnr
      have h := hf.bond_maps_slice ⟨r, x r⟩ hnr (z r).2
      have hbond : H.bondingMap n r hnr (z r).1 = y n := by
        clear h
        induction hnr with
        | refl => simp [y]
        | @step q hnq ih =>
          rw [H.bondingMap_succ_right hnq (z (q + 1)).1]
          have hzstep : H.bond q (z (q + 1)).1 = (z q).1 :=
            congrArg Subtype.val (InverseLimit.bond_proj z q)
          rw [hzstep]
          exact ih
      rwa [hbond] at h
    · intro _ n
      exact (z n).2
  · let α : ℕ → ℕ := fun n ↦ (hf.exists_compact_t2_nonempty_slice x n).choose
    have hα : ∀ n,
        let S : Set (H.graph n) := { a : H.graph n | ⟨n, a⟩ ∈ f ⟨α n, x (α n)⟩ }
        IsCompact S ∧ T2Space S ∧ S.Nonempty :=
      fun n ↦ (hf.exists_compact_t2_nonempty_slice x n).choose_spec
    obtain ⟨k, hk, hm⟩ := exists_strictMono_comp_monotone α
    let m : ℕ → ℕ := α ∘ k
    let Kseq : InverseSeq.{v} :=
      { obj r := { a : H.graph (k r) // ⟨k r, a⟩ ∈ f ⟨m r, x (m r)⟩ }
        bond r z := by
          refine ⟨H.bondingMap (k r) (k (r + 1)) (hk (Nat.lt_succ_self r)).le z.1, ?_⟩
          have h1 : ⟨k r, H.bondingMap (k r) (k (r + 1)) (hk (Nat.lt_succ_self r)).le z.1⟩ ∈
              f ⟨m (r + 1), x (m (r + 1))⟩ :=
            hf.bond_maps_slice ⟨m (r + 1), x (m (r + 1))⟩
              (hk (Nat.lt_succ_self r)).le z.2
          have hmr : m r ≤ m (r + 1) := hm (Nat.le_succ r)
          have hproj : G.bondingMap (m r) (m (r + 1)) hmr (x (m (r + 1))) = x (m r) :=
            InverseLimit.bondingMap_proj x hmr
          have hne_r : ({ a : H.graph (k r) |
              ⟨k r, a⟩ ∈ f ⟨m r,
                G.bondingMap (m r) (m (r + 1)) hmr (x (m (r + 1)))⟩ }).Nonempty := by
            rw [hproj]
            exact (hα (k r)).2.2
          have h2 := (hf.slice_nonempty_of_bond hmr (x (m (r + 1))) (k r) hne_r).2 h1
          rw [hproj] at h2
          exact h2 }
    have hcomp : ∀ r, CompactSpace (Kseq.obj r) := fun r ↦
      isCompact_iff_compactSpace.mp (hα (k r)).1
    have ht2 : ∀ r, T2Space (Kseq.obj r) := fun r ↦ (hα (k r)).2.1
    have hne : ∀ r, Nonempty (Kseq.obj r) := fun r ↦ (hα (k r)).2.2.coe_sort
    have hcont : ∀ r, Continuous (Kseq.bond r) := fun r ↦
      ((H.continuous_bondingMap _).comp continuous_subtype_val).subtype_mk _
    obtain ⟨z⟩ := InverseLimit.nonempty_of_compact_t2 hcont
    have hz_bond : ∀ {a b : ℕ} (hab : a ≤ b),
        H.bondingMap (k a) (k b) (hk.monotone hab) (z b).1 = (z a).1 := by
      intro a b hab
      induction hab with
      | refl => simp
      | @step q haq ih =>
        have hcomp_eq := (H.bondingMap_comp (hk.monotone haq)
          (hk (Nat.lt_succ_self q)).le (z (q + 1)).1).symm
        have hstep : H.bondingMap (k q) (k (q + 1)) (hk (Nat.lt_succ_self q)).le (z (q + 1)).1 =
            (z q).1 := congrArg Subtype.val (InverseLimit.bond_proj z q)
        rw [hcomp_eq, hstep]
        exact ih
    let y : InverseLimit H.toInverseSeq :=
      { val := fun n ↦ H.bondingMap n (k n) (hk.id_le n) (z n).1
        property := fun n ↦ by
          change H.bond n (H.bondingMap (n + 1) (k (n + 1)) (hk.id_le (n + 1)) (z (n + 1)).1) =
            H.bondingMap n (k n) (hk.id_le n) (z n).1
          have h1 : H.bond n (H.bondingMap (n + 1) (k (n + 1)) (hk.id_le (n + 1)) (z (n + 1)).1) =
              H.bondingMap n (k (n + 1))
                (le_trans (Nat.le_succ n) (hk.id_le (n + 1))) (z (n + 1)).1 := by
            rw [← H.bondingMap_succ n]
            exact H.bondingMap_comp (Nat.le_succ n) (hk.id_le (n + 1)) (z (n + 1)).1
          rw [h1]
          have h2 : H.bondingMap n (k (n + 1)) (le_trans (Nat.le_succ n) (hk.id_le (n + 1)))
              (z (n + 1)).1 =
              H.bondingMap n (k n) (hk.id_le n)
                (H.bondingMap (k n) (k (n + 1)) (hk (Nat.lt_succ_self n)).le (z (n + 1)).1) := by
            exact (H.bondingMap_comp (hk.id_le n) (hk (Nat.lt_succ_self n)).le (z (n + 1)).1).symm
          rw [h2, hz_bond (Nat.le_succ n)] }
    refine ⟨k, m, hk, hm, y, ?_, ?_⟩
    · intro r n hnr
      have hnk : n ≤ k r := le_trans (hk.id_le n) (hk.monotone hnr)
      have hy_eq : H.bondingMap n (k r) hnk (z r).1 = y n := by
        have h := (H.bondingMap_comp (hk.id_le n) (hk.monotone hnr) (z r).1).symm
        rw [hz_bond hnr] at h
        exact h
      rw [← hy_eq]
      exact hf.bond_maps_slice ⟨m r, x (m r)⟩ hnk (z r).2
    · intro hself'
      exact absurd hself' hself

/-- Nonemptiness of `InverseLimit H.toInverseSeq` when `InverseLimit G.toInverseSeq` is nonempty and
there exists a g-cell map `f : G → H`. -/
theorem nonempty_inverseLimit_of_isGCellMap (hf : IsGCellMap G H f)
    (hne : Nonempty (InverseLimit G.toInverseSeq)) :
    Nonempty (InverseLimit H.toInverseSeq) := by
  obtain ⟨x⟩ := hne
  obtain ⟨_, _, _, _, y, _⟩ := hf.exists_thread_subseq_of_isGCellMap x
  exact ⟨y⟩

/-- Every g-cell map `f` between cellular inverse sequences admits a weak g-cell map
`fbar : G_∞ → H_∞`. (Whenever `G_∞` is nonempty, `H_∞` is nonempty by Eilenberg–Steenrod
compactness, giving a weak g-cell map; see `isWeakGCellMap_inducedThread_of_levelTrans` and
`isWeakGCellMap_inducedThread_of_singleton` for when the specific thread selection
`IsGCellMap.inducedThread` is a weak g-cell map.) -/
theorem exists_weakGCellMap (hf : IsGCellMap G H f) :
    ∃ fbar : InverseLimit G.toInverseSeq → InverseLimit H.toInverseSeq,
      IsWeakGCellMap G H fbar := by
  classical
  by_cases hne : Nonempty (InverseLimit G.toInverseSeq)
  · obtain ⟨y₀⟩ := hf.nonempty_inverseLimit_of_isGCellMap hne
    exact ⟨fun _ ↦ y₀, fun _ _ _ ↦ H.limitRel_refl y₀⟩
  · refine ⟨fun x ↦ False.elim (hne ⟨x⟩), fun x ↦ False.elim (hne ⟨x⟩)⟩

/-- Every g-cell map `f` between g-cell structures induces a function `G^* → H^*` on their
quotient spaces via an induced weak g-cell map. -/
theorem exists_quotMap [IsGCellStructure G] [IsGCellStructure H] (hf : IsGCellMap G H f) :
    ∃ (fbar : InverseLimit G.toInverseSeq → InverseLimit H.toInverseSeq)
      (hfbar : IsWeakGCellMap G H fbar),
      Nonempty { F : GCellQuotient G → GCellQuotient H // F = WeakGCellMap.quotMap hfbar } := by
  obtain ⟨fbar, hfbar⟩ := hf.exists_weakGCellMap
  exact ⟨fbar, hfbar, ⟨⟨WeakGCellMap.quotMap hfbar, rfl⟩⟩⟩

/-- Canonical thread selection $\overline{f} : G_\infty \to H_\infty$ extracted by
`exists_thread_subseq_of_isGCellMap` for a g-cell map `f`. -/
noncomputable def inducedThread (hf : IsGCellMap G H f)
    (x : InverseLimit G.toInverseSeq) : InverseLimit H.toInverseSeq :=
  (hf.exists_thread_subseq_of_isGCellMap x).choose_spec.choose_spec.choose_spec.choose_spec.choose

/-- When every level relation `(H.graph k).rel` is transitive, `IsGCellMap.inducedThread hf`
is a weak g-cell map. -/
theorem isWeakGCellMap_inducedThread_of_levelTrans (hf : IsGCellMap G H f)
    (htrans : ∀ k : ℕ, ∀ ⦃a b c : H.graph k⦄,
      (H.graph k).rel a b → (H.graph k).rel b c → (H.graph k).rel a c) :
    IsWeakGCellMap G H hf.inducedThread := by
  intro x x' hxx' n
  have hx :=
    (hf.exists_thread_subseq_of_isGCellMap x).choose_spec.choose_spec.choose_spec
      |>.choose_spec.choose_spec
  have hx' :=
    (hf.exists_thread_subseq_of_isGCellMap x').choose_spec.choose_spec.choose_spec
      |>.choose_spec.choose_spec
  let mx := (hf.exists_thread_subseq_of_isGCellMap x).choose_spec.choose
  let mx' := (hf.exists_thread_subseq_of_isGCellMap x').choose_spec.choose
  let y := hf.inducedThread x
  let y' := hf.inducedThread x'
  have hy_mem : ⟨n, y n⟩ ∈ f ⟨mx n, x (mx n)⟩ := hx.1 n n le_rfl
  have hy'_mem : ⟨n, y' n⟩ ∈ f ⟨mx' n, x' (mx' n)⟩ := hx'.1 n n le_rfl
  let M : ℕ := max (mx n) (mx' n)
  have hx_M := hf.slice_nonempty_of_bond (le_max_left (mx n) (mx' n)) (x M) n (by
    have hp := InverseLimit.bondingMap_proj x (le_max_left (mx n) (mx' n))
    change G.bondingMap (mx n) M (le_max_left (mx n) (mx' n)) (x M) = x (mx n) at hp
    rw [hp]
    exact ⟨y n, hy_mem⟩)
  have hx'_M := hf.slice_nonempty_of_bond (le_max_right (mx n) (mx' n)) (x' M) n (by
    have hp := InverseLimit.bondingMap_proj x' (le_max_right (mx n) (mx' n))
    change G.bondingMap (mx' n) M (le_max_right (mx n) (mx' n)) (x' M) = x' (mx' n) at hp
    rw [hp]
    exact ⟨y' n, hy'_mem⟩)
  obtain ⟨u, huM⟩ := hx_M.1
  obtain ⟨v, hvM⟩ := hx'_M.1
  have hu_mx : ⟨n, u⟩ ∈ f ⟨mx n, x (mx n)⟩ := by
    have h := hx_M.2 huM
    have hp : G.bondingMap (mx n) M (le_max_left (mx n) (mx' n)) (x M) = x (mx n) :=
      InverseLimit.bondingMap_proj x (le_max_left (mx n) (mx' n))
    rwa [hp] at h
  have hv_mx' : ⟨n, v⟩ ∈ f ⟨mx' n, x' (mx' n)⟩ := by
    have h := hx'_M.2 hvM
    have hp : G.bondingMap (mx' n) M (le_max_right (mx n) (mx' n)) (x' M) = x' (mx' n) :=
      InverseLimit.bondingMap_proj x' (le_max_right (mx n) (mx' n))
    rwa [hp] at h
  have hyu : (H.graph n).rel (y n) u :=
    hf.rel_of_mem_slice ((G.graph (mx n)).refl _) hy_mem hu_mx
  have huv : (H.graph n).rel u v :=
    hf.rel_of_mem_slice (hxx' M) huM hvM
  have hvy' : (H.graph n).rel v (y' n) :=
    hf.rel_of_mem_slice ((G.graph (mx' n)).refl _) hv_mx' hy'_mem
  exact htrans n hyu (htrans n huv hvy')

/-- Under the singleton-slice condition (`∀ x̄ i, ∃! y, ⟨i, y⟩ ∈ f ⟨i, x̄ i⟩`),
`IsGCellMap.inducedThread hf x i` is the unique element of `f ⟨i, x i⟩ ∩ H_i`. -/
theorem inducedThread_mem_of_singleton (hf : IsGCellMap G H f)
    (hsing : ∀ (x : InverseLimit G.toInverseSeq) (i : ℕ),
      ∃! y : H.graph i, ⟨i, y⟩ ∈ f ⟨i, x i⟩)
    (x : InverseLimit G.toInverseSeq) (i : ℕ) :
    ⟨i, hf.inducedThread x i⟩ ∈ f ⟨i, x i⟩ := by
  have hself : ∀ n : ℕ,
      let S : Set (H.graph n) := { a : H.graph n | ⟨n, a⟩ ∈ f ⟨n, x n⟩ }
      IsCompact S ∧ T2Space S ∧ S.Nonempty := fun n ↦ by
    rcases hsing x n with ⟨y, hy, hyu⟩
    have hseq : { a : H.graph n | ⟨n, a⟩ ∈ f ⟨n, x n⟩ } = {y} := by
      ext z
      exact ⟨fun hz ↦ hyu z hz, fun hz ↦ (Set.mem_singleton_iff.mp hz) ▸ hy⟩
    rw [hseq]
    exact ⟨isCompact_singleton, inferInstance, Set.singleton_nonempty y⟩
  exact
    (hf.exists_thread_subseq_of_isGCellMap x).choose_spec.choose_spec.choose_spec
      |>.choose_spec.choose_spec.2 hself i

/-- Weak g-cell property for `IsGCellMap.inducedThread hf` under the singleton-slice condition
(requiring no transitivity on individual `H.graph i`). -/
theorem isWeakGCellMap_inducedThread_of_singleton (hf : IsGCellMap G H f)
    (hsing : ∀ (x : InverseLimit G.toInverseSeq) (i : ℕ),
      ∃! y : H.graph i, ⟨i, y⟩ ∈ f ⟨i, x i⟩) :
    IsWeakGCellMap G H hf.inducedThread := by
  intro x y hxy i
  exact hf.rel_of_mem_slice (hxy i)
    (hf.inducedThread_mem_of_singleton hsing x i)
    (hf.inducedThread_mem_of_singleton hsing y i)

/-- If `f` is an upper hemicontinuous (`UpperHemicontinuous`) set-valued map whose diagonal slices
`f ⟨i, x i⟩ ∩ H_i` are singletons for every `x : G_∞` and `i : ℕ`, then any map `fbar : G_∞ → H_∞`
selecting `⟨i, fbar x i⟩ ∈ f ⟨i, x i⟩` for all `x, i` is continuous. -/
theorem continuous_of_upperHemicontinuous_singleton
    (hupper :
      let _ : ∀ n, TopologicalSpace (G.toInverseSeq.obj n) := fun n ↦ (G.graph n).topology
      let _ : ∀ k, TopologicalSpace (H.toInverseSeq.obj k) := fun k ↦ (H.graph k).topology
      UpperHemicontinuous f)
    (hsing : ∀ (x : InverseLimit G.toInverseSeq) (i : ℕ),
      ∃! y : H.graph i, ⟨i, y⟩ ∈ f ⟨i, x i⟩)
    {fbar : InverseLimit G.toInverseSeq → InverseLimit H.toInverseSeq}
    (hmem : ∀ (x : InverseLimit G.toInverseSeq) (i : ℕ), ⟨i, fbar x i⟩ ∈ f ⟨i, x i⟩) :
    let _ : ∀ n, TopologicalSpace (G.toInverseSeq.obj n) := fun n ↦ (G.graph n).topology
    let _ : ∀ k, TopologicalSpace (H.toInverseSeq.obj k) := fun k ↦ (H.graph k).topology
    Continuous fbar := by
  intro _ _
  have hlift : fbar = InverseLimit.lift H.toInverseSeq (fun i x ↦ fbar x i)
      (fun i x ↦ InverseLimit.bond_proj (fbar x) i) := rfl
  rw [hlift, InverseLimit.continuous_lift_iff]
  intro i
  rw [continuous_def]
  intro W hW
  let U : Set (Σ n, G.graph n) := { p | { a : H.graph i | ⟨i, a⟩ ∈ f p } ⊆ W }
  have hU_open : IsOpen U := UpperHemicontinuous.isOpen_levelSlice_subset hupper i hW
  let Ui : Set (G.graph i) := { a : G.graph i | ⟨i, a⟩ ∈ U }
  have hUi_open : IsOpen Ui := isOpen_sigma_iff.mp hU_open i
  have heq : (fun x : InverseLimit G.toInverseSeq ↦ fbar x i) ⁻¹' W =
      InverseLimit.proj G.toInverseSeq i ⁻¹' Ui := by
    ext x
    constructor
    · intro hx y hy
      rcases hsing x i with ⟨y₀, _, hy₀u⟩
      have hy_eq : y = y₀ := hy₀u y hy
      have hfbar_eq : fbar x i = y₀ := hy₀u (fbar x i) (hmem x i)
      rw [hy_eq, ← hfbar_eq]
      exact hx
    · intro hx
      exact hx (hmem x i)
  rw [heq]
  exact hUi_open.preimage (InverseLimit.continuous_proj i)

/-- Under `UpperHemicontinuous f` and singleton diagonal slices `f(x_i) ∩ H_i`, `hf.inducedThread`
is a continuous weak g-cell map and its induced quotient map `WeakGCellMap.quotMap` is
continuous. -/
theorem continuous_inducedThread_and_quotMap [IsGCellStructure G] [IsGCellStructure H]
    (hf : IsGCellMap G H f)
    (hupper :
      let _ : ∀ n, TopologicalSpace (G.toInverseSeq.obj n) := fun n ↦ (G.graph n).topology
      let _ : ∀ k, TopologicalSpace (H.toInverseSeq.obj k) := fun k ↦ (H.graph k).topology
      UpperHemicontinuous f)
    (hsing : ∀ (x : InverseLimit G.toInverseSeq) (i : ℕ),
      ∃! y : H.graph i, ⟨i, y⟩ ∈ f ⟨i, x i⟩) :
    let _ : ∀ n, TopologicalSpace (G.toInverseSeq.obj n) := fun n ↦ (G.graph n).topology
    let _ : ∀ k, TopologicalSpace (H.toInverseSeq.obj k) := fun k ↦ (H.graph k).topology
    Continuous hf.inducedThread ∧
      Continuous (WeakGCellMap.quotMap (hf.isWeakGCellMap_inducedThread_of_singleton hsing)) := by
  intro _ _
  have hcont : Continuous hf.inducedThread :=
    continuous_of_upperHemicontinuous_singleton hupper hsing
      (hf.inducedThread_mem_of_singleton hsing)
  exact ⟨hcont, WeakGCellMap.continuous_quotMap (hf.isWeakGCellMap_inducedThread_of_singleton hsing)
    hcont⟩

end InducedWeakFromGCellMap

end IsGCellMap

section QuotMapLiftGCellMap

variable {G : CellularInverseSeq.{u}} {H : CellularInverseSeq.{v}}
variable [IsGCellStructure G] [IsGCellStructure H]

/-- Subset of `H_j` collected from a map `F : G^* → H^*` at cell `A ⊆ G_i`:
`S_{F}(i, A, j) = p'_j((π')⁻¹(F(π(p_i⁻¹(A)))))`. -/
def quotPullbackSlice (F : GCellQuotient G → GCellQuotient H) {i : ℕ} (A : Set (G.graph i))
    (j : ℕ) : Set (H.graph j) :=
  InverseLimit.proj H.toInverseSeq j ''
    (H.gcellQuotProj ⁻¹' (F '' (G.gcellQuotProj '' (InverseLimit.proj G.toInverseSeq i ⁻¹' A))))

/-- Definitional unfolding of `quotPullbackSlice`. -/
lemma quotPullbackSlice_def (F : GCellQuotient G → GCellQuotient H) {i : ℕ} (A : Set (G.graph i))
    (j : ℕ) :
    quotPullbackSlice F A j =
      InverseLimit.proj H.toInverseSeq j ''
        (H.gcellQuotProj ⁻¹' (F '' (G.gcellQuotProj ''
          (InverseLimit.proj G.toInverseSeq i ⁻¹' A)))) := rfl

@[simp, grind =]
lemma mem_quotPullbackSlice_iff (F : GCellQuotient G → GCellQuotient H) {i : ℕ}
    (A : Set (G.graph i)) (j : ℕ) (b : H.graph j) :
    b ∈ quotPullbackSlice F A j ↔
      ∃ (x : InverseLimit G.toInverseSeq) (y : InverseLimit H.toInverseSeq),
        x i ∈ A ∧ H.gcellQuotProj y = F (G.gcellQuotProj x) ∧ y j = b := by
  simp only [quotPullbackSlice_def]
  constructor
  · rintro ⟨y, ⟨q, ⟨z, hz, rfl⟩, hqF⟩, rfl⟩
    exact ⟨z, y, hz, hqF.symm, rfl⟩
  · rintro ⟨x, y, hxA, hxy, rfl⟩
    exact ⟨y, ⟨G.gcellQuotProj x, ⟨x, hxA, rfl⟩, hxy.symm⟩, rfl⟩

/-- Explicit g-cell map construction lifting `F : G^* → H^*`: `quotMapLiftGCellMap F ⟨i, x⟩`
collects `⟨j, y_j⟩` with `y_j ∈ quotPullbackSlice F {x} j` for all indices `j` such that
`quotPullbackSlice F ((G.graph i).ball x) j` is a nonempty simplex in `H.graph j`. -/
def quotMapLiftGCellMap (F : GCellQuotient G → GCellQuotient H) (p : Σ i, G.graph i) :
    Set (Σ j, H.graph j) :=
  { q : Σ j, H.graph j | q.2 ∈ quotPullbackSlice F {p.2} q.1 ∧
    (quotPullbackSlice F ((G.graph p.1).ball p.2) q.1).Nonempty ∧
    ∀ a b, a ∈ quotPullbackSlice F ((G.graph p.1).ball p.2) q.1 →
      b ∈ quotPullbackSlice F ((G.graph p.1).ball p.2) q.1 → (H.graph q.1).rel a b }

/-- Definitional unfolding of `quotMapLiftGCellMap`. -/
lemma quotMapLiftGCellMap_def (F : GCellQuotient G → GCellQuotient H) (p : Σ i, G.graph i) :
    quotMapLiftGCellMap F p =
      { q : Σ j, H.graph j | q.2 ∈ quotPullbackSlice F {p.2} q.1 ∧
        (quotPullbackSlice F ((G.graph p.1).ball p.2) q.1).Nonempty ∧
        ∀ a b, a ∈ quotPullbackSlice F ((G.graph p.1).ball p.2) q.1 →
          b ∈ quotPullbackSlice F ((G.graph p.1).ball p.2) q.1 → (H.graph q.1).rel a b } := rfl

private lemma quotPullbackSlice_mono {F : GCellQuotient G → GCellQuotient H} {i : ℕ}
    {A B : Set (G.graph i)} (hAB : A ⊆ B) (j : ℕ) :
    quotPullbackSlice F A j ⊆ quotPullbackSlice F B j := by
  intro b hb
  rcases (mem_quotPullbackSlice_iff F A j b).mp hb with ⟨x, y, hxA, hxy, rfl⟩
  exact (mem_quotPullbackSlice_iff F B j (y j)).mpr ⟨x, y, hAB hxA, hxy, rfl⟩

private lemma quotPullbackSlice_bond_preimage {F : GCellQuotient G → GCellQuotient H}
    {i j : ℕ} (hij : i ≤ j) (A : Set (G.graph j)) (k : ℕ) :
    quotPullbackSlice F A k ⊆ quotPullbackSlice F (G.bondingMap i j hij '' A) k := by
  intro b hb
  rcases (mem_quotPullbackSlice_iff F A k b).mp hb with ⟨x, y, hxA, hxy, rfl⟩
  refine (mem_quotPullbackSlice_iff F (G.bondingMap i j hij '' A) k (y k)).mpr ⟨x, y, ?_, hxy, rfl⟩
  exact ⟨x j, hxA, InverseLimit.bondingMap_proj x hij⟩

/-- Lifting `F : G^* → H^*` to `quotMapLiftGCellMap F`: if every projection `proj j : G_∞ → G_j`
is surjective and for every thread `x̄ ∈ G_∞` and `k : ℕ` there exists `i : ℕ` making
`quotPullbackSlice F ((G.graph i).ball (x̄ i)) k` a nonempty simplex and
`quotPullbackSlice F {x̄ i} k` compact Hausdorff, then `quotMapLiftGCellMap F` is a g-cell map. -/
theorem isGCellMap_quotMapLiftGCellMap (F : GCellQuotient G → GCellQuotient H)
    (hsurj : ∀ j : ℕ, Function.Surjective (InverseLimit.proj G.toInverseSeq j))
    (hrefine : ∀ (x : InverseLimit G.toInverseSeq) (k : ℕ), ∃ i : ℕ,
      let B := quotPullbackSlice F ((G.graph i).ball (x i)) k
      let S := quotPullbackSlice F {x i} k
      B.Nonempty ∧ (∀ a ∈ B, ∀ b ∈ B, (H.graph k).rel a b) ∧
      IsCompact S ∧ T2Space S) :
    IsGCellMap G H (quotMapLiftGCellMap F) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨n, x⟩ i j hij y ⟨hy_slice, ⟨w₀, hw₀⟩, hsimp⟩
    dsimp only at hy_slice hw₀ hsimp ⊢
    refine ⟨?_, ?_, ?_⟩
    · rcases (mem_quotPullbackSlice_iff F {x} j y).mp hy_slice with ⟨z, w, hzx, hzw, rfl⟩
      refine (mem_quotPullbackSlice_iff F {x} i (H.bondingMap i j hij (w j))).mpr
        ⟨z, w, hzx, hzw, ?_⟩
      exact (InverseLimit.bondingMap_proj w hij).symm
    · rcases (mem_quotPullbackSlice_iff F ((G.graph n).ball x) j w₀).mp hw₀ with
        ⟨z, w, hzx, hzw, rfl⟩
      refine ⟨w i, (mem_quotPullbackSlice_iff F ((G.graph n).ball x) i (w i)).mpr
        ⟨z, w, hzx, hzw, rfl⟩⟩
    · intro a b ha hb
      rcases (mem_quotPullbackSlice_iff F ((G.graph n).ball x) i a).mp ha with
        ⟨za, wa, hza, hwa, rfl⟩
      rcases (mem_quotPullbackSlice_iff F ((G.graph n).ball x) i b).mp hb with
        ⟨zb, wb, hzb, hwb, rfl⟩
      have ha_j : wa j ∈ quotPullbackSlice F ((G.graph n).ball x) j :=
        (mem_quotPullbackSlice_iff F _ j (wa j)).mpr ⟨za, wa, hza, hwa, rfl⟩
      have hb_j : wb j ∈ quotPullbackSlice F ((G.graph n).ball x) j :=
        (mem_quotPullbackSlice_iff F _ j (wb j)).mpr ⟨zb, wb, hzb, hwb, rfl⟩
      have hrel_j := hsimp (wa j) (wb j) ha_j hb_j
      have hrel_i := H.map_rel_bondingMap hij hrel_j
      rwa [H.bondingMap_def, InverseLimit.bondingMap_proj wa hij,
        InverseLimit.bondingMap_proj wb hij] at hrel_i
  · intro i j hij x k ⟨y, _, hne, hsimp⟩
    have hball_sub : G.bondingMap i j hij '' (G.graph j).ball x ⊆
        (G.graph i).ball (G.bondingMap i j hij x) := by
      rintro _ ⟨z, hz, rfl⟩
      exact G.map_rel_bondingMap hij hz
    have hslice_ball_sub : quotPullbackSlice F ((G.graph j).ball x) k ⊆
        quotPullbackSlice F ((G.graph i).ball (G.bondingMap i j hij x)) k :=
      (quotPullbackSlice_bond_preimage hij ((G.graph j).ball x) k).trans
        (quotPullbackSlice_mono hball_sub k)
    obtain ⟨zx, hzx⟩ := hsurj j x
    obtain ⟨w, hw⟩ := Quotient.exists_rep (F (G.gcellQuotProj zx))
    have hw_mem : w k ∈ quotPullbackSlice F {x} k :=
      (mem_quotPullbackSlice_iff F {x} k (w k)).mpr ⟨zx, w, hzx, hw, rfl⟩
    refine ⟨⟨w k, hw_mem, ⟨w k, quotPullbackSlice_mono (fun z hz ↦ by
      rw [Set.mem_singleton_iff.mp hz]; exact (G.graph j).refl x) k hw_mem⟩,
      fun a b ha hb ↦ hsimp a b (hslice_ball_sub ha) (hslice_ball_sub hb)⟩, fun z hz ↦ ?_⟩
    have hsub_pt : quotPullbackSlice F {x} k ⊆
        quotPullbackSlice F {G.bondingMap i j hij x} k := by
      refine (quotPullbackSlice_bond_preimage hij {x} k).trans (quotPullbackSlice_mono ?_ k)
      rintro _ ⟨u, hu, rfl⟩
      rw [Set.mem_singleton_iff.mp hu]
      exact Set.mem_singleton _
    exact ⟨hsub_pt hz.1, hne, hsimp⟩
  · intro i k x y a b hxy ha hb
    have hxa : quotPullbackSlice F {x} k ⊆ quotPullbackSlice F ((G.graph i).ball y) k :=
      quotPullbackSlice_mono (fun z hz ↦ by
        rw [Set.mem_singleton_iff.mp hz]; exact (G.graph i).symm hxy) k
    have hyb : quotPullbackSlice F {y} k ⊆ quotPullbackSlice F ((G.graph i).ball y) k :=
      quotPullbackSlice_mono (fun z hz ↦ by
        rw [Set.mem_singleton_iff.mp hz]; exact (G.graph i).refl y) k
    exact hb.2.2 a b (hxa ha.1) (hyb hb.1)
  · intro x k
    obtain ⟨i, hB_ne, hB_simp, hS_comp, hS_t2⟩ := hrefine x k
    refine ⟨i, ?_⟩
    have hS_ne : (quotPullbackSlice F {x i} k).Nonempty := by
      obtain ⟨w, hw⟩ := Quotient.exists_rep (F (G.gcellQuotProj x))
      exact ⟨w k, (mem_quotPullbackSlice_iff F {x i} k (w k)).mpr ⟨x, w, rfl, hw, rfl⟩⟩
    have hseq : { a : H.graph k | ⟨k, a⟩ ∈ quotMapLiftGCellMap F ⟨i, x i⟩ } =
        quotPullbackSlice F {x i} k := by
      ext z
      refine ⟨fun hz ↦ hz.1, fun hz ↦ ?_⟩
      change z ∈ quotPullbackSlice F {x i} k ∧
        (quotPullbackSlice F ((G.graph i).ball (x i)) k).Nonempty ∧
        ∀ a b, a ∈ quotPullbackSlice F ((G.graph i).ball (x i)) k →
          b ∈ quotPullbackSlice F ((G.graph i).ball (x i)) k → (H.graph k).rel a b
      exact ⟨hz, hB_ne, fun a b ha hb ↦ hB_simp a ha b hb⟩
    dsimp only
    rw [hseq]
    exact ⟨hS_comp, hS_t2, hS_ne⟩

/-- Realization property: if `fbar : G_∞ → H_∞` selects for each `x̄` and `k` a point
`⟨k, fbar x̄ k⟩ ∈ quotMapLiftGCellMap F ⟨i, x̄ i⟩` alongside a representative `ȳ` of `F([x̄])` with
`ȳ k ∈ quotPullbackSlice F ((G.graph i).ball (x̄ i)) k`, then `WeakGCellMap.quotMap hfbar = F`. -/
theorem quotMap_eq_of_quotMapLiftGCellMap_mem (F : GCellQuotient G → GCellQuotient H)
    {fbar : InverseLimit G.toInverseSeq → InverseLimit H.toInverseSeq}
    (hfbar : IsWeakGCellMap G H fbar)
    (hmem : ∀ x : InverseLimit G.toInverseSeq, ∃ y : InverseLimit H.toInverseSeq,
      H.gcellQuotProj y = F (G.gcellQuotProj x) ∧
      ∀ k : ℕ, ∃ i : ℕ, ⟨k, fbar x k⟩ ∈ quotMapLiftGCellMap F ⟨i, x i⟩ ∧
        y k ∈ quotPullbackSlice F ((G.graph i).ball (x i)) k) :
    WeakGCellMap.quotMap hfbar = F := by
  ext q
  induction q using Quotient.ind with
  | _ x =>
    change WeakGCellMap.quotMap hfbar (G.gcellQuotProj x) = F (G.gcellQuotProj x)
    rw [WeakGCellMap.quotMap_proj]
    rcases hmem x with ⟨y, hyF, hk⟩
    rw [← hyF, H.gcellQuotProj_eq_iff]
    intro k
    rcases hk k with ⟨i, hfk, hyk⟩
    have hfx_ball : fbar x k ∈ quotPullbackSlice F ((G.graph i).ball (x i)) k :=
      quotPullbackSlice_mono (fun z hz ↦ by
        rw [Set.mem_singleton_iff.mp hz]; exact (G.graph i).refl (x i)) k hfk.1
    exact hfk.2.2 (fbar x k) (y k) hfx_ball hyk

/-- Under `hsurj` and `hrefine`, whenever `hf.inducedThread` is a weak g-cell map (e.g. via
`isWeakGCellMap_inducedThread_of_levelTrans`), `WeakGCellMap.quotMap hfbar = F` holds. -/
theorem quotMapLiftGCellMap_inducedThread_quotMap_eq (F : GCellQuotient G → GCellQuotient H)
    (hsurj : ∀ j : ℕ, Function.Surjective (InverseLimit.proj G.toInverseSeq j))
    (hrefine : ∀ (x : InverseLimit G.toInverseSeq) (k : ℕ), ∃ i : ℕ,
      let B := quotPullbackSlice F ((G.graph i).ball (x i)) k
      let S := quotPullbackSlice F {x i} k
      B.Nonempty ∧ (∀ a ∈ B, ∀ b ∈ B, (H.graph k).rel a b) ∧
      IsCompact S ∧ T2Space S)
    (hfbar : IsWeakGCellMap G H (isGCellMap_quotMapLiftGCellMap F hsurj hrefine).inducedThread) :
    WeakGCellMap.quotMap hfbar = F := by
  refine quotMap_eq_of_quotMapLiftGCellMap_mem F hfbar fun x ↦ ?_
  obtain ⟨y, hyF⟩ := Quotient.exists_rep (F (G.gcellQuotProj x))
  refine ⟨y, hyF, fun k ↦ ?_⟩
  let hf := isGCellMap_quotMapLiftGCellMap F hsurj hrefine
  let ex := hf.exists_thread_subseq_of_isGCellMap x
  let mx := ex.choose_spec.choose
  have hmem := ex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1 k k le_rfl
  refine ⟨mx k, hmem, ?_⟩
  refine (mem_quotPullbackSlice_iff F ((G.graph (mx k)).ball (x (mx k))) k (y k)).mpr ?_
  exact ⟨x, y, (G.graph (mx k)).refl (x (mx k)), hyF, rfl⟩

end QuotMapLiftGCellMap

end Papers.arxiv_2501_14126
