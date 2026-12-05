module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasem Hamoud, Duaa Abdullah, "Topological
   Indices With Degree Sequence $\mathscr{D}$ of Tree", arXiv:2503.12909,
   https://arxiv.org/abs/2503.12909. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Parameterized
public import PaperLib.Combinatorics.TopologicalIndex.Irregularity
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Caterpillar Spine-Degree Parameterization, Classwise Extrema, and Degree-Sequence Inequalities

This module formalizes under standard Lean axioms the foundational definitions and general
degree-sequence inequalities from Section 2 of Hamoud and Abdullah (`arXiv:2503.12909`), together
with the spine-degree parameterization bridge for caterpillar trees used throughout Section 3.

## Main declarations

- **Caterpillar spine-degree bridge**: `spineLeafCount`, `caterpillarOfSpineDeg`,
  `caterpillarOfSpineDeg_def`, `IsValidSpineDeg`,
  `IsValidSpineDeg.degree_caterpillarOfSpineDeg_inl`,
  `degree_caterpillarOfSpineDeg_inr`, `isTree_caterpillarOfSpineDeg`,
  `isCaterpillar_caterpillarOfSpineDeg`, `spineLeafCount_degree_caterpillarGraph`,
  `isValidSpineDeg_degree_caterpillarGraph`.
- **Classwise irregularity extrema**: `irrMax`, `irrMin`, `sigmaMax`, `sigmaMin`, upper/lower
  bounds, finite-set attainment lemmas, and extremum characterization helpers
  `irrMax_eq_of_mem_of_le`, `sigmaMax_eq_of_mem_of_le`, `sigmaMin_eq_of_mem_of_ge`.
- **Power-mean and Erdős–Gallai degree-sequence inequalities**: `rpow_sum_rpow_le_mul_sum_rpow`,
  `rpow_sum_rpow_le_iff_inv_mul_le`, `rpow_sum_pow_le_of_prime`, `rpow_sum_degree_rpow_le`,
  `sum_degree_lt_le_erdos_gallai`.

## Source correspondence

Corresponds to Section 2 of `main.tex`:
- Spine-degree caterpillar parameterization (`main.tex` L92): `spineLeafCount` – `IsValidSpineDeg`.
- Definition (`main.tex` L139–143): `irrMax`, `irrMin`, `sigmaMax`, `sigmaMin`.
- Power-mean degree-sequence lemma (`main.tex` L106–112, making the implicit constant
  $c = (n - 1)^{-(p - 1)}$ explicit): `rpow_sum_rpow_le_mul_sum_rpow` – `rpow_sum_degree_rpow_le`.
- Erdős–Gallai necessity (`\label{proedo}`, `main.tex` L113–118): `sum_degree_lt_le_erdos_gallai`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2503_12909

/-! ### 1. Caterpillar Spine-Degree Parameterization Bridge -/

section CaterpillarBridge

/-- Number of pendant leaves attached to spine vertex `i : Fin r` when realizing a caterpillar from
its prescribed full-tree spine degrees `d : Fin r → ℕ`. -/
def spineLeafCount {r : ℕ} (d : Fin r → ℕ) (i : Fin r) : ℕ :=
  if r = 1 then d i else if i.val = 0 ∨ i.val + 1 = r then d i - 1 else d i - 2

/-- Definitional expansion of `spineLeafCount`. -/
theorem spineLeafCount_def {r : ℕ} (d : Fin r → ℕ) (i : Fin r) :
    spineLeafCount d i =
      if r = 1 then d i else if i.val = 0 ∨ i.val + 1 = r then d i - 1 else d i - 2 := by rfl

/-- On a single-vertex spine (`r = 1`), `spineLeafCount d i = d i`. -/
theorem spineLeafCount_of_eq_one {r : ℕ} (d : Fin r → ℕ) (hr : r = 1) (i : Fin r) :
    spineLeafCount d i = d i := by simp [spineLeafCount_def, hr]

/-- At a spine endpoint (`i.val = 0` or `i.val + 1 = r`) with `2 ≤ r`,
`spineLeafCount d i = d i - 1`. -/
theorem spineLeafCount_of_endpoint {r : ℕ} (d : Fin r → ℕ) (hr : 2 ≤ r) {i : Fin r}
    (hi : i.val = 0 ∨ i.val + 1 = r) : spineLeafCount d i = d i - 1 := by
  have hr1 : r ≠ 1 := by omega
  simp [spineLeafCount_def, hr1, hi]

/-- At an interior spine vertex (`0 < i.val` and `i.val + 1 < r`),
`spineLeafCount d i = d i - 2`. -/
theorem spineLeafCount_of_interior {r : ℕ} (d : Fin r → ℕ) {i : Fin r}
    (hi0 : 0 < i.val) (hir : i.val + 1 < r) : spineLeafCount d i = d i - 2 := by
  have hr1 : r ≠ 1 := by omega
  have hend : ¬ (i.val = 0 ∨ i.val + 1 = r) := by omega
  simp [spineLeafCount_def, hr1, hend]

/-- Parameterized caterpillar constructed from a spine-degree tuple `d : Fin r → ℕ`. -/
abbrev caterpillarOfSpineDeg {r : ℕ} (d : Fin r → ℕ) :
    SimpleGraph (Fin r ⊕ (Σ i : Fin r, Fin (spineLeafCount d i))) :=
  SimpleGraph.caterpillarGraph (spineLeafCount d)

/-- Definitional expansion of `caterpillarOfSpineDeg`. -/
theorem caterpillarOfSpineDeg_def {r : ℕ} (d : Fin r → ℕ) :
    caterpillarOfSpineDeg d = SimpleGraph.caterpillarGraph (spineLeafCount d) := by rfl

/-- Validity condition for `d : Fin r → ℕ` to occur as the exact spine-vertex degree tuple of a
caterpillar with `2 ≤ r` spine vertices (`1 ≤ d i` at endpoints and `2 ≤ d i` at interior spine
vertices). -/
def IsValidSpineDeg {r : ℕ} (d : Fin r → ℕ) : Prop :=
  2 ≤ r ∧ ∀ i : Fin r,
    ((i.val = 0 ∨ i.val + 1 = r) → 1 ≤ d i) ∧ (0 < i.val → i.val + 1 < r → 2 ≤ d i)

/-- Definitional expansion of `IsValidSpineDeg`. -/
theorem isValidSpineDeg_def {r : ℕ} (d : Fin r → ℕ) :
    IsValidSpineDeg d = (2 ≤ r ∧ ∀ i : Fin r,
      ((i.val = 0 ∨ i.val + 1 = r) → 1 ≤ d i) ∧ (0 < i.val → i.val + 1 < r → 2 ≤ d i)) := by rfl

@[simp, grind =] theorem isValidSpineDeg_iff {r : ℕ} {d : Fin r → ℕ} :
    IsValidSpineDeg d ↔ 2 ≤ r ∧ ∀ i : Fin r,
      ((i.val = 0 ∨ i.val + 1 = r) → 1 ≤ d i) ∧ (0 < i.val → i.val + 1 < r → 2 ≤ d i) := by rfl

/-- Every spine-degree tuple with `2 ≤ r` and `2 ≤ d i` for all `i` satisfies `IsValidSpineDeg`. -/
theorem isValidSpineDeg_of_two_le {r : ℕ} {d : Fin r → ℕ} (hr : 2 ≤ r) (hd : ∀ i, 2 ≤ d i) :
    IsValidSpineDeg d :=
  ⟨hr, fun i ↦ ⟨fun _ ↦ (by omega : 1 ≤ 2).trans (hd i), fun _ _ ↦ hd i⟩⟩

/-- Permuting a spine-degree tuple satisfying `2 ≤ d i` preserves `IsValidSpineDeg`. -/
theorem isValidSpineDeg_comp_perm {r : ℕ} {d : Fin r → ℕ} (hr : 2 ≤ r) (hd : ∀ i, 2 ≤ d i)
    (π : Equiv.Perm (Fin r)) : IsValidSpineDeg (d ∘ π) :=
  isValidSpineDeg_of_two_le hr fun i ↦ hd (π i)

/-- Under `IsValidSpineDeg d`, every spine vertex `.inl i` of `caterpillarOfSpineDeg d` has degree
exactly `d i`. -/
theorem IsValidSpineDeg.degree_caterpillarOfSpineDeg_inl {r : ℕ} {d : Fin r → ℕ}
    (hd : IsValidSpineDeg d) (i : Fin r) :
    (caterpillarOfSpineDeg d).degree (.inl i) = d i := by
  obtain ⟨hr, hdi⟩ := hd
  by_cases hend : i.val = 0 ∨ i.val + 1 = r
  · rw [SimpleGraph.degree_caterpillarGraph_inl_of_endpoint (spineLeafCount d) hr hend,
      spineLeafCount_of_endpoint d hr hend]
    have h1 : 1 ≤ d i := (hdi i).1 hend; omega
  · have hi0 : 0 < i.val := by omega
    have hir : i.val + 1 < r := by have := i.isLt; omega
    rw [SimpleGraph.degree_caterpillarGraph_inl_of_interior (spineLeafCount d) hi0 hir,
      spineLeafCount_of_interior d hi0 hir]
    have h2 : 2 ≤ d i := (hdi i).2 hi0 hir; omega

/-- Every pendant vertex `.inr ⟨i, k⟩` of `caterpillarOfSpineDeg d` has degree `1`. -/
theorem degree_caterpillarOfSpineDeg_inr {r : ℕ} (d : Fin r → ℕ) (i : Fin r)
    (k : Fin (spineLeafCount d i)) :
    (caterpillarOfSpineDeg d).degree (.inr ⟨i, k⟩) = 1 :=
  SimpleGraph.degree_caterpillarGraph_inr (spineLeafCount d) i k

/-- For `r ≠ 0`, `caterpillarOfSpineDeg d` is a tree. -/
theorem isTree_caterpillarOfSpineDeg {r : ℕ} [NeZero r] (d : Fin r → ℕ) :
    (caterpillarOfSpineDeg d).IsTree :=
  SimpleGraph.isTree_caterpillarGraph (spineLeafCount d) (Nat.one_le_iff_ne_zero.mpr (NeZero.ne r))

/-- For `r ≠ 0`, `caterpillarOfSpineDeg d` is a caterpillar. -/
theorem isCaterpillar_caterpillarOfSpineDeg {r : ℕ} [NeZero r] (d : Fin r → ℕ) :
    (caterpillarOfSpineDeg d).IsCaterpillar :=
  SimpleGraph.isCaterpillar_caterpillarGraph (spineLeafCount d)
    (Nat.one_le_iff_ne_zero.mpr (NeZero.ne r))

/-- Surjectivity bridge: for `2 ≤ r`, recovering `spineLeafCount` from the spine-vertex degrees of
`SimpleGraph.caterpillarGraph p` yields `p` back identically. -/
theorem spineLeafCount_degree_caterpillarGraph {r : ℕ} (hr : 2 ≤ r) (p : Fin r → ℕ) :
    spineLeafCount (fun i ↦ (SimpleGraph.caterpillarGraph p).degree (.inl i)) = p := by
  ext i
  by_cases hend : i.val = 0 ∨ i.val + 1 = r
  · rw [spineLeafCount_of_endpoint _ hr hend,
      SimpleGraph.degree_caterpillarGraph_inl_of_endpoint p hr hend]; omega
  · have hi0 : 0 < i.val := by omega
    have hir : i.val + 1 < r := by have := i.isLt; omega
    rw [spineLeafCount_of_interior _ hi0 hir,
      SimpleGraph.degree_caterpillarGraph_inl_of_interior p hi0 hir]; omega

/-- For `2 ≤ r` and any leaf-count profile `p : Fin r → ℕ`, the spine-vertex degree profile of
`SimpleGraph.caterpillarGraph p` satisfies `IsValidSpineDeg`. -/
theorem isValidSpineDeg_degree_caterpillarGraph {r : ℕ} (hr : 2 ≤ r) (p : Fin r → ℕ) :
    IsValidSpineDeg (fun i ↦ (SimpleGraph.caterpillarGraph p).degree (.inl i)) := by
  refine ⟨hr, fun i ↦ ⟨fun hend ↦ ?_, fun hi0 hir ↦ ?_⟩⟩
  · dsimp only; rw [SimpleGraph.degree_caterpillarGraph_inl_of_endpoint p hr hend]; omega
  · dsimp only; rw [SimpleGraph.degree_caterpillarGraph_inl_of_interior p hi0 hir]; omega

end CaterpillarBridge

/-! ### 2. Classwise Irregularity Extrema (`irrMax`, `irrMin`, `sigmaMax`, `sigmaMin`) -/

section IrregularityExtrema

private lemma finite_simpleGraph_set {V : Type*} [Finite V] (S : Set (SimpleGraph V)) :
    S.Finite := by
  have : Finite (SimpleGraph V) :=
    Finite.of_injective SimpleGraph.Adj fun _ _ h ↦ SimpleGraph.ext h
  exact Set.toFinite S

/-- Maximum Albertson irregularity $\mathrm{irr}_{\max}(\mathcal{S})$ over a set `S` of graphs on a
finite vertex type `V` (defaulting to `0` on the empty set via `Real.sSup_empty`). -/
noncomputable def irrMax {V : Type*} [Fintype V] (S : Set (SimpleGraph V)) : ℝ := by
  classical exact sSup ((fun G : SimpleGraph V ↦ G.albertsonIrregularity) '' S)

/-- Minimum Albertson irregularity $\mathrm{irr}_{\min}(\mathcal{S})$ over a set `S` of graphs on a
finite vertex type `V` (defaulting to `0` on the empty set via `Real.sInf_empty`). -/
noncomputable def irrMin {V : Type*} [Fintype V] (S : Set (SimpleGraph V)) : ℝ := by
  classical exact sInf ((fun G : SimpleGraph V ↦ G.albertsonIrregularity) '' S)

/-- Maximum $\sigma$-irregularity $\sigma_{\max}(\mathcal{S})$ over a set `S` of graphs on a finite
vertex type `V` (defaulting to `0` on the empty set via `Real.sSup_empty`). -/
noncomputable def sigmaMax {V : Type*} [Fintype V] (S : Set (SimpleGraph V)) : ℝ := by
  classical exact sSup ((fun G : SimpleGraph V ↦ G.sigmaIrregularity) '' S)

/-- Minimum $\sigma$-irregularity $\sigma_{\min}(\mathcal{S})$ over a set `S` of graphs on a finite
vertex type `V` (defaulting to `0` on the empty set via `Real.sInf_empty`). -/
noncomputable def sigmaMin {V : Type*} [Fintype V] (S : Set (SimpleGraph V)) : ℝ := by
  classical exact sInf ((fun G : SimpleGraph V ↦ G.sigmaIrregularity) '' S)

/-- Definitional expansion of `irrMax`. -/
theorem irrMax_def {V : Type*} [Fintype V] (S : Set (SimpleGraph V)) :
    irrMax S = sSup ((fun G : SimpleGraph V ↦
      @SimpleGraph.albertsonIrregularity V _ G (Classical.decRel G.Adj)) '' S) := by rfl

/-- Definitional expansion of `irrMin`. -/
theorem irrMin_def {V : Type*} [Fintype V] (S : Set (SimpleGraph V)) :
    irrMin S = sInf ((fun G : SimpleGraph V ↦
      @SimpleGraph.albertsonIrregularity V _ G (Classical.decRel G.Adj)) '' S) := by rfl

/-- Definitional expansion of `sigmaMax`. -/
theorem sigmaMax_def {V : Type*} [Fintype V] (S : Set (SimpleGraph V)) :
    sigmaMax S = sSup ((fun G : SimpleGraph V ↦
      @SimpleGraph.sigmaIrregularity V _ G (Classical.decRel G.Adj)) '' S) := by rfl

/-- Definitional expansion of `sigmaMin`. -/
theorem sigmaMin_def {V : Type*} [Fintype V] (S : Set (SimpleGraph V)) :
    sigmaMin S = sInf ((fun G : SimpleGraph V ↦
      @SimpleGraph.sigmaIrregularity V _ G (Classical.decRel G.Adj)) '' S) := by rfl

/-- Every graph `G ∈ S` satisfies `G.albertsonIrregularity ≤ irrMax S`. -/
theorem le_irrMax {V : Type*} [Fintype V] {S : Set (SimpleGraph V)} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ∈ S) : G.albertsonIrregularity ≤ irrMax S := by
  rw [irrMax_def]
  exact le_csSup ((finite_simpleGraph_set S).image _).bddAbove
    ⟨G, hG, G.albertsonIrregularity_congr_decidable _ _⟩

/-- Every graph `G ∈ S` satisfies `irrMin S ≤ G.albertsonIrregularity`. -/
theorem irrMin_le {V : Type*} [Fintype V] {S : Set (SimpleGraph V)} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ∈ S) : irrMin S ≤ G.albertsonIrregularity := by
  rw [irrMin_def]
  exact csInf_le ((finite_simpleGraph_set S).image _).bddBelow
    ⟨G, hG, G.albertsonIrregularity_congr_decidable _ _⟩

/-- On any nonempty set `S` of graphs on `V`, `irrMax S` is attained by a member of `S`. -/
theorem exists_mem_eq_irrMax {V : Type*} [Fintype V] {S : Set (SimpleGraph V)}
    (hS : S.Nonempty) :
    ∃ G ∈ S, @SimpleGraph.albertsonIrregularity V _ G (Classical.decRel G.Adj) = irrMax S := by
  rw [irrMax_def]
  exact (hS.image _).csSup_mem ((finite_simpleGraph_set S).image _)

/-- On any nonempty set `S` of graphs on `V`, `irrMin S` is attained by a member of `S`. -/
theorem exists_mem_eq_irrMin {V : Type*} [Fintype V] {S : Set (SimpleGraph V)}
    (hS : S.Nonempty) :
    ∃ G ∈ S, @SimpleGraph.albertsonIrregularity V _ G (Classical.decRel G.Adj) = irrMin S := by
  rw [irrMin_def]
  exact (hS.image _).csInf_mem ((finite_simpleGraph_set S).image _)

/-- Every graph `G ∈ S` satisfies `G.sigmaIrregularity ≤ sigmaMax S`. -/
theorem le_sigmaMax {V : Type*} [Fintype V] {S : Set (SimpleGraph V)} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ∈ S) : G.sigmaIrregularity ≤ sigmaMax S := by
  rw [sigmaMax_def]
  exact le_csSup ((finite_simpleGraph_set S).image _).bddAbove
    ⟨G, hG, G.sigmaIrregularity_congr_decidable _ _⟩

/-- Every graph `G ∈ S` satisfies `sigmaMin S ≤ G.sigmaIrregularity`. -/
theorem sigmaMin_le {V : Type*} [Fintype V] {S : Set (SimpleGraph V)} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ∈ S) : sigmaMin S ≤ G.sigmaIrregularity := by
  rw [sigmaMin_def]
  exact csInf_le ((finite_simpleGraph_set S).image _).bddBelow
    ⟨G, hG, G.sigmaIrregularity_congr_decidable _ _⟩

/-- On any nonempty set `S` of graphs on `V`, `sigmaMax S` is attained by a member of `S`. -/
theorem exists_mem_eq_sigmaMax {V : Type*} [Fintype V] {S : Set (SimpleGraph V)}
    (hS : S.Nonempty) :
    ∃ G ∈ S, @SimpleGraph.sigmaIrregularity V _ G (Classical.decRel G.Adj) = sigmaMax S := by
  rw [sigmaMax_def]
  exact (hS.image _).csSup_mem ((finite_simpleGraph_set S).image _)

/-- On any nonempty set `S` of graphs on `V`, `sigmaMin S` is attained by a member of `S`. -/
theorem exists_mem_eq_sigmaMin {V : Type*} [Fintype V] {S : Set (SimpleGraph V)}
    (hS : S.Nonempty) :
    ∃ G ∈ S, @SimpleGraph.sigmaIrregularity V _ G (Classical.decRel G.Adj) = sigmaMin S := by
  rw [sigmaMin_def]
  exact (hS.image _).csInf_mem ((finite_simpleGraph_set S).image _)

/-- If `G₀ ∈ S` attains `c` and every `G ∈ S` has Albertson irregularity `≤ c`, then
`irrMax S = c`. -/
theorem irrMax_eq_of_mem_of_le {V : Type*} [Fintype V] {S : Set (SimpleGraph V)}
    {G₀ : SimpleGraph V} [DecidableRel G₀.Adj] (hG₀ : G₀ ∈ S) {c : ℝ}
    (hc : G₀.albertsonIrregularity = c)
    (hle : ∀ G ∈ S, ∀ [DecidableRel G.Adj], G.albertsonIrregularity ≤ c) : irrMax S = c := by
  obtain ⟨G, hGS, hGmax⟩ := exists_mem_eq_irrMax ⟨G₀, hG₀⟩
  exact le_antisymm (hGmax ▸ @hle G hGS (Classical.decRel G.Adj)) (hc ▸ le_irrMax hG₀)

/-- If `G₀ ∈ S` attains `c` and every `G ∈ S` has $\sigma$-irregularity `≤ c`, then
`sigmaMax S = c`. -/
theorem sigmaMax_eq_of_mem_of_le {V : Type*} [Fintype V] {S : Set (SimpleGraph V)}
    {G₀ : SimpleGraph V} [DecidableRel G₀.Adj] (hG₀ : G₀ ∈ S) {c : ℝ}
    (hc : G₀.sigmaIrregularity = c)
    (hle : ∀ G ∈ S, ∀ [DecidableRel G.Adj], G.sigmaIrregularity ≤ c) : sigmaMax S = c := by
  obtain ⟨G, hGS, hGmax⟩ := exists_mem_eq_sigmaMax ⟨G₀, hG₀⟩
  exact le_antisymm (hGmax ▸ @hle G hGS (Classical.decRel G.Adj)) (hc ▸ le_sigmaMax hG₀)

/-- If `G₀ ∈ S` attains `c` and every `G ∈ S` has $\sigma$-irregularity `≥ c`, then
`sigmaMin S = c`. -/
theorem sigmaMin_eq_of_mem_of_ge {V : Type*} [Fintype V] {S : Set (SimpleGraph V)}
    {G₀ : SimpleGraph V} [DecidableRel G₀.Adj] (hG₀ : G₀ ∈ S) {c : ℝ}
    (hc : G₀.sigmaIrregularity = c)
    (hge : ∀ G ∈ S, ∀ [DecidableRel G.Adj], c ≤ G.sigmaIrregularity) : sigmaMin S = c := by
  obtain ⟨G, hGS, hGmin⟩ := exists_mem_eq_sigmaMin ⟨G₀, hG₀⟩
  exact le_antisymm (hc ▸ sigmaMin_le hG₀) (hGmin ▸ @hge G hGS (Classical.decRel G.Adj))

end IrregularityExtrema

/-! ### 3. Power-Mean Degree Sequence Inequality -/

section PowerMeanInequality

private lemma sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℝ} (hp : 1 ≤ p) :
    ∑ i ∈ s, f i ^ p ≤ (∑ i ∈ s, f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hp0 : p ≠ 0 := by linarith
    simp [Real.zero_rpow hp0]
  | insert a s ha ih =>
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (add_le_add_right (ih hfs) (f a ^ p)).trans
      (Real.add_rpow_le_rpow_add hfa (Finset.sum_nonneg hfs) hp)

/-- Power-mean comparison for bounded nonnegative sequences: if `1 ≤ n`, `1 ≤ p`, and
`0 ≤ d i ≤ n - 1` for all `i : Fin n`, then
`(\sum_i d_i^p)^{1/p} ≤ (n - 1)^{1 - 1/p} \sum_i d_i^{1/p}`. -/
theorem rpow_sum_rpow_le_mul_sum_rpow {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 ≤ p)
    {d : Fin n → ℝ} (hd0 : ∀ i, 0 ≤ d i) (hd : ∀ i, d i ≤ (n - 1 : ℝ)) :
    (∑ i : Fin n, d i ^ p) ^ (1 / p) ≤
      ((n - 1 : ℕ) : ℝ) ^ (1 - 1 / p) * ∑ i : Fin n, d i ^ (1 / p) := by
  have hp_pos : 0 < p := by linarith
  have hp_ne : p ≠ 0 := hp_pos.ne'
  set M : ℝ := ((n - 1 : ℕ) : ℝ)
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  have hdM : ∀ i, d i ≤ M := fun i ↦ by
    have hM_eq : M = (n : ℝ) - 1 := by dsimp [M]; rw [Nat.cast_sub hn, Nat.cast_one]
    exact hM_eq ▸ hd i
  let y : Fin n → ℝ := fun i ↦ d i ^ (1 / p)
  have hy0 : ∀ i, 0 ≤ y i := fun i ↦ Real.rpow_nonneg (hd0 i) _
  have hterm : ∀ i : Fin n, d i ^ p ≤ M ^ (p - 1) * y i ^ p := fun i ↦ by
    have hpow_y : y i ^ p = d i := by
      dsimp [y]; rw [← Real.rpow_mul (hd0 i), one_div_mul_cancel hp_ne, Real.rpow_one]
    rw [hpow_y]
    rcases (hd0 i).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow hp_ne, mul_zero]
    · have hsplit : d i ^ p = d i ^ (p - 1) * d i := by
        rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hd0 i) (hdM i) (by linarith)) (hd0 i)
  have hsum1 : ∑ i : Fin n, d i ^ p ≤ M ^ (p - 1) * (∑ i : Fin n, y i) ^ p :=
    (Finset.sum_le_sum fun i _ ↦ hterm i).trans <|
      (Finset.mul_sum _ _ _).symm.trans_le <|
        mul_le_mul_of_nonneg_left (sum_rpow_le_rpow_sum Finset.univ (fun i _ ↦ hy0 i) hp)
          (Real.rpow_nonneg hM0 _)
  have hM_exp : M ^ (p - 1) = (M ^ (1 - 1 / p)) ^ p := by
    rw [← Real.rpow_mul hM0]; congr 1; field_simp
  let R : ℝ := M ^ (1 - 1 / p) * ∑ i : Fin n, y i
  have hR0 : 0 ≤ R := mul_nonneg (Real.rpow_nonneg hM0 _) (Finset.sum_nonneg fun i _ ↦ hy0 i)
  have hsum2 : ∑ i : Fin n, d i ^ p ≤ R ^ p := by
    rwa [hM_exp, ← Real.mul_rpow (Real.rpow_nonneg hM0 _) (Finset.sum_nonneg fun i _ ↦ hy0 i)]
      at hsum1
  have hlhs0 : 0 ≤ ∑ i : Fin n, d i ^ p := Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hd0 i) _
  calc (∑ i : Fin n, d i ^ p) ^ (1 / p)
      ≤ (R ^ p) ^ (1 / p) := Real.rpow_le_rpow hlhs0 hsum2 (by positivity)
    _ = R := by rw [← Real.rpow_mul hR0, mul_one_div_cancel hp_ne, Real.rpow_one]

/-- Equivalent $p$-th power reorganization of the degree-sequence power-mean bound for `2 ≤ n` and
`1 ≤ p`, identifying the constant $c = (n - 1)^{-(p - 1)}$. -/
theorem rpow_sum_rpow_le_iff_inv_mul_le {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 ≤ p)
    {d : Fin n → ℝ} (hd0 : ∀ i, 0 ≤ d i) :
    (∑ i : Fin n, d i ^ p) ^ (1 / p) ≤
      ((n - 1 : ℕ) : ℝ) ^ (1 - 1 / p) * ∑ i : Fin n, d i ^ (1 / p) ↔
    (((n - 1 : ℕ) : ℝ) ^ (p - 1))⁻¹ * ∑ i : Fin n, d i ^ p ≤
      (∑ i : Fin n, d i ^ (1 / p)) ^ p := by
  have hp_pos : 0 < p := by linarith
  have hp_ne : p ≠ 0 := hp_pos.ne'
  set M : ℝ := ((n - 1 : ℕ) : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (by omega)
  let A : ℝ := ∑ i : Fin n, d i ^ p
  let B : ℝ := ∑ i : Fin n, d i ^ (1 / p)
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hd0 i) _
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hd0 i) _
  have hMB0 : 0 ≤ M ^ (1 - 1 / p) * B := mul_nonneg (Real.rpow_nonneg hM_pos.le _) hB0
  rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg hA0 _) hMB0 hp_pos,
    ← Real.rpow_mul hA0, one_div_mul_cancel hp_ne, Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg hM_pos.le _) hB0, ← Real.rpow_mul hM_pos.le,
    show (1 - 1 / p) * p = p - 1 by field_simp]
  have hMp_pos : 0 < M ^ (p - 1) := Real.rpow_pos_of_pos hM_pos _
  exact ⟨fun h ↦ (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hMp_pos.le)).trans_eq
      (inv_mul_cancel_left₀ hMp_pos.ne' _),
    fun h ↦ (mul_inv_cancel_left₀ hMp_pos.ne' A).symm.trans_le
      (mul_le_mul_of_nonneg_left h hMp_pos.le)⟩

/-- Prime-exponent specialization of the power-mean inequality for bounded nonnegative sequences. -/
theorem rpow_sum_pow_le_of_prime {n : ℕ} (hn : 1 ≤ n) {p : ℕ} (hp : Nat.Prime p)
    {d : Fin n → ℝ} (hd0 : ∀ i, 0 ≤ d i) (hd : ∀ i, d i ≤ (n - 1 : ℝ)) :
    (∑ i : Fin n, d i ^ p) ^ (1 / (p : ℝ)) ≤
      ((n - 1 : ℕ) : ℝ) ^ (1 - 1 / (p : ℝ)) * ∑ i : Fin n, d i ^ (1 / (p : ℝ)) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  simpa only [Real.rpow_natCast] using rpow_sum_rpow_le_mul_sum_rpow hn hp1 hd0 hd

/-- Graph-degree specialization of the power-mean inequality on any finite simple graph `G`. -/
theorem rpow_sum_degree_rpow_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {p : ℝ} (hp : 1 ≤ p) :
    (∑ v : V, (G.degree v : ℝ) ^ p) ^ (1 / p) ≤
      ((Fintype.card V - 1 : ℕ) : ℝ) ^ (1 - 1 / p) *
        ∑ v : V, (G.degree v : ℝ) ^ (1 / p) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have hp_inv_ne : p⁻¹ ≠ 0 := inv_ne_zero (by linarith)
    simp [one_div, Real.zero_rpow hp_inv_ne]
  · let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    have hn : 1 ≤ Fintype.card V := Fintype.card_pos
    have hfin := rpow_sum_rpow_le_mul_sum_rpow hn hp (d := fun i ↦ (G.degree (e i) : ℝ))
      (fun _ ↦ Nat.cast_nonneg _) fun i ↦ by
        rw [← Nat.cast_one, ← Nat.cast_sub hn]
        exact Nat.cast_le.mpr (Nat.le_sub_one_of_lt (G.degree_lt_card_verts (e i)))
    rwa [Equiv.sum_comp e (fun v ↦ (G.degree v : ℝ) ^ p),
      Equiv.sum_comp e (fun v ↦ (G.degree v : ℝ) ^ (1 / p))] at hfin

end PowerMeanInequality

/-! ### 4. Erdős–Gallai Degree-Sequence Necessity -/

section ErdosGallaiNecessity

/-- Cardinality of the prefix `{i : Fin n | i.val < r}` for `r ≤ n`. -/
theorem card_filter_val_lt {n r : ℕ} (hr : r ≤ n) :
    #(Finset.univ.filter fun i : Fin n ↦ i.val < r) = r := by
  have hmap : (Finset.univ.filter fun i : Fin n ↦ i.val < r) =
      Finset.univ.map ⟨fun j : Fin r ↦ ⟨j.val, j.isLt.trans_le hr⟩,
        fun _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h)⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Erdős–Gallai necessity inequality for any finite simple graph `G` and any vertex enumeration
`e : Fin k ≃ V` (holding in particular when `i ↦ G.degree (e i)` is antitone): for all `r ≤ k`,
the sum of the first `r` degrees is bounded by `r * (r - 1)` plus the sum of `min r d_i` over the
remaining vertices. -/
theorem sum_degree_lt_le_erdos_gallai {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (e : Fin k ≃ V) {r : ℕ} (hr : r ≤ k) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < r), G.degree (e i) ≤
      r * (r - 1) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ r ≤ i.val), min r (G.degree (e i)) := by
  let S : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ i.val < r)
  let T : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ r ≤ i.val)
  let N : Fin k → Finset (Fin k) := fun i ↦ Finset.univ.filter (fun j : Fin k ↦ G.Adj (e i) (e j))
  have hS_card : #S = r := card_filter_val_lt hr
  have hN_card : ∀ i : Fin k, #(N i) = G.degree (e i) := fun i ↦ by
    rw [← G.card_neighborFinset_eq_degree (e i)]
    refine Finset.card_bij (fun j _ ↦ e j)
      (fun j hj ↦ (G.mem_neighborFinset (e i) (e j)).mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ e.injective h) fun v hv ↦
        ⟨e.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa using (G.mem_neighborFinset (e i) v).mp hv⟩, e.apply_symm_apply v⟩
  have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun i hiS hiT ↦ by
    have := (Finset.mem_filter.mp hiS).2; have := (Finset.mem_filter.mp hiT).2; omega
  have hunion : S ∪ T = Finset.univ := by
    ext i
    simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_ge i.val r
  have hsplit : ∀ i : Fin k, G.degree (e i) = #(N i ∩ S) + #(N i ∩ T) := fun i ↦ by
    rw [← hN_card i,
      ← Finset.card_union_of_disjoint (Disjoint.mono inf_le_right inf_le_right hdisj),
      ← Finset.inter_union_distrib_left, hunion, Finset.inter_univ]
  have h_in_S : ∑ i ∈ S, #(N i ∩ S) ≤ r * (r - 1) := by
    calc ∑ i ∈ S, #(N i ∩ S)
        ≤ ∑ _i ∈ S, (r - 1) := Finset.sum_le_sum fun i hiS ↦ by
          have hsub : N i ∩ S ⊆ S.erase i := fun j hj ↦ by
            obtain ⟨hjN, hjS⟩ := Finset.mem_inter.mp hj
            exact Finset.mem_erase.mpr
              ⟨fun hji ↦ G.ne_of_adj (Finset.mem_filter.mp hjN).2 (congrArg e hji.symm), hjS⟩
          exact (Finset.card_le_card hsub).trans_eq (by rw [Finset.card_erase_of_mem hiS, hS_card])
      _ = r * (r - 1) := by rw [Finset.sum_const, hS_card, smul_eq_mul]
  have h_cross : ∑ i ∈ S, #(N i ∩ T) = ∑ j ∈ T, #(N j ∩ S) := by
    have hL : ∀ i : Fin k, #(N i ∩ T) = ∑ j ∈ T, if G.Adj (e i) (e j) then 1 else 0 := fun i ↦ by
      rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext j; simp [N, and_comm]
    have hR : ∀ j : Fin k, #(N j ∩ S) = ∑ i ∈ S, if G.Adj (e i) (e j) then 1 else 0 := fun j ↦ by
      rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext i; simp [N, G.adj_comm, and_comm]
    simp_rw [hL, hR]; exact Finset.sum_comm
  have h_in_T : ∑ j ∈ T, #(N j ∩ S) ≤ ∑ j ∈ T, min r (G.degree (e j)) :=
    Finset.sum_le_sum fun j _ ↦ le_min
      ((Finset.card_le_card Finset.inter_subset_right).trans_eq hS_card)
      ((Finset.card_le_card Finset.inter_subset_left).trans_eq (hN_card j))
  calc ∑ i ∈ S, G.degree (e i)
      = ∑ i ∈ S, #(N i ∩ S) + ∑ i ∈ S, #(N i ∩ T) := by simp_rw [hsplit, Finset.sum_add_distrib]
    _ ≤ r * (r - 1) + ∑ j ∈ T, min r (G.degree (e j)) := add_le_add h_in_S (h_cross ▸ h_in_T)

end ErdosGallaiNecessity

end Papers.arxiv_2503_12909
