module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis J. Diaz-Diaz, Isaías F.
   de-la-Fuente-Jimenez, Teresa I. Hoekstra-Mendoza, Miguel E. Licona-Velázquez, Victoria
   Terrones-Segura, "Bikernels by monochromatic paths", arXiv:2503.11923 (v1),
   https://arxiv.org/abs/2503.11923. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11923.Basic
public import PaperLib.Combinatorics.Digraph.RootedForest

/-!
# Paths, Cycles, and Regular Color Classes

This module formalizes the first half of Section 1.1 (`Paths, cycles and products`,
`\label{Sec1}`) of *Bikernels by monochromatic paths* by Dennis J. Diaz-Diaz, Isaías F.
de-la-Fuente-Jimenez, Teresa I. Hoekstra-Mendoza, Miguel E. Licona-Velázquez, and Victoria
Terrones-Segura (`arXiv:2503.11923v1`), covering Proposition 1 (`\label{traybi}`), Lemma 2
(`\label{ciclo}`), Remark 1 (`\label{clasesdecolor}`), and Theorem 1 (under standard Lean axioms):

1. **Bicolored directed paths (Proposition 1, `\label{traybi}`)**: characterizes when a properly
   bicolored directed path `orientedPath n` (`1 ≤ n`)—and any digraph isomorphic to it—admits a
   bikernel by monochromatic paths (`orientedPath_hasBikernel_iff`,
   `orientedPath_hasBikernel_iff_of_iso`), together with the adjacent critical-pair extraction
   `orientedPath_exists_adj_critical_of_not_hasBikernel`.
2. **Bicolored directed cycles (Lemma 2, `\label{ciclo}`)**: characterizes when a properly
   bicolored directed cycle `directedCycle n` (`2 ≤ n`, and `3 ≤ n` in simple-path form)—and any
   digraph isomorphic to it—admits a unique bikernel (`directedCycle_existsUnique_bikernel_iff`,
   `directedCycle_hasBikernel_iff`, `directedCycle_existsUnique_bikernel_iff_length_le_two`,
   `directedCycle_existsUnique_bikernel_iff_of_iso`).
3. **Regular color classes (Remark 1, `\label{clasesdecolor}`, and Theorem 1)**: proves that in a
   finite `(2, 2)`-regular bicolored digraph where every vertex has colored out-degrees and
   in-degrees equal to `1`, each color class admits a unique directed 1-factor and a spanning
   decomposition into vertex-disjoint directed cycles
   (`regular_existsUnique_oneFactor_and_cycle_decomp`), every bikernel intersects each monochromatic
   directed cycle in a unique vertex (`isBikernel_existsUnique_mem_cycle_of_regular`), and hence
   both color classes have the same number of disjoint cycles
   (`permCycleCount_eq_of_isOneFactor_of_hasBikernel`,
   `permCycleCount_eq_of_regular_of_hasBikernel`).

## Main declarations

- `Papers.«arxiv-2503.11923».orientedPath_hasBikernel_iff`
- `Papers.«arxiv-2503.11923».orientedPath_hasBikernel_iff_of_iso`
- `Papers.«arxiv-2503.11923».orientedPath_exists_adj_critical_of_not_hasBikernel`
- `Papers.«arxiv-2503.11923».directedCycle_existsUnique_bikernel_iff`
- `Papers.«arxiv-2503.11923».directedCycle_hasBikernel_iff`
- `Papers.«arxiv-2503.11923».directedCycle_hasBikernel_iff_existsUnique`
- `Papers.«arxiv-2503.11923».directedCycle_exists_consec_adj_of_not_hasBikernel`
- `Papers.«arxiv-2503.11923».directedCycle_existsUnique_bikernel_iff_length_le_two`
- `Papers.«arxiv-2503.11923».directedCycle_existsUnique_bikernel_iff_of_iso`
- `Papers.«arxiv-2503.11923».directedCycle_hasBikernel_iff_of_iso`
- `Papers.«arxiv-2503.11923».directedCycle_existsUnique_bikernel_iff_length_le_two_of_iso`
- `Papers.«arxiv-2503.11923».IsDisjointCycleDecomp`
- `Papers.«arxiv-2503.11923».existsUnique_isOneFactor_of_outDegree_inDegree_eq_one`
- `Papers.«arxiv-2503.11923».adj_iff_eq_of_isOneFactor_of_outDegree_eq_one`
- `Papers.«arxiv-2503.11923».exists_isDisjointCycleDecomp_of_isOneFactor`
- `Papers.«arxiv-2503.11923».regular_existsUnique_oneFactor_and_cycle_decomp`
- `Papers.«arxiv-2503.11923».isBikernel_existsUnique_mem_cycle_of_regular`
- `Papers.«arxiv-2503.11923».cycleDecomp_eq_of_isOneFactor_of_hasBikernel`
- `Papers.«arxiv-2503.11923».permCycleCount_eq_of_isOneFactor_of_hasBikernel`
- `Papers.«arxiv-2503.11923».permCycleCount_eq_of_regular_of_hasBikernel`

## Source correspondence

- Formalized version: `arXiv:2503.11923v1` (`main.tex`,
  lines 224–262).
- Proposition 1 (`\label{traybi}`, lines 225–239): `orientedPath_hasBikernel_iff`,
  `orientedPath_hasBikernel_iff_of_iso`,
  `orientedPath_exists_adj_critical_of_not_hasBikernel`.
- Lemma 2 (`\label{ciclo}`, lines 240–247): `directedCycle_existsUnique_bikernel_iff`,
  `directedCycle_hasBikernel_iff`, `directedCycle_hasBikernel_iff_existsUnique`,
  `directedCycle_exists_consec_adj_of_not_hasBikernel`,
  `directedCycle_existsUnique_bikernel_iff_length_le_two`,
  `directedCycle_existsUnique_bikernel_iff_of_iso`, `directedCycle_hasBikernel_iff_of_iso`,
  `directedCycle_existsUnique_bikernel_iff_length_le_two_of_iso`.
- Remark 1 (`\label{clasesdecolor}`, lines 249–255):
  `IsDisjointCycleDecomp`, `existsUnique_isOneFactor_of_outDegree_inDegree_eq_one`,
  `exists_isDisjointCycleDecomp_of_isOneFactor`,
  `regular_existsUnique_oneFactor_and_cycle_decomp`,
  `isBikernel_existsUnique_mem_cycle_of_regular`.
- Theorem 1 (lines 257–262): `cycleDecomp_eq_of_isOneFactor_of_hasBikernel`,
  `permCycleCount_eq_of_isOneFactor_of_hasBikernel`,
  `permCycleCount_eq_of_regular_of_hasBikernel`.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2503_11923

/-! ### 1. Color, Monochromatic Path, and Isomorphism Helpers -/

section Helpers
variable {V W : Type*}

private lemma arc1_adj_toDigraph {G : BicoloredDigraph V} {u v : V} (h : G.arc1.Adj u v) :
    G.toDigraph.Adj u v :=
  (BicoloredDigraph.toDigraph_adj G u v).mpr (.inl h)

private lemma arc2_adj_toDigraph {G : BicoloredDigraph V} {u v : V} (h : G.arc2.Adj u v) :
    G.toDigraph.Adj u v :=
  (BicoloredDigraph.toDigraph_adj G u v).mpr (.inr h)

private lemma colorDigraph_adj_toDigraph {G : BicoloredDigraph V} {c : ArcColor} {u v : V}
    (h : (G.colorDigraph c).Adj u v) : G.toDigraph.Adj u v := by
  cases c with
  | one => rw [BicoloredDigraph.colorDigraph_one] at h; exact arc1_adj_toDigraph h
  | two => rw [BicoloredDigraph.colorDigraph_two] at h; exact arc2_adj_toDigraph h

private lemma arc1_not_arc2 {G : BicoloredDigraph V} (hprop : G.IsProperlyBicolored)
    {u v : V} (h1 : G.arc1.Adj u v) : ¬ G.arc2.Adj u v :=
  fun h2 ↦ (BicoloredDigraph.isProperlyBicolored_iff G).mp hprop ⟨h1, h2⟩

private lemma arc2_not_arc1 {G : BicoloredDigraph V} (hprop : G.IsProperlyBicolored)
    {u v : V} (h2 : G.arc2.Adj u v) : ¬ G.arc1.Adj u v :=
  fun h1 ↦ (BicoloredDigraph.isProperlyBicolored_iff G).mp hprop ⟨h1, h2⟩

private lemma colorDigraph_not_adj_other {G : BicoloredDigraph V}
    (hprop : G.IsProperlyBicolored) {c : ArcColor} {u v : V}
    (h : (G.colorDigraph c).Adj u v) : ¬ (G.colorDigraph c.other).Adj u v := by
  cases c with
  | one =>
    rw [BicoloredDigraph.colorDigraph_one] at h
    rw [ArcColor.other_one, BicoloredDigraph.colorDigraph_two]
    exact arc1_not_arc2 hprop h
  | two =>
    rw [BicoloredDigraph.colorDigraph_two] at h
    rw [ArcColor.other_two, BicoloredDigraph.colorDigraph_one]
    exact arc2_not_arc1 hprop h

private lemma arc2_of_not_arc1 {G : BicoloredDigraph V} {u v : V}
    (h : G.toDigraph.Adj u v) (h1 : ¬ G.arc1.Adj u v) : G.arc2.Adj u v :=
  ((BicoloredDigraph.toDigraph_adj G u v).mp h).resolve_left h1

private lemma arc1_of_not_arc2 {G : BicoloredDigraph V} {u v : V}
    (h : G.toDigraph.Adj u v) (h2 : ¬ G.arc2.Adj u v) : G.arc1.Adj u v :=
  ((BicoloredDigraph.toDigraph_adj G u v).mp h).resolve_right h2

private lemma toDigraph_adj_colorDigraph_or {G : BicoloredDigraph V} {u v : V}
    (h : G.toDigraph.Adj u v) (c : ArcColor) :
    (G.colorDigraph c).Adj u v ∨ (G.colorDigraph c.other).Adj u v := by
  rw [BicoloredDigraph.toDigraph_adj] at h
  cases c with
  | one => simpa using h
  | two => simpa using h.symm

private lemma even_pred_of_odd {k : ℕ} (hk : Odd k) : Even (k - 1) := by
  obtain ⟨m, hm⟩ := hk
  exact ⟨m, by omega⟩

private lemma odd_pred_of_even {k : ℕ} (hkpos : 0 < k) (hk : Even k) : Odd (k - 1) := by
  obtain ⟨m, hm⟩ := hk
  exact ⟨m - 1, by omega⟩

private lemma exists_consec_adj_of_monochromaticPath_three_le {G : BicoloredDigraph V}
    {c : ArcColor} {P : List V} (hP : G.IsMonochromaticPath c P) (hlen : 3 ≤ P.length) :
    ∃ x y z : V, (G.colorDigraph c).Adj x y ∧ (G.colorDigraph c).Adj y z := by
  rw [BicoloredDigraph.isMonochromaticPath_iff] at hP
  have h01 := List.isChain_iff_getElem.mp hP.isChain 0 (by omega)
  have h12 := List.isChain_iff_getElem.mp hP.isChain 1 (by omega)
  exact ⟨P[0], P[1], P[2], h01, h12⟩

private lemma transGen_adj_of_no_consec {G : BicoloredDigraph V}
    (hnoconsec : ∀ c x y z, ¬ ((G.colorDigraph c).Adj x y ∧ (G.colorDigraph c).Adj y z))
    {c : ArcColor} {u v : V} (htr : Relation.TransGen (G.colorDigraph c).Adj u v) :
    (G.colorDigraph c).Adj u v := by
  induction htr with
  | single h => exact h
  | @tail b d _ hbd ih => exact (hnoconsec c _ b d ⟨ih, hbd⟩).elim

private lemma toDigraph_mapEquiv_of_iso {D : Digraph V} {E : Digraph W} (G : BicoloredDigraph V)
    (hG : G.toDigraph = D) (e : D.Iso E) :
    (G.mapEquiv e.toEquiv).toDigraph = E := by
  rw [BicoloredDigraph.mapEquiv_toDigraph, hG]
  ext x y
  rw [Digraph.mapEquiv_adj]
  have hrel := (e.map_rel_iff (a := e.symm x) (b := e.symm y)).symm
  rwa [RelIso.apply_symm_apply, RelIso.apply_symm_apply] at hrel

private lemma mapEquiv_isMonochromaticPath_iff (G : BicoloredDigraph V) (e : V ≃ W)
    (c : ArcColor) (P : List V) :
    (G.mapEquiv e).IsMonochromaticPath c (P.map e) ↔ G.IsMonochromaticPath c P := by
  simp only [BicoloredDigraph.isMonochromaticPath_iff, Digraph.isDirectedPath_iff,
    BicoloredDigraph.mapEquiv_colorDigraph, ne_eq, List.map_eq_nil_iff,
    List.nodup_map_iff e.injective, List.isChain_map, Digraph.mapEquiv_adj, e.symm_apply_apply]

private lemma mapEquiv_monochromaticPath_le_iff (G : BicoloredDigraph V) (e : V ≃ W) :
    (∀ c P, (G.mapEquiv e).IsMonochromaticPath c P → P.length ≤ 2) ↔
      (∀ c P, G.IsMonochromaticPath c P → P.length ≤ 2) := by
  constructor
  · intro h c P hP
    have h' := h c (P.map e) ((mapEquiv_isMonochromaticPath_iff G e c P).mpr hP)
    simpa using h'
  · intro h c Q hQ
    have hmap : Q = (Q.map e.symm).map e := by simp
    have hP : G.IsMonochromaticPath c (Q.map e.symm) := by
      rw [← mapEquiv_isMonochromaticPath_iff G e c (Q.map e.symm), ← hmap]
      exact hQ
    simpa using h c (Q.map e.symm) hP

private lemma mapEquiv_consec_adj_iff (G : BicoloredDigraph V) (e : V ≃ W) :
    (∀ c x y z, ¬ (((G.mapEquiv e).colorDigraph c).Adj x y ∧
        ((G.mapEquiv e).colorDigraph c).Adj y z)) ↔
      (∀ c x y z, ¬ ((G.colorDigraph c).Adj x y ∧ (G.colorDigraph c).Adj y z)) := by
  simp only [BicoloredDigraph.mapEquiv_colorDigraph, Digraph.mapEquiv_adj]
  constructor
  · intro h c x y z hxy
    exact h c (e x) (e y) (e z) (by simpa using hxy)
  · intro h c x y z hxy
    exact h c (e.symm x) (e.symm y) (e.symm z) hxy

private lemma mapEquiv_isSink_iff (G : BicoloredDigraph V) (e : V ≃ W) (v : V) :
    (G.mapEquiv e).IsSink (e v) ↔ G.IsSink v := by
  simp only [BicoloredDigraph.isSink_iff, BicoloredDigraph.mapEquiv_toDigraph,
    Digraph.mapEquiv_adj]
  constructor
  · intro h x hx
    exact h (e x) (by simpa using hx)
  · intro h y hy
    exact h (e.symm y) (by simpa using hy)

private lemma mapEquiv_sink_arc1_iff (G : BicoloredDigraph V) (e : V ≃ W) :
    (∀ v z, (G.mapEquiv e).IsSink z → (G.mapEquiv e).toDigraph.Adj v z →
        (G.mapEquiv e).arc1.Adj v z) ↔
      (∀ v z, G.IsSink z → G.toDigraph.Adj v z → G.arc1.Adj v z) := by
  constructor
  · intro h v z hz hvz
    have hz' : (G.mapEquiv e).IsSink (e z) := (mapEquiv_isSink_iff G e z).mpr hz
    have hvz' : (G.mapEquiv e).toDigraph.Adj (e v) (e z) := by
      rw [BicoloredDigraph.mapEquiv_toDigraph, Digraph.mapEquiv_adj]; simpa using hvz
    have hadj := h (e v) (e z) hz' hvz'
    rw [BicoloredDigraph.mapEquiv_arc1, Digraph.mapEquiv_adj] at hadj
    simpa using hadj
  · intro h v z hz hvz
    have hz' : G.IsSink (e.symm z) := by
      rw [← mapEquiv_isSink_iff G e (e.symm z), e.apply_symm_apply]; exact hz
    have hvz' : G.toDigraph.Adj (e.symm v) (e.symm z) := by
      rwa [BicoloredDigraph.mapEquiv_toDigraph, Digraph.mapEquiv_adj] at hvz
    rw [BicoloredDigraph.mapEquiv_arc1, Digraph.mapEquiv_adj]
    exact h (e.symm v) (e.symm z) hz' hvz'

end Helpers

/-! ### 2. Proposition 1 (`\label{traybi}`): Bicolored Directed Paths -/

section Paths

private lemma orientedPath_isOneSink_of_arc2 {n : ℕ} {G : BicoloredDigraph (Fin n)}
    (hG : G.toDigraph = Digraph.orientedPath n) (hprop : G.IsProperlyBicolored)
    {x y : Fin n} (hxy : G.arc2.Adj x y) : G.IsOneSink x := by
  rw [BicoloredDigraph.isOneSink_iff]
  intro w hxw
  have hxy' : (Digraph.orientedPath n).Adj x y := hG ▸ arc2_adj_toDigraph hxy
  have hxw' : (Digraph.orientedPath n).Adj x w := hG ▸ arc1_adj_toDigraph hxw
  have hwy : w = y := Fin.ext (by rw [Digraph.orientedPath_adj] at hxy' hxw'; omega)
  subst hwy
  exact arc2_not_arc1 hprop hxy hxw

private lemma orientedPath_isTwoSource_of_arc1 {n : ℕ} {G : BicoloredDigraph (Fin n)}
    (hG : G.toDigraph = Digraph.orientedPath n) (hprop : G.IsProperlyBicolored)
    {x y : Fin n} (hxy : G.arc1.Adj x y) : G.IsTwoSource y := by
  rw [BicoloredDigraph.isTwoSource_iff]
  intro w hwy
  have hxy' : (Digraph.orientedPath n).Adj x y := hG ▸ arc1_adj_toDigraph hxy
  have hwy' : (Digraph.orientedPath n).Adj w y := hG ▸ arc2_adj_toDigraph hwy
  have hwx : w = x := Fin.ext (by rw [Digraph.orientedPath_adj] at hxy' hwy'; omega)
  subst hwx
  exact arc1_not_arc2 hprop hxy hwy

private lemma orientedPath_isSink_last {n : ℕ} (hn : 1 ≤ n) {G : BicoloredDigraph (Fin n)}
    (hG : G.toDigraph = Digraph.orientedPath n) :
    G.IsSink ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
  rw [BicoloredDigraph.isSink_iff, hG]
  intro x hx
  rw [Digraph.orientedPath_adj] at hx
  dsimp only at hx
  have := x.isLt
  omega

private lemma orientedPath_isSource_zero {n : ℕ} (hn : 1 ≤ n) {G : BicoloredDigraph (Fin n)}
    (hG : G.toDigraph = Digraph.orientedPath n) :
    G.IsSource ⟨0, hn⟩ := by
  rw [BicoloredDigraph.isSource_iff, hG]
  intro x hx
  rw [Digraph.orientedPath_adj] at hx
  dsimp only at hx
  omega

private lemma orientedPath_color_alt_of_no_consec {n : ℕ} (hn : 2 ≤ n)
    {G : BicoloredDigraph (Fin n)} (hG : G.toDigraph = Digraph.orientedPath n)
    (hnoconsec : ∀ c x y z, ¬ ((G.colorDigraph c).Adj x y ∧ (G.colorDigraph c).Adj y z))
    (hlast : G.arc1.Adj ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩) :
    ∀ k : ℕ, (hk : k + 1 < n) →
      (Even (n - 2 - k) → G.arc1.Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩) ∧
      (Odd (n - 2 - k) → G.arc2.Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩) := by
  intro k hk
  induction hd : n - 2 - k generalizing k with
  | zero =>
    have hk_eq : k = n - 2 := by omega
    subst hk_eq
    have hfin : (⟨n - 2 + 1, hk⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
      ext; simp; omega
    refine ⟨fun _ ↦ hfin ▸ hlast, fun hodd ↦ absurd hodd (by simp)⟩
  | succ d ih =>
    have hk2 : k + 2 < n := by omega
    have ih' := ih (k + 1) hk2 (by omega)
    have hadj : G.toDigraph.Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
      rw [hG, Digraph.orientedPath_adj]
    rcases toDigraph_adj_colorDigraph_or hadj .one with h1 | h2
    · rw [BicoloredDigraph.colorDigraph_one] at h1
      refine ⟨fun _ ↦ h1, fun hodd ↦ ?_⟩
      have heven : Even d := by
        obtain ⟨m, hm⟩ := hodd
        exact ⟨m, by omega⟩
      have hnext := ih'.1 heven
      have hcontra := hnoconsec .one ⟨k, by omega⟩ ⟨k + 1, hk⟩ ⟨k + 2, hk2⟩
      simp only [BicoloredDigraph.colorDigraph_one] at hcontra
      exact (hcontra ⟨h1, hnext⟩).elim
    · rw [ArcColor.other_one, BicoloredDigraph.colorDigraph_two] at h2
      refine ⟨fun heven ↦ ?_, fun _ ↦ h2⟩
      have hodd : Odd d := by
        obtain ⟨m, hm⟩ := heven
        exact ⟨m - 1, by omega⟩
      have hnext := ih'.2 hodd
      have hcontra := hnoconsec .two ⟨k, by omega⟩ ⟨k + 1, hk⟩ ⟨k + 2, hk2⟩
      simp only [BicoloredDigraph.colorDigraph_two] at hcontra
      exact (hcontra ⟨h2, hnext⟩).elim

/-- Helper extraction for Theorem 3 (`\label{prodtray}`): if a properly bicolored directed path
`orientedPath n` (`1 ≤ n`) admits no bikernel, then it contains two adjacent vertices that are
either both `1`-sinks or both `2`-sources. -/
theorem orientedPath_exists_adj_critical_of_not_hasBikernel {n : ℕ} (hn : 1 ≤ n)
    {G : BicoloredDigraph (Fin n)} (hG : G.toDigraph = Digraph.orientedPath n)
    (hprop : G.IsProperlyBicolored) (hno : ¬ G.HasBikernel) :
    ∃ x y : Fin n, (Digraph.orientedPath n).Adj x y ∧
      ((G.IsOneSink x ∧ G.IsOneSink y) ∨ (G.IsTwoSource x ∧ G.IsTwoSource y)) := by
  by_cases hconsec : ∃ c x y z, (G.colorDigraph c).Adj x y ∧ (G.colorDigraph c).Adj y z
  · obtain ⟨c, x, y, z, hxy, hyz⟩ := hconsec
    cases c with
    | one =>
      rw [BicoloredDigraph.colorDigraph_one] at hxy hyz
      refine ⟨y, z, hG ▸ arc1_adj_toDigraph hyz, .inr ⟨?_, ?_⟩⟩
      · exact orientedPath_isTwoSource_of_arc1 hG hprop hxy
      · exact orientedPath_isTwoSource_of_arc1 hG hprop hyz
    | two =>
      rw [BicoloredDigraph.colorDigraph_two] at hxy hyz
      refine ⟨x, y, hG ▸ arc2_adj_toDigraph hxy, .inl ⟨?_, ?_⟩⟩
      · exact orientedPath_isOneSink_of_arc2 hG hprop hxy
      · exact orientedPath_isOneSink_of_arc2 hG hprop hyz
  · have hnoconsec :
        ∀ c x y z, ¬ ((G.colorDigraph c).Adj x y ∧ (G.colorDigraph c).Adj y z) :=
      fun c x y z ⟨h1, h2⟩ ↦ hconsec ⟨c, x, y, z, h1, h2⟩
    by_cases h2 : n < 2
    · have hn1 : n = 1 := by omega
      subst hn1
      exfalso
      apply hno
      rw [BicoloredDigraph.hasBikernel_iff]
      refine ⟨{0}, ?_⟩
      rw [BicoloredDigraph.isBikernel_iff]
      refine ⟨⟨0, rfl⟩, ?_, ?_, ?_⟩
      · rw [BicoloredDigraph.isIndependentByMonochromaticPaths_iff_not_transGen]
        intro u hu v hv hne
        exact (hne (Subsingleton.elim u v)).elim
      · rw [BicoloredDigraph.isAbsorbentColor1_iff_transGen]
        intro v hv
        exact (hv (Subsingleton.elim v 0 ▸ rfl)).elim
      · rw [BicoloredDigraph.isDominantColor2_iff_transGen]
        intro v hv
        exact (hv (Subsingleton.elim v 0 ▸ rfl)).elim
    · have hn2 : 2 ≤ n := by omega
      have hlast_adj : G.toDigraph.Adj ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ := by
        rw [hG, Digraph.orientedPath_adj]; dsimp only; omega
      by_cases hlast1 : G.arc1.Adj ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩
      · have hodd : ¬ Odd n := by
          intro hodd
          exfalso
          apply hno
          let B : Set (Fin n) := {i | Even i.val}
          rw [BicoloredDigraph.hasBikernel_iff]
          refine ⟨B, ?_⟩
          rw [BicoloredDigraph.isBikernel_iff]
          refine ⟨⟨⟨0, hn⟩, Even.zero⟩, ?_, ?_, ?_⟩
          · rw [BicoloredDigraph.isIndependentByMonochromaticPaths_iff_not_transGen]
            intro u hu v hv hne c htr
            have hadj := transGen_adj_of_no_consec hnoconsec htr
            have hpath : (Digraph.orientedPath n).Adj u v :=
              hG ▸ colorDigraph_adj_toDigraph hadj
            rw [Digraph.orientedPath_adj] at hpath
            have hu' : Even u.val := hu
            have hv' : Even v.val := hv
            rw [← hpath] at hv'
            exact (Nat.even_add_one.mp hv') hu'
          · rw [BicoloredDigraph.isAbsorbentColor1_iff_transGen]
            intro v hv
            have hvo : Odd v.val := Nat.not_even_iff_odd.mp hv
            have hvlt : v.val + 1 < n := by
              have : v.val ≠ n - 1 := by
                intro heq
                have : Even (n - 1) := even_pred_of_odd hodd
                rw [← heq] at this
                exact hv this
              omega
            refine ⟨⟨v.val + 1, hvlt⟩, ?_, .single ?_⟩
            · exact hvo.add_one
            · have heven_dist : Even (n - 2 - v.val) := by
                obtain ⟨k, hk⟩ := hodd
                obtain ⟨m, hm⟩ := hvo
                exact ⟨k - m - 1, by omega⟩
              exact (orientedPath_color_alt_of_no_consec hn2 hG hnoconsec hlast1
                v.val hvlt).1 heven_dist
          · rw [BicoloredDigraph.isDominantColor2_iff_transGen]
            intro v hv
            have hvo : Odd v.val := Nat.not_even_iff_odd.mp hv
            have hvpos : 0 < v.val := Nat.pos_of_ne_zero fun h0 ↦ hv (by simp [B, h0])
            have hvlt : v.val - 1 + 1 < n := by omega
            have hpre_eq : (⟨v.val - 1 + 1, hvlt⟩ : Fin n) = v := Fin.ext (by dsimp only; omega)
            refine ⟨⟨v.val - 1, by omega⟩, ?_, .single ?_⟩
            · exact even_pred_of_odd hvo
            · have hodd_dist : Odd (n - 2 - (v.val - 1)) := by
                obtain ⟨k, hk⟩ := hodd
                obtain ⟨m, hm⟩ := hvo
                exact ⟨k - m - 1, by omega⟩
              simpa [hpre_eq] using
                (orientedPath_color_alt_of_no_consec hn2 hG hnoconsec hlast1
                  (v.val - 1) hvlt).2 hodd_dist
        have heven : Even n := Nat.not_odd_iff_even.mp hodd
        have h01_even : Even (n - 2 - 0) := by
          obtain ⟨k, hk⟩ := heven
          exact ⟨k - 1, by omega⟩
        have h01 : G.arc1.Adj ⟨0, hn⟩ ⟨1, hn2⟩ :=
          (orientedPath_color_alt_of_no_consec hn2 hG hnoconsec hlast1 0 hn2).1 h01_even
        refine ⟨⟨0, hn⟩, ⟨1, hn2⟩, by rw [Digraph.orientedPath_adj], .inr ⟨?_, ?_⟩⟩
        · exact (orientedPath_isSource_zero hn hG).isTwoSource
        · exact orientedPath_isTwoSource_of_arc1 hG hprop h01
      · have hlast2 : G.arc2.Adj ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ :=
          arc2_of_not_arc1 hlast_adj hlast1
        refine ⟨⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩,
          by rw [Digraph.orientedPath_adj]; dsimp only; omega, .inl ⟨?_, ?_⟩⟩
        · exact orientedPath_isOneSink_of_arc2 hG hprop hlast2
        · exact (orientedPath_isSink_last hn hG).isOneSink

/-- Proposition 1 (`\label{traybi}`), canonical form on `Digraph.orientedPath n`:
a properly bicolored directed path `P_n` (`1 ≤ n`) has a bikernel if and only if it contains no
monochromatic directed path of `3` or more vertices, `n` is odd, and every arc into a sink has
color `1`. -/
theorem orientedPath_hasBikernel_iff {n : ℕ} (hn : 1 ≤ n)
    {G : BicoloredDigraph (Fin n)} (hG : G.toDigraph = Digraph.orientedPath n)
    (hprop : G.IsProperlyBicolored) :
    G.HasBikernel ↔
      (∀ c P, G.IsMonochromaticPath c P → P.length ≤ 2) ∧
        Odd n ∧ ∀ v z : Fin n, G.IsSink z → G.toDigraph.Adj v z → G.arc1.Adj v z := by
  constructor
  · intro hbik
    rw [BicoloredDigraph.hasBikernel_iff] at hbik
    obtain ⟨B, hB⟩ := hbik
    have hnoconsec :
        ∀ (c : ArcColor) (x y z : Fin n),
          ¬ ((G.colorDigraph c).Adj x y ∧ (G.colorDigraph c).Adj y z) := by
      intro c x y z ⟨hxy, hyz⟩
      cases c with
      | one =>
        rw [BicoloredDigraph.colorDigraph_one] at hxy hyz
        have hy := orientedPath_isTwoSource_of_arc1 hG hprop hxy
        have hz := orientedPath_isTwoSource_of_arc1 hG hprop hyz
        have hne : y ≠ z := fun h ↦ by
          have : (Digraph.orientedPath n).Adj y z := hG ▸ arc1_adj_toDigraph hyz
          rw [Digraph.orientedPath_adj] at this; omega
        exact hB.not_adj (hB.mem_of_isTwoSource hy) (hB.mem_of_isTwoSource hz) hne .one
          (by simpa using hyz)
      | two =>
        rw [BicoloredDigraph.colorDigraph_two] at hxy hyz
        have hx := orientedPath_isOneSink_of_arc2 hG hprop hxy
        have hy := orientedPath_isOneSink_of_arc2 hG hprop hyz
        have hne : x ≠ y := fun h ↦ by
          have : (Digraph.orientedPath n).Adj x y := hG ▸ arc2_adj_toDigraph hxy
          rw [Digraph.orientedPath_adj] at this; omega
        exact hB.not_adj (hB.mem_of_isOneSink hx) (hB.mem_of_isOneSink hy) hne .two
          (by simpa using hxy)
    have hlen : ∀ c P, G.IsMonochromaticPath c P → P.length ≤ 2 := by
      intro c P hP
      by_contra hgt
      have h3 : 3 ≤ P.length := by omega
      obtain ⟨x, y, z, hxy, hyz⟩ := exists_consec_adj_of_monochromaticPath_three_le hP h3
      exact hnoconsec c x y z ⟨hxy, hyz⟩
    have hsink : ∀ v z : Fin n, G.IsSink z → G.toDigraph.Adj v z → G.arc1.Adj v z := by
      intro v z hz hvz
      by_contra hn1
      have hvz2 : G.arc2.Adj v z := arc2_of_not_arc1 hvz hn1
      have hv1 : G.IsOneSink v := orientedPath_isOneSink_of_arc2 hG hprop hvz2
      have hz1 : G.IsOneSink z := hz.isOneSink
      have hne : v ≠ z := fun h ↦ by
        rw [hG, Digraph.orientedPath_adj] at hvz; omega
      exact hB.not_adj (hB.mem_of_isOneSink hv1) (hB.mem_of_isOneSink hz1) hne .two
        (by simpa using hvz2)
    have hodd : Odd n := by
      by_contra hne
      have heven : Even n := Nat.not_odd_iff_even.mp hne
      have hn2 : 2 ≤ n := by obtain ⟨k, hk⟩ := heven; omega
      have hlast1 : G.arc1.Adj ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ :=
        hsink ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩
          (orientedPath_isSink_last hn hG)
          (by rw [hG, Digraph.orientedPath_adj]; dsimp only; omega)
      have h01_even : Even (n - 2 - 0) := by
        obtain ⟨k, hk⟩ := heven
        exact ⟨k - 1, by omega⟩
      have h01 : G.arc1.Adj ⟨0, hn⟩ ⟨1, hn2⟩ :=
        (orientedPath_color_alt_of_no_consec hn2 hG hnoconsec hlast1 0 hn2).1 h01_even
      have h0s : G.IsTwoSource ⟨0, hn⟩ := (orientedPath_isSource_zero hn hG).isTwoSource
      have h1s : G.IsTwoSource ⟨1, hn2⟩ := orientedPath_isTwoSource_of_arc1 hG hprop h01
      have hne01 : (⟨0, hn⟩ : Fin n) ≠ ⟨1, hn2⟩ := by intro h; simp at h
      exact hB.not_adj (hB.mem_of_isTwoSource h0s) (hB.mem_of_isTwoSource h1s) hne01 .one
        (by simpa using h01)
    exact ⟨hlen, hodd, hsink⟩
  · rintro ⟨hlen, hodd, hsink⟩
    by_contra hno
    obtain ⟨x, y, hadj, (⟨hx1, hy1⟩ | ⟨hx2, hy2⟩)⟩ :=
      orientedPath_exists_adj_critical_of_not_hasBikernel hn hG hprop hno
    · have hxy : G.toDigraph.Adj x y := hG ▸ hadj
      by_cases hy_sink : G.IsSink y
      · rw [BicoloredDigraph.isOneSink_iff] at hx1
        exact hx1 y (hsink x y hy_sink hxy)
      · rw [BicoloredDigraph.isSink_iff] at hy_sink
        push Not at hy_sink
        obtain ⟨z, hyz⟩ := hy_sink
        rw [BicoloredDigraph.isOneSink_iff] at hx1 hy1
        have hxy2 : G.arc2.Adj x y := arc2_of_not_arc1 hxy (hx1 y)
        have hyz2 : G.arc2.Adj y z := arc2_of_not_arc1 hyz (hy1 z)
        have hxz : x ≠ z := fun h ↦ by
          have hyz' : (Digraph.orientedPath n).Adj y z := hG ▸ hyz
          rw [Digraph.orientedPath_adj] at hadj hyz'; omega
        have hxy_ne : x ≠ y := fun h ↦ by rw [Digraph.orientedPath_adj] at hadj; omega
        have hyz_ne : y ≠ z := fun h ↦ by
          have hyz' : (Digraph.orientedPath n).Adj y z := hG ▸ hyz
          rw [Digraph.orientedPath_adj] at hyz'; omega
        have hP : G.IsMonochromaticPath .two [x, y, z] := by
          rw [BicoloredDigraph.isMonochromaticPath_iff, Digraph.isDirectedPath_iff]
          refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
          · simp [hxy_ne, hxz, hyz_ne]
          · simp [List.isChain_cons_cons, hxy2, hyz2]
        have hle := hlen .two [x, y, z] hP
        simp at hle
    · have hxy : G.toDigraph.Adj x y := hG ▸ hadj
      by_cases hx_src : G.IsSource x
      · have hnoconsec :
            ∀ (c : ArcColor) (a b d : Fin n),
              ¬ ((G.colorDigraph c).Adj a b ∧ (G.colorDigraph c).Adj b d) := by
          intro c a b d ⟨hab, hbd⟩
          have hab' : (Digraph.orientedPath n).Adj a b := hG ▸ colorDigraph_adj_toDigraph hab
          have hbd' : (Digraph.orientedPath n).Adj b d := hG ▸ colorDigraph_adj_toDigraph hbd
          rw [Digraph.orientedPath_adj] at hab' hbd'
          have hP : G.IsMonochromaticPath c [a, b, d] := by
            rw [BicoloredDigraph.isMonochromaticPath_iff, Digraph.isDirectedPath_iff]
            refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
            · simp [Fin.ext_iff]; omega
            · simp [List.isChain_cons_cons, hab, hbd]
          have := hlen c [a, b, d] hP
          simp at this
        have hn2 : 2 ≤ n := by
          rw [Digraph.orientedPath_adj] at hadj; have := y.isLt; omega
        have hlast1 : G.arc1.Adj ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ :=
          hsink ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩
            (orientedPath_isSink_last hn hG)
            (by rw [hG, Digraph.orientedPath_adj]; dsimp only; omega)
        rw [BicoloredDigraph.isTwoSource_iff] at hy2
        have hxy1 : G.arc1.Adj x y := arc1_of_not_arc2 hxy (hy2 x)
        have hx0 : x = ⟨0, hn⟩ := by
          rw [BicoloredDigraph.isSource_iff, hG, ← Digraph.isSource_iff,
            Digraph.isSource_orientedPath_iff] at hx_src
          exact Fin.ext hx_src
        subst hx0
        have hy1 : y = ⟨1, hn2⟩ := by
          rw [Digraph.orientedPath_adj] at hadj
          exact Fin.ext (by simpa using hadj.symm)
        subst hy1
        have hodd_dist : Odd (n - 2 - 0) := by
          obtain ⟨k, hk⟩ := hodd
          exact ⟨k - 1, by omega⟩
        have h01_2 := (orientedPath_color_alt_of_no_consec hn2 hG hnoconsec hlast1
          0 hn2).2 hodd_dist
        exact arc1_not_arc2 hprop hxy1 h01_2
      · rw [BicoloredDigraph.isSource_iff] at hx_src
        push Not at hx_src
        obtain ⟨w, hwx⟩ := hx_src
        rw [BicoloredDigraph.isTwoSource_iff] at hx2 hy2
        have hwx1 : G.arc1.Adj w x := arc1_of_not_arc2 hwx (hx2 w)
        have hxy1 : G.arc1.Adj x y := arc1_of_not_arc2 hxy (hy2 x)
        have hwx' : (Digraph.orientedPath n).Adj w x := hG ▸ hwx
        rw [Digraph.orientedPath_adj] at hwx' hadj
        have hP : G.IsMonochromaticPath .one [w, x, y] := by
          rw [BicoloredDigraph.isMonochromaticPath_iff, Digraph.isDirectedPath_iff]
          refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
          · simp [Fin.ext_iff]; omega
          · simp [List.isChain_cons_cons, hwx1, hxy1]
        have hle := hlen .one [w, x, y] hP
        simp at hle

/-- Proposition 1 (`\label{traybi}`), transferred along a digraph isomorphism
`e : G.toDigraph.Iso (Digraph.orientedPath n)`. -/
theorem orientedPath_hasBikernel_iff_of_iso {V : Type*} {n : ℕ} (hn : 1 ≤ n)
    {G : BicoloredDigraph V} (e : G.toDigraph.Iso (Digraph.orientedPath n))
    (hprop : G.IsProperlyBicolored) :
    G.HasBikernel ↔
      (∀ c P, G.IsMonochromaticPath c P → P.length ≤ 2) ∧
        Odd n ∧ ∀ v z : V, G.IsSink z → G.toDigraph.Adj v z → G.arc1.Adj v z := by
  let G' := G.mapEquiv e.toEquiv
  have hG' : G'.toDigraph = Digraph.orientedPath n := toDigraph_mapEquiv_of_iso G rfl e
  have hprop' : G'.IsProperlyBicolored :=
    (BicoloredDigraph.mapEquiv_isProperlyBicolored_iff G e.toEquiv).mpr hprop
  have hiff := orientedPath_hasBikernel_iff hn hG' hprop'
  rw [BicoloredDigraph.mapEquiv_hasBikernel_iff,
    mapEquiv_monochromaticPath_le_iff G e.toEquiv,
    mapEquiv_sink_arc1_iff G e.toEquiv] at hiff
  exact hiff

end Paths

/-! ### 3. Lemma 2 (`\label{ciclo}`): Bicolored Directed Cycles -/

section Cycles

private lemma directedCycle_ne_of_adj {n : ℕ} (hn : 2 ≤ n) {x y : Fin n}
    (h : (Digraph.directedCycle n).Adj x y) : x ≠ y :=
  (Digraph.isLoopless_directedCycle hn).ne_of_adj h

private lemma directedCycle_isOneSink_of_arc2 {n : ℕ} {G : BicoloredDigraph (Fin n)}
    (hG : G.toDigraph = Digraph.directedCycle n) (hprop : G.IsProperlyBicolored)
    {x y : Fin n} (hxy : G.arc2.Adj x y) : G.IsOneSink x := by
  rw [BicoloredDigraph.isOneSink_iff]
  intro w hxw
  have hxy' : (Digraph.directedCycle n).Adj x y := hG ▸ arc2_adj_toDigraph hxy
  have hxw' : (Digraph.directedCycle n).Adj x w := hG ▸ arc1_adj_toDigraph hxw
  rw [Digraph.directedCycle_adj] at hxy' hxw'
  have hwy : w = y := Fin.ext (hxw'.symm.trans hxy')
  subst hwy
  exact arc2_not_arc1 hprop hxy hxw

private lemma directedCycle_isTwoSource_of_arc1 {n : ℕ} {G : BicoloredDigraph (Fin n)}
    (hG : G.toDigraph = Digraph.directedCycle n) (hprop : G.IsProperlyBicolored)
    {x y : Fin n} (hxy : G.arc1.Adj x y) : G.IsTwoSource y := by
  rw [BicoloredDigraph.isTwoSource_iff]
  intro w hwy
  have hxy' : (Digraph.directedCycle n).Adj x y := hG ▸ arc1_adj_toDigraph hxy
  have hwy' : (Digraph.directedCycle n).Adj w y := hG ▸ arc2_adj_toDigraph hwy
  rw [Digraph.directedCycle_adj] at hxy' hwy'
  have hwx : w = x := by
    apply Fin.ext
    have hx : x.val < n := x.isLt
    have hw : w.val < n := w.isLt
    have hmod : (w.val + 1) % n = (x.val + 1) % n := hwy'.trans hxy'.symm
    by_cases hwn : w.val + 1 < n <;> by_cases hxn : x.val + 1 < n
    · rw [Nat.mod_eq_of_lt hwn, Nat.mod_eq_of_lt hxn] at hmod; omega
    · rw [Nat.mod_eq_of_lt hwn, show x.val + 1 = n by omega, Nat.mod_self] at hmod; omega
    · rw [Nat.mod_eq_of_lt hxn, show w.val + 1 = n by omega, Nat.mod_self] at hmod; omega
    · omega
  subst hwx
  exact arc1_not_arc2 hprop hxy hwy

private lemma directedCycle_alt_step {n : ℕ} (hn : 2 ≤ n)
    {G : BicoloredDigraph (Fin n)} (hG : G.toDigraph = Digraph.directedCycle n)
    (hnoconsec : ∀ c x y z, ¬ ((G.colorDigraph c).Adj x y ∧ (G.colorDigraph c).Adj y z))
    {c0 : ArcColor}
    (h01 : (G.colorDigraph c0).Adj ⟨0, by omega⟩ ⟨1 % n, Nat.mod_lt _ (by omega)⟩) :
    ∀ k : ℕ,
      (G.colorDigraph (if Even k then c0 else c0.other)).Adj
        ⟨k % n, Nat.mod_lt _ (by omega)⟩ ⟨(k + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
  intro k
  induction k with
  | zero => simpa using h01
  | succ k ih =>
    have hadj : G.toDigraph.Adj
        ⟨(k + 1) % n, Nat.mod_lt _ (by omega)⟩ ⟨(k + 2) % n, Nat.mod_lt _ (by omega)⟩ := by
      rw [hG, Digraph.directedCycle_adj, Nat.mod_add_mod]
    let ck := if Even k then c0 else c0.other
    have hck_other : (if Even (k + 1) then c0 else c0.other) = ck.other := by
      by_cases he : Even k
      · have ho : ¬ Even (k + 1) := by simp [Nat.even_add_one, he]
        simp [ck, he, ho]
      · have he' : Even (k + 1) := Nat.even_add_one.mpr he
        simp [ck, he, he']
    change (G.colorDigraph (if Even (k + 1) then c0 else c0.other)).Adj _ _
    rw [hck_other]
    rcases toDigraph_adj_colorDigraph_or hadj ck with hc | hco
    · exact (hnoconsec ck _ _ _ ⟨ih, hc⟩).elim
    · exact hco

private lemma directedCycle_even_and_existsUnique_of_no_consec {n : ℕ} (hn : 2 ≤ n)
    {G : BicoloredDigraph (Fin n)} (hG : G.toDigraph = Digraph.directedCycle n)
    (hprop : G.IsProperlyBicolored)
    (hnoconsec : ∀ c x y z, ¬ ((G.colorDigraph c).Adj x y ∧ (G.colorDigraph c).Adj y z)) :
    ∃! B : Set (Fin n), G.IsBikernel B := by
  have h01_adj : G.toDigraph.Adj ⟨0, by omega⟩ ⟨1 % n, Nat.mod_lt _ (by omega)⟩ := by
    rw [hG, Digraph.directedCycle_adj]
  have h1mod : (n + 1) % n = 1 % n := by
    rw [add_comm, Nat.add_mod_right]
  rcases toDigraph_adj_colorDigraph_or h01_adj .one with h01_1 | h01_2
  · have halt := directedCycle_alt_step hn hG hnoconsec h01_1
    have heven : Even n := by
      have hn_step := halt n
      have h01' : (G.colorDigraph .one).Adj ⟨n % n, Nat.mod_lt _ (by omega)⟩
          ⟨(n + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
        simpa [Nat.mod_self, h1mod] using h01_1
      by_contra hodd
      simp only [hodd, ↓reduceIte] at hn_step
      exact colorDigraph_not_adj_other (c := .one) hprop h01' hn_step
    let B : Set (Fin n) := {i : Fin n | Odd i.val}
    have hcrit_odd : ∀ i : Fin n, Odd i.val → G.IsTwoSource i ∧ G.IsOneSink i := by
      intro i hi
      have hipos : 0 < i.val := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hi
      have hpre_even : Even (i.val - 1) := even_pred_of_odd hi
      have hpre := halt (i.val - 1)
      simp only [hpre_even, ↓reduceIte, BicoloredDigraph.colorDigraph_one] at hpre
      have hpre_eq : (⟨(i.val - 1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i :=
        Fin.ext (by simp [Nat.sub_add_cancel hipos, Nat.mod_eq_of_lt i.isLt])
      rw [hpre_eq] at hpre
      have hcur := halt i.val
      have hnot_even : ¬ Even i.val := Nat.not_even_iff_odd.mpr hi
      simp only [hnot_even, ↓reduceIte, ArcColor.other_one,
        BicoloredDigraph.colorDigraph_two] at hcur
      rw [show (⟨i.val % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i from
        Fin.ext (Nat.mod_eq_of_lt i.isLt)] at hcur
      exact ⟨directedCycle_isTwoSource_of_arc1 hG hprop hpre,
        directedCycle_isOneSink_of_arc2 hG hprop hcur⟩
    have hB_bik : G.IsBikernel B := by
      rw [BicoloredDigraph.isBikernel_iff]
      refine ⟨⟨⟨1, by omega⟩, by simp [B]⟩, ?_, ?_, ?_⟩
      · rw [BicoloredDigraph.isIndependentByMonochromaticPaths_iff_not_transGen]
        intro u hu v hv hne c htr
        have hadj := transGen_adj_of_no_consec hnoconsec htr
        have hcyc : (Digraph.directedCycle n).Adj u v := hG ▸ colorDigraph_adj_toDigraph hadj
        rw [Digraph.directedCycle_adj] at hcyc
        have hu_odd : Odd u.val := hu
        have hv_odd : Odd v.val := hv
        have hu_lt : u.val < n := u.isLt
        by_cases hult : u.val + 1 < n
        · rw [Nat.mod_eq_of_lt hult] at hcyc
          rw [← hcyc] at hv_odd
          exact (Nat.not_odd_iff_even.mpr hu_odd.add_one) hv_odd
        · have hult_eq : u.val + 1 = n := by omega
          rw [hult_eq, Nat.mod_self] at hcyc
          rw [← hcyc] at hv_odd
          exact Nat.not_odd_zero hv_odd
      · rw [BicoloredDigraph.isAbsorbentColor1_iff_transGen]
        intro v hv
        have hveven : Even v.val := Nat.not_odd_iff_even.mp hv
        have hv1 : G.arc1.Adj v ⟨(v.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
          have h := halt v.val
          simp only [hveven, ↓reduceIte, BicoloredDigraph.colorDigraph_one] at h
          rwa [show (⟨v.val % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = v from
            Fin.ext (Nat.mod_eq_of_lt v.isLt)] at h
        refine ⟨⟨(v.val + 1) % n, Nat.mod_lt _ (by omega)⟩, ?_, .single hv1⟩
        have hv_lt : v.val < n := v.isLt
        have hvlt : v.val + 1 < n := by
          rw [Nat.even_iff] at heven hveven; omega
        change Odd ((v.val + 1) % n)
        rw [Nat.mod_eq_of_lt hvlt]
        exact hveven.add_one
      · rw [BicoloredDigraph.isDominantColor2_iff_transGen]
        intro v hv
        have hveven : Even v.val := Nat.not_odd_iff_even.mp hv
        let p : Fin n := ⟨(v.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
        have hp_odd : Odd p.val := by
          by_cases hv0 : v.val = 0
          · have : p.val = n - 1 := by
              change (v.val + n - 1) % n = n - 1
              rw [hv0, zero_add, Nat.mod_eq_of_lt (by omega)]
            rw [this]
            exact odd_pred_of_even (by omega) heven
          · have : p.val = v.val - 1 := by
              change (v.val + n - 1) % n = v.val - 1
              rw [show v.val + n - 1 = (v.val - 1) + n by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            rw [this]
            exact odd_pred_of_even (Nat.pos_of_ne_zero hv0) hveven
        have hp_not_even : ¬ Even p.val := Nat.not_even_iff_odd.mpr hp_odd
        have hpv : G.arc2.Adj p v := by
          have h := halt p.val
          simp only [hp_not_even, ↓reduceIte, ArcColor.other_one,
            BicoloredDigraph.colorDigraph_two] at h
          have hp_eq : (⟨p.val % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = p :=
            Fin.ext (Nat.mod_eq_of_lt p.isLt)
          have hv_eq : (⟨(p.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = v := by
            apply Fin.ext
            change ((v.val + n - 1) % n + 1) % n = v.val
            rw [Nat.mod_add_mod, show v.val + n - 1 + 1 = v.val + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
          rwa [hp_eq, hv_eq] at h
        exact ⟨p, hp_odd, .single hpv⟩
    refine ⟨B, hB_bik, fun B' hB' ↦ ?_⟩
    ext v
    constructor
    · intro hv
      by_contra hvn
      have hveven : Even v.val := Nat.not_odd_iff_even.mp hvn
      have hv_lt : v.val < n := v.isLt
      have hvlt : v.val + 1 < n := by
        rw [Nat.even_iff] at heven hveven; omega
      let w : Fin n := ⟨v.val + 1, hvlt⟩
      have hw_odd : Odd w.val := hveven.add_one
      have hwB' : w ∈ B' := hB'.mem_of_isTwoSource (hcrit_odd w hw_odd).1
      have hvw : G.arc1.Adj v w := by
        have h := halt v.val
        simp only [hveven, ↓reduceIte, BicoloredDigraph.colorDigraph_one] at h
        rwa [show (⟨v.val % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = v from
          Fin.ext (Nat.mod_eq_of_lt v.isLt),
          show (⟨(v.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = w from
            Fin.ext (Nat.mod_eq_of_lt hvlt)] at h
      have hne : v ≠ w := by intro h; simp [w, Fin.ext_iff] at h
      exact hB'.not_adj hv hwB' hne .one (by simpa using hvw)
    · intro hv
      exact hB'.mem_of_isTwoSource (hcrit_odd v hv).1
  · have halt := directedCycle_alt_step hn hG hnoconsec h01_2
    have heven : Even n := by
      have hn_step := halt n
      have h01' : (G.colorDigraph ArcColor.one.other).Adj ⟨n % n, Nat.mod_lt _ (by omega)⟩
          ⟨(n + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
        simpa [Nat.mod_self, h1mod] using h01_2
      by_contra hodd
      simp only [hodd, ↓reduceIte] at hn_step
      exact colorDigraph_not_adj_other (c := ArcColor.one.other) hprop h01' hn_step
    let B : Set (Fin n) := {i : Fin n | Even i.val}
    have hcrit_even : ∀ i : Fin n, Even i.val → G.IsTwoSource i ∧ G.IsOneSink i := by
      intro i hi
      let p : Fin n := ⟨(i.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
      have hp_odd : Odd p.val := by
        by_cases hi0 : i.val = 0
        · have : p.val = n - 1 := by
            change (i.val + n - 1) % n = n - 1
            rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [this]
          exact odd_pred_of_even (by omega) heven
        · have : p.val = i.val - 1 := by
            change (i.val + n - 1) % n = i.val - 1
            rw [show i.val + n - 1 = (i.val - 1) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [this]
          exact odd_pred_of_even (Nat.pos_of_ne_zero hi0) hi
      have hp_not_even : ¬ Even p.val := Nat.not_even_iff_odd.mpr hp_odd
      have hpre := halt p.val
      simp only [hp_not_even, ↓reduceIte, ArcColor.other_other,
        BicoloredDigraph.colorDigraph_one] at hpre
      have hi_eq : (⟨(p.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i := by
        apply Fin.ext
        change ((i.val + n - 1) % n + 1) % n = i.val
        rw [Nat.mod_add_mod, show i.val + n - 1 + 1 = i.val + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      rw [hi_eq] at hpre
      have hcur := halt i.val
      simp only [hi, ↓reduceIte, ArcColor.other_one, BicoloredDigraph.colorDigraph_two] at hcur
      rw [show (⟨i.val % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i from
        Fin.ext (Nat.mod_eq_of_lt i.isLt)] at hcur
      exact ⟨directedCycle_isTwoSource_of_arc1 hG hprop hpre,
        directedCycle_isOneSink_of_arc2 hG hprop hcur⟩
    have hB_bik : G.IsBikernel B := by
      rw [BicoloredDigraph.isBikernel_iff]
      refine ⟨⟨⟨0, by omega⟩, Even.zero⟩, ?_, ?_, ?_⟩
      · rw [BicoloredDigraph.isIndependentByMonochromaticPaths_iff_not_transGen]
        intro u hu v hv hne c htr
        have hadj := transGen_adj_of_no_consec hnoconsec htr
        have hcyc : (Digraph.directedCycle n).Adj u v := hG ▸ colorDigraph_adj_toDigraph hadj
        rw [Digraph.directedCycle_adj] at hcyc
        have hu_even : Even u.val := hu
        have hv_even : Even v.val := hv
        have hu_lt : u.val < n := u.isLt
        have hult : u.val + 1 < n := by
          rw [Nat.even_iff] at heven hu_even; omega
        rw [Nat.mod_eq_of_lt hult] at hcyc
        rw [← hcyc] at hv_even
        exact (Nat.even_add_one.mp hv_even) hu_even
      · rw [BicoloredDigraph.isAbsorbentColor1_iff_transGen]
        intro v hv
        have hvodd : Odd v.val := Nat.not_even_iff_odd.mp hv
        have hv_not_even : ¬ Even v.val := hv
        have hv1 : G.arc1.Adj v ⟨(v.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
          have h := halt v.val
          simp only [hv_not_even, ↓reduceIte, ArcColor.other_other,
            BicoloredDigraph.colorDigraph_one] at h
          rwa [show (⟨v.val % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = v from
            Fin.ext (Nat.mod_eq_of_lt v.isLt)] at h
        refine ⟨⟨(v.val + 1) % n, Nat.mod_lt _ (by omega)⟩, ?_, .single hv1⟩
        change Even ((v.val + 1) % n)
        by_cases hvlt : v.val + 1 < n
        · rw [Nat.mod_eq_of_lt hvlt]; exact hvodd.add_one
        · rw [show v.val + 1 = n by omega, Nat.mod_self]; exact Even.zero
      · rw [BicoloredDigraph.isDominantColor2_iff_transGen]
        intro v hv
        have hvodd : Odd v.val := Nat.not_even_iff_odd.mp hv
        have hvpos : 0 < v.val := Nat.pos_of_ne_zero fun h0 ↦ hv (by simp [B, h0])
        have hpre_even : Even (v.val - 1) := even_pred_of_odd hvodd
        have hpre_lt : v.val - 1 < n := by omega
        let p : Fin n := ⟨v.val - 1, hpre_lt⟩
        have hpv : G.arc2.Adj p v := by
          have h := halt (v.val - 1)
          simp only [hpre_even, ↓reduceIte, ArcColor.other_one,
            BicoloredDigraph.colorDigraph_two] at h
          have hp_eq : (⟨(v.val - 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = p :=
            Fin.ext (Nat.mod_eq_of_lt hpre_lt)
          have hv_eq : (⟨(v.val - 1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = v := by
            apply Fin.ext; simp [Nat.sub_add_cancel hvpos, Nat.mod_eq_of_lt v.isLt]
          rwa [hp_eq, hv_eq] at h
        exact ⟨p, hpre_even, .single hpv⟩
    refine ⟨B, hB_bik, fun B' hB' ↦ ?_⟩
    ext v
    constructor
    · intro hv
      by_contra hvn
      have hvodd : Odd v.val := Nat.not_even_iff_odd.mp hvn
      let w : Fin n := ⟨(v.val + 1) % n, Nat.mod_lt _ (by omega)⟩
      have hw_even : Even w.val := by
        change Even ((v.val + 1) % n)
        by_cases hvlt : v.val + 1 < n
        · rw [Nat.mod_eq_of_lt hvlt]; exact hvodd.add_one
        · rw [show v.val + 1 = n by omega, Nat.mod_self]; exact Even.zero
      have hwB' : w ∈ B' := hB'.mem_of_isTwoSource (hcrit_even w hw_even).1
      have hvw : G.arc1.Adj v w := by
        have h := halt v.val
        have hv_not_even : ¬ Even v.val := hvn
        simp only [hv_not_even, ↓reduceIte, ArcColor.other_other,
          BicoloredDigraph.colorDigraph_one] at h
        rwa [show (⟨v.val % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = v from
          Fin.ext (Nat.mod_eq_of_lt v.isLt)] at h
      have hne : v ≠ w := directedCycle_ne_of_adj hn (hG ▸ arc1_adj_toDigraph hvw)
      exact hB'.not_adj hv hwB' hne .one (by simpa using hvw)
    · intro hv
      exact hB'.mem_of_isTwoSource (hcrit_even v hv).1

/-- Existence of a bikernel on `Digraph.directedCycle n` (`2 ≤ n`) is equivalent to having no
two consecutive arcs of the same color. -/
theorem directedCycle_hasBikernel_iff {n : ℕ} (hn : 2 ≤ n)
    {G : BicoloredDigraph (Fin n)} (hG : G.toDigraph = Digraph.directedCycle n)
    (hprop : G.IsProperlyBicolored) :
    G.HasBikernel ↔
      ∀ (c : ArcColor) (x y z : Fin n),
        ¬ ((G.colorDigraph c).Adj x y ∧ (G.colorDigraph c).Adj y z) := by
  constructor
  · intro h
    rw [BicoloredDigraph.hasBikernel_iff] at h
    obtain ⟨B, hB⟩ := h
    intro c x y z ⟨hxy, hyz⟩
    cases c with
    | one =>
      rw [BicoloredDigraph.colorDigraph_one] at hxy hyz
      have hy := directedCycle_isTwoSource_of_arc1 hG hprop hxy
      have hz := directedCycle_isTwoSource_of_arc1 hG hprop hyz
      have hne : y ≠ z := directedCycle_ne_of_adj hn (hG ▸ arc1_adj_toDigraph hyz)
      exact hB.not_adj (hB.mem_of_isTwoSource hy) (hB.mem_of_isTwoSource hz) hne .one
        (by simpa using hyz)
    | two =>
      rw [BicoloredDigraph.colorDigraph_two] at hxy hyz
      have hx := directedCycle_isOneSink_of_arc2 hG hprop hxy
      have hy := directedCycle_isOneSink_of_arc2 hG hprop hyz
      have hne : x ≠ y := directedCycle_ne_of_adj hn (hG ▸ arc2_adj_toDigraph hxy)
      exact hB.not_adj (hB.mem_of_isOneSink hx) (hB.mem_of_isOneSink hy) hne .two
        (by simpa using hxy)
  · intro h
    rw [BicoloredDigraph.hasBikernel_iff]
    exact (directedCycle_even_and_existsUnique_of_no_consec hn hG hprop h).exists

/-- Lemma 2 (`\label{ciclo}`), unique bikernel equivalence on `Digraph.directedCycle n`
(`2 ≤ n`). -/
theorem directedCycle_existsUnique_bikernel_iff {n : ℕ} (hn : 2 ≤ n)
    {G : BicoloredDigraph (Fin n)} (hG : G.toDigraph = Digraph.directedCycle n)
    (hprop : G.IsProperlyBicolored) :
    (∃! B : Set (Fin n), G.IsBikernel B) ↔
      ∀ (c : ArcColor) (x y z : Fin n),
        ¬ ((G.colorDigraph c).Adj x y ∧ (G.colorDigraph c).Adj y z) :=
  ⟨fun ⟨B, hB, _⟩ ↦ (directedCycle_hasBikernel_iff hn hG hprop).mp
      ((BicoloredDigraph.hasBikernel_iff _).mpr ⟨B, hB⟩),
    directedCycle_even_and_existsUnique_of_no_consec hn hG hprop⟩

/-- On `Digraph.directedCycle n` (`2 ≤ n`), existence of a bikernel implies its uniqueness. -/
theorem directedCycle_hasBikernel_iff_existsUnique {n : ℕ} (hn : 2 ≤ n)
    {G : BicoloredDigraph (Fin n)} (hG : G.toDigraph = Digraph.directedCycle n)
    (hprop : G.IsProperlyBicolored) :
    G.HasBikernel ↔ ∃! B : Set (Fin n), G.IsBikernel B :=
  (directedCycle_hasBikernel_iff hn hG hprop).trans
    (directedCycle_existsUnique_bikernel_iff hn hG hprop).symm

/-- If a properly bicolored directed cycle `directedCycle n` (`2 ≤ n`) has no bikernel, then it
contains two consecutive arcs of the same color. -/
theorem directedCycle_exists_consec_adj_of_not_hasBikernel {n : ℕ} (hn : 2 ≤ n)
    {G : BicoloredDigraph (Fin n)} (hG : G.toDigraph = Digraph.directedCycle n)
    (hprop : G.IsProperlyBicolored) (hno : ¬ G.HasBikernel) :
    ∃ (c : ArcColor) (x y z : Fin n),
      (G.colorDigraph c).Adj x y ∧ (G.colorDigraph c).Adj y z := by
  have h := mt (directedCycle_hasBikernel_iff hn hG hprop).mpr hno
  push Not at h
  exact h

/-- Lemma 2 (`\label{ciclo}`), simple-path formulation for `3 ≤ n`: a directed cycle of length
`3 ≤ n` has a unique bikernel if and only if every simple monochromatic path has at most `2`
vertices (`≤ 1` arc). -/
theorem directedCycle_existsUnique_bikernel_iff_length_le_two {n : ℕ} (hn : 3 ≤ n)
    {G : BicoloredDigraph (Fin n)} (hG : G.toDigraph = Digraph.directedCycle n)
    (hprop : G.IsProperlyBicolored) :
    (∃! B : Set (Fin n), G.IsBikernel B) ↔
      ∀ c P, G.IsMonochromaticPath c P → P.length ≤ 2 := by
  rw [directedCycle_existsUnique_bikernel_iff (by omega) hG hprop]
  constructor
  · intro hnoconsec c P hP
    by_contra hgt
    obtain ⟨x, y, z, hxy, hyz⟩ := exists_consec_adj_of_monochromaticPath_three_le hP (by omega)
    exact hnoconsec c x y z ⟨hxy, hyz⟩
  · intro hlen c x y z ⟨hxy, hyz⟩
    have hxy' : (Digraph.directedCycle n).Adj x y := hG ▸ colorDigraph_adj_toDigraph hxy
    have hyz' : (Digraph.directedCycle n).Adj y z := hG ▸ colorDigraph_adj_toDigraph hyz
    rw [Digraph.directedCycle_adj] at hxy' hyz'
    have hxz : x ≠ z := by
      intro heq; subst heq
      have hx_lt := x.isLt; have hy_lt := y.isLt
      rw [← hxy', Nat.mod_add_mod] at hyz'
      have hx2 : (x.val + 2) % n = x.val := by simpa [add_assoc] using hyz'
      rcases Nat.lt_or_ge (x.val + 2) n with hlt | hle
      · rw [Nat.mod_eq_of_lt hlt] at hx2; omega
      · rw [(Nat.mod_eq_sub_mod hle).trans (Nat.mod_eq_of_lt (by omega))] at hx2; omega
    have hxy_ne : x ≠ y := directedCycle_ne_of_adj (by omega) (hG ▸ colorDigraph_adj_toDigraph hxy)
    have hyz_ne : y ≠ z := directedCycle_ne_of_adj (by omega) (hG ▸ colorDigraph_adj_toDigraph hyz)
    have hP : G.IsMonochromaticPath c [x, y, z] := by
      rw [BicoloredDigraph.isMonochromaticPath_iff, Digraph.isDirectedPath_iff]
      refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
      · simp [hxy_ne, hxz, hyz_ne]
      · simp [List.isChain_cons_cons, hxy, hyz]
    have := hlen c [x, y, z] hP
    simp at this

/-- Lemma 2 (`\label{ciclo}`), isomorphism-transferred form (`2 ≤ n`). -/
theorem directedCycle_existsUnique_bikernel_iff_of_iso {V : Type*} {n : ℕ} (hn : 2 ≤ n)
    {G : BicoloredDigraph V} (e : G.toDigraph.Iso (Digraph.directedCycle n))
    (hprop : G.IsProperlyBicolored) :
    (∃! B : Set V, G.IsBikernel B) ↔
      ∀ (c : ArcColor) (x y z : V),
        ¬ ((G.colorDigraph c).Adj x y ∧ (G.colorDigraph c).Adj y z) := by
  let G' := G.mapEquiv e.toEquiv
  have hG' : G'.toDigraph = Digraph.directedCycle n := toDigraph_mapEquiv_of_iso G rfl e
  have hprop' : G'.IsProperlyBicolored :=
    (BicoloredDigraph.mapEquiv_isProperlyBicolored_iff G e.toEquiv).mpr hprop
  have hiff := directedCycle_existsUnique_bikernel_iff hn hG' hprop'
  rw [mapEquiv_consec_adj_iff G e.toEquiv] at hiff
  refine Iff.trans ?_ hiff
  let imgSymm : ∀ S : Set (Fin n), e.toEquiv '' (e.toEquiv.symm '' S) = S := fun S ↦ by
    ext w
    exact ⟨fun ⟨_, ⟨y, hy, hyx⟩, hxw⟩ ↦ by simpa [← hxw, ← hyx] using hy,
      fun hw ↦ ⟨e.toEquiv.symm w, ⟨w, hw, rfl⟩, e.toEquiv.apply_symm_apply w⟩⟩
  constructor
  · rintro ⟨B, hB, huniq⟩
    refine ⟨e.toEquiv '' B, (BicoloredDigraph.mapEquiv_isBikernel_iff G e.toEquiv B).mpr hB, ?_⟩
    intro B' hB'
    have hpre : G.IsBikernel (e.toEquiv.symm '' B') := by
      rw [← BicoloredDigraph.mapEquiv_isBikernel_iff G e.toEquiv, imgSymm B']
      exact hB'
    exact (imgSymm B').symm.trans (congrArg (e.toEquiv '' ·) (huniq _ hpre))
  · rintro ⟨B', hB', huniq⟩
    refine ⟨e.toEquiv.symm '' B', ?_, ?_⟩
    · dsimp only
      rw [← BicoloredDigraph.mapEquiv_isBikernel_iff G e.toEquiv, imgSymm B']
      exact hB'
    · intro B hB
      have heq := huniq (e.toEquiv '' B)
        ((BicoloredDigraph.mapEquiv_isBikernel_iff G e.toEquiv B).mpr hB)
      have himgB : e.toEquiv.symm '' (e.toEquiv '' B) = B := by
        ext v
        exact ⟨fun ⟨_, ⟨u, hu, huw⟩, hwv⟩ ↦ by
            rw [← hwv, ← huw]; exact (e.toEquiv.symm_apply_apply u).symm ▸ hu,
          fun hv ↦ ⟨e.toEquiv v, ⟨v, hv, rfl⟩, e.toEquiv.symm_apply_apply v⟩⟩
      exact himgB.symm.trans (congrArg (e.toEquiv.symm '' ·) heq)

/-- Existence of a bikernel transferred along `e : G.toDigraph.Iso (Digraph.directedCycle n)`
(`2 ≤ n`). -/
theorem directedCycle_hasBikernel_iff_of_iso {V : Type*} {n : ℕ} (hn : 2 ≤ n)
    {G : BicoloredDigraph V} (e : G.toDigraph.Iso (Digraph.directedCycle n))
    (hprop : G.IsProperlyBicolored) :
    G.HasBikernel ↔
      ∀ (c : ArcColor) (x y z : V),
        ¬ ((G.colorDigraph c).Adj x y ∧ (G.colorDigraph c).Adj y z) := by
  rw [← BicoloredDigraph.mapEquiv_hasBikernel_iff G e.toEquiv,
    directedCycle_hasBikernel_iff hn (toDigraph_mapEquiv_of_iso G rfl e)
      ((BicoloredDigraph.mapEquiv_isProperlyBicolored_iff G e.toEquiv).mpr hprop),
    mapEquiv_consec_adj_iff]

/-- Lemma 2 (`\label{ciclo}`), simple-path formulation for `3 ≤ n` transferred along an
isomorphism `e : G.toDigraph.Iso (Digraph.directedCycle n)`. -/
theorem directedCycle_existsUnique_bikernel_iff_length_le_two_of_iso {V : Type*} {n : ℕ}
    (hn : 3 ≤ n) {G : BicoloredDigraph V} (e : G.toDigraph.Iso (Digraph.directedCycle n))
    (hprop : G.IsProperlyBicolored) :
    (∃! B : Set V, G.IsBikernel B) ↔
      ∀ c P, G.IsMonochromaticPath c P → P.length ≤ 2 := by
  rw [directedCycle_existsUnique_bikernel_iff_of_iso (by omega) e hprop]
  have hG' : (G.mapEquiv e.toEquiv).toDigraph = Digraph.directedCycle n :=
    toDigraph_mapEquiv_of_iso G rfl e
  have hprop' : (G.mapEquiv e.toEquiv).IsProperlyBicolored :=
    (BicoloredDigraph.mapEquiv_isProperlyBicolored_iff G e.toEquiv).mpr hprop
  have h1 := directedCycle_existsUnique_bikernel_iff (by omega) hG' hprop'
  have h2 := directedCycle_existsUnique_bikernel_iff_length_le_two hn hG' hprop'
  rw [← mapEquiv_consec_adj_iff G e.toEquiv, ← h1, h2,
    mapEquiv_monochromaticPath_le_iff G e.toEquiv]

end Cycles

/-! ### 4. Remark 1 (`\label{clasesdecolor}`) & Theorem 1: `(2, 2)`-Regular Digraphs -/

section RegularColorClasses

private lemma existsUnique_outNeighbor_of_outDegree_eq_one {V : Type*} [Fintype V]
    {D : Digraph V} (h : ∀ v : V, D.outDegree v = 1) (v : V) : ∃! w : V, D.Adj v w := by
  have hv := h v
  rw [Digraph.outDegree_def, Set.ncard_eq_one] at hv
  obtain ⟨w, hw⟩ := hv
  exact ⟨w, Digraph.mem_outNeighborSet_iff.mp (hw ▸ Set.mem_singleton w),
    fun u hu ↦ Set.mem_singleton_iff.mp (hw ▸ Digraph.mem_outNeighborSet_iff.mpr hu)⟩

private lemma existsUnique_inNeighbor_of_inDegree_eq_one {V : Type*} [Fintype V]
    {D : Digraph V} (h : ∀ v : V, D.inDegree v = 1) (v : V) : ∃! u : V, D.Adj u v := by
  have hv := h v
  rw [Digraph.inDegree_def, Set.ncard_eq_one] at hv
  obtain ⟨u, hu⟩ := hv
  exact ⟨u, Digraph.mem_inNeighborSet_iff.mp (hu ▸ Set.mem_singleton u),
    fun w hw ↦ Set.mem_singleton_iff.mp (hu ▸ Digraph.mem_inNeighborSet_iff.mpr hw)⟩

/-- Any finite digraph in which every vertex has out-degree `1` and in-degree `1` admits a unique
directed 1-factor `σ : Equiv.Perm V`. -/
theorem existsUnique_isOneFactor_of_outDegree_inDegree_eq_one {V : Type*} [Fintype V]
    {D : Digraph V} (hout : ∀ v : V, D.outDegree v = 1) (hin : ∀ v : V, D.inDegree v = 1) :
    ∃! σ : Equiv.Perm V, D.IsOneFactor σ := by
  classical
  let f : V → V := fun v ↦ (existsUnique_outNeighbor_of_outDegree_eq_one hout v).choose
  have hf_adj : ∀ v : V, D.Adj v (f v) :=
    fun v ↦ (existsUnique_outNeighbor_of_outDegree_eq_one hout v).choose_spec.1
  have hf_uniq : ∀ v w : V, D.Adj v w → w = f v :=
    fun v w hvw ↦ (existsUnique_outNeighbor_of_outDegree_eq_one hout v).choose_spec.2 w hvw
  have hf_inj : Function.Injective f := by
    intro v₁ v₂ hEq
    have h₁ : D.Adj v₁ (f v₁) := hf_adj v₁
    have h₂ : D.Adj v₂ (f v₁) := hEq ▸ hf_adj v₂
    obtain ⟨u, _, hu_uniq⟩ := existsUnique_inNeighbor_of_inDegree_eq_one hin (f v₁)
    exact (hu_uniq v₁ h₁).trans (hu_uniq v₂ h₂).symm
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩
  let σ : Equiv.Perm V := Equiv.ofBijective f hf_bij
  refine ⟨σ, fun v ↦ hf_adj v, fun σ' hσ' ↦ ?_⟩
  ext v
  exact hf_uniq v (σ' v) (hσ' v)

private lemma isChain_transGen_of_lt {V : Type*} {D : Digraph V} {L : List V}
    (hchain : L.IsChain D.Adj) {i j : ℕ} (hi : i < j) (hj : j < L.length) :
    Relation.TransGen D.Adj L[i] L[j] := by
  induction j generalizing i with
  | zero => omega
  | succ k ih =>
    have hk : k < L.length := by omega
    have hadj : D.Adj L[k] L[k + 1] := List.isChain_iff_getElem.mp hchain k hj
    by_cases hik : i = k
    · subst hik; exact .single hadj
    · exact (ih (by omega) hk).tail hadj

private lemma isDirectedCycle_transGen {V : Type*} {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C) {u v : V} (hu : u ∈ C) (hv : v ∈ C) (hne : u ≠ v) :
    Relation.TransGen D.Adj u v := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  have hij : i ≠ j := fun h ↦ hne (by subst h; rfl)
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · exact isChain_transGen_of_lt hC.isChain hlt hj
  · have hpos : 0 < C.length := hC.isDirectedPath.length_pos
    have hto_last : Relation.ReflTransGen D.Adj C[i] (C.getLast hC.ne_nil) := by
      rw [List.getLast_eq_getElem]
      by_cases hil : i = C.length - 1
      · simp only [hil]; exact .refl
      · exact (isChain_transGen_of_lt hC.isChain (by omega) (by omega)).to_reflTransGen
    have hto_head : Relation.TransGen D.Adj C[i] (C.head hC.ne_nil) :=
      Relation.TransGen.trans_right hto_last (.single hC.adj_getLast_head)
    have hhead_to_j : Relation.ReflTransGen D.Adj (C.head hC.ne_nil) C[j] := by
      rw [List.head_eq_getElem_zero]
      by_cases hj0 : j = 0
      · simp only [hj0]; exact .refl
      · exact (isChain_transGen_of_lt hC.isChain (by omega) hj).to_reflTransGen
    exact Relation.TransGen.trans_left hto_head hhead_to_j

private lemma mem_isDirectedCycle_of_outDegree_eq_one {V : Type*} [Fintype V] {D : Digraph V}
    (hout : ∀ v : V, D.outDegree v = 1) {C : List V} (hC : D.IsDirectedCycle C)
    {u w : V} (hu : u ∈ C) (hadj : D.Adj u w) : w ∈ C := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  have hnext : ∃ w' ∈ C, D.Adj C[i] w' := by
    by_cases hil : i + 1 < C.length
    · exact ⟨C[i + 1], List.getElem_mem hil, List.isChain_iff_getElem.mp hC.isChain i hil⟩
    · refine ⟨C.head hC.ne_nil, List.head_mem hC.ne_nil, ?_⟩
      have hlast : C[i] = C.getLast hC.ne_nil := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      rw [hlast]
      exact hC.adj_getLast_head
  obtain ⟨w', hw'C, hww'⟩ := hnext
  obtain ⟨_, _, huniq⟩ := existsUnique_outNeighbor_of_outDegree_eq_one hout C[i]
  have heq : w = w' := (huniq w hadj).trans (huniq w' hww').symm
  exact heq ▸ hw'C

private lemma mem_isDirectedCycle_of_transGen_outDegree_eq_one {V : Type*} [Fintype V]
    {D : Digraph V} (hout : ∀ v : V, D.outDegree v = 1) {C : List V} (hC : D.IsDirectedCycle C)
    {u w : V} (hu : u ∈ C) (htr : Relation.TransGen D.Adj u w) : w ∈ C := by
  induction htr with
  | single h => exact mem_isDirectedCycle_of_outDegree_eq_one hout hC hu h
  | tail _ hbc ih => exact mem_isDirectedCycle_of_outDegree_eq_one hout hC ih hbc

private lemma mem_isDirectedCycle_of_inDegree_eq_one {V : Type*} [Fintype V] {D : Digraph V}
    (hin : ∀ v : V, D.inDegree v = 1) {C : List V} (hC : D.IsDirectedCycle C)
    {u w : V} (hw : w ∈ C) (hadj : D.Adj u w) : u ∈ C := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
  have hprev : ∃ u' ∈ C, D.Adj u' C[j] := by
    by_cases hj0 : j = 0
    · refine ⟨C.getLast hC.ne_nil, List.getLast_mem hC.ne_nil, ?_⟩
      have hhead : C[j] = C.head hC.ne_nil := by
        rw [List.head_eq_getElem_zero]; congr 1
      rw [hhead]
      exact hC.adj_getLast_head
    · refine ⟨C[j - 1], List.getElem_mem (by omega), ?_⟩
      have h := List.isChain_iff_getElem.mp hC.isChain (j - 1) (by omega)
      simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)] using h
  obtain ⟨u', hu'C, hu'w⟩ := hprev
  obtain ⟨_, _, huniq⟩ := existsUnique_inNeighbor_of_inDegree_eq_one hin C[j]
  have heq : u = u' := (huniq u hadj).trans (huniq u' hu'w).symm
  exact heq ▸ hu'C

private lemma mem_isDirectedCycle_of_transGen_inDegree_eq_one {V : Type*} [Fintype V]
    {D : Digraph V} (hin : ∀ v : V, D.inDegree v = 1) {C : List V} (hC : D.IsDirectedCycle C)
    {u w : V} (hw : w ∈ C) (htr : Relation.TransGen D.Adj u w) : u ∈ C := by
  revert hw
  induction htr with
  | single h => intro hw; exact mem_isDirectedCycle_of_inDegree_eq_one hin hC hw h
  | @tail b d _ hbd ih =>
    intro hw
    exact ih (mem_isDirectedCycle_of_inDegree_eq_one hin hC hw hbd)

/-- A list `Cs` of directed cycles partitions `D` into vertex-disjoint directed cycles if every
`C ∈ Cs` is a directed cycle of `D`, the cycles in `Cs` are pairwise vertex-disjoint, every
vertex belongs to some `C ∈ Cs`, and the arcs of `D` are precisely the cyclic arcs of `Cs`. -/
def IsDisjointCycleDecomp {V : Type*} (D : Digraph V) (Cs : List (List V)) : Prop :=
  (∀ C ∈ Cs, D.IsDirectedCycle C) ∧ Cs.Pairwise List.Disjoint ∧
    (∀ v : V, ∃ C ∈ Cs, v ∈ C) ∧
    (∀ u v : V, D.Adj u v ↔ ∃ C ∈ Cs, ∃ (k : ℕ) (hk : k < C.length),
      C[k] = u ∧ C[(k + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)) = v)

lemma isDisjointCycleDecomp_def {V : Type*} (D : Digraph V) (Cs : List (List V)) :
    IsDisjointCycleDecomp D Cs =
      ((∀ C ∈ Cs, D.IsDirectedCycle C) ∧ Cs.Pairwise List.Disjoint ∧
        (∀ v : V, ∃ C ∈ Cs, v ∈ C) ∧
        (∀ u v : V, D.Adj u v ↔ ∃ C ∈ Cs, ∃ (k : ℕ) (hk : k < C.length),
          C[k] = u ∧ C[(k + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)) = v)) := by
  unfold IsDisjointCycleDecomp; rfl

theorem isDisjointCycleDecomp_iff {V : Type*} (D : Digraph V) (Cs : List (List V)) :
    IsDisjointCycleDecomp D Cs ↔
      (∀ C ∈ Cs, D.IsDirectedCycle C) ∧ Cs.Pairwise List.Disjoint ∧
        (∀ v : V, ∃ C ∈ Cs, v ∈ C) ∧
        (∀ u v : V, D.Adj u v ↔ ∃ C ∈ Cs, ∃ (k : ℕ) (hk : k < C.length),
          C[k] = u ∧ C[(k + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)) = v) := by
  unfold IsDisjointCycleDecomp; rfl

private lemma isDirectedCycle_adj_next {V : Type*} {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C) {k : ℕ} (hk : k < C.length) :
    D.Adj C[k] (C[(k + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk))) := by
  have heq : ∀ {a b} {ha : a < C.length} {hb : b < C.length}, a = b → C[a] = C[b] :=
    fun h ↦ by subst h; rfl
  by_cases hkn : k + 1 < C.length
  · rw [heq (Nat.mod_eq_of_lt hkn)]
    exact List.isChain_iff_getElem.mp hC.isChain k hkn
  · rw [heq (show (k + 1) % C.length = 0 by rw [show k + 1 = C.length by omega, Nat.mod_self])
        (hb := Nat.zero_lt_of_lt hk),
      heq (show k = C.length - 1 by omega)
        (hb := Nat.sub_lt (Nat.zero_lt_of_lt hk) Nat.one_pos),
      ← List.getLast_eq_getElem hC.ne_nil, ← List.head_eq_getElem_zero hC.ne_nil]
    exact hC.adj_getLast_head

/-- When every vertex has out-degree `1`, any directed 1-factor `σ` captures all arcs of `D`. -/
theorem adj_iff_eq_of_isOneFactor_of_outDegree_eq_one {V : Type*} [Fintype V]
    {D : Digraph V} (hout : ∀ v : V, D.outDegree v = 1)
    {σ : Equiv.Perm V} (hσ : D.IsOneFactor σ) (u v : V) : D.Adj u v ↔ v = σ u := by
  refine ⟨fun huv ↦ ?_, fun h ↦ h ▸ hσ u⟩
  obtain ⟨w, _, huniq⟩ := existsUnique_outNeighbor_of_outDegree_eq_one hout u
  exact (huniq v huv).trans (huniq (σ u) (hσ u)).symm

/-- When every vertex has out-degree `1`, any directed 1-factor `σ` yields an exact
vertex-and-arc-partitioning disjoint directed-cycle decomposition of `D`. -/
theorem exists_isDisjointCycleDecomp_of_isOneFactor {V : Type*} [Fintype V]
    {D : Digraph V} (hout : ∀ v : V, D.outDegree v = 1)
    {σ : Equiv.Perm V} (hσ : D.IsOneFactor σ) :
    ∃ Cs : List (List V), Cs.length = Digraph.permCycleCount σ ∧
      IsDisjointCycleDecomp D Cs := by
  obtain ⟨Cs, hlen, hC, hdisj, hcov, _⟩ := hσ.exists_cycle_decomposition
  refine ⟨Cs, hlen, hC, hdisj, hcov, fun u v ↦ ⟨fun huv ↦ ?_, ?_⟩⟩
  · obtain ⟨C, hCin, huC⟩ := hcov u
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem huC
    refine ⟨C, hCin, k, hk, rfl, ?_⟩
    have hadj := isDirectedCycle_adj_next (hC C hCin) hk
    obtain ⟨w, _, huniq⟩ := existsUnique_outNeighbor_of_outDegree_eq_one hout C[k]
    exact (huniq _ hadj).trans (huniq v huv).symm
  · rintro ⟨C, hCin, k, hk, rfl, rfl⟩
    exact isDirectedCycle_adj_next (hC C hCin) hk

/-- Remark 1 (`\label{clasesdecolor}`), part 1: in a finite `(2, 2)`-regular bicolored digraph in
which every vertex has in-degree `1` and out-degree `1` in each color, each color subdigraph has a
unique directed 1-factor capturing all its arcs and decomposes into vertex-disjoint directed cycles.
-/
theorem regular_existsUnique_oneFactor_and_cycle_decomp {V : Type*} [Fintype V]
    {G : BicoloredDigraph V}
    (hreg : ∀ v : V, G.outDegreeColor .one v = 1 ∧ G.inDegreeColor .one v = 1 ∧
      G.outDegreeColor .two v = 1 ∧ G.inDegreeColor .two v = 1) :
    (∃! σ₁ : Equiv.Perm V, G.arc1.IsOneFactor σ₁ ∧
      (∀ u v : V, G.arc1.Adj u v ↔ v = σ₁ u) ∧
      ∃ Cs₁ : List (List V), Cs₁.length = Digraph.permCycleCount σ₁ ∧
        IsDisjointCycleDecomp G.arc1 Cs₁) ∧
    (∃! σ₂ : Equiv.Perm V, G.arc2.IsOneFactor σ₂ ∧
      (∀ u v : V, G.arc2.Adj u v ↔ v = σ₂ u) ∧
      ∃ Cs₂ : List (List V), Cs₂.length = Digraph.permCycleCount σ₂ ∧
        IsDisjointCycleDecomp G.arc2 Cs₂) := by
  have h1out : ∀ v, G.arc1.outDegree v = 1 := fun v ↦ by
    simpa [BicoloredDigraph.outDegreeColor_def] using (hreg v).1
  have h1in : ∀ v, G.arc1.inDegree v = 1 := fun v ↦ by
    simpa [BicoloredDigraph.inDegreeColor_def] using (hreg v).2.1
  have h2out : ∀ v, G.arc2.outDegree v = 1 := fun v ↦ by
    simpa [BicoloredDigraph.outDegreeColor_def] using (hreg v).2.2.1
  have h2in : ∀ v, G.arc2.inDegree v = 1 := fun v ↦ by
    simpa [BicoloredDigraph.inDegreeColor_def] using (hreg v).2.2.2
  obtain ⟨σ₁, hσ₁, hu₁⟩ := existsUnique_isOneFactor_of_outDegree_inDegree_eq_one h1out h1in
  obtain ⟨σ₂, hσ₂, hu₂⟩ := existsUnique_isOneFactor_of_outDegree_inDegree_eq_one h2out h2in
  exact ⟨⟨σ₁, ⟨hσ₁, adj_iff_eq_of_isOneFactor_of_outDegree_eq_one h1out hσ₁,
      exists_isDisjointCycleDecomp_of_isOneFactor h1out hσ₁⟩, fun _ h ↦ hu₁ _ h.1⟩,
    ⟨σ₂, ⟨hσ₂, adj_iff_eq_of_isOneFactor_of_outDegree_eq_one h2out hσ₂,
      exists_isDisjointCycleDecomp_of_isOneFactor h2out hσ₂⟩, fun _ h ↦ hu₂ _ h.1⟩⟩

/-- Remark 1 (`\label{clasesdecolor}`), part 2: in a `(2, 2)`-regular bicolored digraph where
every vertex has colored out-degrees and in-degrees equal to `1`, every bikernel `B` intersects
every directed cycle of color `1` and every directed cycle of color `2` in a unique vertex. -/
theorem isBikernel_existsUnique_mem_cycle_of_regular {V : Type*} [Fintype V]
    {G : BicoloredDigraph V}
    (hreg : ∀ v : V, G.outDegreeColor .one v = 1 ∧ G.inDegreeColor .one v = 1 ∧
      G.outDegreeColor .two v = 1 ∧ G.inDegreeColor .two v = 1)
    {B : Set V} (hB : G.IsBikernel B) :
    (∀ C : List V, G.arc1.IsDirectedCycle C → ∃! x : V, x ∈ C ∧ x ∈ B) ∧
      (∀ C : List V, G.arc2.IsDirectedCycle C → ∃! x : V, x ∈ C ∧ x ∈ B) := by
  have h1out : ∀ v, G.arc1.outDegree v = 1 := fun v ↦ by
    simpa [BicoloredDigraph.outDegreeColor_def] using (hreg v).1
  have h2in : ∀ v, G.arc2.inDegree v = 1 := fun v ↦ by
    simpa [BicoloredDigraph.inDegreeColor_def] using (hreg v).2.2.2
  rw [BicoloredDigraph.isBikernel_iff] at hB
  have hind := (BicoloredDigraph.isIndependentByMonochromaticPaths_iff_not_transGen G B).mp hB.2.1
  constructor
  · intro C hC
    obtain ⟨v₀, hv₀⟩ := List.exists_mem_of_ne_nil C hC.ne_nil
    have hex : ∃ x : V, x ∈ C ∧ x ∈ B := by
      by_cases hv₀B : v₀ ∈ B
      · exact ⟨v₀, hv₀, hv₀B⟩
      · obtain ⟨x, hxB, htr⟩ :=
          (BicoloredDigraph.isAbsorbentColor1_iff_transGen G B).mp hB.2.2.1 hv₀B
        exact ⟨x, mem_isDirectedCycle_of_transGen_outDegree_eq_one h1out hC hv₀ htr, hxB⟩
    obtain ⟨x, hxC, hxB⟩ := hex
    refine ⟨x, ⟨hxC, hxB⟩, fun y ⟨hyC, hyB⟩ ↦ ?_⟩
    by_contra hyx
    have htr := isDirectedCycle_transGen hC hyC hxC hyx
    exact hind hyB hxB hyx .one (by simpa using htr)
  · intro C hC
    obtain ⟨v₀, hv₀⟩ := List.exists_mem_of_ne_nil C hC.ne_nil
    have hex : ∃ x : V, x ∈ C ∧ x ∈ B := by
      by_cases hv₀B : v₀ ∈ B
      · exact ⟨v₀, hv₀, hv₀B⟩
      · obtain ⟨x, hxB, htr⟩ :=
          (BicoloredDigraph.isDominantColor2_iff_transGen G B).mp hB.2.2.2 hv₀B
        exact ⟨x, mem_isDirectedCycle_of_transGen_inDegree_eq_one h2in hC hv₀ htr, hxB⟩
    obtain ⟨x, hxC, hxB⟩ := hex
    refine ⟨x, ⟨hxC, hxB⟩, fun y ⟨hyC, hyB⟩ ↦ ?_⟩
    by_contra hyx
    have htr := isDirectedCycle_transGen hC hyC hxC hyx
    exact hind hyB hxB hyx .two (by simpa using htr)

private lemma length_eq_card_filter_of_cycle_decomp {V : Type*} [Fintype V]
    {B : Set V} {Cs : List (List V)}
    (hdisj : Cs.Pairwise List.Disjoint)
    (hcov : ∀ v : V, ∃ C ∈ Cs, v ∈ C)
    (huniq : ∀ C ∈ Cs, ∃! x : V, x ∈ C ∧ x ∈ B) :
    Cs.length = @Finset.card V (@Finset.filter V (· ∈ B) (Classical.decPred _) Finset.univ) := by
  classical
  let Bfin : Finset V := @Finset.filter V (· ∈ B) (Classical.decPred _) Finset.univ
  have hf_mem : ∀ (i : Fin Cs.length),
      (huniq Cs[i] (List.getElem_mem i.isLt)).choose ∈ Bfin := by
    intro i
    simp only [Bfin, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (huniq Cs[i] (List.getElem_mem i.isLt)).choose_spec.1.2
  refine (Fintype.card_fin Cs.length).symm.trans ?_
  refine Finset.card_bij (s := (Finset.univ : Finset (Fin Cs.length))) (t := Bfin)
    (fun i _ ↦ (huniq Cs[i] (List.getElem_mem i.isLt)).choose)
    (fun i _ ↦ hf_mem i) ?_ ?_
  · intro i₁ _ i₂ _ heq
    by_contra hne
    have hij : i₁.val ≠ i₂.val := fun h ↦ hne (Fin.ext h)
    have hx1 : (huniq Cs[i₁] (List.getElem_mem i₁.isLt)).choose ∈ Cs[i₁] :=
      (huniq Cs[i₁] (List.getElem_mem i₁.isLt)).choose_spec.1.1
    have hx2 : (huniq Cs[i₁] (List.getElem_mem i₁.isLt)).choose ∈ Cs[i₂] :=
      heq ▸ (huniq Cs[i₂] (List.getElem_mem i₂.isLt)).choose_spec.1.1
    rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
    · exact (List.pairwise_iff_getElem.mp hdisj i₁.val i₂.val i₁.isLt i₂.isLt hlt) hx1 hx2
    · exact (List.pairwise_iff_getElem.mp hdisj i₂.val i₁.val i₂.isLt i₁.isLt hgt) hx2 hx1
  · intro b hb
    simp only [Bfin, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    obtain ⟨C, hC, hbC⟩ := hcov b
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hC
    refine ⟨⟨i, hi⟩, Finset.mem_univ _, ?_⟩
    exact ((huniq Cs[i] hC).choose_spec.2 b ⟨hbC, hb⟩).symm

/-- Theorem 1 (1-factor form): in a finite `(2, 2)`-regular bicolored digraph with a bikernel,
given directed 1-factors `σ₁, σ₂` of `G.arc1` and `G.arc2`, both color classes decompose into the
same number `k` of vertex-and-arc-partitioning disjoint directed cycles and match `σ₁, σ₂` on all
arcs. -/
theorem cycleDecomp_eq_of_isOneFactor_of_hasBikernel {V : Type*} [Fintype V]
    {G : BicoloredDigraph V}
    (hreg : ∀ v : V, G.outDegreeColor .one v = 1 ∧ G.inDegreeColor .one v = 1 ∧
      G.outDegreeColor .two v = 1 ∧ G.inDegreeColor .two v = 1)
    {σ₁ σ₂ : Equiv.Perm V} (hσ₁ : G.arc1.IsOneFactor σ₁) (hσ₂ : G.arc2.IsOneFactor σ₂)
    (hbik : G.HasBikernel) :
    (∀ u v : V, G.arc1.Adj u v ↔ v = σ₁ u) ∧
    (∀ u v : V, G.arc2.Adj u v ↔ v = σ₂ u) ∧
    ∃ (k : ℕ) (Cs₁ Cs₂ : List (List V)),
      Digraph.permCycleCount σ₁ = k ∧ Digraph.permCycleCount σ₂ = k ∧
      Cs₁.length = k ∧ Cs₂.length = k ∧
      IsDisjointCycleDecomp G.arc1 Cs₁ ∧ IsDisjointCycleDecomp G.arc2 Cs₂ := by
  have h1out : ∀ v, G.arc1.outDegree v = 1 := fun v ↦ by
    simpa [BicoloredDigraph.outDegreeColor_def] using (hreg v).1
  have h2out : ∀ v, G.arc2.outDegree v = 1 := fun v ↦ by
    simpa [BicoloredDigraph.outDegreeColor_def] using (hreg v).2.2.1
  rw [BicoloredDigraph.hasBikernel_iff] at hbik
  obtain ⟨B, hB⟩ := hbik
  obtain ⟨hcyc1, hcyc2⟩ := isBikernel_existsUnique_mem_cycle_of_regular hreg hB
  obtain ⟨Cs₁, hlen₁, hdec₁⟩ := exists_isDisjointCycleDecomp_of_isOneFactor h1out hσ₁
  obtain ⟨Cs₂, hlen₂, hdec₂⟩ := exists_isDisjointCycleDecomp_of_isOneFactor h2out hσ₂
  have hc₁ := length_eq_card_filter_of_cycle_decomp hdec₁.2.1 hdec₁.2.2.1
    fun C hC ↦ hcyc1 C (hdec₁.1 C hC)
  have hc₂ := length_eq_card_filter_of_cycle_decomp hdec₂.2.1 hdec₂.2.2.1
    fun C hC ↦ hcyc2 C (hdec₂.1 C hC)
  exact ⟨adj_iff_eq_of_isOneFactor_of_outDegree_eq_one h1out hσ₁,
    adj_iff_eq_of_isOneFactor_of_outDegree_eq_one h2out hσ₂, Cs₁.length, Cs₁, Cs₂,
    hlen₁.symm, hlen₂.symm.trans (hc₂.trans hc₁.symm), rfl, hc₂.trans hc₁.symm, hdec₁, hdec₂⟩

/-- Theorem 1 (cycle-count equality form): in a finite `(2, 2)`-regular bicolored digraph with a
bikernel, the color-`1` and color-`2` 1-factors have equal permutation cycle counts. -/
theorem permCycleCount_eq_of_isOneFactor_of_hasBikernel {V : Type*} [Fintype V]
    {G : BicoloredDigraph V}
    (hreg : ∀ v : V, G.outDegreeColor .one v = 1 ∧ G.inDegreeColor .one v = 1 ∧
      G.outDegreeColor .two v = 1 ∧ G.inDegreeColor .two v = 1)
    {σ₁ σ₂ : Equiv.Perm V} (hσ₁ : G.arc1.IsOneFactor σ₁) (hσ₂ : G.arc2.IsOneFactor σ₂)
    (hbik : G.HasBikernel) :
    Digraph.permCycleCount σ₁ = Digraph.permCycleCount σ₂ := by
  obtain ⟨_, _, _, _, _, h₁, h₂, _⟩ :=
    cycleDecomp_eq_of_isOneFactor_of_hasBikernel hreg hσ₁ hσ₂ hbik
  exact h₁.trans h₂.symm

/-- Theorem 1: a finite `(2, 2)`-regular bicolored digraph with a bikernel has unique color-`1`
and color-`2` 1-factors capturing all arcs of their respective colors, each decomposing into the
same number `k` of vertex-and-arc-partitioning disjoint directed cycles. -/
theorem permCycleCount_eq_of_regular_of_hasBikernel {V : Type*} [Fintype V]
    {G : BicoloredDigraph V}
    (hreg : ∀ v : V, G.outDegreeColor .one v = 1 ∧ G.inDegreeColor .one v = 1 ∧
      G.outDegreeColor .two v = 1 ∧ G.inDegreeColor .two v = 1)
    (hbik : G.HasBikernel) :
    ∃ (k : ℕ) (σ₁ σ₂ : Equiv.Perm V) (Cs₁ Cs₂ : List (List V)),
      G.arc1.IsOneFactor σ₁ ∧ G.arc2.IsOneFactor σ₂ ∧
      (∀ u v : V, G.arc1.Adj u v ↔ v = σ₁ u) ∧
      (∀ u v : V, G.arc2.Adj u v ↔ v = σ₂ u) ∧
      Digraph.permCycleCount σ₁ = k ∧ Digraph.permCycleCount σ₂ = k ∧
      Cs₁.length = k ∧ Cs₂.length = k ∧
      IsDisjointCycleDecomp G.arc1 Cs₁ ∧ IsDisjointCycleDecomp G.arc2 Cs₂ := by
  obtain ⟨σ₁, ⟨hσ₁, _⟩, _⟩ := (regular_existsUnique_oneFactor_and_cycle_decomp hreg).1
  obtain ⟨σ₂, ⟨hσ₂, _⟩, _⟩ := (regular_existsUnique_oneFactor_and_cycle_decomp hreg).2
  obtain ⟨hadj₁, hadj₂, k, Cs₁, Cs₂, hrest⟩ :=
    cycleDecomp_eq_of_isOneFactor_of_hasBikernel hreg hσ₁ hσ₂ hbik
  exact ⟨k, σ₁, σ₂, Cs₁, Cs₂, hσ₁, hσ₂, hadj₁, hadj₂, hrest⟩

end RegularColorClasses

end Papers.arxiv_2503_11923
