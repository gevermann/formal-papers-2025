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

/-!
# Bicolored Directed Cycles with a Chord (Section 1.3)

This module formalizes Section 1.3 (`\label{Scicloconcuerda}`, *Directed cycles with chords*) of
*Bikernels by monochromatic paths* by Dennis J. Diaz-Diaz, Isaías F. de-la-Fuente-Jimenez,
Teresa I. Hoekstra-Mendoza, Miguel E. Licona-Velázquez, and Victoria Terrones-Segura
(`arXiv:2503.11923v1`, `main.tex` lines 483–629):

1. **Directed cycle with a chord model**: `IsChordedCycle G a b` on `Fin n` (`4 ≤ n`) over the
   canonical base cycle `Digraph.directedCycle n` and non-consecutive chord `(a, b)`, together
   with `BicoloredDigraph.baseCycleDigraph`, `BicoloredDigraph.baseColor`,
   `BicoloredDigraph.chordColor`, consecutive 3- and 4-vertex base-cycle paths
   (`baseTriple`, `baseQuad`, `BicoloredDigraph.IsBaseMono3`, `BicoloredDigraph.IsBaseMono4`), and
   exact bridges to `BicoloredDigraph.IsMonochromaticPath` on `G.baseCycleDigraph`.
2. **Structural lemmas (Lemmas 4–6)**:
   - Lemma 4 (`\label{1,2}`): `mem_bikernel_of_cycle_one_two` and
     `mem_bikernel_of_baseColor_one_two`.
   - Lemma 5 (`\label{4}`): `no_baseMono4_of_hasBikernel` and
     `baseCycleDigraph_path_length_le_three_of_hasBikernel`.
   - Lemma 6 (`\label{3uni}`): `unique_baseMono3_and_mem_chord_of_hasBikernel`,
     `chord_of_isBikernel_baseMono3_one`, and `chord_of_isBikernel_baseMono3_two`.
3. **Characterization theorem (Theorem 9)**: `ChordedCycleCond1`, `ChordedCycleCond2`,
   `chordedCycleCond1_iff_parity`, `odd_of_chordedCycleCond2`, and
   `hasBikernel_iff_chordedCycleCond`.
4. **Concrete witnesses**: all three panels of Figure `\ref{casos1,2,3}` on `Fin 6`
   (`fig6Panel1Digraph`, `fig6Panel2Digraph`, `fig6Panel3Digraph`), both color cases of Condition 2
   on `Fin 5` (`fig5Cond2OneDigraph`, `fig5Cond2TwoDigraph`), and a negative `Fin 6` witness
   (`fig6InvalidChordDigraph_not_hasBikernel`).

## Main declarations

- `Papers.«arxiv-2503.11923».BicoloredDigraph.baseCycleDigraph`
- `Papers.«arxiv-2503.11923».BicoloredDigraph.baseColor`
- `Papers.«arxiv-2503.11923».BicoloredDigraph.chordColor`
- `Papers.«arxiv-2503.11923».IsChordedCycle`
- `Papers.«arxiv-2503.11923».BicoloredDigraph.IsBaseMono3`,
  `Papers.«arxiv-2503.11923».BicoloredDigraph.IsBaseMono4`
- `Papers.«arxiv-2503.11923».mem_bikernel_of_cycle_one_two`,
  `Papers.«arxiv-2503.11923».mem_bikernel_of_baseColor_one_two`
- `Papers.«arxiv-2503.11923».no_baseMono4_of_hasBikernel`,
  `Papers.«arxiv-2503.11923».baseCycleDigraph_path_length_le_three_of_hasBikernel`
- `Papers.«arxiv-2503.11923».unique_baseMono3_and_mem_chord_of_hasBikernel`
- `Papers.«arxiv-2503.11923».ChordedCycleCond1`,
  `Papers.«arxiv-2503.11923».ChordedCycleCond2`,
  `Papers.«arxiv-2503.11923».hasBikernel_iff_chordedCycleCond`

## Source correspondence

- Formalized version: `arXiv:2503.11923v1` (`main.tex`,
  Section 1.3 `\label{Scicloconcuerda}`, lines 483–629).
- Lemma 4 (`\label{1,2}`, lines 486–492): `mem_bikernel_of_cycle_one_two`,
  `mem_bikernel_of_baseColor_one_two`.
- Lemma 5 (`\label{4}`, lines 494–504): `no_baseMono4_of_hasBikernel`,
  `baseCycleDigraph_path_length_le_three_of_hasBikernel`.
- Lemma 6 (`\label{3uni}`, lines 506–523): `unique_baseMono3_and_mem_chord_of_hasBikernel`,
  `chord_of_isBikernel_baseMono3_one`, `chord_of_isBikernel_baseMono3_two`.
- Theorem 9 (lines 526–627): `ChordedCycleCond1`, `ChordedCycleCond2`,
  `hasBikernel_iff_chordedCycleCond`.
- Figure `\ref{casos1,2,3}` (lines 546–606): `fig6Panel1Digraph_witness`,
  `fig6Panel2Digraph_witness`, `fig6Panel3Digraph_witness`.
-/

public section

namespace Papers.arxiv_2503_11923

open Finset Function Relation

/-! ### 1. Base-Cycle `Fin n` Arithmetic Helpers -/

private lemma directedCycle_adj_iff_eq_add_one {n : ℕ} [NeZero n] (i j : Fin n) :
    (Digraph.directedCycle n).Adj i j ↔ j = i + 1 := by
  rw [Digraph.directedCycle_adj, Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  exact eq_comm

private lemma directedCycle_adj_add_one {n : ℕ} [NeZero n] (i : Fin n) :
    (Digraph.directedCycle n).Adj i (i + 1) :=
  (directedCycle_adj_iff_eq_add_one i (i + 1)).mpr rfl

private lemma fin_add_nat_ne {n : ℕ} [NeZero n] {j k : ℕ} (hj : j < n) (hk : k < n)
    (hjk : j ≠ k) (i : Fin n) : i + Fin.ofNat n j ≠ i + Fin.ofNat n k := by
  intro h
  have hjk' : Fin.ofNat n j = Fin.ofNat n k := add_left_cancel h
  have hv := congrArg Fin.val hjk'
  change j % n = k % n at hv
  rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk] at hv
  exact hjk hv

private lemma fin_ne_add_ofNat {n : ℕ} [NeZero n] (k : ℕ) (hk0 : 0 < k) (hk : k < n)
    (i : Fin n) : i ≠ i + Fin.ofNat n k := by
  intro h
  have h0 : i + Fin.ofNat n 0 = i + Fin.ofNat n k := by
    change i + 0 = i + Fin.ofNat n k; rw [add_zero]; exact h
  exact fin_add_nat_ne (NeZero.pos n) hk hk0.ne i h0

private lemma fin_add_one_add_one {n : ℕ} [NeZero n] (i : Fin n) : i + 1 + 1 = i + 2 := by
  rw [add_assoc]; congr 1; ext; simp [Fin.val_add]

private lemma fin_add_two_add_one {n : ℕ} [NeZero n] (i : Fin n) : i + 2 + 1 = i + 3 := by
  rw [add_assoc]; congr 1; ext; simp [Fin.val_add]

private lemma fin_add_one_ne_self {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) : i + 1 ≠ i :=
  (fin_ne_add_ofNat 1 (by omega) hn i).symm

private lemma fin_sub_one_ne_self {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) : i - 1 ≠ i :=
  fun h ↦ fin_add_one_ne_self hn (i - 1) (by rw [sub_add_cancel]; exact h.symm)

private lemma fin_val_one_of_lt {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (1 : Fin n).val = 1 := by
  simp [Nat.mod_eq_of_lt (by omega : 1 < n)]

private lemma fin_val_sub_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (v : Fin n) :
    (v - 1).val = if v.val = 0 then n - 1 else v.val - 1 := by
  have hsum : ((v - 1).val + 1) % n = v.val := by
    have hv : (v - 1 + 1 : Fin n).val = v.val := by rw [sub_add_cancel]
    rwa [Fin.val_add, Fin.val_one', Nat.add_mod_mod] at hv
  have hlt : (v - 1).val < n := (v - 1).isLt
  split_ifs with hv0
  · rw [hv0] at hsum
    by_contra hne
    rw [Nat.mod_eq_of_lt (by omega)] at hsum
    omega
  · by_cases hlast : (v - 1).val + 1 = n
    · rw [hlast, Nat.mod_self] at hsum; exact absurd hsum.symm hv0
    · rw [Nat.mod_eq_of_lt (by omega)] at hsum; omega

private lemma fin_val_add_one_of_lt {n : ℕ} [NeZero n] {d : Fin n} (hd : d.val + 1 < n) :
    (d + 1).val = d.val + 1 := by
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt hd]

private lemma fin_val_sub_add_val_sub_eq {n : ℕ} [NeZero n] {u v : Fin n} (hne : u ≠ v) :
    (u - v).val + (v - u).val = n := by
  have huv : 0 < (u - v).val := Nat.pos_of_ne_zero fun h ↦ hne (sub_eq_zero.mp (Fin.ext h))
  have hvu : 0 < (v - u).val := Nat.pos_of_ne_zero fun h ↦ hne.symm (sub_eq_zero.mp (Fin.ext h))
  have hsum : (u - v) + (v - u) = 0 := by abel
  have hmod : ((u - v).val + (v - u).val) % n = 0 := by
    have hv := congrArg Fin.val hsum; rwa [Fin.val_add, Fin.val_zero] at hv
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod
  rcases Nat.eq_zero_or_pos k with rfl | _
  · omega
  · have : k = 1 := by have := (u - v).isLt; have := (v - u).isLt; nlinarith
    rw [hk, this, mul_one]

private lemma isBikernel_indep {V : Type*} {G : BicoloredDigraph V} {B : Set V}
    (hB : G.IsBikernel B) : G.IsIndependentByMonochromaticPaths B :=
  ((BicoloredDigraph.isBikernel_iff G B).mp hB).2.1

/-! ### 2. Directed Cycle with a Chord, Base-Cycle Subdigraph, and Arc Colors -/

namespace BicoloredDigraph

/-- The spanning base-cycle bicolored subdigraph of `G` on `Fin n`, keeping only arcs along
`Digraph.directedCycle n`. -/
def baseCycleDigraph {n : ℕ} (G : BicoloredDigraph (Fin n)) : BicoloredDigraph (Fin n) where
  arc1 := G.arc1 ⊓ Digraph.directedCycle n
  arc2 := G.arc2 ⊓ Digraph.directedCycle n

lemma baseCycleDigraph_def {n : ℕ} (G : BicoloredDigraph (Fin n)) :
    G.baseCycleDigraph =
      ⟨G.arc1 ⊓ Digraph.directedCycle n, G.arc2 ⊓ Digraph.directedCycle n⟩ := by
  unfold baseCycleDigraph; rfl

@[simp] theorem baseCycleDigraph_arc1 {n : ℕ} (G : BicoloredDigraph (Fin n)) :
    G.baseCycleDigraph.arc1 = G.arc1 ⊓ Digraph.directedCycle n := by
  unfold baseCycleDigraph; rfl

@[simp] theorem baseCycleDigraph_arc2 {n : ℕ} (G : BicoloredDigraph (Fin n)) :
    G.baseCycleDigraph.arc2 = G.arc2 ⊓ Digraph.directedCycle n := by
  unfold baseCycleDigraph; rfl

@[simp] theorem baseCycleDigraph_colorDigraph {n : ℕ} (G : BicoloredDigraph (Fin n))
    (c : ArcColor) :
    G.baseCycleDigraph.colorDigraph c = G.colorDigraph c ⊓ Digraph.directedCycle n := by
  cases c <;> simp

/-- The color of the base-cycle arc leaving `i : Fin n`. -/
noncomputable def baseColor {n : ℕ} (G : BicoloredDigraph (Fin n)) (i : Fin n) : ArcColor := by
  classical exact if G.arc1.Adj i ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩ then .one else .two

lemma baseColor_def {n : ℕ} (G : BicoloredDigraph (Fin n)) (i : Fin n) :
    G.baseColor i =
      (by classical exact if G.arc1.Adj i ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩
        then .one else .two) := by
  unfold baseColor; rfl

theorem baseColor_eq_one_iff {n : ℕ} [NeZero n] (G : BicoloredDigraph (Fin n)) (i : Fin n) :
    G.baseColor i = .one ↔ G.arc1.Adj i (i + 1) := by
  classical
  have hsucc : (⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩ : Fin n) = i + 1 := by
    ext; simp [Fin.val_add, Nat.add_mod_mod]
  rw [baseColor_def, hsucc]
  constructor
  · intro h; split_ifs at h with h1; exact h1
  · intro h1; exact ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn

/-- The color of the ordered pair `(a, b)` in `G` (the chord color when `(a, b)` is the chord). -/
noncomputable def chordColor {n : ℕ} (G : BicoloredDigraph (Fin n)) (a b : Fin n) : ArcColor := by
  classical exact if G.arc1.Adj a b then .one else .two

lemma chordColor_def {n : ℕ} (G : BicoloredDigraph (Fin n)) (a b : Fin n) :
    G.chordColor a b = (by classical exact if G.arc1.Adj a b then .one else .two) := by
  unfold chordColor; rfl

theorem chordColor_eq_one_iff {n : ℕ} (G : BicoloredDigraph (Fin n)) (a b : Fin n) :
    G.chordColor a b = .one ↔ G.arc1.Adj a b := by
  classical
  rw [chordColor_def]
  constructor
  · intro h; split_ifs at h with h1; exact h1
  · intro h1; exact ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn

end BicoloredDigraph

/-- `G : BicoloredDigraph (Fin n)` is a properly bicolored directed cycle with a non-consecutive
chord `(a, b)` if `4 ≤ n`, `G` is properly bicolored, `a ≠ b`, neither `(a, b)` nor `(b, a)` is
an arc of `Digraph.directedCycle n`, and `G.toDigraph` is the union of `Digraph.directedCycle n`
and the single chord `(a, b)`. -/
def IsChordedCycle {n : ℕ} (G : BicoloredDigraph (Fin n)) (a b : Fin n) : Prop :=
  4 ≤ n ∧ G.IsProperlyBicolored ∧ a ≠ b ∧
    ¬ (Digraph.directedCycle n).Adj a b ∧ ¬ (Digraph.directedCycle n).Adj b a ∧
    G.toDigraph = Digraph.directedCycle n ⊔ Digraph.ofArcSet {(a, b)}

lemma isChordedCycle_def {n : ℕ} (G : BicoloredDigraph (Fin n)) (a b : Fin n) :
    IsChordedCycle G a b =
      (4 ≤ n ∧ G.IsProperlyBicolored ∧ a ≠ b ∧
        ¬ (Digraph.directedCycle n).Adj a b ∧ ¬ (Digraph.directedCycle n).Adj b a ∧
        G.toDigraph = Digraph.directedCycle n ⊔ Digraph.ofArcSet {(a, b)}) := by
  unfold IsChordedCycle; rfl

theorem isChordedCycle_iff {n : ℕ} (G : BicoloredDigraph (Fin n)) (a b : Fin n) :
    IsChordedCycle G a b ↔
      4 ≤ n ∧ G.IsProperlyBicolored ∧ a ≠ b ∧
        ¬ (Digraph.directedCycle n).Adj a b ∧ ¬ (Digraph.directedCycle n).Adj b a ∧
        G.toDigraph = Digraph.directedCycle n ⊔ Digraph.ofArcSet {(a, b)} := by
  unfold IsChordedCycle; rfl

namespace IsChordedCycle

section API

variable {n : ℕ} {G : BicoloredDigraph (Fin n)} {a b : Fin n}

theorem four_le (hG : IsChordedCycle G a b) : 4 ≤ n := ((isChordedCycle_iff G a b).mp hG).1
theorem neZero (hG : IsChordedCycle G a b) : NeZero n := ⟨have := hG.four_le; by omega⟩
theorem isProperlyBicolored (hG : IsChordedCycle G a b) : G.IsProperlyBicolored :=
  ((isChordedCycle_iff G a b).mp hG).2.1
theorem chord_ne (hG : IsChordedCycle G a b) : a ≠ b :=
  ((isChordedCycle_iff G a b).mp hG).2.2.1
theorem not_cycle_adj_chord (hG : IsChordedCycle G a b) : ¬ (Digraph.directedCycle n).Adj a b :=
  ((isChordedCycle_iff G a b).mp hG).2.2.2.1
theorem not_cycle_adj_chord_symm (hG : IsChordedCycle G a b) :
    ¬ (Digraph.directedCycle n).Adj b a := ((isChordedCycle_iff G a b).mp hG).2.2.2.2.1
theorem toDigraph_eq (hG : IsChordedCycle G a b) :
    G.toDigraph = Digraph.directedCycle n ⊔ Digraph.ofArcSet {(a, b)} :=
  ((isChordedCycle_iff G a b).mp hG).2.2.2.2.2

theorem a_ne_b_add_one [NeZero n] (hG : IsChordedCycle G a b) : a ≠ b + 1 := fun h ↦
  hG.not_cycle_adj_chord_symm ((directedCycle_adj_iff_eq_add_one b a).mpr h)

theorem b_ne_a_sub_one [NeZero n] (hG : IsChordedCycle G a b) : b ≠ a - 1 := fun h ↦
  hG.not_cycle_adj_chord_symm
    ((directedCycle_adj_iff_eq_add_one b a).mpr (by rw [h, sub_add_cancel]))

theorem baseColor_eq_two_iff [NeZero n] (hG : IsChordedCycle G a b) (i : Fin n) :
    G.baseColor i = .two ↔ G.arc2.Adj i (i + 1) := by
  have htot : G.toDigraph.Adj i (i + 1) := by
    rw [hG.toDigraph_eq, Digraph.sup_adj]; exact .inl (directedCycle_adj_add_one i)
  rw [BicoloredDigraph.toDigraph_adj] at htot
  have hprop := (BicoloredDigraph.isProperlyBicolored_iff G).mp hG.isProperlyBicolored
  constructor
  · intro h2
    rcases htot with h1 | h2'
    · have h1' := (G.baseColor_eq_one_iff i).mpr h1; rw [h2] at h1'; cases h1'
    · exact h2'
  · intro h2
    cases hc : G.baseColor i
    · exact (hprop ⟨(G.baseColor_eq_one_iff i).mp hc, h2⟩).elim
    · rfl

theorem chordColor_eq_two_iff (hG : IsChordedCycle G a b) :
    G.chordColor a b = .two ↔ G.arc2.Adj a b := by
  have htot : G.toDigraph.Adj a b := by
    rw [hG.toDigraph_eq, Digraph.sup_adj]; exact .inr (by simp [Digraph.ofArcSet_adj])
  rw [BicoloredDigraph.toDigraph_adj] at htot
  have hprop := (BicoloredDigraph.isProperlyBicolored_iff G).mp hG.isProperlyBicolored
  constructor
  · intro h2
    rcases htot with h1 | h2'
    · have h1' := (G.chordColor_eq_one_iff a b).mpr h1; rw [h2] at h1'; cases h1'
    · exact h2'
  · intro h2
    cases hc : G.chordColor a b
    · exact (hprop ⟨(G.chordColor_eq_one_iff a b).mp hc, h2⟩).elim
    · rfl

theorem base_arc_colorDigraph [NeZero n] (hG : IsChordedCycle G a b) (i : Fin n)
    (c : ArcColor) : (G.colorDigraph c).Adj i (i + 1) ↔ G.baseColor i = c := by
  cases c <;> simp [BicoloredDigraph.baseColor_eq_one_iff, hG.baseColor_eq_two_iff]

theorem chord_arc_colorDigraph (hG : IsChordedCycle G a b) (c : ArcColor) :
    (G.colorDigraph c).Adj a b ↔ G.chordColor a b = c := by
  cases c <;> simp [BicoloredDigraph.chordColor_eq_one_iff, hG.chordColor_eq_two_iff]

theorem colorDigraph_adj_iff [NeZero n] (hG : IsChordedCycle G a b) (c : ArcColor) (u v : Fin n) :
    (G.colorDigraph c).Adj u v ↔
      ((u = a ∧ v = b) ∧ G.chordColor a b = c) ∨ (v = u + 1 ∧ G.baseColor u = c) := by
  constructor
  · intro hadj
    have htot : G.toDigraph.Adj u v := by
      rw [BicoloredDigraph.toDigraph_adj]
      cases c <;> simp only [BicoloredDigraph.colorDigraph_one,
        BicoloredDigraph.colorDigraph_two] at hadj
      exacts [.inl hadj, .inr hadj]
    rw [hG.toDigraph_eq, Digraph.sup_adj, directedCycle_adj_iff_eq_add_one,
      Digraph.ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq] at htot
    rcases htot with rfl | ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, (hG.base_arc_colorDigraph u c).mp hadj⟩
    · exact .inl ⟨⟨rfl, rfl⟩, (hG.chord_arc_colorDigraph c).mp hadj⟩
  · rintro (⟨⟨rfl, rfl⟩, hc⟩ | ⟨rfl, hc⟩)
    · exact (hG.chord_arc_colorDigraph c).mpr hc
    · exact (hG.base_arc_colorDigraph u c).mpr hc

theorem isOneSink_iff [NeZero n] (hG : IsChordedCycle G a b) (v : Fin n) :
    G.IsOneSink v ↔ G.baseColor v = .two ∧ (v = a → G.chordColor a b = .two) := by
  rw [BicoloredDigraph.isOneSink_iff, ← G.colorDigraph_one]
  simp_rw [hG.colorDigraph_adj_iff .one]
  constructor
  · intro h
    refine ⟨?_, fun hva ↦ ?_⟩
    · cases hc : G.baseColor v <;> [exact (h (v + 1) (.inr ⟨rfl, hc⟩)).elim; rfl]
    · subst hva; cases hc : G.chordColor v b <;> [exact (h b (.inl ⟨⟨rfl, rfl⟩, hc⟩)).elim; rfl]
  · rintro ⟨h1, h2⟩ x (⟨⟨hva, _⟩, hc⟩ | ⟨_, hc⟩)
    · rw [h2 hva] at hc; cases hc
    · rw [h1] at hc; cases hc

theorem isTwoSource_iff [NeZero n] (hG : IsChordedCycle G a b) (v : Fin n) :
    G.IsTwoSource v ↔ G.baseColor (v - 1) = .one ∧ (v = b → G.chordColor a b = .one) := by
  rw [BicoloredDigraph.isTwoSource_iff, ← G.colorDigraph_two]
  simp_rw [hG.colorDigraph_adj_iff .two]
  constructor
  · intro h
    refine ⟨?_, fun hvb ↦ ?_⟩
    · cases hc : G.baseColor (v - 1) <;>
        [rfl; exact (h (v - 1) (.inr ⟨(sub_add_cancel v 1).symm, hc⟩)).elim]
    · subst hvb; cases hc : G.chordColor a v <;> [rfl; exact (h a (.inl ⟨⟨rfl, rfl⟩, hc⟩)).elim]
  · rintro ⟨h1, h2⟩ x (⟨⟨_, hvb⟩, hc⟩ | ⟨hvx, hc⟩)
    · rw [h2 hvb] at hc; cases hc
    · rw [eq_sub_of_add_eq hvx.symm, h1] at hc; cases hc

theorem isOneSink_of_ne [NeZero n] (hG : IsChordedCycle G a b) {v : Fin n} (hva : v ≠ a)
    (hv : G.baseColor v = .two) : G.IsOneSink v :=
  (hG.isOneSink_iff v).mpr ⟨hv, fun h ↦ absurd h hva⟩

theorem isTwoSource_of_ne [NeZero n] (hG : IsChordedCycle G a b) {v : Fin n} (hvb : v ≠ b)
    (hv : G.baseColor (v - 1) = .one) : G.IsTwoSource v :=
  (hG.isTwoSource_iff v).mpr ⟨hv, fun h ↦ absurd h hvb⟩

end API

end IsChordedCycle

/-! ### 3. Consecutive Base-Cycle Paths and Monochromatic Path Bridges -/

/-- The consecutive 3-vertex path `(i, i + 1, i + 2)` in `Digraph.directedCycle n`. -/
def baseTriple (n : ℕ) [NeZero n] (i : Fin n) : List (Fin n) := [i, i + 1, i + 2]

lemma baseTriple_def (n : ℕ) [NeZero n] (i : Fin n) :
    baseTriple n i = [i, i + 1, i + 2] := by
  unfold baseTriple; rfl

/-- The consecutive 4-vertex path `(i, i + 1, i + 2, i + 3)` in `Digraph.directedCycle n`. -/
def baseQuad (n : ℕ) [NeZero n] (i : Fin n) : List (Fin n) := [i, i + 1, i + 2, i + 3]

lemma baseQuad_def (n : ℕ) [NeZero n] (i : Fin n) :
    baseQuad n i = [i, i + 1, i + 2, i + 3] := by
  unfold baseQuad; rfl

namespace BicoloredDigraph

/-- The 3-vertex base-cycle path `(i, i + 1, i + 2)` is monochromatic of color `c`. -/
def IsBaseMono3 {n : ℕ} [NeZero n] (G : BicoloredDigraph (Fin n)) (i : Fin n) (c : ArcColor) :
    Prop :=
  G.baseColor i = c ∧ G.baseColor (i + 1) = c

lemma isBaseMono3_def {n : ℕ} [NeZero n] (G : BicoloredDigraph (Fin n)) (i : Fin n)
    (c : ArcColor) :
    G.IsBaseMono3 i c = (G.baseColor i = c ∧ G.baseColor (i + 1) = c) := by
  unfold IsBaseMono3; rfl

@[simp] theorem isBaseMono3_iff {n : ℕ} [NeZero n] (G : BicoloredDigraph (Fin n)) (i : Fin n)
    (c : ArcColor) :
    G.IsBaseMono3 i c ↔ G.baseColor i = c ∧ G.baseColor (i + 1) = c := by
  unfold IsBaseMono3; rfl

/-- The 4-vertex base-cycle path `(i, i + 1, i + 2, i + 3)` is monochromatic of color `c`. -/
def IsBaseMono4 {n : ℕ} [NeZero n] (G : BicoloredDigraph (Fin n)) (i : Fin n) (c : ArcColor) :
    Prop :=
  G.baseColor i = c ∧ G.baseColor (i + 1) = c ∧ G.baseColor (i + 2) = c

lemma isBaseMono4_def {n : ℕ} [NeZero n] (G : BicoloredDigraph (Fin n)) (i : Fin n)
    (c : ArcColor) :
    G.IsBaseMono4 i c =
      (G.baseColor i = c ∧ G.baseColor (i + 1) = c ∧ G.baseColor (i + 2) = c) := by
  unfold IsBaseMono4; rfl

@[simp] theorem isBaseMono4_iff {n : ℕ} [NeZero n] (G : BicoloredDigraph (Fin n)) (i : Fin n)
    (c : ArcColor) :
    G.IsBaseMono4 i c ↔
      G.baseColor i = c ∧ G.baseColor (i + 1) = c ∧ G.baseColor (i + 2) = c := by
  unfold IsBaseMono4; rfl

end BicoloredDigraph

private lemma baseQuad_nodup {n : ℕ} [NeZero n] (hn : 4 ≤ n) (i : Fin n) :
    (baseQuad n i).Nodup := by
  rw [baseQuad_def]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
    not_or, not_false_eq_true, and_true]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · exact fin_ne_add_ofNat 1 (by omega) (by omega) i
  · exact fin_ne_add_ofNat 2 (by omega) (by omega) i
  · exact fin_ne_add_ofNat 3 (by omega) (by omega) i
  · exact fin_add_nat_ne (j := 1) (k := 2) (by omega) (by omega) (by omega) i
  · exact fin_add_nat_ne (j := 1) (k := 3) (by omega) (by omega) (by omega) i
  · exact fin_add_nat_ne (j := 2) (k := 3) (by omega) (by omega) (by omega) i

theorem isBaseMono3_iff_isMonochromaticPath {n : ℕ} [NeZero n] {G : BicoloredDigraph (Fin n)}
    {a b : Fin n} (hG : IsChordedCycle G a b) (i : Fin n) (c : ArcColor) :
    G.IsBaseMono3 i c ↔ G.baseCycleDigraph.IsMonochromaticPath c (baseTriple n i) := by
  have hn := hG.four_le
  rw [BicoloredDigraph.isBaseMono3_iff, BicoloredDigraph.isMonochromaticPath_iff,
    Digraph.isDirectedPath_iff, baseTriple_def, BicoloredDigraph.baseCycleDigraph_colorDigraph]
  have h12 := fin_add_one_add_one i
  constructor
  · rintro ⟨hc1, hc2⟩
    refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_or, not_false_eq_true, and_true]
      refine ⟨⟨fin_ne_add_ofNat 1 (by omega) (by omega) i,
        fin_ne_add_ofNat 2 (by omega) (by omega) i⟩,
        fin_add_nat_ne (j := 1) (k := 2) (by omega) (by omega) (by omega) i⟩
    · rw [List.isChain_cons_cons, List.isChain_cons_cons]
      refine ⟨⟨(hG.base_arc_colorDigraph i c).mpr hc1, directedCycle_adj_add_one i⟩,
        ⟨?_, ?_⟩, List.isChain_singleton _⟩
      · rw [← h12]; exact (hG.base_arc_colorDigraph (i + 1) c).mpr hc2
      · rw [← h12]; exact directedCycle_adj_add_one (i + 1)
  · rintro ⟨_, _, hch⟩
    rw [List.isChain_cons_cons, List.isChain_cons_cons] at hch
    refine ⟨(hG.base_arc_colorDigraph i c).mp hch.1.1, ?_⟩
    rw [← h12] at hch; exact (hG.base_arc_colorDigraph (i + 1) c).mp hch.2.1.1

theorem baseCycleDigraph_isMonochromaticPath_length_three_iff {n : ℕ} [NeZero n]
    {G : BicoloredDigraph (Fin n)} {a b : Fin n} (hG : IsChordedCycle G a b)
    (c : ArcColor) (P : List (Fin n)) :
    (G.baseCycleDigraph.IsMonochromaticPath c P ∧ P.length = 3) ↔
      ∃ i : Fin n, P = baseTriple n i ∧ G.IsBaseMono3 i c := by
  constructor
  · rintro ⟨hP, hlen⟩
    rcases P with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | tl⟩⟩⟩ <;> simp at hlen
    rw [BicoloredDigraph.isMonochromaticPath_iff, Digraph.isDirectedPath_iff,
      BicoloredDigraph.baseCycleDigraph_colorDigraph] at hP
    have hch := hP.2.2
    rw [List.isChain_cons_cons, List.isChain_cons_cons] at hch
    have hy : y = x + 1 := (directedCycle_adj_iff_eq_add_one x y).mp hch.1.2
    have hz : z = y + 1 := (directedCycle_adj_iff_eq_add_one y z).mp hch.2.1.2
    subst hy; subst hz
    refine ⟨x, ?_, (hG.base_arc_colorDigraph x c).mp hch.1.1,
      (hG.base_arc_colorDigraph (x + 1) c).mp hch.2.1.1⟩
    rw [baseTriple_def, fin_add_one_add_one]
  · rintro ⟨i, rfl, hmono⟩
    exact ⟨(isBaseMono3_iff_isMonochromaticPath hG i c).mp hmono, by simp [baseTriple_def]⟩

theorem isBaseMono4_iff_isMonochromaticPath {n : ℕ} [NeZero n] {G : BicoloredDigraph (Fin n)}
    {a b : Fin n} (hG : IsChordedCycle G a b) (i : Fin n) (c : ArcColor) :
    G.IsBaseMono4 i c ↔ G.baseCycleDigraph.IsMonochromaticPath c (baseQuad n i) := by
  have hn := hG.four_le
  rw [BicoloredDigraph.isBaseMono4_iff, BicoloredDigraph.isMonochromaticPath_iff,
    Digraph.isDirectedPath_iff, BicoloredDigraph.baseCycleDigraph_colorDigraph]
  have h12 := fin_add_one_add_one i
  have h23 := fin_add_two_add_one i
  constructor
  · rintro ⟨hc1, hc2, hc3⟩
    refine ⟨by rw [baseQuad_def]; exact List.cons_ne_nil _ _, baseQuad_nodup hn i, ?_⟩
    rw [baseQuad_def, List.isChain_cons_cons, List.isChain_cons_cons, List.isChain_cons_cons]
    refine ⟨⟨(hG.base_arc_colorDigraph i c).mpr hc1, directedCycle_adj_add_one i⟩,
      ⟨?_, ?_⟩, ⟨?_, ?_⟩, List.isChain_singleton _⟩
    · rw [← h12]; exact (hG.base_arc_colorDigraph (i + 1) c).mpr hc2
    · rw [← h12]; exact directedCycle_adj_add_one (i + 1)
    · rw [← h23]; exact (hG.base_arc_colorDigraph (i + 2) c).mpr hc3
    · rw [← h23]; exact directedCycle_adj_add_one (i + 2)
  · rintro ⟨_, _, hch⟩
    rw [baseQuad_def, List.isChain_cons_cons, List.isChain_cons_cons,
      List.isChain_cons_cons] at hch
    refine ⟨(hG.base_arc_colorDigraph i c).mp hch.1.1, ?_, ?_⟩
    · rw [← h12] at hch; exact (hG.base_arc_colorDigraph (i + 1) c).mp hch.2.1.1
    · rw [← h23] at hch; exact (hG.base_arc_colorDigraph (i + 2) c).mp hch.2.2.1.1

theorem exists_isBaseMono4_iff_exists_isMonochromaticPath {n : ℕ} [NeZero n]
    {G : BicoloredDigraph (Fin n)} {a b : Fin n} (hG : IsChordedCycle G a b) :
    (∃ (i : Fin n) (c : ArcColor), G.IsBaseMono4 i c) ↔
      (∃ (c : ArcColor) (P : List (Fin n)),
        G.baseCycleDigraph.IsMonochromaticPath c P ∧ 4 ≤ P.length) := by
  constructor
  · rintro ⟨i, c, hmono⟩
    exact ⟨c, baseQuad n i, (isBaseMono4_iff_isMonochromaticPath hG i c).mp hmono,
      by simp [baseQuad_def]⟩
  · rintro ⟨c, P, hP, hlen⟩
    have hP4 : G.baseCycleDigraph.IsMonochromaticPath c (P.take 4) := by
      rw [BicoloredDigraph.isMonochromaticPath_iff, Digraph.isDirectedPath_iff] at hP ⊢
      refine ⟨?_, hP.2.1.sublist (List.take_sublist 4 P), hP.2.2.take 4⟩
      intro hnil
      have hl : (P.take 4).length = 0 := by simp [hnil]
      rw [List.length_take] at hl; omega
    have hlen4 : (P.take 4).length = 4 := by rw [List.length_take]; omega
    rcases hQ : P.take 4 with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, _ | tl⟩⟩⟩⟩ <;>
      simp [hQ] at hlen4
    rw [hQ, BicoloredDigraph.isMonochromaticPath_iff, Digraph.isDirectedPath_iff,
      BicoloredDigraph.baseCycleDigraph_colorDigraph] at hP4
    have hch := hP4.2.2
    rw [List.isChain_cons_cons, List.isChain_cons_cons, List.isChain_cons_cons] at hch
    have hy : y = x + 1 := (directedCycle_adj_iff_eq_add_one x y).mp hch.1.2
    have hz : z = y + 1 := (directedCycle_adj_iff_eq_add_one y z).mp hch.2.1.2
    have hw : w = z + 1 := (directedCycle_adj_iff_eq_add_one z w).mp hch.2.2.1.2
    subst hy; subst hz; subst hw
    have hc2 : G.baseColor (x + 2) = c := by
      rw [← fin_add_one_add_one x]; exact (hG.base_arc_colorDigraph (x + 1 + 1) c).mp hch.2.2.1.1
    exact ⟨x, c, (hG.base_arc_colorDigraph x c).mp hch.1.1,
      (hG.base_arc_colorDigraph (x + 1) c).mp hch.2.1.1, hc2⟩

/-! ### 4. Structural Lemmas 4, 5, and 6 -/

/-- **Lemma 4 (`\label{1,2}`)**: if `(x, y, z)` is a length-2 directed path in the base cycle
where `(x, y)` has color `1` and `(y, z)` has color `2`, then `y` belongs to every bikernel `B` of
`G`. -/
theorem mem_bikernel_of_cycle_one_two {n : ℕ} {G : BicoloredDigraph (Fin n)} {a b : Fin n}
    (hG : IsChordedCycle G a b) {B : Set (Fin n)} (hB : G.IsBikernel B)
    {x y z : Fin n} (hxy : (Digraph.directedCycle n).Adj x y)
    (hyz : (Digraph.directedCycle n).Adj y z)
    (h1 : G.arc1.Adj x y) (h2 : G.arc2.Adj y z) : y ∈ B := by
  have : NeZero n := hG.neZero
  have hyx : y = x + 1 := (directedCycle_adj_iff_eq_add_one x y).mp hxy
  have hzy : z = y + 1 := (directedCycle_adj_iff_eq_add_one y z).mp hyz
  subst hyx; subst hzy
  have hc1 : G.baseColor x = .one := (G.baseColor_eq_one_iff x).mpr h1
  have hc2 : G.baseColor (x + 1) = .two := (hG.baseColor_eq_two_iff (x + 1)).mpr h2
  by_cases hyb : x + 1 = b
  · exact hB.mem_of_isOneSink (hG.isOneSink_of_ne (fun h ↦ hG.chord_ne (h.symm.trans hyb)) hc2)
  · exact hB.mem_of_isTwoSource (hG.isTwoSource_of_ne hyb (by simpa using hc1))

/-- Index form of **Lemma 4 (`\label{1,2}`)**: if `G.baseColor i = .one` and
`G.baseColor (i + 1) = .two`, then `i + 1` belongs to every bikernel `B` of `G`. -/
theorem mem_bikernel_of_baseColor_one_two {n : ℕ} [NeZero n] {G : BicoloredDigraph (Fin n)}
    {a b : Fin n} (hG : IsChordedCycle G a b) {B : Set (Fin n)} (hB : G.IsBikernel B)
    (i : Fin n) (h1 : G.baseColor i = .one) (h2 : G.baseColor (i + 1) = .two) : i + 1 ∈ B :=
  mem_bikernel_of_cycle_one_two hG hB (directedCycle_adj_add_one i)
    (directedCycle_adj_add_one (i + 1)) ((G.baseColor_eq_one_iff i).mp h1)
    ((hG.baseColor_eq_two_iff (i + 1)).mp h2)

/-- **Lemma 5 (`\label{4}`)**: if `G` admits a bikernel, then its base cycle contains no
monochromatic 4-vertex path (`i, i + 1, i + 2, i + 3`). -/
theorem no_baseMono4_of_hasBikernel {n : ℕ} [NeZero n] {G : BicoloredDigraph (Fin n)}
    {a b : Fin n} (hG : IsChordedCycle G a b) (hB : G.HasBikernel) :
    ¬ ∃ i : Fin n, G.baseColor i = G.baseColor (i + 1) ∧
      G.baseColor (i + 1) = G.baseColor (i + 2) := by
  have hn := hG.four_le
  rw [BicoloredDigraph.hasBikernel_iff] at hB
  obtain ⟨B, hB⟩ := hB
  rintro ⟨i, h12, h23⟩
  have h01_ne : i ≠ i + 1 := fin_ne_add_ofNat 1 (by omega) (by omega) i
  have h12_ne : i + 1 ≠ i + 2 :=
    fin_add_nat_ne (j := 1) (k := 2) (by omega) (by omega) (by omega) i
  have h23_ne : i + 2 ≠ i + 3 :=
    fin_add_nat_ne (j := 2) (k := 3) (by omega) (by omega) (by omega) i
  have h02_ne : i ≠ i + 2 := fin_ne_add_ofNat 2 (by omega) (by omega) i
  have h13_ne : i + 1 ≠ i + 3 :=
    fin_add_nat_ne (j := 1) (k := 3) (by omega) (by omega) (by omega) i
  have h12' := fin_add_one_add_one i
  have h23' := fin_add_two_add_one i
  cases hc : G.baseColor i
  · have hc1 : G.baseColor (i + 1) = .one := h12.symm.trans hc
    have hc2 : G.baseColor (i + 2) = .one := h23.symm.trans hc1
    have hmem : ∀ v : Fin n, v ≠ b → G.baseColor (v - 1) = .one → v ∈ B :=
      fun v hv hbv ↦ hB.mem_of_isTwoSource (hG.isTwoSource_of_ne hv hbv)
    have h1B : i + 1 ≠ b → i + 1 ∈ B := fun hv ↦ hmem (i + 1) hv (by simpa using hc)
    have h2B : i + 2 ≠ b → i + 2 ∈ B := fun hv ↦
      hmem (i + 2) hv (by rw [← h12', add_sub_cancel_right]; exact hc1)
    have h3B : i + 3 ≠ b → i + 3 ∈ B := fun hv ↦
      hmem (i + 3) hv (by rw [← h23', add_sub_cancel_right]; exact hc2)
    have hadj12 : (G.colorDigraph .one).Adj (i + 1) (i + 2) := by
      rw [← h12']; exact (hG.base_arc_colorDigraph (i + 1) .one).mpr hc1
    have hadj23 : (G.colorDigraph .one).Adj (i + 2) (i + 3) := by
      rw [← h23']; exact (hG.base_arc_colorDigraph (i + 2) .one).mpr hc2
    by_cases h1b : i + 1 = b
    · exact hB.not_adj (h2B fun h ↦ h12_ne (h1b.trans h.symm))
        (h3B fun h ↦ h13_ne (h1b.trans h.symm)) h23_ne .one hadj23
    · by_cases h2b : i + 2 = b
      · exact (BicoloredDigraph.isIndependentByMonochromaticPaths_iff_not_transGen G B).mp
          (isBikernel_indep hB) (h1B h1b) (h3B fun h ↦ h23_ne (h2b.trans h.symm)) h13_ne .one
          (.tail (.single hadj12) hadj23)
      · exact hB.not_adj (h1B h1b) (h2B h2b) h12_ne .one hadj12
  · have hc1 : G.baseColor (i + 1) = .two := h12.symm.trans hc
    have hc2 : G.baseColor (i + 2) = .two := h23.symm.trans hc1
    have hmem : ∀ v : Fin n, v ≠ a → G.baseColor v = .two → v ∈ B :=
      fun v hv hbv ↦ hB.mem_of_isOneSink (hG.isOneSink_of_ne hv hbv)
    have h0B : i ≠ a → i ∈ B := fun hv ↦ hmem i hv hc
    have h1B : i + 1 ≠ a → i + 1 ∈ B := fun hv ↦ hmem (i + 1) hv hc1
    have h2B : i + 2 ≠ a → i + 2 ∈ B := fun hv ↦ hmem (i + 2) hv hc2
    have hadj01 : (G.colorDigraph .two).Adj i (i + 1) := (hG.base_arc_colorDigraph i .two).mpr hc
    have hadj12 : (G.colorDigraph .two).Adj (i + 1) (i + 2) := by
      rw [← h12']; exact (hG.base_arc_colorDigraph (i + 1) .two).mpr hc1
    by_cases h0a : i = a
    · exact hB.not_adj (h1B fun h ↦ h01_ne (h0a.trans h.symm))
        (h2B fun h ↦ h02_ne (h0a.trans h.symm)) h12_ne .two hadj12
    · by_cases h1a : i + 1 = a
      · exact (BicoloredDigraph.isIndependentByMonochromaticPaths_iff_not_transGen G B).mp
          (isBikernel_indep hB) (h0B h0a) (h2B fun h ↦ h12_ne (h1a.trans h.symm)) h02_ne .two
          (.tail (.single hadj01) hadj12)
      · exact hB.not_adj (h0B h0a) (h1B h1a) h01_ne .two hadj01

/-- List-path formulation of **Lemma 5 (`\label{4}`)**: every monochromatic path in the base
cycle subdigraph has at most `3` vertices (length `≤ 3`). -/
theorem baseCycleDigraph_path_length_le_three_of_hasBikernel {n : ℕ} {G : BicoloredDigraph (Fin n)}
    {a b : Fin n} (hG : IsChordedCycle G a b) (hB : G.HasBikernel)
    {c : ArcColor} {P : List (Fin n)} (hP : G.baseCycleDigraph.IsMonochromaticPath c P) :
    P.length ≤ 3 := by
  have : NeZero n := hG.neZero
  by_contra hgt
  obtain ⟨i, c', hi⟩ :=
    (exists_isBaseMono4_iff_exists_isMonochromaticPath hG).mpr ⟨c, P, hP, by omega⟩
  rw [BicoloredDigraph.isBaseMono4_iff] at hi
  exact no_baseMono4_of_hasBikernel hG hB ⟨i, hi.1.trans hi.2.1.symm, hi.2.1.trans hi.2.2.symm⟩

/-- Sharp color-1 version of the second part of Lemma 6 (`\label{3uni}`): if `(i, i + 1, i + 2)`
is a color-1 base-cycle path in a chorded cycle admitting a bikernel, then `i + 1 = b` and the
chord has color `2`. -/
theorem chord_of_isBikernel_baseMono3_one {n : ℕ} [NeZero n] {G : BicoloredDigraph (Fin n)}
    {a b : Fin n} (hG : IsChordedCycle G a b) {B : Set (Fin n)} (hB : G.IsBikernel B)
    {i : Fin n} (h0 : G.baseColor i = .one) (h1 : G.baseColor (i + 1) = .one) :
    i + 1 = b ∧ G.chordColor a b = .two := by
  have hn := hG.four_le
  have h12' := fin_add_one_add_one i
  have hbik : G.HasBikernel := (BicoloredDigraph.hasBikernel_iff G).mpr ⟨B, hB⟩
  have h2_two : G.baseColor (i + 2) = .two := by
    cases hc2 : G.baseColor (i + 2)
    · exact absurd ⟨i, h0.trans h1.symm, h1.trans hc2.symm⟩ (no_baseMono4_of_hasBikernel hG hbik)
    · rfl
  have hzB : i + 2 ∈ B := by
    rw [← h12']
    exact mem_bikernel_of_baseColor_one_two hG hB (i + 1) h1 (by simpa [h12'] using h2_two)
  have h12_ne : i + 1 ≠ i + 2 :=
    fin_add_nat_ne (j := 1) (k := 2) (by omega) (by omega) (by omega) i
  have hadj12 : (G.colorDigraph .one).Adj (i + 1) (i + 2) := by
    rw [← h12']; exact (hG.base_arc_colorDigraph (i + 1) .one).mpr h1
  have hyb : i + 1 = b := by
    by_contra hne
    exact hB.not_adj (hB.mem_of_isTwoSource (hG.isTwoSource_of_ne hne (by simpa using h0)))
      hzB h12_ne .one hadj12
  refine ⟨hyb, ?_⟩
  cases hc : G.chordColor a b
  · have hy2s : G.IsTwoSource (i + 1) :=
      (hG.isTwoSource_iff (i + 1)).mpr ⟨by simpa using h0, fun _ ↦ hc⟩
    exact absurd (hB.not_adj (hB.mem_of_isTwoSource hy2s) hzB h12_ne .one hadj12) id
  · rfl

/-- Sharp color-2 version of the second part of Lemma 6 (`\label{3uni}`): if `(i, i + 1, i + 2)`
is a color-2 base-cycle path in a chorded cycle admitting a bikernel, then `i + 1 = a` and the
chord has color `1`. -/
theorem chord_of_isBikernel_baseMono3_two {n : ℕ} [NeZero n] {G : BicoloredDigraph (Fin n)}
    {a b : Fin n} (hG : IsChordedCycle G a b) {B : Set (Fin n)} (hB : G.IsBikernel B)
    {i : Fin n} (h0 : G.baseColor i = .two) (h1 : G.baseColor (i + 1) = .two) :
    i + 1 = a ∧ G.chordColor a b = .one := by
  have hn := hG.four_le
  have hbik : G.HasBikernel := (BicoloredDigraph.hasBikernel_iff G).mpr ⟨B, hB⟩
  have hprev_one : G.baseColor (i - 1) = .one := by
    cases hcp : G.baseColor (i - 1)
    · rfl
    · have h12 : G.baseColor (i - 1) = G.baseColor (i - 1 + 1) := by
        simpa [sub_add_cancel] using hcp.trans h0.symm
      have h23 : G.baseColor (i - 1 + 1) = G.baseColor (i - 1 + 2) := by
        rw [sub_add_cancel, ← fin_add_one_add_one (i - 1), sub_add_cancel]
        exact h0.trans h1.symm
      exact absurd ⟨i - 1, h12, h23⟩ (no_baseMono4_of_hasBikernel hG hbik)
  have hxB : i ∈ B := by
    simpa [sub_add_cancel] using mem_bikernel_of_baseColor_one_two hG hB (i - 1) hprev_one
      (by simpa [sub_add_cancel] using h0)
  have h01_ne : i ≠ i + 1 := fin_ne_add_ofNat 1 (by omega) (by omega) i
  have hadj01 : (G.colorDigraph .two).Adj i (i + 1) := (hG.base_arc_colorDigraph i .two).mpr h0
  have hya : i + 1 = a := by
    by_contra hne
    exact hB.not_adj hxB (hB.mem_of_isOneSink (hG.isOneSink_of_ne hne h1)) h01_ne .two hadj01
  refine ⟨hya, ?_⟩
  cases hc : G.chordColor a b
  · rfl
  · have hy1s : G.IsOneSink (i + 1) := (hG.isOneSink_iff (i + 1)).mpr ⟨h1, fun _ ↦ hc⟩
    exact absurd (hB.not_adj hxB (hB.mem_of_isOneSink hy1s) h01_ne .two hadj01) id

/-- **Lemma 6 (`\label{3uni}`)**: if `G` has a bikernel, then its base cycle contains at most one
monochromatic 3-vertex path, and if `(i, i + 1, i + 2)` is one, then `i + 1` is an endpoint of
the chord `(a, b)`. -/
theorem unique_baseMono3_and_mem_chord_of_hasBikernel {n : ℕ} [NeZero n]
    {G : BicoloredDigraph (Fin n)} {a b : Fin n} (hG : IsChordedCycle G a b) (hB : G.HasBikernel) :
    (∀ i j : Fin n, G.baseColor i = G.baseColor (i + 1) →
      G.baseColor j = G.baseColor (j + 1) → i = j) ∧
    (∀ i : Fin n, G.baseColor i = G.baseColor (i + 1) → i + 1 = a ∨ i + 1 = b) := by
  rw [BicoloredDigraph.hasBikernel_iff] at hB
  obtain ⟨B, hB⟩ := hB
  constructor
  · intro i j hi hj
    cases hci : G.baseColor i <;> cases hcj : G.baseColor j
    · exact add_right_cancel
        ((chord_of_isBikernel_baseMono3_one hG hB hci (hi.symm.trans hci)).1.trans
          (chord_of_isBikernel_baseMono3_one hG hB hcj (hj.symm.trans hcj)).1.symm)
    · have h2 := (chord_of_isBikernel_baseMono3_one hG hB hci (hi.symm.trans hci)).2
      have h1 := (chord_of_isBikernel_baseMono3_two hG hB hcj (hj.symm.trans hcj)).2
      rw [h2] at h1; cases h1
    · have h1 := (chord_of_isBikernel_baseMono3_two hG hB hci (hi.symm.trans hci)).2
      have h2 := (chord_of_isBikernel_baseMono3_one hG hB hcj (hj.symm.trans hcj)).2
      rw [h1] at h2; cases h2
    · exact add_right_cancel
        ((chord_of_isBikernel_baseMono3_two hG hB hci (hi.symm.trans hci)).1.trans
          (chord_of_isBikernel_baseMono3_two hG hB hcj (hj.symm.trans hcj)).1.symm)
  · intro i hi
    cases hci : G.baseColor i
    · exact .inr (chord_of_isBikernel_baseMono3_one hG hB hci (hi.symm.trans hci)).1
    · exact .inl (chord_of_isBikernel_baseMono3_two hG hB hci (hi.symm.trans hci)).1

/-! ### 5. Alternating Parity Lemmas and Theorem 9 -/

private lemma arcColor_ne_iff_eq_other {c d : ArcColor} : c ≠ d ↔ c = d.other := by
  cases c <;> cases d <;> simp

private lemma even_and_parity_of_no_baseMono3 {n : ℕ} [NeZero n] {G : BicoloredDigraph (Fin n)}
    (hn : 1 ≤ n) (halt : ∀ i : Fin n, G.baseColor (i + 1) ≠ G.baseColor i) :
    Even n ∧ ∃ parity : Bool, ∀ i : Fin n,
      (decide (i.val % 2 = 0) = parity → G.baseColor i = .one) ∧
      (decide (i.val % 2 = 0) ≠ parity → G.baseColor i = .two) := by
  let parity : Bool := decide (G.baseColor 0 = .one)
  have hformula : ∀ (k : ℕ) (hk : k < n),
      G.baseColor ⟨k, hk⟩ = if decide (k % 2 = 0) = parity then .one else .two := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [show (⟨0, hk⟩ : Fin n) = 0 from Fin.ext rfl]
      cases hc0 : G.baseColor 0 <;> simp [parity, hc0]
    | succ k ih =>
      intro hk1
      have hk : k < n := by omega
      have hsucc : (⟨k + 1, hk1⟩ : Fin n) = ⟨k, hk⟩ + 1 := by
        ext; simp [Fin.val_add, Nat.add_mod_mod, Nat.mod_eq_of_lt hk1]
      have hne := halt ⟨k, hk⟩
      rw [← hsucc, ih hk, arcColor_ne_iff_eq_other] at hne
      rw [hne]
      have hmod : decide ((k + 1) % 2 = 0) = !(decide (k % 2 = 0)) := by
        rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [Nat.add_mod, hk]
      rw [hmod]
      cases parity <;> cases decide (k % 2 = 0) <;> simp
  have heven : Even n := by
    have hn1 : n - 1 < n := by omega
    have hlast : (⟨n - 1, hn1⟩ : Fin n) + 1 = 0 := by
      ext; simp only [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.add_mod_mod]
      rw [Nat.sub_add_cancel hn, Nat.mod_self]
    have hne := halt ⟨n - 1, hn1⟩
    rw [hlast] at hne
    have h0 := hformula 0 hn
    rw [show (⟨0, hn⟩ : Fin n) = 0 from Fin.ext rfl] at h0
    rw [h0, hformula (n - 1) hn1] at hne
    have hpar_ne : decide ((n - 1) % 2 = 0) ≠ true := fun htrue ↦ by
      cases hp : parity <;> simp [htrue, hp] at hne
    have hodd_last : (n - 1) % 2 = 1 := by
      by_contra h0'; exact hpar_ne (decide_eq_true (by omega))
    exact Nat.even_iff.mpr (by omega)
  refine ⟨heven, parity, fun i ↦ ?_⟩
  have hfi := hformula i.val i.isLt
  rw [show (⟨i.val, i.isLt⟩ : Fin n) = i from Fin.ext rfl] at hfi
  exact ⟨fun hp ↦ by rw [hfi, ite_eq_left_iff.mpr fun h ↦ absurd hp h],
    fun hp ↦ by rw [hfi, ite_eq_right_iff.mpr fun h ↦ absurd h hp]⟩

private lemma odd_and_formula_of_unique_baseMono3 {n : ℕ} [NeZero n] {G : BicoloredDigraph (Fin n)}
    (hn : 4 ≤ n) {y : Fin n} {c : ArcColor}
    (huniq : ∀ z : Fin n, G.baseColor (z - 1) = G.baseColor z → z = y)
    (hy_prev : G.baseColor (y - 1) = c) (hy : G.baseColor y = c) :
    Odd n ∧ ∀ v : Fin n,
      G.baseColor v = if (v - y).val % 2 = 0 then c else c.other := by
  have hofNat_add1 : ∀ m : ℕ, Fin.ofNat n m + 1 = Fin.ofNat n (m + 1) := by
    intro m; ext; change (m % n + 1 % n) % n = (m + 1) % n; rw [Nat.mod_add_mod, Nat.add_mod_mod]
  have halt : ∀ i : Fin n, i ≠ y - 1 → G.baseColor (i + 1) ≠ G.baseColor i := fun i hi heq ↦
    hi (eq_sub_of_add_eq (huniq (i + 1) (by simpa using heq.symm)))
  have hformula : ∀ (k : ℕ), k < n →
      G.baseColor (y + Fin.ofNat n k) = if k % 2 = 0 then c else c.other := by
    intro k
    induction k with
    | zero => intro _; simpa using hy
    | succ k ih =>
      intro hk1
      have hne_prev : y + Fin.ofNat n k ≠ y - 1 := fun heq ↦ by
        have hstep : y + Fin.ofNat n (k + 1) = y := by
          rw [← hofNat_add1, ← add_assoc, heq, sub_add_cancel]
        exact fin_add_nat_ne (j := k + 1) (k := 0) hk1 (by omega) (by omega) y
          (by change y + Fin.ofNat n (k + 1) = y + 0; rw [hstep, add_zero])
      have hflip := halt (y + Fin.ofNat n k) hne_prev
      rw [ih (by omega), arcColor_ne_iff_eq_other] at hflip
      have hadd1 : (y + Fin.ofNat n k) + 1 = y + Fin.ofNat n (k + 1) := by
        rw [← hofNat_add1, add_assoc]
      rw [hadd1] at hflip; rw [hflip]
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have h1 : (m + m) % 2 = 0 := by omega
        have h2 : (m + m + 1) % 2 ≠ 0 := by omega
        simp [h1, h2]
      · have h2 : (2 * m + 1 + 1) % 2 = 0 := by omega
        simp [h2]
  have hodd : Odd n := by
    have hn1 : n - 1 < n := by omega
    have hcast : Fin.ofNat n (n - 1) = (-1 : Fin n) := by
      ext; change (n - 1) % n = ((0 : Fin n) - 1).val
      rw [fin_val_sub_one (by omega), Fin.val_zero]; simp [Nat.mod_eq_of_lt hn1]
    have hy_m1 : y + Fin.ofNat n (n - 1) = y - 1 := by rw [hcast, ← sub_eq_add_neg]
    have hf := hformula (n - 1) hn1
    rw [hy_m1, hy_prev] at hf
    have heven_last : (n - 1) % 2 = 0 := by
      by_contra hne
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hf
      exact c.other_ne hf.symm
    exact Nat.odd_iff.mpr (by omega)
  refine ⟨hodd, fun v ↦ ?_⟩
  have hcast : y + Fin.ofNat n (v - y).val = v := by
    have hvy_cast : Fin.ofNat n (v - y).val = v - y := by
      ext
      change (v - y).val % n = (v - y).val
      rw [Nat.mod_eq_of_lt (v - y).isLt]
    rw [hvy_cast, add_sub_cancel]
  have hf := hformula (v - y).val (v - y).isLt
  rwa [hcast] at hf

private theorem isIndependentByMonochromaticPaths_of_isSupercritical {V : Type*}
    {G : BicoloredDigraph V} {B : Set V}
    (h1 : ∀ v ∈ B, G.IsOneSink v) (h2 : ∀ v ∈ B, G.IsTwoSource v) :
    G.IsIndependentByMonochromaticPaths B := by
  rw [BicoloredDigraph.isIndependentByMonochromaticPaths_iff_not_transGen]
  intro u hu v hv _ c htr
  cases c
  · rcases Relation.TransGen.head'_iff.mp htr with ⟨w, huw, -⟩
    rw [BicoloredDigraph.colorDigraph_one] at huw
    exact (BicoloredDigraph.isOneSink_iff G u).mp (h1 u hu) w huw
  · rcases Relation.TransGen.tail'_iff.mp htr with ⟨w, -, hwv⟩
    rw [BicoloredDigraph.colorDigraph_two] at hwv
    exact (BicoloredDigraph.isTwoSource_iff G v).mp (h2 v hv) w hwv

/-- **Condition 1 of Theorem 9** (`main.tex` lines 529–533): the base cycle has no monochromatic
3-vertex path (forcing `Even n`), and relative to the alternating even-parity set
`{v | G.baseColor (v - 1) = .one}`, at least one chord endpoint lies outside the set, `a` in the
set forces chord color `2`, and `b` in the set forces chord color `1`. -/
def ChordedCycleCond1 {n : ℕ} [NeZero n] (G : BicoloredDigraph (Fin n)) (a b : Fin n) : Prop :=
  (∀ i : Fin n, G.baseColor (i + 1) ≠ G.baseColor i) ∧ Even n ∧
    (G.baseColor (a - 1) = .two ∨ G.baseColor (b - 1) = .two) ∧
    (G.baseColor (a - 1) = .one → G.chordColor a b = .two) ∧
    (G.baseColor (b - 1) = .one → G.chordColor a b = .one)

lemma chordedCycleCond1_def {n : ℕ} [NeZero n] (G : BicoloredDigraph (Fin n)) (a b : Fin n) :
    ChordedCycleCond1 G a b =
      ((∀ i : Fin n, G.baseColor (i + 1) ≠ G.baseColor i) ∧ Even n ∧
        (G.baseColor (a - 1) = .two ∨ G.baseColor (b - 1) = .two) ∧
        (G.baseColor (a - 1) = .one → G.chordColor a b = .two) ∧
        (G.baseColor (b - 1) = .one → G.chordColor a b = .one)) := by
  unfold ChordedCycleCond1; rfl

theorem chordedCycleCond1_iff {n : ℕ} [NeZero n] (G : BicoloredDigraph (Fin n)) (a b : Fin n) :
    ChordedCycleCond1 G a b ↔
      (∀ i : Fin n, G.baseColor (i + 1) ≠ G.baseColor i) ∧ Even n ∧
        (G.baseColor (a - 1) = .two ∨ G.baseColor (b - 1) = .two) ∧
        (G.baseColor (a - 1) = .one → G.chordColor a b = .two) ∧
        (G.baseColor (b - 1) = .one → G.chordColor a b = .one) := by
  unfold ChordedCycleCond1; rfl

/-- Explicit `Bool`-parity characterization of `ChordedCycleCond1`, accommodating either rotation
(`0`-based even indices having color `1` vs `2`). -/
theorem chordedCycleCond1_iff_parity {n : ℕ} [NeZero n] {G : BicoloredDigraph (Fin n)}
    {a b : Fin n} (hn : 2 ≤ n) :
    ChordedCycleCond1 G a b ↔
      Even n ∧ ∃ parity : Bool,
        (∀ i : Fin n,
          (decide (i.val % 2 = 0) = parity → G.baseColor i = .one) ∧
          (decide (i.val % 2 = 0) ≠ parity → G.baseColor i = .two)) ∧
        (decide (a.val % 2 = 0) = parity ∨ decide (b.val % 2 = 0) = parity) ∧
        (decide (a.val % 2 = 0) ≠ parity → G.chordColor a b = .two) ∧
        (decide (b.val % 2 = 0) ≠ parity → G.chordColor a b = .one) := by
  have hprev_par : ∀ (heven : Even n) (v : Fin n),
      decide ((v - 1).val % 2 = 0) = !(decide (v.val % 2 = 0)) := by
    intro heven v
    rw [fin_val_sub_one hn v]
    obtain ⟨m, hm⟩ := heven
    split_ifs with hv0
    · simp [hv0, show (n - 1) % 2 = 1 by omega]
    · rcases Nat.even_or_odd v.val with ⟨k, hk⟩ | ⟨k, hk⟩
      · simp [show (v.val - 1) % 2 = 1 by omega, show v.val % 2 = 0 by omega]
      · simp [show (v.val - 1) % 2 = 0 by omega, show v.val % 2 = 1 by omega]
  have hiff_of : ∀ (heven : Even n) (parity : Bool),
      (∀ i : Fin n,
        (decide (i.val % 2 = 0) = parity → G.baseColor i = .one) ∧
        (decide (i.val % 2 = 0) ≠ parity → G.baseColor i = .two)) →
      ∀ v : Fin n,
        (G.baseColor (v - 1) = .one ↔ decide (v.val % 2 = 0) ≠ parity) ∧
        (G.baseColor (v - 1) = .two ↔ decide (v.val % 2 = 0) = parity) := by
    intro heven parity hcol v
    rcases hcol (v - 1) with ⟨h1, h2⟩
    rw [hprev_par heven v] at h1 h2
    cases parity <;> cases hdv : decide (v.val % 2 = 0) <;> simp_all
  constructor
  · intro hcond
    rw [chordedCycleCond1_iff] at hcond
    obtain ⟨halt, -, hor, ha, hb⟩ := hcond
    obtain ⟨heven, parity, hcol⟩ := even_and_parity_of_no_baseMono3 (by omega) halt
    have hiff := hiff_of heven parity hcol
    exact ⟨heven, parity, hcol, hor.imp (fun h ↦ (hiff a).2.mp h) (fun h ↦ (hiff b).2.mp h),
      fun h ↦ ha ((hiff a).1.mpr h), fun h ↦ hb ((hiff b).1.mpr h)⟩
  · rintro ⟨heven, parity, hcol, hor, ha, hb⟩
    have halt : ∀ i : Fin n, G.baseColor (i + 1) ≠ G.baseColor i := by
      intro i
      have hsucc : decide ((i + 1).val % 2 = 0) = !(decide (i.val % 2 = 0)) := by
        rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
        obtain ⟨m, hm⟩ := heven
        rcases eq_or_lt_of_le (show i.val + 1 ≤ n from i.isLt) with heq | hlt'
        · rw [heq, Nat.mod_self]; simp [show i.val % 2 = 1 by omega]
        · rw [Nat.mod_eq_of_lt hlt']
          rcases Nat.even_or_odd i.val with ⟨k, hk⟩ | ⟨k, hk⟩
          · simp [show (i.val + 1) % 2 = 1 by omega, show i.val % 2 = 0 by omega]
          · simp [show (i.val + 1) % 2 = 0 by omega, show i.val % 2 = 1 by omega]
      rcases hcol i with ⟨hi1, hi2⟩
      rcases hcol (i + 1) with ⟨hs1, hs2⟩
      rw [hsucc] at hs1 hs2
      cases parity <;> cases hdi : decide (i.val % 2 = 0) <;> simp_all
    have hiff := hiff_of heven parity hcol
    rw [chordedCycleCond1_iff]
    exact ⟨halt, heven, hor.imp (fun h ↦ (hiff a).2.mpr h) (fun h ↦ (hiff b).2.mpr h),
      fun h ↦ ha ((hiff a).1.mp h), fun h ↦ hb ((hiff b).1.mp h)⟩

/-- **Condition 2 of Theorem 9** (`main.tex` lines 535–539): there exists a unique vertex `y` such
that `(y - 1, y, y + 1)` is a monochromatic 3-vertex path in the base cycle (of some color `c`),
and if `c = .one` then the chord is `(a, y)` of color `2`, while if `c = .two` then the chord is
`(y, b)` of color `1`. -/
def ChordedCycleCond2 {n : ℕ} [NeZero n] (G : BicoloredDigraph (Fin n)) (a b : Fin n) : Prop :=
  ∃ (y : Fin n) (c : ArcColor),
    (∀ z : Fin n, G.baseColor (z - 1) = G.baseColor z → z = y) ∧
    G.baseColor (y - 1) = c ∧ G.baseColor y = c ∧
    (c = .one → b = y ∧ G.chordColor a b = .two) ∧
    (c = .two → a = y ∧ G.chordColor a b = .one)

lemma chordedCycleCond2_def {n : ℕ} [NeZero n] (G : BicoloredDigraph (Fin n)) (a b : Fin n) :
    ChordedCycleCond2 G a b =
      (∃ (y : Fin n) (c : ArcColor),
        (∀ z : Fin n, G.baseColor (z - 1) = G.baseColor z → z = y) ∧
        G.baseColor (y - 1) = c ∧ G.baseColor y = c ∧
        (c = .one → b = y ∧ G.chordColor a b = .two) ∧
        (c = .two → a = y ∧ G.chordColor a b = .one)) := by
  unfold ChordedCycleCond2; rfl

theorem chordedCycleCond2_iff {n : ℕ} [NeZero n] (G : BicoloredDigraph (Fin n)) (a b : Fin n) :
    ChordedCycleCond2 G a b ↔
      ∃ (y : Fin n) (c : ArcColor),
        (∀ z : Fin n, G.baseColor (z - 1) = G.baseColor z → z = y) ∧
        G.baseColor (y - 1) = c ∧ G.baseColor y = c ∧
        (c = .one → b = y ∧ G.chordColor a b = .two) ∧
        (c = .two → a = y ∧ G.chordColor a b = .one) := by
  unfold ChordedCycleCond2; rfl

/-- Condition 2 forces `n` to be odd (`main.tex` line 609). -/
theorem odd_of_chordedCycleCond2 {n : ℕ} [NeZero n] {G : BicoloredDigraph (Fin n)} {a b : Fin n}
    (hn : 4 ≤ n) (h2 : ChordedCycleCond2 G a b) : Odd n := by
  rw [chordedCycleCond2_iff] at h2
  obtain ⟨y, c, huniq, hyp, hy, _⟩ := h2
  exact (odd_and_formula_of_unique_baseMono3 hn huniq hyp hy).1

private lemma sub_one_sub_val {n : ℕ} [NeZero n] (hn : 2 ≤ n) {v y : Fin n} (hvy : v ≠ y) :
    (v - 1 - y).val = (v - y).val - 1 := by
  rw [sub_right_comm, fin_val_sub_one hn (v - y)]
  have hne0 : (v - y).val ≠ 0 := fun h ↦ hvy (sub_eq_zero.mp (Fin.ext h))
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hne0

private lemma add_one_sub_val {n : ℕ} [NeZero n] {v y : Fin n} (hlt : (v - y).val + 1 < n) :
    (v + 1 - y).val = (v - y).val + 1 := by
  rw [add_sub_right_comm]; exact fin_val_add_one_of_lt hlt

private theorem cond1_implies_hasBikernel {n : ℕ} [NeZero n] {G : BicoloredDigraph (Fin n)}
    {a b : Fin n} (hG : IsChordedCycle G a b) (h1 : ChordedCycleCond1 G a b) :
    G.HasBikernel := by
  rw [chordedCycleCond1_iff] at h1
  obtain ⟨halt, _, -, ha_ch, hb_ch⟩ := h1
  let B : Set (Fin n) := {v | G.baseColor (v - 1) = .one}
  have hcol_opp : ∀ v : Fin n, G.baseColor (v - 1) = .one ↔ G.baseColor v = .two := by
    intro v; have hne := halt (v - 1); rw [sub_add_cancel] at hne
    cases hc1 : G.baseColor (v - 1) <;> cases hc2 : G.baseColor v <;> simp_all
  have h1s : ∀ v ∈ B, G.IsOneSink v := fun v hv ↦
    (hG.isOneSink_iff v).mpr ⟨(hcol_opp v).mp hv, fun hva ↦ ha_ch (hva ▸ hv)⟩
  have h2s : ∀ v ∈ B, G.IsTwoSource v := fun v hv ↦
    (hG.isTwoSource_iff v).mpr ⟨hv, fun hvb ↦ hb_ch (hvb ▸ hv)⟩
  rw [BicoloredDigraph.hasBikernel_iff]
  simp_rw [BicoloredDigraph.isBikernel_iff]
  refine ⟨B, ?_, isIndependentByMonochromaticPaths_of_isSupercritical h1s h2s, ?_, ?_⟩
  · cases hc0 : G.baseColor 0
    · exact ⟨1, by change G.baseColor (1 - 1) = .one; simpa using hc0⟩
    · exact ⟨0, (hcol_opp 0).mpr hc0⟩
  · rw [BicoloredDigraph.isAbsorbentColor1_iff_transGen]
    intro v hv
    have hv2 : G.baseColor (v - 1) = .two := by
      cases hcv : G.baseColor (v - 1) <;> [exact (hv hcv).elim; rfl]
    have hv1 : G.baseColor v = .one := by
      have hne := halt (v - 1); rw [sub_add_cancel, hv2] at hne
      cases hcv : G.baseColor v <;> [rfl; exact (hne hcv).elim]
    exact ⟨v + 1, by change G.baseColor (v + 1 - 1) = .one; simpa using hv1,
      .single ((G.baseColor_eq_one_iff v).mp hv1)⟩
  · rw [BicoloredDigraph.isDominantColor2_iff_transGen]
    intro v hv
    have hv2 : G.baseColor (v - 1) = .two := by
      cases hcv : G.baseColor (v - 1) <;> [exact (hv hcv).elim; rfl]
    have hprev1 : G.baseColor (v - 1 - 1) = .one := by
      have hne := halt (v - 1 - 1); rw [sub_add_cancel, hv2] at hne
      cases hcp : G.baseColor (v - 1 - 1) <;> [rfl; exact (hne hcp.symm).elim]
    exact ⟨v - 1, hprev1,
      .single (by simpa [sub_add_cancel] using (hG.baseColor_eq_two_iff (v - 1)).mp hv2)⟩

private theorem cond2_one_implies_hasBikernel {n : ℕ} [NeZero n] {G : BicoloredDigraph (Fin n)}
    {a b : Fin n} (hG : IsChordedCycle G a b) {y : Fin n}
    (huniq : ∀ z : Fin n, G.baseColor (z - 1) = G.baseColor z → z = y)
    (hy_prev : G.baseColor (y - 1) = .one) (hy : G.baseColor y = .one)
    (hby : b = y) (hch : G.chordColor a b = .two) : G.HasBikernel := by
  have hn := hG.four_le
  obtain ⟨_, hcol⟩ := odd_and_formula_of_unique_baseMono3 hn huniq hy_prev hy
  let B : Set (Fin n) := {v | (v - y).val % 2 = 1}
  have h1s : ∀ v ∈ B, G.IsOneSink v := fun v hv ↦ by
    have hvy : v ≠ y := fun h ↦ by subst h; simp [B] at hv
    have hv_odd : (v - y).val % 2 = 1 := hv
    exact (hG.isOneSink_iff v).mpr ⟨by rw [hcol v]; simp [hv_odd], fun _ ↦ hch⟩
  have h2s : ∀ v ∈ B, G.IsTwoSource v := fun v hv ↦ by
    have hvy : v ≠ y := fun h ↦ by subst h; simp [B] at hv
    have hv_odd : (v - y).val % 2 = 1 := hv
    have hpos : 0 < (v - y).val := Nat.pos_of_ne_zero fun h ↦ hvy (sub_eq_zero.mp (Fin.ext h))
    have hp1 : G.baseColor (v - 1) = .one := by
      rw [hcol (v - 1), sub_one_sub_val (by omega) hvy]
      simp [show ((v - y).val - 1) % 2 = 0 by omega]
    exact hG.isTwoSource_of_ne (hby ▸ hvy) hp1
  rw [BicoloredDigraph.hasBikernel_iff]
  simp_rw [BicoloredDigraph.isBikernel_iff]
  refine ⟨B, ?_, isIndependentByMonochromaticPaths_of_isSupercritical h1s h2s, ?_, ?_⟩
  · refine ⟨y + 1, ?_⟩
    change (y + 1 - y).val % 2 = 1
    rw [show (y + 1 - y : Fin n) = 1 by abel, fin_val_one_of_lt (by omega)]
  · rw [BicoloredDigraph.isAbsorbentColor1_iff_transGen]
    intro v hv
    have hev : (v - y).val % 2 = 0 := by simp [B] at hv; omega
    have hvc1 : G.baseColor v = .one := by rw [hcol v]; simp [hev]
    by_cases hv_prev : v = y - 1
    · subst hv_prev
      refine ⟨y + 1, ?_, .tail (.single ?_) ((G.baseColor_eq_one_iff y).mp hy)⟩
      · change (y + 1 - y).val % 2 = 1
        rw [show (y + 1 - y : Fin n) = 1 by abel, fin_val_one_of_lt (by omega)]
      · simpa [sub_add_cancel] using (G.baseColor_eq_one_iff (y - 1)).mp hy_prev
    · have hne_max : (v - y).val + 1 < n := by
        by_contra hge
        have heq : (v - y).val = n - 1 := by have := (v - y).isLt; omega
        have h10 : (1 : Fin n) ≠ 0 := fun h ↦ by
          have hv1 := congrArg Fin.val h
          rw [fin_val_one_of_lt (by omega), Fin.val_zero] at hv1
          omega
        have hsub : v - y = (-1 : Fin n) := by
          ext; rw [heq, Fin.val_neg, ite_eq_right_iff.mpr fun h ↦ absurd h h10,
            fin_val_one_of_lt (by omega)]
        have hvy' : v = y - 1 := calc
          v = y + (v - y) := by abel
          _ = y + (-1 : Fin n) := by rw [hsub]
          _ = y - 1 := (sub_eq_add_neg y 1).symm
        exact hv_prev hvy'
      refine ⟨v + 1, ?_, .single ((G.baseColor_eq_one_iff v).mp hvc1)⟩
      change (v + 1 - y).val % 2 = 1
      rw [add_one_sub_val hne_max]; omega
  · rw [BicoloredDigraph.isDominantColor2_iff_transGen]
    intro v hv
    have hev : (v - y).val % 2 = 0 := by simp [B] at hv; omega
    have hprev2 : ∀ u : Fin n, u ≠ y → (u - y).val % 2 = 0 →
        u - 1 ∈ B ∧ G.arc2.Adj (u - 1) u := by
      intro u huy huev
      have hpos : 0 < (u - y).val := Nat.pos_of_ne_zero fun h ↦ huy (sub_eq_zero.mp (Fin.ext h))
      have hsub := sub_one_sub_val (by omega) huy
      have hc : G.baseColor (u - 1) = .two := by
        rw [hcol (u - 1), hsub]
        simp [show ((u - y).val - 1) % 2 ≠ 0 by omega]
      exact ⟨by change (u - 1 - y).val % 2 = 1; rw [hsub]; omega,
        by simpa [sub_add_cancel] using (hG.baseColor_eq_two_iff (u - 1)).mp hc⟩
    by_cases hvy : v = y
    · rw [hvy]
      have ha2 : G.arc2.Adj a y := hby ▸ (hG.chordColor_eq_two_iff.mp hch)
      by_cases haB : a ∈ B
      · exact ⟨a, haB, .single ha2⟩
      · obtain ⟨ha1B, ha12⟩ := hprev2 a (hby ▸ hG.chord_ne) (by simp [B] at haB; omega)
        exact ⟨a - 1, ha1B, .tail (.single ha12) ha2⟩
    · obtain ⟨hv1B, hv12⟩ := hprev2 v hvy hev
      exact ⟨v - 1, hv1B, .single hv12⟩

private theorem cond2_two_implies_hasBikernel {n : ℕ} [NeZero n] {G : BicoloredDigraph (Fin n)}
    {a b : Fin n} (hG : IsChordedCycle G a b) {y : Fin n}
    (huniq : ∀ z : Fin n, G.baseColor (z - 1) = G.baseColor z → z = y)
    (hy_prev : G.baseColor (y - 1) = .two) (hy : G.baseColor y = .two)
    (hay : a = y) (hch : G.chordColor a b = .one) : G.HasBikernel := by
  have hn := hG.four_le
  obtain ⟨hodd, hcol⟩ := odd_and_formula_of_unique_baseMono3 hn huniq hy_prev hy
  let B : Set (Fin n) := {v | (y - v).val % 2 = 1}
  have hB_iff : ∀ v : Fin n, v ∈ B ↔ v ≠ y ∧ (v - y).val % 2 = 0 := fun v ↦ by
    change (y - v).val % 2 = 1 ↔ v ≠ y ∧ (v - y).val % 2 = 0
    by_cases hvy : v = y
    · subst hvy; simp
    · have := fin_val_sub_add_val_sub_eq hvy
      obtain ⟨m, hm⟩ := hodd
      exact ⟨fun hv ↦ ⟨hvy, by omega⟩, fun ⟨_, hv⟩ ↦ by omega⟩
  have hy1B : y - 1 ∈ B := (hB_iff (y - 1)).mpr ⟨fin_sub_one_ne_self (by omega) y, by
    rw [show (y - 1 - y : Fin n) = (-1 : Fin n) by abel, Fin.val_neg,
      fin_val_one_of_lt (by omega)]
    split_ifs with h10
    · omega
    · rcases hodd with ⟨m, rfl⟩; omega⟩
  have h1s : ∀ v ∈ B, G.IsOneSink v := fun v hv ↦ by
    obtain ⟨hvy, hev⟩ := (hB_iff v).mp hv
    exact hG.isOneSink_of_ne (hay ▸ hvy) (by rw [hcol v]; simp [hev])
  have h2s : ∀ v ∈ B, G.IsTwoSource v := fun v hv ↦ by
    obtain ⟨hvy, hev⟩ := (hB_iff v).mp hv
    have hpos : 0 < (v - y).val := Nat.pos_of_ne_zero fun h ↦ hvy (sub_eq_zero.mp (Fin.ext h))
    have hp1 : G.baseColor (v - 1) = .one := by
      rw [hcol (v - 1), sub_one_sub_val (by omega) hvy]
      simp [show ((v - y).val - 1) % 2 ≠ 0 by omega]
    exact (hG.isTwoSource_iff v).mpr ⟨hp1, fun _ ↦ hch⟩
  have hsucc1 : ∀ u : Fin n, u ≠ y → u ∉ B → u + 1 ∈ B ∧ G.arc1.Adj u (u + 1) := by
    intro u huy huB
    have hu_odd : (u - y).val % 2 = 1 := by
      have hu' := (hB_iff u).not.mp huB; push Not at hu'; have := hu' huy; omega
    have huc1 : G.baseColor u = .one := by
      rw [hcol u]; simp [show (u - y).val % 2 ≠ 0 by omega]
    have hlt : (u - y).val + 1 < n := by
      obtain ⟨m, hm⟩ := hodd; have := (u - y).isLt; omega
    have hadd := add_one_sub_val hlt
    have hu1_ne : u + 1 ≠ y := fun h0 ↦ by
      have hv0 := congrArg Fin.val (sub_eq_zero.mpr h0)
      rw [hadd, Fin.val_zero] at hv0; omega
    exact ⟨(hB_iff (u + 1)).mpr ⟨hu1_ne, by rw [hadd]; omega⟩, (G.baseColor_eq_one_iff u).mp huc1⟩
  rw [BicoloredDigraph.hasBikernel_iff]
  simp_rw [BicoloredDigraph.isBikernel_iff]
  refine ⟨B, ⟨y - 1, hy1B⟩, isIndependentByMonochromaticPaths_of_isSupercritical h1s h2s, ?_, ?_⟩
  · rw [BicoloredDigraph.isAbsorbentColor1_iff_transGen]
    intro v hv
    by_cases hvy : v = y
    · rw [hvy]
      have hch1 : G.arc1.Adj y b := hay ▸ (G.chordColor_eq_one_iff a b).mp hch
      by_cases hbB : b ∈ B
      · exact ⟨b, hbB, .single hch1⟩
      · obtain ⟨hb1B, hb1⟩ := hsucc1 b (hay ▸ hG.chord_ne.symm) hbB
        exact ⟨b + 1, hb1B, .tail (.single hch1) hb1⟩
    · obtain ⟨hv1B, hv1⟩ := hsucc1 v hvy hv
      exact ⟨v + 1, hv1B, .single hv1⟩
  · rw [BicoloredDigraph.isDominantColor2_iff_transGen]
    intro v hv
    have ha1 : G.arc2.Adj (y - 1) y := by
      simpa [sub_add_cancel] using (hG.baseColor_eq_two_iff (y - 1)).mp hy_prev
    by_cases hvy1 : v = y + 1
    · subst hvy1
      exact ⟨y - 1, hy1B, .tail (.single ha1) ((hG.baseColor_eq_two_iff y).mp hy)⟩
    · by_cases hvy : v = y
      · rw [hvy]; exact ⟨y - 1, hy1B, .single ha1⟩
      · have hv_odd : (v - y).val % 2 = 1 := by
          have hv' := (hB_iff v).not.mp hv; push Not at hv'; have := hv' hvy; omega
        have hv_pos : 0 < (v - y).val := Nat.pos_of_ne_zero fun h ↦ hvy (sub_eq_zero.mp (Fin.ext h))
        have hsub := sub_one_sub_val (by omega) hvy
        have hv1B : v - 1 ∈ B :=
          (hB_iff (v - 1)).mpr ⟨fun h ↦ hvy1 (by rw [← h, sub_add_cancel]), by rw [hsub]; omega⟩
        have hv1c : G.baseColor (v - 1) = .two := by
          rw [hcol (v - 1), hsub]; simp [show ((v - y).val - 1) % 2 = 0 by omega]
        exact ⟨v - 1, hv1B,
          .single (by simpa [sub_add_cancel] using (hG.baseColor_eq_two_iff (v - 1)).mp hv1c)⟩

/-- **Theorem 9** (`main.tex` lines 526–627): a properly bicolored directed cycle with a chord
`(a, b)` on `Fin n` (`4 ≤ n`) admits a bikernel by monochromatic paths if and only if either
`ChordedCycleCond1 G a b` or `ChordedCycleCond2 G a b` holds. -/
theorem hasBikernel_iff_chordedCycleCond {n : ℕ} [NeZero n] {G : BicoloredDigraph (Fin n)}
    {a b : Fin n} (hG : IsChordedCycle G a b) :
    G.HasBikernel ↔ ChordedCycleCond1 G a b ∨ ChordedCycleCond2 G a b := by
  have hn := hG.four_le
  constructor
  · intro hB
    by_cases hmono : ∃ i : Fin n, G.baseColor i = G.baseColor (i + 1)
    · obtain ⟨i, hi⟩ := hmono
      obtain ⟨huniq, _⟩ := unique_baseMono3_and_mem_chord_of_hasBikernel hG hB
      rw [BicoloredDigraph.hasBikernel_iff] at hB
      obtain ⟨B, hB'⟩ := hB
      rw [chordedCycleCond2_iff]
      refine .inr ⟨i + 1, G.baseColor i, ?_, by simp, hi.symm, ?_, ?_⟩
      · intro z hz; exact eq_add_of_sub_eq (huniq (z - 1) i (by simpa [sub_add_cancel] using hz) hi)
      · intro h1
        have hc := chord_of_isBikernel_baseMono3_one hG hB' h1 (hi.symm.trans h1)
        exact ⟨hc.1.symm, hc.2⟩
      · intro h2
        have hc := chord_of_isBikernel_baseMono3_two hG hB' h2 (hi.symm.trans h2)
        exact ⟨hc.1.symm, hc.2⟩
    · push Not at hmono
      have halt : ∀ i : Fin n, G.baseColor (i + 1) ≠ G.baseColor i := fun i h ↦ hmono i h.symm
      obtain ⟨heven, _⟩ := even_and_parity_of_no_baseMono3 (by omega) halt
      rw [BicoloredDigraph.hasBikernel_iff] at hB
      obtain ⟨B, hB'⟩ := hB
      have hcol_opp : ∀ v : Fin n, G.baseColor (v - 1) = .one ↔ G.baseColor v = .two := by
        intro v; have hne := halt (v - 1); rw [sub_add_cancel] at hne
        cases hc1 : G.baseColor (v - 1) <;> cases hc2 : G.baseColor v <;> simp_all
      have hmemB : ∀ v : Fin n, G.baseColor (v - 1) = .one → v ∈ B := fun v hv ↦ by
        simpa [sub_add_cancel] using mem_bikernel_of_baseColor_one_two hG hB' (v - 1) hv
          (by simpa [sub_add_cancel] using (hcol_opp v).mp hv)
      have hor : G.baseColor (a - 1) = .two ∨ G.baseColor (b - 1) = .two := by
        by_contra hboth
        push Not at hboth
        have ha1 : G.baseColor (a - 1) = .one := by
          cases hc : G.baseColor (a - 1) <;> simp_all
        have hb1 : G.baseColor (b - 1) = .one := by
          cases hc : G.baseColor (b - 1) <;> simp_all
        cases hc : G.chordColor a b
        · exact hB'.not_adj (hmemB a ha1) (hmemB b hb1) hG.chord_ne .one
            ((hG.chord_arc_colorDigraph .one).mpr hc)
        · exact hB'.not_adj (hmemB a ha1) (hmemB b hb1) hG.chord_ne .two
            ((hG.chord_arc_colorDigraph .two).mpr hc)
      rw [chordedCycleCond1_iff]
      refine .inl ⟨halt, heven, hor, ?_, ?_⟩
      · intro ha1
        have hb2 : G.baseColor (b - 1) = .two := hor.resolve_left (by rw [ha1]; decide)
        have hb1 : G.baseColor b = .one := by
          have hne := halt (b - 1); rw [sub_add_cancel, hb2] at hne
          cases hc : G.baseColor b <;> simp_all
        cases hc : G.chordColor a b
        · have htr : Relation.TransGen G.arc1.Adj a (b + 1) :=
            .tail (.single ((G.chordColor_eq_one_iff a b).mp hc))
              ((G.baseColor_eq_one_iff b).mp hb1)
          exact ((BicoloredDigraph.isIndependentByMonochromaticPaths_iff_not_transGen G B).mp
            (isBikernel_indep hB') (hmemB a ha1) (hmemB (b + 1) (by simpa using hb1))
            hG.a_ne_b_add_one .one (by simpa using htr)).elim
        · rfl
      · intro hb1
        have ha2 : G.baseColor (a - 1) = .two := hor.resolve_right (by rw [hb1]; decide)
        have hap1 : G.baseColor (a - 1 - 1) = .one := by
          have hne := halt (a - 1 - 1); rw [sub_add_cancel, ha2] at hne
          cases hc : G.baseColor (a - 1 - 1) <;> simp_all
        cases hc : G.chordColor a b
        · rfl
        · have hadj1 : G.arc2.Adj (a - 1) a := by
            simpa [sub_add_cancel] using (hG.baseColor_eq_two_iff (a - 1)).mp ha2
          have htr : Relation.TransGen G.arc2.Adj (a - 1) b :=
            .tail (.single hadj1) (hG.chordColor_eq_two_iff.mp hc)
          exact ((BicoloredDigraph.isIndependentByMonochromaticPaths_iff_not_transGen G B).mp
            (isBikernel_indep hB') (hmemB (a - 1) hap1) (hmemB b hb1)
            hG.b_ne_a_sub_one.symm .two (by simpa using htr)).elim
  · rintro (h1 | h2)
    · exact cond1_implies_hasBikernel hG h1
    · rw [chordedCycleCond2_iff] at h2
      obtain ⟨y, c, huniq, hyp, hy, hc1, hc2⟩ := h2
      cases c
      · obtain ⟨hby, hch⟩ := hc1 rfl
        exact cond2_one_implies_hasBikernel hG huniq hyp hy hby hch
      · obtain ⟨hay, hch⟩ := hc2 rfl
        exact cond2_two_implies_hasBikernel hG huniq hyp hy hay hch

/-! ### 6. Concrete Witnesses: Figure `\ref{casos1,2,3}`, Condition 2, and Separation -/

/-- Panel 1 of Figure `\ref{casos1,2,3}` (`\label{casos1,2,3}`) on `Fin 6`: alternating base cycle
with chord `(1, 4)` (even-to-odd in 1-based indexing) of color `2`. -/
def fig6Panel1Digraph : BicoloredDigraph (Fin 6) :=
  BicoloredDigraph.ofColorFn (Digraph.directedCycle 6 ⊔ Digraph.ofArcSet {(1, 4)})
    fun u v ↦ if u = 1 ∧ v = 4 then .two else if u.val % 2 = 0 then .one else .two

/-- Panel 2 of Figure `\ref{casos1,2,3}` on `Fin 6`: alternating base cycle with chord `(4, 1)`
(odd-to-even in 1-based indexing) of color `1`. -/
def fig6Panel2Digraph : BicoloredDigraph (Fin 6) :=
  BicoloredDigraph.ofColorFn (Digraph.directedCycle 6 ⊔ Digraph.ofArcSet {(4, 1)})
    fun u v ↦ if u = 4 ∧ v = 1 then .one else if u.val % 2 = 0 then .one else .two

/-- Panel 3 of Figure `\ref{casos1,2,3}` on `Fin 6`: alternating base cycle with chord `(0, 2)`
(odd-to-odd in 1-based indexing) of arbitrary color `c`. -/
def fig6Panel3Digraph (c : ArcColor) : BicoloredDigraph (Fin 6) :=
  BicoloredDigraph.ofColorFn (Digraph.directedCycle 6 ⊔ Digraph.ofArcSet {(0, 2)})
    fun u v ↦ if u = 0 ∧ v = 2 then c else if u.val % 2 = 0 then .one else .two

/-- Condition 2 witness on `Fin 5` with color-1 monochromatic 3-vertex path `(0, 1, 2)` and
color-2 chord `(3, 1)`. -/
def fig5Cond2OneDigraph : BicoloredDigraph (Fin 5) :=
  BicoloredDigraph.ofColorFn (Digraph.directedCycle 5 ⊔ Digraph.ofArcSet {(3, 1)})
    fun u v ↦
      if u = 3 ∧ v = 1 then .two
      else if u = 1 ∨ u = 0 ∨ u = 3 then .one
      else .two

/-- Condition 2 witness on `Fin 5` with color-2 monochromatic 3-vertex path `(0, 1, 2)` and
color-1 chord `(1, 4)`. -/
def fig5Cond2TwoDigraph : BicoloredDigraph (Fin 5) :=
  BicoloredDigraph.ofColorFn (Digraph.directedCycle 5 ⊔ Digraph.ofArcSet {(1, 4)})
    fun u v ↦
      if u = 1 ∧ v = 4 then .one
      else if u = 0 ∨ u = 1 ∨ u = 3 then .two
      else .one

/-- Negative witness on `Fin 6`: alternating base cycle with chord `(1, 3)` between two
vertices of the base-cycle bikernel `{1, 3, 5}`, violating Condition 1. -/
def fig6InvalidChordDigraph : BicoloredDigraph (Fin 6) :=
  BicoloredDigraph.ofColorFn (Digraph.directedCycle 6 ⊔ Digraph.ofArcSet {(1, 3)})
    fun u v ↦ if u = 1 ∧ v = 3 then .two else if u.val % 2 = 0 then .one else .two

private lemma isChordedCycle_ofColorFn {n : ℕ} (hn : 4 ≤ n) {a b : Fin n} (hne : a ≠ b)
    (h1 : (a.val + 1) % n ≠ b.val) (h2 : (b.val + 1) % n ≠ a.val)
    (col : Fin n → Fin n → ArcColor) :
    IsChordedCycle
      (BicoloredDigraph.ofColorFn (Digraph.directedCycle n ⊔ Digraph.ofArcSet {(a, b)}) col)
      a b :=
  (isChordedCycle_iff _ a b).mpr
    ⟨hn, BicoloredDigraph.ofColorFn_isProperlyBicolored _ col, hne,
      by rwa [Digraph.directedCycle_adj], by rwa [Digraph.directedCycle_adj],
      BicoloredDigraph.ofColorFn_toDigraph _ col⟩

private lemma baseColor_ofColorFn {n : ℕ} [NeZero n] (a b : Fin n)
    (col : Fin n → Fin n → ArcColor) (i : Fin n) :
    (BicoloredDigraph.ofColorFn (Digraph.directedCycle n ⊔ Digraph.ofArcSet {(a, b)})
      col).baseColor i = col i (i + 1) := by
  let G := BicoloredDigraph.ofColorFn (Digraph.directedCycle n ⊔ Digraph.ofArcSet {(a, b)}) col
  cases hc : col i (i + 1)
  · rw [BicoloredDigraph.baseColor_eq_one_iff, BicoloredDigraph.ofColorFn_arc1_adj]
    exact ⟨.inl (directedCycle_adj_add_one i), hc⟩
  · cases hbc : G.baseColor i
    · have h1 := ((BicoloredDigraph.ofColorFn_arc1_adj _ _ _ _).mp
        ((BicoloredDigraph.baseColor_eq_one_iff G i).mp hbc)).2
      rw [hc] at h1; cases h1
    · rfl

private lemma chordColor_ofColorFn {n : ℕ} (a b : Fin n) (col : Fin n → Fin n → ArcColor) :
    (BicoloredDigraph.ofColorFn (Digraph.directedCycle n ⊔ Digraph.ofArcSet {(a, b)})
      col).chordColor a b = col a b := by
  let G := BicoloredDigraph.ofColorFn (Digraph.directedCycle n ⊔ Digraph.ofArcSet {(a, b)}) col
  cases hc : col a b
  · rw [BicoloredDigraph.chordColor_eq_one_iff, BicoloredDigraph.ofColorFn_arc1_adj]
    exact ⟨.inr (by simp [Digraph.ofArcSet_adj]), hc⟩
  · cases hcc : G.chordColor a b
    · have h1 := ((BicoloredDigraph.ofColorFn_arc1_adj _ _ _ _).mp
        ((BicoloredDigraph.chordColor_eq_one_iff G a b).mp hcc)).2
      rw [hc] at h1; cases h1
    · rfl

/-- Verification of Panel 1 of Figure `\ref{casos1,2,3}` on `fig6Panel1Digraph`. -/
theorem fig6Panel1Digraph_witness :
    IsChordedCycle fig6Panel1Digraph 1 4 ∧
      ChordedCycleCond1 fig6Panel1Digraph 1 4 ∧ fig6Panel1Digraph.HasBikernel := by
  have hG : IsChordedCycle fig6Panel1Digraph 1 4 :=
    isChordedCycle_ofColorFn (by decide) (by decide) (by decide) (by decide) _
  have hbase : ∀ i : Fin 6, fig6Panel1Digraph.baseColor i =
      if i.val % 2 = 0 then .one else .two := fun i ↦ by
    rw [fig6Panel1Digraph, baseColor_ofColorFn]; fin_cases i <;> decide
  have hch : fig6Panel1Digraph.chordColor 1 4 = .two := by
    rw [fig6Panel1Digraph, chordColor_ofColorFn]; decide
  have hcond : ChordedCycleCond1 fig6Panel1Digraph 1 4 := by
    rw [chordedCycleCond1_iff]
    refine ⟨fun i ↦ ?_, ⟨3, rfl⟩, .inr (by simp [hbase]), fun _ ↦ hch, fun h ↦ by simp [hbase] at h⟩
    fin_cases i <;> simp [hbase]
  exact ⟨hG, hcond, (hasBikernel_iff_chordedCycleCond hG).mpr (.inl hcond)⟩

/-- Verification of Panel 2 of Figure `\ref{casos1,2,3}` on `fig6Panel2Digraph`. -/
theorem fig6Panel2Digraph_witness :
    IsChordedCycle fig6Panel2Digraph 4 1 ∧
      ChordedCycleCond1 fig6Panel2Digraph 4 1 ∧ fig6Panel2Digraph.HasBikernel := by
  have hG : IsChordedCycle fig6Panel2Digraph 4 1 :=
    isChordedCycle_ofColorFn (by decide) (by decide) (by decide) (by decide) _
  have hbase : ∀ i : Fin 6, fig6Panel2Digraph.baseColor i =
      if i.val % 2 = 0 then .one else .two := fun i ↦ by
    rw [fig6Panel2Digraph, baseColor_ofColorFn]; fin_cases i <;> decide
  have hch : fig6Panel2Digraph.chordColor 4 1 = .one := by
    rw [fig6Panel2Digraph, chordColor_ofColorFn]; decide
  have hcond : ChordedCycleCond1 fig6Panel2Digraph 4 1 := by
    rw [chordedCycleCond1_iff]
    refine ⟨fun i ↦ ?_, ⟨3, rfl⟩, .inl (by simp [hbase]), fun h ↦ by simp [hbase] at h, fun _ ↦ hch⟩
    fin_cases i <;> simp [hbase]
  exact ⟨hG, hcond, (hasBikernel_iff_chordedCycleCond hG).mpr (.inl hcond)⟩

/-- Verification of Panel 3 of Figure `\ref{casos1,2,3}` on `fig6Panel3Digraph c` for both
possible chord colors `c : ArcColor`. -/
theorem fig6Panel3Digraph_witness (c : ArcColor) :
    IsChordedCycle (fig6Panel3Digraph c) 0 2 ∧
      ChordedCycleCond1 (fig6Panel3Digraph c) 0 2 ∧ (fig6Panel3Digraph c).HasBikernel := by
  have hG : IsChordedCycle (fig6Panel3Digraph c) 0 2 :=
    isChordedCycle_ofColorFn (by decide) (by decide) (by decide) (by decide) _
  have hbase : ∀ i : Fin 6, (fig6Panel3Digraph c).baseColor i =
      if i.val % 2 = 0 then .one else .two := fun i ↦ by
    rw [fig6Panel3Digraph, baseColor_ofColorFn]; cases c <;> fin_cases i <;> decide
  have hcond : ChordedCycleCond1 (fig6Panel3Digraph c) 0 2 := by
    rw [chordedCycleCond1_iff]
    refine ⟨fun i ↦ ?_, ⟨3, rfl⟩, .inl (by simp [hbase]),
      fun h ↦ by simp [hbase] at h, fun h ↦ by simp [hbase] at h⟩
    fin_cases i <;> simp [hbase]
  exact ⟨hG, hcond, (hasBikernel_iff_chordedCycleCond hG).mpr (.inl hcond)⟩

/-- Verification of Condition 2 (`c = .one`) on `fig5Cond2OneDigraph`. -/
theorem fig5Cond2OneDigraph_witness :
    IsChordedCycle fig5Cond2OneDigraph 3 1 ∧
      ChordedCycleCond2 fig5Cond2OneDigraph 3 1 ∧ fig5Cond2OneDigraph.HasBikernel := by
  have hG : IsChordedCycle fig5Cond2OneDigraph 3 1 :=
    isChordedCycle_ofColorFn (by decide) (by decide) (by decide) (by decide) _
  have hbase : ∀ i : Fin 5, fig5Cond2OneDigraph.baseColor i =
      if i = 1 ∨ i = 0 ∨ i = 3 then .one else .two := fun i ↦ by
    rw [fig5Cond2OneDigraph, baseColor_ofColorFn]; fin_cases i <;> decide
  have hch : fig5Cond2OneDigraph.chordColor 3 1 = .two := by
    rw [fig5Cond2OneDigraph, chordColor_ofColorFn]; decide
  have hcond : ChordedCycleCond2 fig5Cond2OneDigraph 3 1 := by
    rw [chordedCycleCond2_iff]
    refine ⟨1, .one, fun z hz ↦ ?_, by simp [hbase], by simp [hbase],
      fun _ ↦ ⟨rfl, hch⟩, fun h ↦ ArcColor.noConfusion h⟩
    rw [hbase, hbase] at hz; revert z hz; decide
  exact ⟨hG, hcond, (hasBikernel_iff_chordedCycleCond hG).mpr (.inr hcond)⟩

/-- Verification of Condition 2 (`c = .two`) on `fig5Cond2TwoDigraph`. -/
theorem fig5Cond2TwoDigraph_witness :
    IsChordedCycle fig5Cond2TwoDigraph 1 4 ∧
      ChordedCycleCond2 fig5Cond2TwoDigraph 1 4 ∧ fig5Cond2TwoDigraph.HasBikernel := by
  have hG : IsChordedCycle fig5Cond2TwoDigraph 1 4 :=
    isChordedCycle_ofColorFn (by decide) (by decide) (by decide) (by decide) _
  have hbase : ∀ i : Fin 5, fig5Cond2TwoDigraph.baseColor i =
      if i = 0 ∨ i = 1 ∨ i = 3 then .two else .one := fun i ↦ by
    rw [fig5Cond2TwoDigraph, baseColor_ofColorFn]; fin_cases i <;> decide
  have hch : fig5Cond2TwoDigraph.chordColor 1 4 = .one := by
    rw [fig5Cond2TwoDigraph, chordColor_ofColorFn]; decide
  have hcond : ChordedCycleCond2 fig5Cond2TwoDigraph 1 4 := by
    rw [chordedCycleCond2_iff]
    refine ⟨1, .two, fun z hz ↦ ?_, by simp [hbase], by simp [hbase],
      fun h ↦ ArcColor.noConfusion h, fun _ ↦ ⟨rfl, hch⟩⟩
    rw [hbase, hbase] at hz; revert z hz; decide
  exact ⟨hG, hcond, (hasBikernel_iff_chordedCycleCond hG).mpr (.inr hcond)⟩

/-- Negative witness on `Fin 6`: joining two even-parity vertices `1` and `3` with a chord
precludes any bikernel. -/
theorem fig6InvalidChordDigraph_not_hasBikernel :
    IsChordedCycle fig6InvalidChordDigraph 1 3 ∧ ¬ fig6InvalidChordDigraph.HasBikernel := by
  have hG : IsChordedCycle fig6InvalidChordDigraph 1 3 :=
    isChordedCycle_ofColorFn (by decide) (by decide) (by decide) (by decide) _
  have hbase : ∀ i : Fin 6, fig6InvalidChordDigraph.baseColor i =
      if i.val % 2 = 0 then .one else .two := fun i ↦ by
    rw [fig6InvalidChordDigraph, baseColor_ofColorFn]; fin_cases i <;> decide
  refine ⟨hG, fun hbik ↦ ?_⟩
  rcases (hasBikernel_iff_chordedCycleCond hG).mp hbik with h1 | h2
  · rw [chordedCycleCond1_iff] at h1; have hbad := h1.2.2.1; simp [hbase] at hbad
  · obtain ⟨m, hm⟩ := odd_of_chordedCycleCond2 hG.four_le h2; omega

end Papers.arxiv_2503_11923
