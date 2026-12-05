module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Araujo, Rafael Filipe, Rafael
   Miyazaki, "A note on the maximum ratio between chromatic number and clique number",
   arXiv:2512.16062, https://arxiv.org/abs/2512.16062. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.DiagonalConjecture
public import PaperLib.Combinatorics.Ramsey.OffDiagonalUpper
public import PaperLib.Combinatorics.Enumerative.BinomialAsymptotics
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs

/-!
# Core Definitions and Asymptotic Invariants for `arXiv:2512.16062`

This module defines the fundamental quantities studied in Igor Araujo, Rafael Filipe, and Rafael
Miyazaki, *On the maximum ratio between chromatic number and clique number* (`arXiv:2512.16062`):

- `Papers.arxiv_2512_16062.maxChiOmegaRatio`: the extremal ratio $f(n) := \max \{ \chi(G) /
  \omega(G) \}$ over all simple graphs $G$ on `Fin n`, on canonical Mathlib `SimpleGraph`,
  `SimpleGraph.chromaticNumber`, and `SimpleGraph.cliqueNum`.
- `Papers.arxiv_2512_16062.normalizedMaxRatio`: the normalized ratio
  $g(n) := \frac{(\log_2 n)^2}{n} f(n)$.
- `Papers.arxiv_2512_16062.diagRamseyLimInf` ($L$) and
  `Papers.arxiv_2512_16062.diagRamseyLimSup` ($D$): the `liminf` and `limsup` of
  $\frac{\log_2 R(k, k)}{k}$ as $k \to \infty$.
- `Papers.arxiv_2512_16062.offDiagRamseyMaxRatio` and
  `Papers.arxiv_2512_16062.offDiagRamseyLimSup` ($M$): the inner maximum
  $\max_{1 \le s \le t} \frac{\log_2 R(s, t)}{\sqrt{s t}}$ and its `limsup` as $t \to \infty$.

It also supplies complete unfolding, attainment, boundedness, isomorphism-invariance, and
unconditional upper/lower-bound APIs (including the uniform upper bound on
`offDiagRamseyMaxRatio` via binary entropy and the inequality $D \le M$), proved under standard Lean
axioms.

## Main declarations

- `chromaticNumber_toNat_eq`, `one_le_cliqueNum`, `one_le_chromaticNumber_toNat`,
  `chi_div_omega_congr`, `chromaticNumber_toNat_le_card`, `cliqueNum_le_card`.
- `maxChiOmegaRatio`, `maxChiOmegaRatio_def`, `chi_div_omega_le_maxChiOmegaRatio`,
  `chi_div_omega_le_maxChiOmegaRatio_of_card`, `exists_simpleGraph_maxChiOmegaRatio`,
  `maxChiOmegaRatio_le_iff`, `maxChiOmegaRatio_zero`, `maxChiOmegaRatio_nonneg`,
  `one_le_maxChiOmegaRatio`, `maxChiOmegaRatio_one`, `maxChiOmegaRatio_le_self`.
- `normalizedMaxRatio`, `normalizedMaxRatio_def`, `normalizedMaxRatio_zero`,
  `normalizedMaxRatio_one`, `normalizedMaxRatio_nonneg`.
- `diagRamseyLimInf`, `diagRamseyLimInf_def`, `diagRamseyLimSup`, `diagRamseyLimSup_def`.
- `offDiagRamseyMaxRatio`, `offDiagRamseyMaxRatio_def`, `offDiagRamseyMaxRatio_zero`,
  `offDiagRamseyMaxRatio_nonneg`, `div_sqrt_le_offDiagRamseyMaxRatio`,
  `exists_le_offDiagRamseyMaxRatio`, `diag_le_offDiagRamseyMaxRatio`,
  `offDiagRamseyLimSup`, `offDiagRamseyLimSup_def`.
- `half_le_diagRamseyLimInf`, `diagRamseyLimInf_le_diagRamseyLimSup`, `diagRamseyLimSup_le_two`,
  `diagRamseyLimSup_le_offDiagRamseyLimSup`, `half_le_offDiagRamseyLimSup`,
  `offDiagRamseyMaxRatio_le_five`, `offDiagRamseyLimSup_le_five`,
  `isBoundedUnder_le_offDiagRamseyMaxRatio`, `isCoboundedUnder_le_offDiagRamseyMaxRatio`,
  `isCoboundedUnder_ge_offDiagRamseyMaxRatio`.
- `Papers.arxiv_2512_16062.WeakMultRamseyDiagonalConjecture` (Conjecture 1.1),
  `Papers.arxiv_2512_16062.RamseyDiagonalConjecture` (Conjecture A.1),
  `Papers.arxiv_2512_16062.MultRamseyDiagonalConjecture` (Conjecture A.2), and
  `Papers.arxiv_2512_16062.GnnwOffDiagonalBoundHypothesis` (Eq. `(9)`, GNNW `arXiv:2407.19026`):
  1-to-1 namespace recalls of the canonical `SimpleGraph` predicates in `PaperLib`.
- `three_div_two_le_maxChiOmegaRatio_five`: concrete nontrivial witness on `SimpleGraph (Fin 5)`.

## Source correspondence

Corresponds to `maxratio.tex`:
- Section 1: definition of $f(n)$ (lines 129–133) and Conjecture 1.1
  (`\label{conj:weak.mult.RDC}`, lines 141–146).
- Section 2: definitions of $g(n)$, $L$, $M$, $D$, and inequality
  `\eqref{ineq:limsups}` ($D \le M$, lines 183–187, 208–211, 217).
- Section 3: GNNW off-diagonal bound `\eqref{eq:CGMS}` (lines 313–316).
- Appendix A: Conjecture A.1 (`\label{conj:RDC}`, lines 361–366)
  and Conjecture A.2 (`\label{conj:mult.RDC}`, lines 372–377).

## Formalization Notes

None.
-/

public section

open Filter SimpleGraph

namespace Papers.arxiv_2512_16062

/-! ### 0. 1-to-1 Namespace Recalls of Conjectures and External Preprint Hypotheses -/

/-- **Conjecture 1.1:** for all `s, t, k : ℕ` with `s * t ≤ k ^ 2`,
`R(s, t) ≤ R(k, k)`. Definitional recall of `SimpleGraph.WeakMultRamseyDiagonalConjecture`. -/
abbrev WeakMultRamseyDiagonalConjecture : Prop := SimpleGraph.WeakMultRamseyDiagonalConjecture

/-- **Conjecture A.1 (`\label{conj:RDC}`, Ramsey Diagonal Conjecture):** for all
`s₁ ≤ s₂ ≤ t₂ ≤ t₁` with `s₁ + t₁ ≤ s₂ + t₂`, `R(s₁, t₁) ≤ R(s₂, t₂)`. Definitional recall of
`SimpleGraph.RamseyDiagonalConjecture`. -/
abbrev RamseyDiagonalConjecture : Prop := SimpleGraph.RamseyDiagonalConjecture

/-- **Conjecture A.2 (`\label{conj:mult.RDC}`, Multiplicative Ramsey Diagonal Conjecture):** for all
`s₁ ≤ s₂ ≤ t₂ ≤ t₁` with `s₁ * t₁ ≤ s₂ * t₂`, `R(s₁, t₁) ≤ R(s₂, t₂)`. Definitional recall of
`SimpleGraph.MultRamseyDiagonalConjecture`. -/
abbrev MultRamseyDiagonalConjecture : Prop := SimpleGraph.MultRamseyDiagonalConjecture

/-- **Equation `(9)` (`\label{eq:CGMS}`, Gupta–Ndiaye–Norin–Wei `arXiv:2407.19026`):**
`R(s, t) ≤ exp(-(0.14 / e) * s + o(t)) * (s + t).choose s` for `1 ≤ s ≤ t`. Definitional recall of
`SimpleGraph.GnnwOffDiagonalBoundHypothesis`. -/
abbrev GnnwOffDiagonalBoundHypothesis : Prop := SimpleGraph.GnnwOffDiagonalBoundHypothesis

/-! ### 1. Graph Coloring / Clique Ratio and Extremal Function `f(n)` -/

section GraphInvariants

/-- For any finite graph `G : SimpleGraph V`, its chromatic number is finite and its `toNat` cast
equals `G.chromaticNumber` in `ℕ∞`. -/
theorem chromaticNumber_toNat_eq {V : Type*} [Finite V] (G : SimpleGraph V) :
    (G.chromaticNumber.toNat : ℕ∞) = G.chromaticNumber := by
  let _ : Fintype V := Fintype.ofFinite V
  exact ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top _) G.chromaticNumber_le_card)

/-- For any finite nonempty graph `G : SimpleGraph V`, `1 ≤ G.cliqueNum`. -/
theorem one_le_cliqueNum {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.cliqueNum := by
  have hv : G.IsNClique 1 {Classical.arbitrary V} := SimpleGraph.isNClique_singleton.mpr rfl
  simpa [Finset.card_singleton] using hv.isClique.card_le_cliqueNum

/-- For any finite nonempty graph `G : SimpleGraph V`, `1 ≤ G.chromaticNumber.toNat`. -/
theorem one_le_chromaticNumber_toNat {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.chromaticNumber.toNat := by
  have h1 : 1 ≤ G.cliqueNum := one_le_cliqueNum G
  have hle : (G.cliqueNum : ℕ∞) ≤ G.chromaticNumber := G.cliqueNum_le_chromaticNumber
  rw [← chromaticNumber_toNat_eq G] at hle
  exact h1.trans (Nat.cast_le.mp hle)

/-- Graph-isomorphism invariance of the chromatic-to-clique ratio. -/
theorem chi_div_omega_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    (G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ) =
      (H.chromaticNumber.toNat : ℝ) / (H.cliqueNum : ℝ) := by
  have hchi : G.chromaticNumber = H.chromaticNumber :=
    le_antisymm (SimpleGraph.chromaticNumber_mono_of_hom e.toHom)
      (SimpleGraph.chromaticNumber_mono_of_hom e.symm.toHom)
  rw [hchi, SimpleGraph.cliqueNum_congr e]

/-- For any finite graph `G : SimpleGraph V`, `G.chromaticNumber.toNat ≤ Nat.card V`. -/
theorem chromaticNumber_toNat_le_card {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.chromaticNumber.toNat ≤ Nat.card V := by
  let _ : Fintype V := Fintype.ofFinite V
  have hle : G.chromaticNumber ≤ (Fintype.card V : ℕ∞) := G.chromaticNumber_le_card
  rw [← chromaticNumber_toNat_eq G, Nat.cast_le] at hle
  simpa [Nat.card_eq_fintype_card] using hle

/-- For any finite graph `G : SimpleGraph V`, `G.cliqueNum ≤ Nat.card V`. -/
theorem cliqueNum_le_card {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.cliqueNum ≤ Nat.card V :=
  G.cliqueNum_le_natCard

/-- The maximum chromatic-to-clique ratio over all simple graphs on `n` vertices:
`f(n) := max { χ(G) / ω(G) : G is a graph on n vertices }`. -/
noncomputable def maxChiOmegaRatio (n : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ G : SimpleGraph (Fin n),
    r = (G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ) }

/-- Definitional equality unfolding `maxChiOmegaRatio`. -/
lemma maxChiOmegaRatio_def (n : ℕ) :
    maxChiOmegaRatio n =
      sSup { r : ℝ | ∃ G : SimpleGraph (Fin n),
        r = (G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ) } := by
  rfl

private def maxChiOmegaSet (n : ℕ) : Set ℝ :=
  { r : ℝ | ∃ G : SimpleGraph (Fin n), r = (G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ) }

private lemma maxChiOmegaSet_nonempty (n : ℕ) : (maxChiOmegaSet n).Nonempty :=
  ⟨_, ⟨⊥, rfl⟩⟩

private lemma maxChiOmegaSet_finite (n : ℕ) : (maxChiOmegaSet n).Finite := by
  refine Set.Finite.subset
    (((Finset.Icc 0 n ×ˢ Finset.Icc 0 n).image
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ) / (p.2 : ℝ))) : Finset ℝ).finite_toSet ?_
  rintro r ⟨G, rfl⟩
  rw [Finset.mem_coe, Finset.mem_image]
  refine ⟨(G.chromaticNumber.toNat, G.cliqueNum), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
  · exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, by
      simpa using chromaticNumber_toNat_le_card G⟩
  · exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, by
      simpa using cliqueNum_le_card G⟩

private lemma maxChiOmegaSet_bddAbove (n : ℕ) : BddAbove (maxChiOmegaSet n) :=
  (maxChiOmegaSet_finite n).bddAbove

/-- Every graph `G : SimpleGraph (Fin n)` has ratio `χ(G) / ω(G) ≤ maxChiOmegaRatio n`. -/
theorem chi_div_omega_le_maxChiOmegaRatio {n : ℕ} (G : SimpleGraph (Fin n)) :
    (G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ) ≤ maxChiOmegaRatio n :=
  le_csSup (maxChiOmegaSet_bddAbove n) ⟨G, rfl⟩

/-- Any finite graph `G : SimpleGraph V` on `n = Nat.card V` vertices satisfies
`χ(G) / ω(G) ≤ maxChiOmegaRatio n`. -/
theorem chi_div_omega_le_maxChiOmegaRatio_of_card {V : Type*} [Finite V] {n : ℕ}
    (hn : Nat.card V = n) (G : SimpleGraph V) :
    (G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ) ≤ maxChiOmegaRatio n := by
  have hcard : Nat.card V = Nat.card (Fin n) := by simp [hn]
  obtain ⟨e⟩ := Finite.card_eq.mp hcard
  let H : SimpleGraph (Fin n) := G.comap e.symm.toEmbedding
  have hIso : G ≃g H :=
    { toEquiv := e
      map_rel_iff' := fun {a b} ↦ by simp [H] }
  rw [chi_div_omega_congr hIso]
  exact chi_div_omega_le_maxChiOmegaRatio H

/-- Attainment of the maximum in `maxChiOmegaRatio n`: for every `n : ℕ`, there exists a graph on
`Fin n` achieving `maxChiOmegaRatio n`. -/
theorem exists_simpleGraph_maxChiOmegaRatio (n : ℕ) :
    ∃ G : SimpleGraph (Fin n),
      maxChiOmegaRatio n = (G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ) := by
  have hmem : maxChiOmegaRatio n ∈ maxChiOmegaSet n :=
    (maxChiOmegaSet_nonempty n).csSup_mem (maxChiOmegaSet_finite n)
  obtain ⟨G, hG⟩ := hmem
  exact ⟨G, hG⟩

/-- Upper-bound characterization of `maxChiOmegaRatio n`. -/
theorem maxChiOmegaRatio_le_iff {n : ℕ} {x : ℝ} :
    maxChiOmegaRatio n ≤ x ↔
      ∀ G : SimpleGraph (Fin n), (G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ) ≤ x :=
  ⟨fun h G ↦ (chi_div_omega_le_maxChiOmegaRatio G).trans h,
    fun h ↦ csSup_le (maxChiOmegaSet_nonempty n) (by rintro r ⟨G, rfl⟩; exact h G)⟩

/-- At `n = 0`, `maxChiOmegaRatio 0 = 0`. -/
@[simp] theorem maxChiOmegaRatio_zero : maxChiOmegaRatio 0 = 0 := by
  apply le_antisymm
  · rw [maxChiOmegaRatio_le_iff]
    intro G
    simp [Subsingleton.elim G ⊥]
  · obtain ⟨G, hG⟩ := exists_simpleGraph_maxChiOmegaRatio 0
    rw [hG]
    positivity

/-- Nonnegativity of `maxChiOmegaRatio n`. -/
theorem maxChiOmegaRatio_nonneg (n : ℕ) : 0 ≤ maxChiOmegaRatio n := by
  obtain ⟨G, hG⟩ := exists_simpleGraph_maxChiOmegaRatio n
  rw [hG]
  positivity

/-- For `1 ≤ n`, `1 ≤ maxChiOmegaRatio n` (witnessed by the edgeless or complete graph). -/
theorem one_le_maxChiOmegaRatio {n : ℕ} (hn : 1 ≤ n) : 1 ≤ maxChiOmegaRatio n := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hbot : ((⊥ : SimpleGraph (Fin n)).chromaticNumber.toNat : ℝ) /
      ((⊥ : SimpleGraph (Fin n)).cliqueNum : ℝ) = 1 := by
    have htoNat : (⊥ : SimpleGraph (Fin n)).chromaticNumber.toNat = 1 := by
      rw [SimpleGraph.chromaticNumber_bot]; rfl
    rw [htoNat, SimpleGraph.cliqueNum_bot]
    norm_num
  rw [← hbot]
  exact chi_div_omega_le_maxChiOmegaRatio ⊥

/-- At `n = 1`, `maxChiOmegaRatio 1 = 1`. -/
@[simp] theorem maxChiOmegaRatio_one : maxChiOmegaRatio 1 = 1 := by
  apply le_antisymm
  · rw [maxChiOmegaRatio_le_iff]
    intro G
    have h1 : G.chromaticNumber.toNat ≤ 1 := by
      simpa using chromaticNumber_toNat_le_card G
    have h2 : 1 ≤ G.cliqueNum := one_le_cliqueNum G
    rw [div_le_one (by exact_mod_cast h2)]
    exact_mod_cast h1.trans h2
  · exact one_le_maxChiOmegaRatio le_rfl

/-- Trivial linear upper bound `maxChiOmegaRatio n ≤ n`. -/
theorem maxChiOmegaRatio_le_self (n : ℕ) : maxChiOmegaRatio n ≤ (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [maxChiOmegaRatio_le_iff]
    intro G
    have h1 : (G.chromaticNumber.toNat : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by simpa using chromaticNumber_toNat_le_card G)
    have h2 : (1 : ℝ) ≤ (G.cliqueNum : ℝ) := by exact_mod_cast one_le_cliqueNum G
    exact (div_le_self (by positivity) h2).trans h1

/-- Concrete nontrivial witness on `Fin 5`: the 5-cycle has `ω(C_5) = 2` and `χ(C_5) = 3`,
showing `3 / 2 ≤ maxChiOmegaRatio 5`. -/
theorem three_div_two_le_maxChiOmegaRatio_five : (3 : ℝ) / 2 ≤ maxChiOmegaRatio 5 := by
  classical
  let C5 : SimpleGraph (Fin 5) :=
    { Adj := fun i j ↦ (i.1 + 1) % 5 = j.1 ∨ (j.1 + 1) % 5 = i.1
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ by omega⟩ }
  have hc3 : ¬ C5.Colorable 2 := by
    rintro ⟨c⟩
    have h01 : (c 0).1 ≠ (c 1).1 := Fin.val_ne_of_ne (c.valid (Or.inl (by decide)))
    have h12 : (c 1).1 ≠ (c 2).1 := Fin.val_ne_of_ne (c.valid (Or.inl (by decide)))
    have h23 : (c 2).1 ≠ (c 3).1 := Fin.val_ne_of_ne (c.valid (Or.inl (by decide)))
    have h34 : (c 3).1 ≠ (c 4).1 := Fin.val_ne_of_ne (c.valid (Or.inl (by decide)))
    have h40 : (c 4).1 ≠ (c 0).1 := Fin.val_ne_of_ne (c.valid (Or.inl (by decide)))
    omega
  have hchi : 3 ≤ C5.chromaticNumber.toNat := by
    have hlt : ¬ C5.chromaticNumber ≤ ((2 : ℕ) : ℕ∞) := by
      rwa [SimpleGraph.chromaticNumber_le_iff_colorable]
    have h3le : (3 : ℕ∞) ≤ C5.chromaticNumber := by
      rcases lt_or_ge (2 : ℕ∞) C5.chromaticNumber with h | h
      · exact Order.succ_le_of_lt h
      · exact (hlt h).elim
    rw [← chromaticNumber_toNat_eq C5] at h3le
    exact Nat.cast_le.mp h3le
  have hclq : C5.cliqueNum ≤ 2 := by
    obtain ⟨s, hs⟩ := C5.exists_isNClique_cliqueNum
    by_contra! hgt
    have h3s : 3 ≤ s.card := by rw [hs.card_eq]; omega
    obtain ⟨t, hts, ht3⟩ := Finset.exists_subset_card_eq h3s
    have ht : C5.IsClique (t : Set (Fin 5)) := hs.isClique.subset (by exact_mod_cast hts)
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht3
    have h1 : C5.Adj a b := ht (by simp) (by simp) hab
    have h2 : C5.Adj a c := ht (by simp) (by simp) hac
    have h3 : C5.Adj b c := ht (by simp) (by simp) hbc
    simp only [C5] at h1 h2 h3
    omega
  have hclq_pos : (0 : ℝ) < (C5.cliqueNum : ℝ) := by exact_mod_cast one_le_cliqueNum C5
  have hratio : (3 : ℝ) / 2 ≤ (C5.chromaticNumber.toNat : ℝ) / (C5.cliqueNum : ℝ) := by
    calc (3 : ℝ) / 2 ≤ (C5.chromaticNumber.toNat : ℝ) / 2 := by
          gcongr
          exact_mod_cast hchi
      _ ≤ (C5.chromaticNumber.toNat : ℝ) / (C5.cliqueNum : ℝ) := by
          gcongr
          exact_mod_cast hclq
  exact hratio.trans (chi_div_omega_le_maxChiOmegaRatio C5)

end GraphInvariants

/-! ### 2. Normalized Ratio `g(n)` and Asymptotic Ramsey Constants `L`, `D`, `M` -/

section AsymptoticDefinitions

/-- Normalized chromatic-to-clique ratio `g(n) := ((log₂ n)^2 / n) * f(n)`. -/
noncomputable def normalizedMaxRatio (n : ℕ) : ℝ :=
  (Real.logb 2 (n : ℝ)) ^ 2 / (n : ℝ) * maxChiOmegaRatio n

/-- Definitional equality unfolding `normalizedMaxRatio`. -/
lemma normalizedMaxRatio_def (n : ℕ) :
    normalizedMaxRatio n = (Real.logb 2 (n : ℝ)) ^ 2 / (n : ℝ) * maxChiOmegaRatio n := by
  rfl

/-- At `n = 0`, `normalizedMaxRatio 0 = 0`. -/
@[simp] theorem normalizedMaxRatio_zero : normalizedMaxRatio 0 = 0 := by
  simp [normalizedMaxRatio_def]

/-- At `n = 1`, `normalizedMaxRatio 1 = 0`. -/
@[simp] theorem normalizedMaxRatio_one : normalizedMaxRatio 1 = 0 := by
  simp [normalizedMaxRatio_def]

/-- Nonnegativity of `normalizedMaxRatio n`. -/
theorem normalizedMaxRatio_nonneg (n : ℕ) : 0 ≤ normalizedMaxRatio n := by
  rw [normalizedMaxRatio_def]
  exact mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg n)) (maxChiOmegaRatio_nonneg n)

/-- Lower asymptotic diagonal Ramsey growth rate `L := liminf_{k → ∞} log₂ R(k, k) / k`. -/
noncomputable def diagRamseyLimInf : ℝ :=
  Filter.liminf (fun k : ℕ ↦ Real.logb 2 (cliqueRamsey k k : ℝ) / (k : ℝ)) atTop

/-- Definitional equality unfolding `diagRamseyLimInf`. -/
lemma diagRamseyLimInf_def :
    diagRamseyLimInf =
      Filter.liminf (fun k : ℕ ↦ Real.logb 2 (cliqueRamsey k k : ℝ) / (k : ℝ)) atTop := by
  rfl

/-- Upper asymptotic diagonal Ramsey growth rate `D := limsup_{k → ∞} log₂ R(k, k) / k`. -/
noncomputable def diagRamseyLimSup : ℝ :=
  Filter.limsup (fun k : ℕ ↦ Real.logb 2 (cliqueRamsey k k : ℝ) / (k : ℝ)) atTop

/-- Definitional equality unfolding `diagRamseyLimSup`. -/
lemma diagRamseyLimSup_def :
    diagRamseyLimSup =
      Filter.limsup (fun k : ℕ ↦ Real.logb 2 (cliqueRamsey k k : ℝ) / (k : ℝ)) atTop := by
  rfl

/-- Off-diagonal inner maximum `max_{1 ≤ s ≤ t} log₂ R(s, t) / √(s t)` (returning `0` at `t = 0`).
-/
noncomputable def offDiagRamseyMaxRatio (t : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ s ∈ Finset.Icc 1 t,
    r = Real.logb 2 (cliqueRamsey s t : ℝ) / Real.sqrt ((s : ℝ) * (t : ℝ)) }

/-- Definitional equality unfolding `offDiagRamseyMaxRatio`. -/
lemma offDiagRamseyMaxRatio_def (t : ℕ) :
    offDiagRamseyMaxRatio t =
      sSup { r : ℝ | ∃ s ∈ Finset.Icc 1 t,
        r = Real.logb 2 (cliqueRamsey s t : ℝ) / Real.sqrt ((s : ℝ) * (t : ℝ)) } := by
  rfl

private def offDiagRamseySet (t : ℕ) : Set ℝ :=
  { r : ℝ | ∃ s ∈ Finset.Icc 1 t,
    r = Real.logb 2 (cliqueRamsey s t : ℝ) / Real.sqrt ((s : ℝ) * (t : ℝ)) }

private lemma offDiagRamseySet_finite (t : ℕ) : (offDiagRamseySet t).Finite :=
  ((Finset.Icc 1 t).finite_toSet.image
    (fun s : ℕ ↦ Real.logb 2 (cliqueRamsey s t : ℝ) / Real.sqrt ((s : ℝ) * (t : ℝ)))).subset
    (by rintro r ⟨s, hs, rfl⟩; exact ⟨s, hs, rfl⟩)

private lemma offDiagRamseySet_bddAbove (t : ℕ) : BddAbove (offDiagRamseySet t) :=
  (offDiagRamseySet_finite t).bddAbove

private lemma offDiagRamseySet_nonempty {t : ℕ} (ht : 1 ≤ t) : (offDiagRamseySet t).Nonempty :=
  ⟨_, ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, ht⟩, rfl⟩⟩

/-- At `t = 0`, `offDiagRamseyMaxRatio 0 = 0`. -/
@[simp] theorem offDiagRamseyMaxRatio_zero : offDiagRamseyMaxRatio 0 = 0 := by
  rw [offDiagRamseyMaxRatio_def]
  have hEmpty : { r : ℝ | ∃ s ∈ Finset.Icc 1 0,
      r = Real.logb 2 (cliqueRamsey s 0 : ℝ) / Real.sqrt ((s : ℝ) * (0 : ℕ)) } = ∅ := by
    ext r
    simp
  rw [hEmpty, Real.sSup_empty]

/-- Nonnegativity of `offDiagRamseyMaxRatio t` for all `t : ℕ`. -/
theorem offDiagRamseyMaxRatio_nonneg (t : ℕ) : 0 ≤ offDiagRamseyMaxRatio t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · have h1 : (1 : ℝ) ≤ (cliqueRamsey 1 t : ℝ) := by
      rw [cliqueRamsey_one_left ht]; norm_num
    have h0 : (0 : ℝ) ≤ Real.logb 2 (cliqueRamsey 1 t : ℝ) / Real.sqrt ((1 : ℝ) * (t : ℝ)) :=
      div_nonneg (Real.logb_nonneg (by norm_num) h1) (Real.sqrt_nonneg _)
    exact h0.trans (le_csSup (offDiagRamseySet_bddAbove t)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, ht⟩, by simp⟩)

/-- Every `1 ≤ s ≤ t` satisfies `log₂ R(s, t) / √(s t) ≤ offDiagRamseyMaxRatio t`. -/
theorem div_sqrt_le_offDiagRamseyMaxRatio {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) :
    Real.logb 2 (cliqueRamsey s t : ℝ) / Real.sqrt ((s : ℝ) * (t : ℝ)) ≤
      offDiagRamseyMaxRatio t :=
  le_csSup (offDiagRamseySet_bddAbove t) ⟨s, Finset.mem_Icc.mpr ⟨hs, hst⟩, rfl⟩

/-- Attainment of `offDiagRamseyMaxRatio t` for `1 ≤ t`. -/
theorem exists_le_offDiagRamseyMaxRatio {t : ℕ} (ht : 1 ≤ t) :
    ∃ s : ℕ, 1 ≤ s ∧ s ≤ t ∧
      offDiagRamseyMaxRatio t =
        Real.logb 2 (cliqueRamsey s t : ℝ) / Real.sqrt ((s : ℝ) * (t : ℝ)) := by
  have hmem := (offDiagRamseySet_nonempty ht).csSup_mem (offDiagRamseySet_finite t)
  obtain ⟨s, hs, hrs⟩ := hmem
  exact ⟨s, (Finset.mem_Icc.mp hs).1, (Finset.mem_Icc.mp hs).2, hrs⟩

/-- Diagonal specialization `log₂ R(k, k) / k ≤ offDiagRamseyMaxRatio k` for `1 ≤ k`. -/
theorem diag_le_offDiagRamseyMaxRatio {k : ℕ} (hk : 1 ≤ k) :
    Real.logb 2 (cliqueRamsey k k : ℝ) / (k : ℝ) ≤ offDiagRamseyMaxRatio k := by
  have hsqrt : Real.sqrt ((k : ℝ) * (k : ℝ)) = (k : ℝ) :=
    Real.sqrt_mul_self (Nat.cast_nonneg k)
  simpa [hsqrt] using div_sqrt_le_offDiagRamseyMaxRatio hk le_rfl

/-- Asymptotic off-diagonal Ramsey growth rate
`M := limsup_{t → ∞} max_{1 ≤ s ≤ t} log₂ R(s, t) / √(s t)`. -/
noncomputable def offDiagRamseyLimSup : ℝ :=
  Filter.limsup offDiagRamseyMaxRatio atTop

/-- Definitional equality unfolding `offDiagRamseyLimSup`. -/
lemma offDiagRamseyLimSup_def :
    offDiagRamseyLimSup = Filter.limsup offDiagRamseyMaxRatio atTop := by
  rfl

/-! ### 3. Unconditional Bounds on `L`, `D`, and `M` -/

private lemma binEntropy_le_two_sqrt_two_mul_sqrt {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.binEntropy p ≤ 2 * Real.sqrt 2 * Real.sqrt (p * (1 - p)) := by
  have h1 : -(p * Real.log p) ≤ 2 * Real.sqrt p * (1 - p) := by
    rcases eq_or_lt_of_le hp0 with rfl | hp_pos
    · simp
    · set u : ℝ := (Real.sqrt p)⁻¹
      have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
      have hu_pos : 0 < u := inv_pos.mpr hsp
      have hu_sq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0
      have hlogp : -(Real.log p) = 2 * Real.log u := by
        have hp_eq : p = (u⁻¹) ^ 2 := by
          simp only [u, inv_inv, sq]
          exact hu_sq.symm
        rw [hp_eq, Real.log_pow, Real.log_inv]
        push_cast
        ring
      have hlog_le : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
      have hp_u : p * u = Real.sqrt p := by
        rw [← hu_sq]
        simp [u, hsp.ne']
      have hsp_ge : p ≤ Real.sqrt p := by
        nlinarith [Real.mul_self_sqrt hp0]
      calc -(p * Real.log p) = p * (2 * Real.log u) := by rw [← hlogp]; ring
        _ ≤ p * (2 * (u - 1)) := by gcongr
        _ = 2 * Real.sqrt p * (1 - Real.sqrt p) := by linarith
        _ ≤ 2 * Real.sqrt p * (1 - p) := by gcongr
  have h2 : -((1 - p) * Real.log (1 - p)) ≤ 2 * Real.sqrt (1 - p) * p := by
    rcases eq_or_lt_of_le (sub_nonneg.mpr hp1) with hq0 | hq_pos
    · have hp_one : p = 1 := by linarith
      subst hp_one
      simp
    · set q := 1 - p
      set v : ℝ := (Real.sqrt q)⁻¹
      have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
      have hv_pos : 0 < v := inv_pos.mpr hsq
      have hsq_sq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq_pos.le
      have hlogq : -(Real.log q) = 2 * Real.log v := by
        have hq_eq : q = (v⁻¹) ^ 2 := by
          simp only [v, inv_inv, sq]
          exact hsq_sq.symm
        rw [hq_eq, Real.log_pow, Real.log_inv]
        push_cast
        ring
      have hlog_le : Real.log v ≤ v - 1 := Real.log_le_sub_one_of_pos hv_pos
      have hq_v : q * v = Real.sqrt q := by
        rw [← hsq_sq]
        simp [v, hsq.ne']
      have hsq_ge : q ≤ Real.sqrt q := by nlinarith [Real.mul_self_sqrt hq_pos.le]
      calc -(q * Real.log q) = q * (2 * Real.log v) := by rw [← hlogq]; ring
        _ ≤ q * (2 * (v - 1)) := by gcongr
        _ = 2 * Real.sqrt q * (1 - Real.sqrt q) := by linarith
        _ ≤ 2 * Real.sqrt q * (1 - q) := by gcongr
        _ = 2 * Real.sqrt (1 - p) * p := by simp [q]
  have hsum_sq : (Real.sqrt (1 - p) + Real.sqrt p) ^ 2 ≤ 2 := by
    have hsp : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0
    have hsq : Real.sqrt (1 - p) * Real.sqrt (1 - p) = 1 - p :=
      Real.mul_self_sqrt (sub_nonneg.mpr hp1)
    nlinarith [sq_nonneg (Real.sqrt (1 - p) - Real.sqrt p)]
  have hsum_le : Real.sqrt (1 - p) + Real.sqrt p ≤ Real.sqrt 2 :=
    Real.le_sqrt_of_sq_le hsum_sq
  have hmul_sqrt : Real.sqrt p * Real.sqrt (1 - p) = Real.sqrt (p * (1 - p)) :=
    (Real.sqrt_mul hp0 (1 - p)).symm
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog, neg_mul]
  calc -(p * Real.log p) + -((1 - p) * Real.log (1 - p))
      ≤ 2 * Real.sqrt p * (1 - p) + 2 * Real.sqrt (1 - p) * p := add_le_add h1 h2
    _ = 2 * (Real.sqrt p * Real.sqrt (1 - p)) * (Real.sqrt (1 - p) + Real.sqrt p) := by
        have hp_sq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0
        have hq_sq : Real.sqrt (1 - p) * Real.sqrt (1 - p) = 1 - p :=
          Real.mul_self_sqrt (sub_nonneg.mpr hp1)
        have hcalc :
            2 * (Real.sqrt p * Real.sqrt (1 - p)) * (Real.sqrt (1 - p) + Real.sqrt p) =
              2 * Real.sqrt p * (Real.sqrt (1 - p) * Real.sqrt (1 - p)) +
                2 * Real.sqrt (1 - p) * (Real.sqrt p * Real.sqrt p) := by ring
        rw [hcalc, hq_sq, hp_sq]
    _ ≤ 2 * Real.sqrt (p * (1 - p)) * Real.sqrt 2 := by
        rw [hmul_sqrt]
        exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 2 * Real.sqrt 2 * Real.sqrt (p * (1 - p)) := by ring

/-- Uniform unconditional upper bound `offDiagRamseyMaxRatio t ≤ 5` for all `t : ℕ`. -/
theorem offDiagRamseyMaxRatio_le_five (t : ℕ) : offDiagRamseyMaxRatio t ≤ 5 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · refine csSup_le (offDiagRamseySet_nonempty ht) ?_
    rintro r ⟨s, hs, rfl⟩
    obtain ⟨hs1, hst⟩ := Finset.mem_Icc.mp hs
    have hR : cliqueRamsey s t ≤ (s + t).choose s := cliqueRamsey_le_choose_sum_top hs1 ht
    have hR_pos : (0 : ℝ) < (cliqueRamsey s t : ℝ) := by
      have h1 : 1 ≤ cliqueRamsey s t := by
        calc 1 = cliqueRamsey 1 1 := (cliqueRamsey_one_left le_rfl).symm
          _ ≤ cliqueRamsey s t := cliqueRamsey_mono hs1 ht
      exact_mod_cast h1
    have hlogR : Real.logb 2 (cliqueRamsey s t : ℝ) ≤
        ((s + t : ℕ) : ℝ) * (Real.binEntropy ((s : ℝ) / ((s + t : ℕ) : ℝ)) / Real.log 2) :=
      (Real.logb_le_logb_of_le (by norm_num) hR_pos (by exact_mod_cast hR)).trans
        (Real.logb_two_choose_le_mul_binEntropy (by omega) (by omega))
    set p : ℝ := (s : ℝ) / ((s + t : ℕ) : ℝ)
    have hst_pos : (0 : ℝ) < ((s + t : ℕ) : ℝ) := by positivity
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.le_add_right s t) hst_pos.le
    have h1sub : 1 - p = (t : ℝ) / ((s + t : ℕ) : ℝ) := by
      simp only [p, Nat.cast_add]
      field_simp [hst_pos.ne']
      ring
    have hsqrt_prod :
        ((s + t : ℕ) : ℝ) * Real.sqrt (p * (1 - p)) = Real.sqrt ((s : ℝ) * (t : ℝ)) := by
      rw [h1sub]
      have hmul : p * ((t : ℝ) / ((s + t : ℕ) : ℝ)) =
          ((s : ℝ) * (t : ℝ)) / ((s + t : ℕ) : ℝ) ^ 2 := by
        simp only [p]; ring
      rw [hmul, Real.sqrt_div (by positivity), Real.sqrt_sq hst_pos.le]
      field_simp [hst_pos.ne']
    have hsqrt_st_pos : 0 < Real.sqrt ((s : ℝ) * (t : ℝ)) :=
      Real.sqrt_pos.mpr (by positivity)
    have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hsqrt2 : Real.sqrt 2 < 1.5 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hbound_log : Real.logb 2 (cliqueRamsey s t : ℝ) ≤
        (2 * Real.sqrt 2 / Real.log 2) * Real.sqrt ((s : ℝ) * (t : ℝ)) := by
      calc Real.logb 2 (cliqueRamsey s t : ℝ)
          ≤ ((s + t : ℕ) : ℝ) * (Real.binEntropy p / Real.log 2) := hlogR
        _ ≤ ((s + t : ℕ) : ℝ) * ((2 * Real.sqrt 2 * Real.sqrt (p * (1 - p))) / Real.log 2) := by
            have hbe := binEntropy_le_two_sqrt_two_mul_sqrt hp0 hp1
            have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
            gcongr
        _ = (2 * Real.sqrt 2 / Real.log 2) * (((s + t : ℕ) : ℝ) * Real.sqrt (p * (1 - p))) := by
            ring
        _ = (2 * Real.sqrt 2 / Real.log 2) * Real.sqrt ((s : ℝ) * (t : ℝ)) := by rw [hsqrt_prod]
    have hc : 2 * Real.sqrt 2 / Real.log 2 ≤ 5 := by
      rw [div_le_iff₀ (Real.log_pos (by norm_num))]
      nlinarith
    rw [div_le_iff₀ hsqrt_st_pos]
    exact hbound_log.trans (mul_le_mul_of_nonneg_right hc hsqrt_st_pos.le)

/-- Boundedness above of `offDiagRamseyMaxRatio` at `atTop`. -/
theorem isBoundedUnder_le_offDiagRamseyMaxRatio :
    Filter.IsBoundedUnder (· ≤ ·) atTop offDiagRamseyMaxRatio :=
  Filter.isBoundedUnder_of ⟨5, offDiagRamseyMaxRatio_le_five⟩

/-- Coboundedness below (`≤` dual) of `offDiagRamseyMaxRatio` at `atTop`. -/
theorem isCoboundedUnder_le_offDiagRamseyMaxRatio :
    Filter.IsCoboundedUnder (· ≤ ·) atTop offDiagRamseyMaxRatio :=
  Filter.isCoboundedUnder_le_of_eventually_le atTop (x := 0)
    (Eventually.of_forall offDiagRamseyMaxRatio_nonneg)

/-- Coboundedness above (`≥` dual) of `offDiagRamseyMaxRatio` at `atTop`. -/
theorem isCoboundedUnder_ge_offDiagRamseyMaxRatio :
    Filter.IsCoboundedUnder (· ≥ ·) atTop offDiagRamseyMaxRatio :=
  isBoundedUnder_le_offDiagRamseyMaxRatio.isCobounded_flip

/-- Unconditional lower bound `1 / 2 ≤ L` (`diagRamseyLimInf`). -/
theorem half_le_diagRamseyLimInf : (1 : ℝ) / 2 ≤ diagRamseyLimInf :=
  half_le_liminf_logb_cliqueRamsey_diag

/-- Unconditional ordering `L ≤ D` (`diagRamseyLimInf ≤ diagRamseyLimSup`). -/
theorem diagRamseyLimInf_le_diagRamseyLimSup : diagRamseyLimInf ≤ diagRamseyLimSup :=
  liminf_le_limsup_logb_cliqueRamsey_diag

/-- Unconditional Erdős–Szekeres bound `D ≤ 2` (`diagRamseyLimSup ≤ 2`). -/
theorem diagRamseyLimSup_le_two : diagRamseyLimSup ≤ 2 :=
  limsup_logb_cliqueRamsey_diag_le_two

/-- Inequality `D ≤ M` (`\eqref{ineq:limsups}`):
`limsup_{k → ∞} log₂ R(k, k) / k ≤ limsup_{t → ∞} max_{1 ≤ s ≤ t} log₂ R(s, t) / √(s t)`. -/
theorem diagRamseyLimSup_le_offDiagRamseyLimSup :
    diagRamseyLimSup ≤ offDiagRamseyLimSup := by
  refine Filter.limsup_le_limsup ?_
    (Filter.isCoboundedUnder_le_of_eventually_le atTop (x := 0) ?_)
    isBoundedUnder_le_offDiagRamseyMaxRatio
  · filter_upwards [eventually_ge_atTop 1] with k hk
    exact diag_le_offDiagRamseyMaxRatio hk
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have h1 : (1 : ℝ) ≤ (cliqueRamsey k k : ℝ) := by
      have h : 1 ≤ cliqueRamsey k k := by
        calc 1 = cliqueRamsey 1 1 := (cliqueRamsey_one_left le_rfl).symm
          _ ≤ cliqueRamsey k k := cliqueRamsey_mono hk hk
      exact_mod_cast h
    exact div_nonneg (Real.logb_nonneg (by norm_num) h1) (Nat.cast_nonneg k)

/-- Unconditional positivity/lower bound `1 / 2 ≤ M` (`offDiagRamseyLimSup`). -/
theorem half_le_offDiagRamseyLimSup : (1 : ℝ) / 2 ≤ offDiagRamseyLimSup :=
  half_le_diagRamseyLimInf.trans
    (diagRamseyLimInf_le_diagRamseyLimSup.trans diagRamseyLimSup_le_offDiagRamseyLimSup)

/-- Unconditional finite upper bound `M ≤ 5` (`offDiagRamseyLimSup ≤ 5`). -/
theorem offDiagRamseyLimSup_le_five : offDiagRamseyLimSup ≤ 5 :=
  Filter.limsup_le_of_le isCoboundedUnder_le_offDiagRamseyMaxRatio
    (Eventually.of_forall offDiagRamseyMaxRatio_le_five)

end AsymptoticDefinitions

end Papers.arxiv_2512_16062
