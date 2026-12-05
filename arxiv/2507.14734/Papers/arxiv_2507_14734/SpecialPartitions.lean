module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnaswami Alladi, "Basis partitions and
   their signature", arXiv:2507.14734, https://arxiv.org/abs/2507.14734. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14734.TwoModularCoords
import Papers.arxiv_2507_14734.CompleteBasis
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Special Partitions, Principal-Hook Bijection, and Sliding Identity in $P_{o,d}$

Formalizes the 2-modular sliding bijection between primary partitions in $P_{o,d}$ (paired with a
subset of right-arm column sizes) and basis partitions in $P_{o,d}$, the principal-hook bijection
between primary partitions in $P_{o,d}$ and special partitions $\Psi$, the exact block-count
formula `specialTrueBlockCount` for distinct right-arm column sizes, the signature-refined and
unrefined enumerations of basis partitions in $P_{o,d}$ (Theorem 11), and explicit counterexamples
to the `arXiv:2507.14734v1` raw gap-count weight `specialGapCount` (revised in
`arXiv:2507.14734v2` to match `specialTrueBlockCount`).

## Main declarations

- `Papers.«arxiv-2507.14734».TwoModGraph.slide2Mod`,
  `Papers.«arxiv-2507.14734».slidingEquivBasis2Mod`: 2-modular sliding bijection generating all
  basis partitions in $P_{o,d}$ from primary partitions in $P_{o,d}$.
- `Papers.«arxiv-2507.14734».primary2ModEquivSpecial`: principal-hook bijection between primary
  2-modular Ferrers graphs of size $n$ and special partitions of $n$.
- `Papers.«arxiv-2507.14734».rightArmColSizes_card_eq_specialTrueBlockCount`: exact equality
  $|C_{\mathrm{right}}(\pi)| = \ell^*(\tilde\pi)$.
- `Papers.«arxiv-2507.14734».theorem_11_repaired_poly`,
  `Papers.«arxiv-2507.14734».theorem_11_repaired_count`: repaired polynomial and count identities
  for basis partitions in $P_{o,d}$.
- `Papers.«arxiv-2507.14734».erratum_thm_11_five_counterexample`,
  `Papers.«arxiv-2507.14734».erratum_thm_11_seven_gap_counterexample`: verified counterexamples to
  the literal gap-count weight `specialGapCount` at $n = 5$ and $n = 7$.

## Source correspondence

Corresponds to Section 9 (`eq:9.2`, `thm:11`, `eq:9.3`, `eq:9.4`) of K. Alladi,
*Basis partitions and their signature* (`arXiv:2507.14734v2`).

## Formalization notes

Historical `v1` note: `arXiv:2507.14734v1` defined $\ell$ as the raw gap count
$b_i - b_{i+1} > 4$ (`specialGapCount`), which failed at $n = 5$ and $n = 7$
(`erratum_thm_11_five_counterexample`, `erratum_thm_11_seven_gap_counterexample`). In
`arXiv:2507.14734v2` (`basis-ptns-milne-vol-LaTeXVersion-new.tex`), Theorem 11 was revised to use
$m(b_{i+1}) = 4 + [b_{i+1}]_2$ and an extra term for odd $b_i$, which agrees with
`specialTrueBlockCount` on every special partition; thus `theorem_11_repaired_count` and
`theorem_11_repaired_poly` faithfully formalize the `v2` statement. See
`Papers/arxiv-2507.14734/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2507_14734

open Finset

/-! ### Primary 2-Modular Graphs and Right-Arm Column Size Enumeration -/

namespace TwoModGraph

/-- Coordinate characterization of primary 2-modular Ferrers graphs (`durfeeBottomLeg = ⊥`). -/
theorem isPrimary2Mod_iff_coords (g : TwoModGraph) :
    g.IsPrimary2Mod ↔
      ∀ j ∈ Finset.Icc 1 g.durfee, g.bottomEvenMult j = 0 ∧ g.bottomOdd j = false := by
  rw [isPrimary2Mod_iff]
  constructor
  · intro hbot j _
    have hB0 : bottomRowMult g.diagram j = 0 := by
      rw [bottomRowMult_def, hbot, bot_rowLens]; rfl
    have hm := g.bottomRowMult_eq_even_add_odd j
    rw [hB0] at hm
    cases hbo : g.bottomOdd j
    · rw [hbo] at hm
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hm
      exact ⟨hm.symm, rfl⟩
    · rw [hbo] at hm
      simp only [↓reduceIte] at hm; omega
  · intro h
    have hRL : g.diagram.durfeeBottomLeg.rowLens = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro l hl
      have hbd := rowLens_mem_bounds g.diagram.durfeeBottomLeg_rowLen_zero_le hl
      rw [← durfee_def] at hbd
      obtain ⟨he0, ho0⟩ := h l (Finset.mem_Icc.mpr hbd)
      have hm := g.bottomRowMult_eq_even_add_odd l
      rw [he0, ho0] at hm
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero, bottomRowMult_def] at hm
      exact absurd (List.count_pos_iff.mpr hl) (by omega)
    rw [← YoungDiagram.ofRowLens_to_rowLens_eq_self (μ := g.diagram.durfeeBottomLeg),
      ← YoungDiagram.ofRowLens_to_rowLens_eq_self (μ := ⊥)]
    simp only [hRL, bot_rowLens]

/-- Every primary 2-modular Ferrers graph has empty `bottomLegRowSizes`. -/
theorem bottomLegRowSizes_eq_empty_of_isPrimary2Mod {g : TwoModGraph} (hg : g.IsPrimary2Mod) :
    g.bottomLegRowSizes = ∅ := by
  ext s
  simp only [g.mem_bottomLegRowSizes_iff, Finset.notMem_empty, iff_false, not_exists, not_and]
  intro j hj
  obtain ⟨he0, ho0⟩ := (g.isPrimary2Mod_iff_coords).mp hg j hj
  rintro (⟨_, hp⟩ | ⟨_, ho⟩)
  · omega
  · rw [ho0] at ho; exact Bool.noConfusion ho

/-- Every primary 2-modular Ferrers graph is a basis 2-modular Ferrers graph. -/
theorem IsPrimary2Mod.isBasis2Mod {g : TwoModGraph} (hg : g.IsPrimary2Mod) : g.IsBasis2Mod := by
  rw [isBasis2Mod_iff, bottomLegRowSizes_eq_empty_of_isPrimary2Mod hg]
  exact Finset.disjoint_empty_right _

/-- Exact Durfee-coordinate formula for `g.rightArmColSizes.card`. -/
theorem rightArmColSizes_card_eq_coords (g : TwoModGraph) :
    g.rightArmColSizes.card =
      ((Finset.Icc 1 g.durfee).filter fun j ↦ g.rightOdd j = true).card +
      ((Finset.Icc 1 g.durfee).filter fun j ↦ 0 < g.rightEvenMult j).card := by
  have hconj := g.conjugate.sig2Mod_eq_coords
  have hset : g.conjugate.bottomLegRowSizes = g.rightArmColSizes := by
    rw [bottomLegRowSizes_def, rightArmColSizes_def, conjugate_diagram,
      YoungDiagram.durfeeBottomLeg_transpose, durfee_conjugate]
    congr 1; ext c; exact rowSize_conjugate g _
  rw [sig2Mod_def, hset, durfee_conjugate] at hconj
  have hod : ∀ j, g.conjugate.bottomOdd j = g.rightOdd j := fun j ↦ by
    rw [bottomOdd_def, conjugate_conjugate]
  have hev : ∀ j, g.conjugate.bottomEvenMult j = g.rightEvenMult j := fun j ↦ by
    rw [bottomEvenMult_def, rightEvenMult_def, bottomRowMult_def, rightColMult_def,
      conjugate_diagram, YoungDiagram.durfeeBottomLeg_transpose, hod]
  simp_rw [hev, hod] at hconj
  omega

/-- Number of rows `colLen 0` of a primary 2-modular graph equals its Durfee square size. -/
theorem colLen_zero_eq_durfee_of_isPrimary2Mod {g : TwoModGraph} (hg : g.IsPrimary2Mod) :
    g.diagram.colLen 0 = g.durfee := by
  rw [isPrimary2Mod_iff] at hg
  rw [durfee_def]
  by_cases hk : g.diagram.durfee = 0
  · have hbot : g.diagram = ⊥ := YoungDiagram.durfee_eq_zero_iff.mp hk
    rw [hk, hbot]
    by_contra hne
    exact YoungDiagram.notMem_bot (0, 0)
      (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hne))
  · apply le_antisymm
    · by_contra hgt
      have hmem : (g.diagram.durfee, 0) ∈ g.diagram :=
        YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
      have hleg : (0, 0) ∈ g.diagram.durfeeBottomLeg := by
        rw [YoungDiagram.mem_durfeeBottomLeg]; simpa using hmem
      rw [hg] at hleg
      exact YoungDiagram.notMem_bot (0, 0) hleg
    · have hmem : (g.diagram.durfee - 1, 0) ∈ g.diagram :=
        (YoungDiagram.le_durfee_iff_subset.mp (le_refl g.diagram.durfee))
          (g.diagram.durfee - 1) (by omega) 0 (by omega)
      rw [YoungDiagram.mem_iff_lt_colLen] at hmem
      omega

/-! ### 2-Modular Sliding Operation (`slide2Mod`) -/

/-- Slide the parts of `g` whose sizes belong to `S` below the Durfee square and place all other
non-Durfee parts to the right of the Durfee square (`S = ∅` unslides `g` to its primary form). -/
def slide2Mod (g : TwoModGraph) (S : Finset ℕ) : TwoModGraph :=
  ofCoords g.durfee g.durfeeOne
    (fun j ↦ if 2 * j ∈ S then 0 else g.rightEvenMult j + g.bottomEvenMult j)
    (fun j ↦ if 2 * j ∈ S then g.rightEvenMult j + g.bottomEvenMult j else 0)
    (fun j ↦ if 2 * j - 1 ∈ S then false else (g.rightOdd j || g.bottomOdd j))
    (fun j ↦ if 2 * j - 1 ∈ S then (g.rightOdd j || g.bottomOdd j) else false)
    (by
      intro hd1
      obtain ⟨hk, heRk, heBk, hoRk, hoBk⟩ := g.durfeeOne_implies_last_zero hd1
      refine ⟨hk, ?_, ?_, ?_, ?_⟩ <;> simp [heRk, heBk, hoRk, hoBk])

@[simp]
theorem durfee_slide2Mod (g : TwoModGraph) (S : Finset ℕ) : (g.slide2Mod S).durfee = g.durfee :=
  durfee_ofCoords _ _ _ _ _ _ _

@[simp]
theorem durfeeOne_slide2Mod (g : TwoModGraph) (S : Finset ℕ) :
    (g.slide2Mod S).durfeeOne = g.durfeeOne :=
  durfeeOne_ofCoords _ _ _ _ _ _ _

theorem rightEvenMult_slide2Mod (g : TwoModGraph) (S : Finset ℕ) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ g.durfee) :
    (g.slide2Mod S).rightEvenMult j =
      if 2 * j ∈ S then 0 else g.rightEvenMult j + g.bottomEvenMult j :=
  rightEvenMult_ofCoords _ _ _ _ _ _ _ hj1 hj2

theorem bottomEvenMult_slide2Mod (g : TwoModGraph) (S : Finset ℕ) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ g.durfee) :
    (g.slide2Mod S).bottomEvenMult j =
      if 2 * j ∈ S then g.rightEvenMult j + g.bottomEvenMult j else 0 :=
  bottomEvenMult_ofCoords _ _ _ _ _ _ _ hj1 hj2

theorem rightOdd_slide2Mod (g : TwoModGraph) (S : Finset ℕ) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ g.durfee) :
    (g.slide2Mod S).rightOdd j =
      if 2 * j - 1 ∈ S then false else (g.rightOdd j || g.bottomOdd j) :=
  rightOdd_ofCoords _ _ _ _ _ _ _ hj1 hj2

theorem bottomOdd_slide2Mod (g : TwoModGraph) (S : Finset ℕ) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ g.durfee) :
    (g.slide2Mod S).bottomOdd j =
      if 2 * j - 1 ∈ S then (g.rightOdd j || g.bottomOdd j) else false :=
  bottomOdd_ofCoords _ _ _ _ _ _ _ hj1 hj2

theorem isBasis2Mod_slide2Mod (g : TwoModGraph) (S : Finset ℕ) : (g.slide2Mod S).IsBasis2Mod := by
  rw [isBasis2Mod_iff_coords, durfee_slide2Mod]
  intro j hj
  rw [Finset.mem_Icc] at hj
  rw [g.rightEvenMult_slide2Mod S hj.1 hj.2, g.bottomEvenMult_slide2Mod S hj.1 hj.2,
    g.rightOdd_slide2Mod S hj.1 hj.2, g.bottomOdd_slide2Mod S hj.1 hj.2]
  refine ⟨?_, ?_⟩
  · by_cases h : 2 * j ∈ S <;> simp [h]
  · by_cases h : 2 * j - 1 ∈ S <;> simp [h]

theorem isPrimary2Mod_slide2Mod_empty (g : TwoModGraph) : (g.slide2Mod ∅).IsPrimary2Mod := by
  rw [isPrimary2Mod_iff_coords, durfee_slide2Mod]
  intro j hj
  rw [Finset.mem_Icc] at hj
  rw [g.bottomEvenMult_slide2Mod ∅ hj.1 hj.2, g.bottomOdd_slide2Mod ∅ hj.1 hj.2]
  simp

theorem size_slide2Mod_of_isBasis2Mod {g : TwoModGraph} (hg : g.IsBasis2Mod) (S : Finset ℕ) :
    (g.slide2Mod S).size = g.size := by
  have h1 := (g.slide2Mod S).size_add_durfeeOne_eq_coords
  have h2 := g.size_add_durfeeOne_eq_coords
  rw [durfee_slide2Mod, durfeeOne_slide2Mod] at h1
  have hsum : (∑ j ∈ Finset.Icc 1 g.durfee,
      (2 * j * ((g.slide2Mod S).rightEvenMult j + (g.slide2Mod S).bottomEvenMult j) +
        (2 * j - 1) *
          ((if (g.slide2Mod S).rightOdd j then 1 else 0) +
            (if (g.slide2Mod S).bottomOdd j then 1 else 0)))) =
      ∑ j ∈ Finset.Icc 1 g.durfee,
        (2 * j * (g.rightEvenMult j + g.bottomEvenMult j) +
          (2 * j - 1) *
            ((if g.rightOdd j then 1 else 0) + (if g.bottomOdd j then 1 else 0))) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hb := (g.isBasis2Mod_iff_coords).mp hg j hj
    rw [Finset.mem_Icc] at hj
    rw [g.rightEvenMult_slide2Mod S hj.1 hj.2, g.bottomEvenMult_slide2Mod S hj.1 hj.2,
      g.rightOdd_slide2Mod S hj.1 hj.2, g.bottomOdd_slide2Mod S hj.1 hj.2]
    have hev : (if 2 * j ∈ S then 0 else g.rightEvenMult j + g.bottomEvenMult j) +
        (if 2 * j ∈ S then g.rightEvenMult j + g.bottomEvenMult j else 0) =
        g.rightEvenMult j + g.bottomEvenMult j := by
      by_cases h : 2 * j ∈ S <;> simp [h]
    have hod : (if (if 2 * j - 1 ∈ S then false else (g.rightOdd j || g.bottomOdd j))
          then 1 else 0) +
        (if (if 2 * j - 1 ∈ S then (g.rightOdd j || g.bottomOdd j) else false)
          then 1 else 0) =
        (if g.rightOdd j then 1 else 0) + (if g.bottomOdd j then 1 else 0) := by
      rcases hb.2 with h0 | h0 <;> by_cases hS : 2 * j - 1 ∈ S <;>
        cases hro : g.rightOdd j <;> cases hbo : g.bottomOdd j <;> simp_all
    rw [hev, hod]
  omega

theorem bottomLegRowSizes_slide2Mod {g : TwoModGraph}
    {S : Finset ℕ} (hS : S ⊆ g.rightArmColSizes) :
    (g.slide2Mod S).bottomLegRowSizes = S := by
  ext s
  rw [(g.slide2Mod S).mem_bottomLegRowSizes_iff, durfee_slide2Mod]
  constructor
  · rintro ⟨j, hj, ⟨rfl, hp⟩ | ⟨rfl, ho⟩⟩
    · rw [Finset.mem_Icc] at hj
      rw [g.bottomEvenMult_slide2Mod S hj.1 hj.2] at hp
      by_contra hnot; simp [hnot] at hp
    · rw [Finset.mem_Icc] at hj
      rw [g.bottomOdd_slide2Mod S hj.1 hj.2] at ho
      by_contra hnot; simp [hnot] at ho
  · intro hs
    obtain ⟨j, hj, ⟨rfl, hp⟩ | ⟨rfl, ho⟩⟩ := (g.mem_rightArmColSizes_iff s).mp (hS hs)
    · refine ⟨j, hj, Or.inl ⟨rfl, ?_⟩⟩
      rw [Finset.mem_Icc] at hj
      rw [g.bottomEvenMult_slide2Mod S hj.1 hj.2]
      simp only [hs, ↓reduceIte]; omega
    · refine ⟨j, hj, Or.inr ⟨rfl, ?_⟩⟩
      rw [Finset.mem_Icc] at hj
      rw [g.bottomOdd_slide2Mod S hj.1 hj.2]
      simp [hs, ho]

theorem slide2Mod_empty_slide2Mod_of_isPrimary2Mod {g : TwoModGraph} (hg : g.IsPrimary2Mod)
    (S : Finset ℕ) : (g.slide2Mod S).slide2Mod ∅ = g := by
  apply ext_coords
  · simp
  · simp
  · intro j hj
    rw [durfee_slide2Mod, durfee_slide2Mod] at hj
    obtain ⟨he0, _⟩ := (g.isPrimary2Mod_iff_coords).mp hg j hj
    rw [Finset.mem_Icc] at hj
    rw [(g.slide2Mod S).rightEvenMult_slide2Mod ∅ hj.1 (by simpa using hj.2),
      g.rightEvenMult_slide2Mod S hj.1 hj.2, g.bottomEvenMult_slide2Mod S hj.1 hj.2,
      he0, add_zero]
    by_cases h : 2 * j ∈ S <;> simp [h]
  · intro j hj
    rw [durfee_slide2Mod, durfee_slide2Mod] at hj
    obtain ⟨he0, _⟩ := (g.isPrimary2Mod_iff_coords).mp hg j hj
    rw [Finset.mem_Icc] at hj
    rw [(g.slide2Mod S).bottomEvenMult_slide2Mod ∅ hj.1 (by simpa using hj.2)]
    simp [he0]
  · intro j hj
    rw [durfee_slide2Mod, durfee_slide2Mod] at hj
    obtain ⟨_, ho0⟩ := (g.isPrimary2Mod_iff_coords).mp hg j hj
    rw [Finset.mem_Icc] at hj
    rw [(g.slide2Mod S).rightOdd_slide2Mod ∅ hj.1 (by simpa using hj.2),
      g.rightOdd_slide2Mod S hj.1 hj.2, g.bottomOdd_slide2Mod S hj.1 hj.2, ho0, Bool.or_false]
    by_cases h : 2 * j - 1 ∈ S <;> simp [h]
  · intro j hj
    rw [durfee_slide2Mod, durfee_slide2Mod] at hj
    obtain ⟨_, ho0⟩ := (g.isPrimary2Mod_iff_coords).mp hg j hj
    rw [Finset.mem_Icc] at hj
    rw [(g.slide2Mod S).bottomOdd_slide2Mod ∅ hj.1 (by simpa using hj.2)]
    simp [ho0]

theorem bottomLegRowSizes_subset_unslide {h : TwoModGraph} :
    h.bottomLegRowSizes ⊆ (h.slide2Mod ∅).rightArmColSizes := by
  intro s hs
  obtain ⟨j, hj, ⟨rfl, hp⟩ | ⟨rfl, ho⟩⟩ := (h.mem_bottomLegRowSizes_iff s).mp hs
  · rw [(h.slide2Mod ∅).mem_rightArmColSizes_iff, durfee_slide2Mod]
    refine ⟨j, hj, Or.inl ⟨rfl, ?_⟩⟩
    rw [Finset.mem_Icc] at hj
    rw [h.rightEvenMult_slide2Mod ∅ hj.1 hj.2]
    simp only [Finset.notMem_empty, ↓reduceIte]; omega
  · rw [(h.slide2Mod ∅).mem_rightArmColSizes_iff, durfee_slide2Mod]
    refine ⟨j, hj, Or.inr ⟨rfl, ?_⟩⟩
    rw [Finset.mem_Icc] at hj
    rw [h.rightOdd_slide2Mod ∅ hj.1 hj.2]
    simp [ho]

theorem slide2Mod_unslide_of_isBasis2Mod {h : TwoModGraph} (hh : h.IsBasis2Mod) :
    (h.slide2Mod ∅).slide2Mod h.bottomLegRowSizes = h := by
  have hmem_ev : ∀ j ∈ Finset.Icc 1 h.durfee,
      2 * j ∈ h.bottomLegRowSizes ↔ 0 < h.bottomEvenMult j := fun j hj ↦ by
    rw [h.mem_bottomLegRowSizes_iff]
    refine ⟨?_, fun hp ↦ ⟨j, hj, Or.inl ⟨rfl, hp⟩⟩⟩
    rintro ⟨j', hj', ⟨heq, hp⟩ | ⟨heq, _⟩⟩
    · rwa [show j = j' by omega]
    · rw [Finset.mem_Icc] at hj'; omega
  have hmem_od : ∀ j ∈ Finset.Icc 1 h.durfee,
      2 * j - 1 ∈ h.bottomLegRowSizes ↔ h.bottomOdd j = true := fun j hj ↦ by
    rw [h.mem_bottomLegRowSizes_iff]
    refine ⟨?_, fun ho ↦ ⟨j, hj, Or.inr ⟨rfl, ho⟩⟩⟩
    rintro ⟨j', hj', ⟨heq, _⟩ | ⟨heq, ho⟩⟩ <;> rw [Finset.mem_Icc] at hj hj'
    · omega
    · rwa [show j = j' by omega]
  apply ext_coords
  · simp
  · simp
  · intro j hj
    rw [durfee_slide2Mod, durfee_slide2Mod] at hj
    have hb := (h.isBasis2Mod_iff_coords).mp hh j hj
    have hmem := hmem_ev j hj
    rw [Finset.mem_Icc] at hj
    rw [(h.slide2Mod ∅).rightEvenMult_slide2Mod h.bottomLegRowSizes hj.1 (by simpa using hj.2),
      h.rightEvenMult_slide2Mod ∅ hj.1 hj.2, h.bottomEvenMult_slide2Mod ∅ hj.1 hj.2]
    simp only [Finset.notMem_empty, ↓reduceIte, add_zero]
    by_cases h2 : 2 * j ∈ h.bottomLegRowSizes
    · have hp := hmem.mp h2; rcases hb.1 with h0 | h0 <;> simp [h2] <;> omega
    · simp [h2, show h.bottomEvenMult j = 0 by have := mt hmem.mpr h2; omega]
  · intro j hj
    rw [durfee_slide2Mod, durfee_slide2Mod] at hj
    have hb := (h.isBasis2Mod_iff_coords).mp hh j hj
    have hmem := hmem_ev j hj
    rw [Finset.mem_Icc] at hj
    rw [(h.slide2Mod ∅).bottomEvenMult_slide2Mod h.bottomLegRowSizes hj.1 (by simpa using hj.2),
      h.rightEvenMult_slide2Mod ∅ hj.1 hj.2, h.bottomEvenMult_slide2Mod ∅ hj.1 hj.2]
    simp only [Finset.notMem_empty, ↓reduceIte, add_zero]
    by_cases h2 : 2 * j ∈ h.bottomLegRowSizes
    · have hp := hmem.mp h2; rcases hb.1 with h0 | h0 <;> simp [h2] <;> omega
    · simp [h2, show h.bottomEvenMult j = 0 by have := mt hmem.mpr h2; omega]
  · intro j hj
    rw [durfee_slide2Mod, durfee_slide2Mod] at hj
    have hb := (h.isBasis2Mod_iff_coords).mp hh j hj
    have hmem := hmem_od j hj
    rw [Finset.mem_Icc] at hj
    rw [(h.slide2Mod ∅).rightOdd_slide2Mod h.bottomLegRowSizes hj.1 (by simpa using hj.2),
      h.rightOdd_slide2Mod ∅ hj.1 hj.2, h.bottomOdd_slide2Mod ∅ hj.1 hj.2]
    simp only [Finset.notMem_empty, ↓reduceIte, Bool.or_false]
    by_cases h2 : 2 * j - 1 ∈ h.bottomLegRowSizes
    · have ho := hmem.mp h2
      rcases hb.2 with h0 | h0 <;> [simp [h2, h0]; (rw [ho] at h0; exact Bool.noConfusion h0)]
    · simp [h2, Bool.eq_false_iff.mpr (mt hmem.mpr h2)]
  · intro j hj
    rw [durfee_slide2Mod, durfee_slide2Mod] at hj
    have hmem := hmem_od j hj
    rw [Finset.mem_Icc] at hj
    rw [(h.slide2Mod ∅).bottomOdd_slide2Mod h.bottomLegRowSizes hj.1 (by simpa using hj.2),
      h.rightOdd_slide2Mod ∅ hj.1 hj.2, h.bottomOdd_slide2Mod ∅ hj.1 hj.2]
    simp only [Finset.notMem_empty, ↓reduceIte, Bool.or_false]
    by_cases h2 : 2 * j - 1 ∈ h.bottomLegRowSizes
    · simp [h2, hmem.mp h2]
    · simp [h2, Bool.eq_false_iff.mpr (mt hmem.mpr h2)]

end TwoModGraph

private theorem sigma_powerset_ext {α : Type*} {P : α → Prop} {Q : α → Finset ℕ}
    {x y : Σ a : {a : α // P a}, {S : Finset ℕ // S ∈ (Q a.1).powerset}}
    (h1 : x.1.1 = y.1.1) (h2 : x.2.1 = y.2.1) : x = y := by
  obtain ⟨⟨a₁, ha₁⟩, ⟨S₁, hS₁⟩⟩ := x
  obtain ⟨⟨a₂, ha₂⟩, ⟨S₂, hS₂⟩⟩ := y
  dsimp only at h1 h2
  subst h1; subst h2
  rfl

/-- Exact 2-modular sliding bijection between pairs `(g, S)` (a primary 2-modular Ferrers graph of
size `n` and a subset `S` of its distinct right-arm column sizes) and basis 2-modular Ferrers
graphs of size `n`. -/
def slidingEquivBasis2Mod (n : ℕ) :
    (Σ g : {g : TwoModGraph // g.IsPrimary2Mod ∧ g.size = n},
      {S : Finset ℕ // S ∈ g.1.rightArmColSizes.powerset}) ≃
      {h : TwoModGraph // h.IsBasis2Mod ∧ h.size = n} where
  toFun x :=
    ⟨x.1.1.slide2Mod x.2.1,
      x.1.1.isBasis2Mod_slide2Mod x.2.1,
      (x.1.1.size_slide2Mod_of_isBasis2Mod x.1.2.1.isBasis2Mod x.2.1).trans x.1.2.2⟩
  invFun h :=
    ⟨⟨h.1.slide2Mod ∅, h.1.isPrimary2Mod_slide2Mod_empty,
        (h.1.size_slide2Mod_of_isBasis2Mod h.2.1 ∅).trans h.2.2⟩,
      ⟨h.1.bottomLegRowSizes, Finset.mem_powerset.mpr TwoModGraph.bottomLegRowSizes_subset_unslide⟩⟩
  left_inv x :=
    sigma_powerset_ext
      (TwoModGraph.slide2Mod_empty_slide2Mod_of_isPrimary2Mod x.1.2.1 x.2.1)
      (TwoModGraph.bottomLegRowSizes_slide2Mod (Finset.mem_powerset.mp x.2.2))
  right_inv h := Subtype.ext (TwoModGraph.slide2Mod_unslide_of_isBasis2Mod h.2.1)

theorem val_slidingEquivBasis2Mod (n : ℕ)
    (x : Σ g : {g : TwoModGraph // g.IsPrimary2Mod ∧ g.size = n},
      {S : Finset ℕ // S ∈ g.1.rightArmColSizes.powerset}) :
    (slidingEquivBasis2Mod n x).1 = x.1.1.slide2Mod x.2.1 := by
  rfl

@[simp]
theorem sig2Mod_slidingEquivBasis2Mod (n : ℕ)
    (x : Σ g : {g : TwoModGraph // g.IsPrimary2Mod ∧ g.size = n},
      {S : Finset ℕ // S ∈ g.1.rightArmColSizes.powerset}) :
    (slidingEquivBasis2Mod n x).1.sig2Mod = x.2.1.card := by
  simp only [slidingEquivBasis2Mod, Equiv.coe_fn_mk, TwoModGraph.sig2Mod_def]
  rw [TwoModGraph.bottomLegRowSizes_slide2Mod (Finset.mem_powerset.mp x.2.2)]

/-! ### Principal-Hook Shear Bijection (`primary2ModEquivSpecial`) -/

private theorem two_mul_sum_fin (k : ℕ) : 2 * ∑ i : Fin k, i.1 = k * (k - 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ i) k]
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases m with
    | zero => simp
    | succ s => simp only [Nat.add_sub_cancel]; ring

/-- Lower bound on row lengths of a special partition: the $i$-th row has length at least
$4(k - 1 - i) + 1$. -/
theorem special_rowLen_ge {n : ℕ} {q : Nat.Partition n} (hq : IsSpecialPartition q)
    {i : ℕ} (hi : i < (YoungDiagram.ofPartition q).rowLens.length) :
    4 * ((YoungDiagram.ofPartition q).rowLens.length - 1 - i) + 1 ≤
      (YoungDiagram.ofPartition q).rowLen i := by
  set ν := YoungDiagram.ofPartition q with hν_def
  have hstep : ∀ d : ℕ, (hd : d < ν.rowLens.length) →
      4 * d + 1 ≤ ν.rowLen (ν.rowLens.length - 1 - d) := by
    intro d
    induction d with
    | zero =>
      intro hd
      have hpos : 0 < ν.rowLens[ν.rowLens.length - 1]'(by omega) :=
        YoungDiagram.pos_of_mem_rowLens ν _ (List.getElem_mem _)
      rw [YoungDiagram.get_rowLens] at hpos
      simp only [Nat.mul_zero, zero_add, Nat.sub_zero]
      omega
    | succ d ih =>
      intro hd
      have hdiff := ((isSpecialPartition_iff q).mp hq
        (ν.rowLens.length - 1 - (d + 1)) (by rw [← hν_def]; omega)).1
      rw [YoungDiagram.get_rowLens, YoungDiagram.get_rowLens, ← hν_def] at hdiff
      have hsub : ν.rowLens.length - 1 - (d + 1) + 1 = ν.rowLens.length - 1 - d := by omega
      rw [hsub] at hdiff
      have hprev := ih (by omega)
      omega
  have h := hstep (ν.rowLens.length - 1 - i) (by omega)
  have hsub : ν.rowLens.length - 1 - (ν.rowLens.length - 1 - i) = i := by omega
  rwa [hsub] at h

private theorem rowSize_ge_two_mul_durfee_sub_one {g : TwoModGraph} {i : ℕ} (hi : i < g.durfee) :
    2 * g.durfee - 1 ≤ g.rowSize i := by
  have hmem : (i, g.durfee - 1) ∈ g.diagram :=
    (YoungDiagram.le_durfee_iff_subset.mp (le_refl g.diagram.durfee))
      i (by rw [← TwoModGraph.durfee_def]; exact hi)
      (g.durfee - 1) (by rw [← TwoModGraph.durfee_def]; omega)
  rw [YoungDiagram.mem_iff_lt_rowLen] at hmem
  have hr := g.rowSize_add_one_indicator i
  split_ifs at hr <;> omega

private def primaryToSpecialList (g : TwoModGraph) : List ℕ :=
  List.ofFn fun i : Fin g.durfee ↦ (g.rowSize i.1 + 2 * g.durfee) - (4 * i.1 + 2)

private theorem primaryToSpecialList_sortedGE (g : TwoModGraph) :
    (primaryToSpecialList g).SortedGE := by
  rw [List.sortedGE_iff_pairwise, List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [primaryToSpecialList, List.length_ofFn] at hi hj
  simp only [primaryToSpecialList, List.getElem_ofFn]
  have hanti := g.rowSize_anti (le_of_lt hij)
  have hlb := rowSize_ge_two_mul_durfee_sub_one hj
  omega

private theorem primaryToSpecialList_pos (g : TwoModGraph) {x : ℕ}
    (hx : x ∈ primaryToSpecialList g) : 0 < x := by
  simp only [primaryToSpecialList, List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  have hlb := rowSize_ge_two_mul_durfee_sub_one i.2
  omega

private theorem primaryToSpecialList_sum {g : TwoModGraph} (hg : g.IsPrimary2Mod) :
    (primaryToSpecialList g).sum = g.size := by
  rw [primaryToSpecialList, List.sum_ofFn]
  have hsum_row : ∑ i : Fin g.durfee, g.rowSize i.1 = g.size := by
    rw [← g.sum_rowSize_eq_size, g.colLen_zero_eq_durfee_of_isPrimary2Mod hg]
    exact Fin.sum_univ_eq_sum_range g.rowSize g.durfee
  let S_nat : ℕ := ∑ i : Fin g.durfee, ((g.rowSize i.1 + 2 * g.durfee) - (4 * i.1 + 2))
  have hZ : (S_nat : ℤ) = (g.size : ℤ) := by
    dsimp only [S_nat]
    rw [Nat.cast_sum]
    have hterm : ∀ i : Fin g.durfee,
        (((g.rowSize i.1 + 2 * g.durfee) - (4 * i.1 + 2) : ℕ) : ℤ) =
          (g.rowSize i.1 : ℤ) + 2 * g.durfee - 4 * i.1 - 2 := fun i ↦ by
      have hlb := rowSize_ge_two_mul_durfee_sub_one i.2
      have hle : 4 * i.1 + 2 ≤ g.rowSize i.1 + 2 * g.durfee := by omega
      zify [hle]; ring
    simp_rw [hterm]
    simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have hsumZ : (∑ x : Fin g.durfee, (g.rowSize x.1 : ℤ)) = g.size := by exact_mod_cast hsum_row
    have htriZ : 2 * (∑ x : Fin g.durfee, (x.1 : ℤ)) = (g.durfee : ℤ) * (g.durfee - 1) := by
      have h2 := two_mul_sum_fin g.durfee
      cases hd : g.durfee with
      | zero => simp
      | succ m =>
        rw [hd] at h2
        simp only [Nat.add_sub_cancel] at h2
        have hZ2 : (2 * ∑ i : Fin (m + 1), (i.1 : ℤ)) = ((m + 1 : ℕ) : ℤ) * m := by
          exact_mod_cast h2
        rw [hZ2]
        push_cast
        ring
    linarith
  exact Nat.cast_inj.mp hZ

private theorem youngDiagram_eq_of_rowLens_eq {μ ν : YoungDiagram} (h : μ.rowLens = ν.rowLens) :
    μ = ν := by
  ext c
  rw [← YoungDiagram.ofRowLens_to_rowLens_eq_self (μ := μ),
    ← YoungDiagram.ofRowLens_to_rowLens_eq_self (μ := ν)]
  simp only [h]

private def primaryToSpecial {n : ℕ} (g : {g : TwoModGraph // g.IsPrimary2Mod ∧ g.size = n}) :
    {q : Nat.Partition n // IsSpecialPartition q} :=
  let μ := YoungDiagram.ofRowLens (primaryToSpecialList g.1) (primaryToSpecialList_sortedGE g.1)
  have hRL : μ.rowLens = primaryToSpecialList g.1 :=
    YoungDiagram.rowLens_ofRowLens_eq_self (fun _ hx ↦ primaryToSpecialList_pos g.1 hx)
  have hcard : μ.card = n := by
    rw [← YoungDiagram.sum_rowLens_eq_card, hRL, primaryToSpecialList_sum g.2.1, g.2.2]
  ⟨μ.toPartition hcard, by
    rw [isSpecialPartition_iff]
    simp only [YoungDiagram.ofPartition_toPartition]
    intro i hi
    rw [hRL, primaryToSpecialList, List.length_ofFn] at hi
    have hg0 : μ.rowLens[i]'(by rw [hRL, primaryToSpecialList, List.length_ofFn]; omega) =
        (g.1.rowSize i + 2 * g.1.durfee) - (4 * i + 2) := by simp [hRL, primaryToSpecialList]
    have hg1 : μ.rowLens[i + 1]'(by rw [hRL, primaryToSpecialList, List.length_ofFn]; exact hi) =
        (g.1.rowSize (i + 1) + 2 * g.1.durfee) - (4 * (i + 1) + 2) := by
      simp [hRL, primaryToSpecialList]
    rw [hg0, hg1]
    have hanti := g.1.rowSize_anti (show i ≤ i + 1 by omega)
    have hlb0 := rowSize_ge_two_mul_durfee_sub_one (g := g.1) (i := i) (by omega)
    have hlb1 := rowSize_ge_two_mul_durfee_sub_one (g := g.1) (i := i + 1) hi
    refine ⟨by omega, fun hodd ↦ ?_⟩
    have hlt : g.1.rowSize (i + 1) < g.1.rowSize i := by
      rcases hodd with ho0 | ho1
      · have ho0' : Odd (g.1.rowSize i) := by
          rw [Nat.odd_iff] at ho0 ⊢; omega
        exact g.1.rowSize_lt_of_odd (show i < i + 1 by omega) ho0'
      · have ho1' : Odd (g.1.rowSize (i + 1)) := by
          rw [Nat.odd_iff] at ho1 ⊢; omega
        by_contra hge
        have heq : g.1.rowSize i = g.1.rowSize (i + 1) := by omega
        exact absurd (g.1.rowSize_lt_of_odd (show i < i + 1 by omega) (heq ▸ ho1')) (by omega)
    omega⟩

private def specialToPrimaryList {n : ℕ} (q : Nat.Partition n) : List ℕ :=
  let L := (YoungDiagram.ofPartition q).rowLens
  List.ofFn fun i : Fin L.length ↦ (L[i.1] + 4 * i.1 + 2) - 2 * L.length

private theorem specialToPrimaryList_sortedGE {n : ℕ} {q : Nat.Partition n}
    (hq : IsSpecialPartition q) : (specialToPrimaryList q).SortedGE := by
  rw [List.sortedGE_iff_pairwise, List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [specialToPrimaryList, List.length_ofFn] at hi hj
  simp only [specialToPrimaryList, List.getElem_ofFn, YoungDiagram.get_rowLens]
  have hstep : ∀ s : ℕ, (hs : i + s < (YoungDiagram.ofPartition q).rowLens.length) →
      ((YoungDiagram.ofPartition q).rowLen (i + s) + 4 * (i + s) + 2) -
          2 * (YoungDiagram.ofPartition q).rowLens.length ≤
        ((YoungDiagram.ofPartition q).rowLen i + 4 * i + 2) -
          2 * (YoungDiagram.ofPartition q).rowLens.length := by
    intro s
    induction s with
    | zero => intro _; simp
    | succ s ih =>
      intro hs
      have hassoc : i + (s + 1) = i + s + 1 := by omega
      have hs' : i + s + 1 < (YoungDiagram.ofPartition q).rowLens.length := hassoc ▸ hs
      have hprev := ih (by omega)
      have hdiff := ((isSpecialPartition_iff q).mp hq (i + s) hs').1
      rw [YoungDiagram.get_rowLens, YoungDiagram.get_rowLens] at hdiff
      have hlb := special_rowLen_ge hq (i := i + s + 1) hs'
      rw [hassoc]
      omega
  have h := hstep (j - i) (by omega)
  have hsub : i + (j - i) = j := by omega
  rwa [hsub] at h

private theorem specialToPrimaryList_ge {n : ℕ} {q : Nat.Partition n}
    (hq : IsSpecialPartition q) {i : ℕ} (hi : i < (specialToPrimaryList q).length) :
    2 * (YoungDiagram.ofPartition q).rowLens.length - 1 ≤ (specialToPrimaryList q)[i]'hi := by
  have hi' : i < (YoungDiagram.ofPartition q).rowLens.length := by
    simpa only [specialToPrimaryList, List.length_ofFn] using hi
  simp only [specialToPrimaryList, List.getElem_ofFn]
  have hlb := special_rowLen_ge hq hi'
  rw [← YoungDiagram.get_rowLens (h := hi')] at hlb
  omega

private theorem specialToPrimaryList_sum {n : ℕ} {q : Nat.Partition n}
    (hq : IsSpecialPartition q) : (specialToPrimaryList q).sum = n := by
  let L := (YoungDiagram.ofPartition q).rowLens
  change (List.ofFn fun i : Fin L.length ↦ (L[i.1] + 4 * i.1 + 2) - 2 * L.length).sum = n
  rw [List.sum_ofFn]
  have hLsum : ∑ i : Fin L.length, L[i.1] = n := by
    rw [← List.sum_ofFn]
    have hL_eq : (List.ofFn fun i : Fin L.length ↦ L[i.1]) = L := by
      apply List.ext_getElem <;> simp
    rw [hL_eq]
    exact (YoungDiagram.sum_rowLens_eq_card _).trans (YoungDiagram.card_ofPartition q)
  let S_nat : ℕ := ∑ i : Fin L.length, ((L[i.1] + 4 * i.1 + 2) - 2 * L.length)
  have hZ : (S_nat : ℤ) = (n : ℤ) := by
    dsimp only [S_nat]
    rw [Nat.cast_sum]
    have hterm : ∀ i : Fin L.length,
        (((L[i.1] + 4 * i.1 + 2) - 2 * L.length : ℕ) : ℤ) =
          (L[i.1] : ℤ) + 4 * i.1 + 2 - 2 * L.length := fun i ↦ by
      have hlb := special_rowLen_ge hq i.2
      rw [← YoungDiagram.get_rowLens (h := i.2)] at hlb
      change 4 * (L.length - 1 - i.1) + 1 ≤ L[i.1] at hlb
      have hle : 2 * L.length ≤ L[i.1] + 4 * i.1 + 2 := by omega
      zify [hle]
    simp_rw [hterm]
    simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have hsumZ : (∑ x : Fin L.length, (L[x.1] : ℤ)) = n := by exact_mod_cast hLsum
    have htriZ : 2 * (∑ x : Fin L.length, (x.1 : ℤ)) = (L.length : ℤ) * (L.length - 1) := by
      have h2 := two_mul_sum_fin L.length
      cases hd : L.length with
      | zero => simp
      | succ m =>
        rw [hd] at h2; simp only [Nat.add_sub_cancel] at h2
        have hZ2 : (2 * ∑ i : Fin (m + 1), (i.1 : ℤ)) = ((m + 1 : ℕ) : ℤ) * m := by
          exact_mod_cast h2
        rw [hZ2]; push_cast; ring
    linarith
  exact Nat.cast_inj.mp hZ

private def specialToPrimary {n : ℕ} (q : {q : Nat.Partition n // IsSpecialPartition q}) :
    {g : TwoModGraph // g.IsPrimary2Mod ∧ g.size = n} :=
  let M := specialToPrimaryList q.1
  have hMpos : ∀ x ∈ M, 0 < x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hlen : M.length = (YoungDiagram.ofPartition q.1).rowLens.length := by
      dsimp only [M, specialToPrimaryList]; rw [List.length_ofFn]
    have hi' : i < (YoungDiagram.ofPartition q.1).rowLens.length := hlen ▸ hi
    have hge := specialToPrimaryList_ge q.2 hi
    change 2 * (YoungDiagram.ofPartition q.1).rowLens.length - 1 ≤ M[i]'hi at hge
    omega
  let α := YoungDiagram.ofRowLens M (specialToPrimaryList_sortedGE q.2)
  have hαRL : α.rowLens = M := YoungDiagram.rowLens_ofRowLens_eq_self hMpos
  have hαcard : α.card = n := by
    rw [← YoungDiagram.sum_rowLens_eq_card, hαRL, specialToPrimaryList_sum q.2]
  let p := α.toPartition hαcard
  have hpRL : (YoungDiagram.ofPartition p).rowLens = M := by
    rw [YoungDiagram.ofPartition_toPartition]; exact hαRL
  have hp_odd : IsOddDistinct p := by
    rw [isOddDistinct_iff]
    intro x _ hodd
    have hcnt : p.parts.count x = M.count x := by
      rw [← hpRL, YoungDiagram.rowLens_ofPartition_eq_sort_parts, ← Multiset.coe_count]
      exact (congrArg (Multiset.count x) (Multiset.sort_eq p.parts (· ≥ ·))).symm
    rw [hcnt, List.count_eq_length_filter]
    have hflt : (M.filter (· == x)).length =
        ((Finset.range M.length).filter fun idx ↦ M.getD idx 0 = x).card := by
      have hMmap : M = (List.range M.length).map fun idx ↦ M.getD idx 0 := by
        apply List.ext_getElem
        · simp
        · intro idx hidx _
          simp only [List.getElem_map, List.getElem_range]
          exact (List.getD_eq_getElem _ _ hidx).symm
      conv_lhs => rw [hMmap, List.filter_map, List.length_map]
      rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
      congr 1; ext idx; simp
    rw [hflt]
    refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
    by_contra hne
    suffices ∀ a b : ℕ, a < M.length ∧ M.getD a 0 = x →
        b < M.length ∧ M.getD b 0 = x → a < b → False by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact this i₁ i₂ hi₁ hi₂ hlt
      · exact this i₂ i₁ hi₂ hi₁ hgt
    intro i₁ i₂ hi₁ hi₂ hlt
    have hlenM : M.length = (YoungDiagram.ofPartition q.1).rowLens.length := by
      dsimp only [M, specialToPrimaryList]; rw [List.length_ofFn]
    have hm1 : M[i₁] = x := by rw [← List.getD_eq_getElem _ _ hi₁.1]; exact hi₁.2
    have hm2 : M[i₂] = x := by rw [← List.getD_eq_getElem _ _ hi₂.1]; exact hi₂.2
    have hanti : M[i₂] ≤ M[i₁ + 1]'(by omega) := by
      have hs := List.sortedGE_iff_pairwise.mp (specialToPrimaryList_sortedGE q.2)
      by_cases heq1 : i₁ + 1 = i₂
      · subst heq1; exact le_refl _
      · exact List.pairwise_iff_getElem.mp hs (i₁ + 1) i₂
          (show i₁ + 1 < M.length by omega) hi₂.1 (by omega)
    have hsp := (isSpecialPartition_iff q.1).mp q.2 i₁ (by omega)
    have hd0 : M[i₁] = ((YoungDiagram.ofPartition q.1).rowLens[i₁]'(by omega) + 4 * i₁ + 2) -
        2 * (YoungDiagram.ofPartition q.1).rowLens.length := by
      simp only [M, specialToPrimaryList, List.getElem_ofFn]
    have hd1 : M[i₁ + 1]'(by omega) =
        ((YoungDiagram.ofPartition q.1).rowLens[i₁ + 1]'(by omega) + 4 * (i₁ + 1) + 2) -
          2 * (YoungDiagram.ofPartition q.1).rowLens.length := by
      simp only [M, specialToPrimaryList, List.getElem_ofFn]
    have ho_q : Odd ((YoungDiagram.ofPartition q.1).rowLens[i₁]'(by omega)) := by
      have hlb := special_rowLen_ge q.2 (i := i₁) (by omega)
      rw [← YoungDiagram.get_rowLens (h := by omega)] at hlb
      rw [← hm1, hd0] at hodd
      rw [Nat.odd_iff] at hodd ⊢
      omega
    have h5 := hsp.2 (Or.inl ho_q)
    have hlb1 := special_rowLen_ge q.2 (i := i₁ + 1) (by omega)
    rw [← YoungDiagram.get_rowLens (h := by omega)] at hlb1
    omega
  let g := twoModOfOddDistinct p hp_odd
  ⟨g, by
    have hlenM : M.length = (YoungDiagram.ofPartition q.1).rowLens.length := by
      dsimp only [M, specialToPrimaryList]; rw [List.length_ofFn]
    have hgRL : g.diagram.rowLens = M.map (fun x ↦ (x + 1) / 2) := by
      dsimp only [g]
      rw [twoModOfOddDistinct_diagram]
      have hpos2 : ∀ y ∈ (YoungDiagram.ofPartition p).rowLens.map (fun x ↦ (x + 1) / 2),
          0 < y := by
        intro y hy
        rw [List.mem_map] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        have := YoungDiagram.pos_of_mem_rowLens _ x hx
        omega
      rw [YoungDiagram.rowLens_ofRowLens_eq_self hpos2, hpRL]
    refine ⟨?_, size_twoModOfOddDistinct p hp_odd⟩
    rw [TwoModGraph.isPrimary2Mod_iff]
    ext c
    simp only [YoungDiagram.mem_cells, YoungDiagram.mem_durfeeBottomLeg, YoungDiagram.notMem_bot,
      iff_false]
    intro hmem
    rw [YoungDiagram.mem_iff_lt_rowLen] at hmem
    have hdurf_ge : M.length ≤ g.diagram.durfee := by
      rw [YoungDiagram.le_durfee_iff_subset]
      intro r hr col hcol
      rw [YoungDiagram.mem_iff_lt_rowLen]
      have hget : g.diagram.rowLens[r]'(by rw [hgRL, List.length_map]; exact hr) =
          (M[r]'hr + 1) / 2 := by simp [hgRL]
      rw [YoungDiagram.get_rowLens] at hget
      have hge := specialToPrimaryList_ge q.2 hr
      have hMget : M[r]'hr = (specialToPrimaryList q.1)[r]'hr := rfl
      omega
    have hr_out : g.diagram.rowLens.length ≤ g.diagram.durfee + c.1 := by
      rw [hgRL, List.length_map]; omega
    have h0 : g.diagram.rowLen (g.diagram.durfee + c.1) = 0 := by
      by_contra hne
      have hm0 : (g.diagram.durfee + c.1, 0) ∈ g.diagram :=
        YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
      rw [YoungDiagram.mem_iff_lt_colLen, ← YoungDiagram.length_rowLens] at hm0
      omega
    omega⟩

private theorem specialToPrimary_primaryToSpecial {n : ℕ}
    (g : {g : TwoModGraph // g.IsPrimary2Mod ∧ g.size = n}) :
    specialToPrimary (primaryToSpecial g) = g := by
  rcases g with ⟨g, hg_prim, rfl⟩
  apply Subtype.ext
  have hRL_q : (YoungDiagram.ofPartition (primaryToSpecial ⟨g, hg_prim, rfl⟩).1).rowLens =
      primaryToSpecialList g := by
    dsimp only [primaryToSpecial]
    rw [YoungDiagram.ofPartition_toPartition]
    exact YoungDiagram.rowLens_ofRowLens_eq_self (fun _ hx ↦ primaryToSpecialList_pos g hx)
  have hM_eq : specialToPrimaryList (primaryToSpecial ⟨g, hg_prim, rfl⟩).1 =
      (List.range (g.diagram.colLen 0)).map g.rowSize := by
    rw [g.colLen_zero_eq_durfee_of_isPrimary2Mod hg_prim]
    apply List.ext_getElem
    · dsimp only [specialToPrimaryList]
      rw [List.length_ofFn, hRL_q, primaryToSpecialList, List.length_ofFn,
        List.length_map, List.length_range]
    · intro i hi1 hi2
      simp only [List.length_map, List.length_range] at hi2
      simp only [specialToPrimaryList, List.getElem_ofFn, List.getElem_map, List.getElem_range]
      have hlen : (YoungDiagram.ofPartition (primaryToSpecial ⟨g, hg_prim, rfl⟩).1).rowLens.length =
          g.durfee := by rw [hRL_q, primaryToSpecialList, List.length_ofFn]
      have hget : (YoungDiagram.ofPartition (primaryToSpecial ⟨g, hg_prim, rfl⟩).1).rowLens[i]'(by
          rw [hlen]; exact hi2) =
          (g.rowSize i + 2 * g.durfee) - (4 * i + 2) := by
        simp [hRL_q, primaryToSpecialList]
      rw [hget, hlen]
      have hlb := rowSize_ge_two_mul_durfee_sub_one hi2
      omega
  dsimp only [specialToPrimary]
  set p : Nat.Partition g.size :=
    (YoungDiagram.ofRowLens (specialToPrimaryList (primaryToSpecial ⟨g, hg_prim, rfl⟩).1)
      (specialToPrimaryList_sortedGE (primaryToSpecial ⟨g, hg_prim, rfl⟩).2)).toPartition _
  have hp_eq : p = oddDistinctOfTwoMod g := by
    apply YoungDiagram.ofPartition_injective
    apply youngDiagram_eq_of_rowLens_eq
    rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.rowLens_ofRowLens_eq_self, hM_eq,
      rowLens_ofPartition_oddDistinctOfTwoMod]
    intro x hx
    rw [hM_eq, List.mem_map] at hx
    obtain ⟨idx, hidx, rfl⟩ := hx
    rw [List.mem_range, g.colLen_zero_eq_durfee_of_isPrimary2Mod hg_prim] at hidx
    have := rowSize_ge_two_mul_durfee_sub_one hidx
    omega
  have htwo : ∀ (q' : Nat.Partition g.size) (hq' : IsOddDistinct q'),
      q' = oddDistinctOfTwoMod g → twoModOfOddDistinct q' hq' = g := by
    rintro _ hq' rfl
    exact twoModOfOddDistinct_oddDistinctOfTwoMod g
  exact htwo p _ hp_eq

/-- Principal-hook bijection (`π ↦ \tilde π`) between primary 2-modular Ferrers graphs of size `n`
and special partitions of `n`. -/
def primary2ModEquivSpecial (n : ℕ) :
    {g : TwoModGraph // g.IsPrimary2Mod ∧ g.size = n} ≃
      {q : Nat.Partition n // IsSpecialPartition q} where
  toFun := primaryToSpecial
  invFun := specialToPrimary
  left_inv g := specialToPrimary_primaryToSpecial g
  right_inv q := by
    apply Subtype.ext
    apply YoungDiagram.ofPartition_injective
    apply youngDiagram_eq_of_rowLens_eq
    let L := (YoungDiagram.ofPartition q.1).rowLens
    let g := specialToPrimary q
    have hMpos : ∀ x ∈ specialToPrimaryList q.1, 0 < x := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have hlen : (specialToPrimaryList q.1).length = L.length := by
        rw [specialToPrimaryList, List.length_ofFn]
      have hi' : i < (YoungDiagram.ofPartition q.1).rowLens.length := hlen ▸ hi
      have hge := specialToPrimaryList_ge q.2 hi
      omega
    have hgd : g.1.durfee = L.length := by
      rw [← g.1.colLen_zero_eq_durfee_of_isPrimary2Mod g.2.1]
      dsimp only [g, specialToPrimary]
      rw [colLen_zero_twoModOfOddDistinct, YoungDiagram.ofPartition_toPartition,
        YoungDiagram.rowLens_ofRowLens_eq_self hMpos, specialToPrimaryList, List.length_ofFn]
    have hg_row : ∀ (i : ℕ) (hi : i < L.length),
        g.1.rowSize i = (L[i]'hi + 4 * i + 2) - 2 * L.length := by
      intro i hi
      dsimp only [g, specialToPrimary]
      rw [rowSize_twoModOfOddDistinct, YoungDiagram.ofPartition_toPartition,
        ← YoungDiagram.get_rowLens (h := by
          rw [YoungDiagram.rowLens_ofRowLens_eq_self hMpos, specialToPrimaryList, List.length_ofFn]
          exact hi)]
      simp only [YoungDiagram.rowLens_ofRowLens_eq_self hMpos]
      simp only [specialToPrimaryList, List.getElem_ofFn]
      rfl
    dsimp only [primaryToSpecial]
    rw [YoungDiagram.ofPartition_toPartition,
      YoungDiagram.rowLens_ofRowLens_eq_self (fun _ hx ↦ primaryToSpecialList_pos g.1 hx)]
    apply List.ext_getElem
    · rw [primaryToSpecialList, List.length_ofFn, hgd]
    · intro i hi1 hi2
      simp only [primaryToSpecialList, List.getElem_ofFn]
      dsimp only [L] at hg_row hgd
      rw [hg_row i hi2, hgd]
      have hlb := special_rowLen_ge q.2 hi2
      rw [← YoungDiagram.get_rowLens (h := hi2)] at hlb
      omega

theorem rowLens_primary2ModEquivSpecial {n : ℕ}
    (g : {g : TwoModGraph // g.IsPrimary2Mod ∧ g.size = n}) :
    (YoungDiagram.ofPartition (primary2ModEquivSpecial n g).1).rowLens =
      List.ofFn fun i : Fin g.1.durfee ↦ (g.1.rowSize i.1 + 2 * g.1.durfee) - (4 * i.1 + 2) := by
  change (YoungDiagram.ofPartition (primaryToSpecial g).1).rowLens = _
  dsimp only [primaryToSpecial]
  rw [YoungDiagram.ofPartition_toPartition]
  exact YoungDiagram.rowLens_ofRowLens_eq_self (fun _ hx ↦ primaryToSpecialList_pos g.1 hx)

/-! ### Exact Block-Count Formula and Repaired Theorem 11 -/

/-- Under `primary2ModEquivSpecial`, the number of distinct column sizes strictly to the right of
the Durfee square of `g` equals `specialTrueBlockCount` of the corresponding special partition. -/
theorem rightArmColSizes_card_eq_specialTrueBlockCount {n : ℕ}
    (g : {g : TwoModGraph // g.IsPrimary2Mod ∧ g.size = n}) :
    g.1.rightArmColSizes.card = specialTrueBlockCount (primary2ModEquivSpecial n g).1 := by
  have hRL_orig := rowLens_primary2ModEquivSpecial g
  set q := (primary2ModEquivSpecial n g).1
  rw [g.1.rightArmColSizes_card_eq_coords, specialTrueBlockCount_def]
  have hRL : (YoungDiagram.ofPartition q).rowLens =
      List.ofFn fun i : Fin g.1.durfee ↦ (g.1.rowSize i.1 + 2 * g.1.durfee) - (4 * i.1 + 2) :=
    hRL_orig
  have hlen : (YoungDiagram.ofPartition q).rowLens.length = g.1.durfee := by
    rw [hRL, List.length_ofFn]
  have hL_get : ∀ i : Fin (YoungDiagram.ofPartition q).rowLens.length,
      (YoungDiagram.ofPartition q).rowLens[i.1] =
        (g.1.rowSize i.1 + 2 * g.1.durfee) - (4 * i.1 + 2) := fun i ↦ by
    have hi' : i.1 < (List.ofFn fun idx : Fin g.1.durfee ↦
        (g.1.rowSize idx.1 + 2 * g.1.durfee) - (4 * idx.1 + 2)).length := by
      rw [List.length_ofFn, ← hlen]; exact i.2
    have h1 : (YoungDiagram.ofPartition q).rowLens[i.1] =
        (List.ofFn fun idx : Fin g.1.durfee ↦
          (g.1.rowSize idx.1 + 2 * g.1.durfee) - (4 * idx.1 + 2))[i.1]'hi' := by
      congr 1
    rw [h1, List.getElem_ofFn]
  congr 1
  · refine Finset.card_bij (fun j hj ↦ ⟨j - 1, by
        rw [Finset.mem_filter, Finset.mem_Icc] at hj; omega⟩)
      ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      let i : Fin (YoungDiagram.ofPartition q).rowLens.length := ⟨j - 1, by omega⟩
      have hsub : i.1 + 1 = j := by dsimp only [i]; omega
      have hro := hj.2
      rw [← hsub, g.1.rightOdd_eq_true, Nat.add_sub_cancel] at hro
      have hrow := g.1.rowSize_add_one_indicator i.1
      simp only [hro.2.2.2, ↓reduceIte] at hrow
      have hlb := rowSize_ge_two_mul_durfee_sub_one (g := g.1) (i := i.1) (by omega)
      change (YoungDiagram.ofPartition q).rowLens[i.1] % 2 = 1 ∧
        3 ≤ (YoungDiagram.ofPartition q).rowLens[i.1]
      rw [hL_get i]
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_filter, Finset.mem_Icc] at hj₁ hj₂
      have hv := congrArg Fin.val heq; dsimp only at hv; omega
    · intro i hi
      rw [Finset.mem_filter] at hi
      obtain ⟨_, hmod, hge3⟩ := hi
      change (YoungDiagram.ofPartition q).rowLens[i.1] % 2 = 1 at hmod
      change 3 ≤ (YoungDiagram.ofPartition q).rowLens[i.1] at hge3
      rw [hL_get i] at hmod hge3
      have hik : i.1 < g.1.durfee := by have := i.2; omega
      have hlb := rowSize_ge_two_mul_durfee_sub_one hik
      have ha_odd : g.1.rowSize i.1 % 2 = 1 := by omega
      have ha_ge : 2 * g.1.durfee + 1 ≤ g.1.rowSize i.1 := by
        by_cases hlt : i.1 + 1 < g.1.durfee
        · have hodd_a : Odd (g.1.rowSize i.1) := Nat.odd_iff.mpr ha_odd
          have hgt := g.1.rowSize_lt_of_odd (show i.1 < i.1 + 1 by omega) hodd_a
          have hlb1 := rowSize_ge_two_mul_durfee_sub_one hlt
          omega
        · have hilast : i.1 = g.1.durfee - 1 := by omega
          rw [hilast] at hge3 ha_odd ⊢
          omega
      have hrow := g.1.rowSize_add_one_indicator i.1
      have hone : (i.1, g.1.diagram.rowLen i.1 - 1) ∈ g.1.ones := by
        by_contra hnot; simp only [hnot, ↓reduceIte, add_zero] at hrow; omega
      simp only [hone, ↓reduceIte] at hrow
      have hro : g.1.rightOdd (i.1 + 1) = true := by
        rw [g.1.rightOdd_eq_true, Nat.add_sub_cancel]
        exact ⟨by omega, by omega, by omega, hone⟩
      refine ⟨i.1 + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hro⟩, ?_⟩
      apply Fin.ext; dsimp only; omega
  · refine Finset.card_bij (fun j hj ↦ ⟨j - 1, by
        rw [Finset.mem_filter, Finset.mem_Icc] at hj; omega⟩)
      ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      let i : Fin (YoungDiagram.ofPartition q).rowLens.length := ⟨j - 1, by omega⟩
      have hsub : i.1 + 1 = j := by dsimp only [i]; omega
      have hik : i.1 < g.1.durfee := by omega
      have hmpos : 0 < g.1.rightEvenMult (i.1 + 1) := by rw [hsub]; exact hj.2
      rw [g.1.rightEvenMult_def] at hmpos
      have hstep := colLen_sub_colLen_succ g.1.diagram.durfeeRightArm i.1
      rw [← rightColMult_def] at hstep
      have hrl0 := rowLen_eq_durfee_add_rightArm_colLen g.1.diagram
        (i := i.1) (by rw [← TwoModGraph.durfee_def]; exact hik)
      rw [← TwoModGraph.durfee_def] at hrl0
      have hr0 := g.1.rowSize_add_one_indicator i.1
      have hlb0 := rowSize_ge_two_mul_durfee_sub_one hik
      change if h : i.1 + 1 < (YoungDiagram.ofPartition q).rowLens.length then
          ((YoungDiagram.ofPartition q).rowLens[i.1 + 1] + 1) / 2 + 3 ≤
            (YoungDiagram.ofPartition q).rowLens[i.1] / 2
        else 4 ≤ (YoungDiagram.ofPartition q).rowLens[i.1]
      by_cases hlt : i.1 + 1 < (YoungDiagram.ofPartition q).rowLens.length
      · simp only [hlt, ↓reduceDIte]
        have hlt' : i.1 + 1 < g.1.durfee := by omega
        have hrl1 := rowLen_eq_durfee_add_rightArm_colLen g.1.diagram
          (i := i.1 + 1) (by rw [← TwoModGraph.durfee_def]; exact hlt')
        rw [← TwoModGraph.durfee_def] at hrl1
        have hr1 := g.1.rowSize_add_one_indicator (i.1 + 1)
        have hlb1 := rowSize_ge_two_mul_durfee_sub_one hlt'
        rw [hL_get i, hL_get ⟨i.1 + 1, hlt⟩]
        dsimp only
        cases hro : g.1.rightOdd (i.1 + 1)
        · have hnot : (i.1, g.1.diagram.rowLen i.1 - 1) ∉ g.1.ones := by
            intro hone
            have htrue : g.1.rightOdd (i.1 + 1) = true := by
              rw [g.1.rightOdd_eq_true, Nat.add_sub_cancel]
              exact ⟨by omega, by omega, by omega, hone⟩
            rw [hro] at htrue; exact Bool.noConfusion htrue
          rw [hro] at hmpos
          simp only [Bool.false_eq_true, ↓reduceIte] at hmpos
          simp only [hnot, ↓reduceIte, add_zero] at hr0
          split_ifs at hr1 <;> omega
        · have hone := ((g.1.rightOdd_eq_true (i.1 + 1)).mp hro).2.2.2
          rw [Nat.add_sub_cancel] at hone
          rw [hro] at hmpos
          simp only [↓reduceIte] at hmpos
          simp only [hone, ↓reduceIte] at hr0
          split_ifs at hr1 <;> omega
      · simp only [hlt, ↓reduceDIte]
        have hilast : i.1 + 1 = g.1.diagram.durfee := by
          rw [← TwoModGraph.durfee_def]; omega
        have hz : g.1.diagram.durfeeRightArm.colLen (i.1 + 1) = 0 :=
          colLen_eq_zero_of_rowLen_zero_le
            (g.1.diagram.durfeeRightArm_rowLen_zero_le.trans_eq hilast.symm)
        rw [hL_get i]
        cases hro : g.1.rightOdd (i.1 + 1)
        · have hnot : (i.1, g.1.diagram.rowLen i.1 - 1) ∉ g.1.ones := by
            intro hone
            have htrue : g.1.rightOdd (i.1 + 1) = true := by
              rw [g.1.rightOdd_eq_true, Nat.add_sub_cancel]
              exact ⟨by omega, by omega, by omega, hone⟩
            rw [hro] at htrue; exact Bool.noConfusion htrue
          rw [hro] at hmpos
          simp only [Bool.false_eq_true, ↓reduceIte] at hmpos
          simp only [hnot, ↓reduceIte, add_zero] at hr0
          omega
        · have hone := ((g.1.rightOdd_eq_true (i.1 + 1)).mp hro).2.2.2
          rw [Nat.add_sub_cancel] at hone
          rw [hro] at hmpos
          simp only [↓reduceIte] at hmpos
          simp only [hone, ↓reduceIte] at hr0
          omega
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_filter, Finset.mem_Icc] at hj₁ hj₂
      have hv := congrArg Fin.val heq; dsimp only at hv; omega
    · intro i hi
      rw [Finset.mem_filter] at hi
      have hik : i.1 < g.1.durfee := by have := i.2; omega
      have hstep := colLen_sub_colLen_succ g.1.diagram.durfeeRightArm i.1
      rw [← rightColMult_def] at hstep
      have hrl0 := rowLen_eq_durfee_add_rightArm_colLen g.1.diagram
        (i := i.1) (by rw [← TwoModGraph.durfee_def]; exact hik)
      rw [← TwoModGraph.durfee_def] at hrl0
      have hr0 := g.1.rowSize_add_one_indicator i.1
      have hlb0 := rowSize_ge_two_mul_durfee_sub_one hik
      have hmpos : 0 < g.1.rightEvenMult (i.1 + 1) := by
        rw [g.1.rightEvenMult_def]
        have hcond := hi.2
        change (if h : i.1 + 1 < (YoungDiagram.ofPartition q).rowLens.length then
            ((YoungDiagram.ofPartition q).rowLens[i.1 + 1] + 1) / 2 + 3 ≤
              (YoungDiagram.ofPartition q).rowLens[i.1] / 2
          else 4 ≤ (YoungDiagram.ofPartition q).rowLens[i.1]) at hcond
        by_cases hlt : i.1 + 1 < (YoungDiagram.ofPartition q).rowLens.length
        · simp only [hlt, ↓reduceDIte] at hcond
          have hlt' : i.1 + 1 < g.1.durfee := by omega
          have hrl1 := rowLen_eq_durfee_add_rightArm_colLen g.1.diagram
            (i := i.1 + 1) (by rw [← TwoModGraph.durfee_def]; exact hlt')
          rw [← TwoModGraph.durfee_def] at hrl1
          have hr1 := g.1.rowSize_add_one_indicator (i.1 + 1)
          have hlb1 := rowSize_ge_two_mul_durfee_sub_one hlt'
          rw [hL_get i, hL_get ⟨i.1 + 1, hlt⟩] at hcond
          dsimp only at hcond
          cases hro : g.1.rightOdd (i.1 + 1)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            split_ifs at hr0 <;> split_ifs at hr1 <;> omega
          · have hone := ((g.1.rightOdd_eq_true (i.1 + 1)).mp hro).2.2.2
            rw [Nat.add_sub_cancel] at hone
            simp only [hone, ↓reduceIte] at hr0
            simp only [↓reduceIte]
            split_ifs at hr1 <;> omega
        · simp only [hlt, ↓reduceDIte] at hcond
          have hilast : i.1 + 1 = g.1.diagram.durfee := by
            rw [← TwoModGraph.durfee_def]; omega
          have hz : g.1.diagram.durfeeRightArm.colLen (i.1 + 1) = 0 :=
            colLen_eq_zero_of_rowLen_zero_le
              (g.1.diagram.durfeeRightArm_rowLen_zero_le.trans_eq hilast.symm)
          rw [hL_get i] at hcond
          cases hro : g.1.rightOdd (i.1 + 1)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            split_ifs at hr0 <;> omega
          · have hone := ((g.1.rightOdd_eq_true (i.1 + 1)).mp hro).2.2.2
            rw [Nat.add_sub_cancel] at hone
            simp only [hone, ↓reduceIte] at hr0
            simp only [↓reduceIte]
            omega
      refine ⟨i.1 + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hmpos⟩, ?_⟩
      apply Fin.ext; dsimp only; omega

private theorem sig2Mod_le_size (g : TwoModGraph) : g.sig2Mod ≤ g.size := by
  rw [g.sig2Mod_eq_coords]
  have h1 := g.size_add_durfeeOne_eq_coords
  have hE : ((Finset.Icc 1 g.durfee).filter fun j ↦ 0 < g.bottomEvenMult j).card ≤
      ∑ j ∈ Finset.Icc 1 g.durfee, 2 * j * (g.rightEvenMult j + g.bottomEvenMult j) := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    by_cases hp : 0 < g.bottomEvenMult j
    · simp only [hp, ↓reduceIte]; nlinarith
    · simp [hp]
  have hO : ((Finset.Icc 1 g.durfee).filter fun j ↦ g.bottomOdd j = true).card ≤
      ∑ j ∈ Finset.Icc 1 g.durfee,
        (2 * j - 1) * ((if g.rightOdd j then 1 else 0) + (if g.bottomOdd j then 1 else 0)) := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    by_cases ho : g.bottomOdd j = true
    · simp only [ho, ↓reduceIte]
      exact Nat.mul_pos (by omega) (by omega)
    · simp [ho]
  have hsum := Finset.sum_add_distrib (s := Finset.Icc 1 g.durfee)
    (f := fun j ↦ 2 * j * (g.rightEvenMult j + g.bottomEvenMult j))
    (g := fun j ↦ (2 * j - 1) *
      ((if g.rightOdd j then 1 else 0) + (if g.bottomOdd j then 1 else 0)))
  have hd_bound : (if g.durfeeOne then 1 else 0) ≤ 2 * g.durfee ^ 2 := by
    cases hd1 : g.durfeeOne
    · simp
    · have hk := ((g.durfeeOne_eq_true).mp hd1).1
      simp only [↓reduceIte]; nlinarith
  omega

private theorem sum_powerset_pow_nat {R : Type*} [CommSemiring R] (A : Finset ℕ) (z : R) :
    ∑ S ∈ A.powerset, z ^ S.card = (1 + z) ^ A.card := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.card_insert_of_notMem ha,
      pow_succ, mul_add, mul_one, ih]
    · congr 1
      rw [Finset.sum_image]
      · rw [← ih, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hnot : a ∉ t := fun hmem ↦ ha (Finset.mem_powerset.mp ht hmem)
        rw [Finset.card_insert_of_notMem hnot, pow_succ]
      · intro x hx y hy hxy
        have hx' : a ∉ x := fun hmem ↦ ha (Finset.mem_powerset.mp hx hmem)
        have hy' : a ∉ y := fun hmem ↦ ha (Finset.mem_powerset.mp hy hmem)
        have := congrArg (fun u ↦ u.erase a) hxy
        simpa [Finset.erase_insert hx', Finset.erase_insert hy'] using this
    · rw [Finset.disjoint_left]
      intro t ht hmem
      rw [Finset.mem_image] at hmem
      obtain ⟨u, _, rfl⟩ := hmem
      exact ha (Finset.mem_powerset.mp ht (Finset.mem_insert_self a u))

/-- Equivalence between `{h : TwoModGraph // h.IsBasis2Mod ∧ h.size = n}` and basis partitions of
`n` in $P_{o,d}$. -/
def basis2ModGraphEquiv (n : ℕ) :
    {h : TwoModGraph // h.IsBasis2Mod ∧ h.size = n} ≃
      {p : Nat.Partition n //
        ∃ hp : IsOddDistinct p, (twoModOfOddDistinct p hp).IsBasis2Mod} where
  toFun h :=
    let p := twoModEquivOddDistinct n ⟨h.1, h.2.2⟩
    ⟨p.1, p.2, by
      have heq : twoModOfOddDistinct p.1 p.2 = h.1 := by
        have hs := congrArg Subtype.val ((twoModEquivOddDistinct n).symm_apply_apply ⟨h.1, h.2.2⟩)
        rwa [twoModEquivOddDistinct_symm_apply_val] at hs
      rw [heq]
      exact h.2.1⟩
  invFun p :=
    let hp := p.2.choose
    ⟨twoModOfOddDistinct p.1 hp, p.2.choose_spec, size_twoModOfOddDistinct p.1 hp⟩
  left_inv h := by
    apply Subtype.ext
    dsimp only
    have hs := congrArg Subtype.val ((twoModEquivOddDistinct n).symm_apply_apply ⟨h.1, h.2.2⟩)
    rwa [twoModEquivOddDistinct_symm_apply_val] at hs
  right_inv p := by
    apply Subtype.ext
    dsimp only
    have hsymm : (⟨twoModOfOddDistinct p.1 p.2.choose, size_twoModOfOddDistinct p.1 p.2.choose⟩ :
        {g : TwoModGraph // g.size = n}) = (twoModEquivOddDistinct n).symm ⟨p.1, p.2.choose⟩ :=
      Subtype.ext (twoModEquivOddDistinct_symm_apply_val n ⟨p.1, p.2.choose⟩).symm
    rw [hsymm]
    exact congrArg Subtype.val ((twoModEquivOddDistinct n).apply_symm_apply ⟨p.1, p.2.choose⟩)

theorem twoModOfOddDistinct_basis2ModGraphEquiv (n : ℕ)
    (h : {h : TwoModGraph // h.IsBasis2Mod ∧ h.size = n}) :
    twoModOfOddDistinct (basis2ModGraphEquiv n h).1 (basis2ModGraphEquiv n h).2.choose = h.1 := by
  have hs := congrArg Subtype.val ((twoModEquivOddDistinct n).symm_apply_apply ⟨h.1, h.2.2⟩)
  rw [twoModEquivOddDistinct_symm_apply_val] at hs
  exact hs

theorem basis2ModGraphEquiv_of_oddDistinct (n : ℕ) (p : Nat.Partition n) (hp_odd : IsOddDistinct p)
    (hbas : (twoModOfOddDistinct p hp_odd).IsBasis2Mod) :
    (basis2ModGraphEquiv n
      ⟨twoModOfOddDistinct p hp_odd, hbas, size_twoModOfOddDistinct p hp_odd⟩).1 = p := by
  change (twoModEquivOddDistinct n
    ⟨twoModOfOddDistinct p hp_odd, size_twoModOfOddDistinct p hp_odd⟩).1 = p
  have hsymm : (⟨twoModOfOddDistinct p hp_odd, size_twoModOfOddDistinct p hp_odd⟩ :
      {g : TwoModGraph // g.size = n}) = (twoModEquivOddDistinct n).symm ⟨p, hp_odd⟩ :=
    Subtype.ext (twoModEquivOddDistinct_symm_apply_val n ⟨p, hp_odd⟩).symm
  rw [hsymm]
  exact congrArg Subtype.val ((twoModEquivOddDistinct n).apply_symm_apply ⟨p, hp_odd⟩)

/-- Finite-type instance on basis 2-modular Ferrers graphs of size `n`. -/
noncomputable instance instFintypeBasis2ModGraph (n : ℕ) :
    Fintype {h : TwoModGraph // h.IsBasis2Mod ∧ h.size = n} :=
  Fintype.ofEquiv _ (basis2ModGraphEquiv n).symm

/-- Finite-type instance on primary 2-modular Ferrers graphs of size `n`. -/
noncomputable instance instFintypePrimary2ModGraph (n : ℕ) :
    Fintype {g : TwoModGraph // g.IsPrimary2Mod ∧ g.size = n} :=
  Fintype.ofEquiv _ (primary2ModEquivSpecial n).symm

/-- Repaired signature-refined identity for basis partitions in $P_{o,d}$:
$\sum_{j=0}^n b_{o,d}(n; j) z^j = \sum_{\tilde\pi \in \Psi(n)} (1 + z)^{\ell^*(\tilde\pi)}$. -/
theorem theorem_11_repaired_poly {R : Type*} [CommSemiring R] (n : ℕ) (z : R) :
    ∑ j ∈ Finset.range (n + 1), (basis2ModSigCount n j : R) * z ^ j =
      ∑ q ∈ Finset.univ.filter (fun q : Nat.Partition n ↦ IsSpecialPartition q),
        (1 + z) ^ specialTrueBlockCount q := by
  classical
  have hLHS : ∑ j ∈ Finset.range (n + 1), (basis2ModSigCount n j : R) * z ^ j =
      ∑ h : {h : TwoModGraph // h.IsBasis2Mod ∧ h.size = n}, z ^ h.1.sig2Mod := by
    have hbij : ∀ j : ℕ,
        basis2ModSigCount n j =
          (Finset.univ.filter
            fun h : {h : TwoModGraph // h.IsBasis2Mod ∧ h.size = n} ↦ h.1.sig2Mod = j).card := by
      intro j
      rw [basis2ModSigCount_def]
      symm
      refine Finset.card_bij (fun h _ ↦ (basis2ModGraphEquiv n h).1) ?_ ?_ ?_
      · intro h hh
        rw [Finset.mem_filter] at hh ⊢
        have heq := twoModOfOddDistinct_basis2ModGraphEquiv n h
        exact ⟨Finset.mem_univ _, (basis2ModGraphEquiv n h).2.choose, heq ▸ h.2.1, heq ▸ hh.2⟩
      · intro h₁ _ h₂ _ heq
        exact (basis2ModGraphEquiv n).injective (Subtype.ext heq)
      · intro p hp
        rw [Finset.mem_filter] at hp
        obtain ⟨hp_odd, hbas, hsig⟩ := hp.2
        exact ⟨⟨twoModOfOddDistinct p hp_odd, hbas, size_twoModOfOddDistinct p hp_odd⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsig⟩,
          basis2ModGraphEquiv_of_oddDistinct n p hp_odd hbas⟩
    simp_rw [hbij]
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset {h : TwoModGraph // h.IsBasis2Mod ∧ h.size = n}))
      (g := fun h ↦ h.1.sig2Mod)
      (t := Finset.range (n + 1))
      (fun h _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le ((sig2Mod_le_size h.1).trans_eq h.2.2)))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc : ∑ h ∈ Finset.univ.filter
        (fun h : {h : TwoModGraph // h.IsBasis2Mod ∧ h.size = n} ↦ h.1.sig2Mod = j),
        z ^ h.1.sig2Mod =
        ∑ _h ∈ Finset.univ.filter
          (fun h : {h : TwoModGraph // h.IsBasis2Mod ∧ h.size = n} ↦ h.1.sig2Mod = j), z ^ j :=
      Finset.sum_congr rfl fun h hh ↦ by rw [(Finset.mem_filter.mp hh).2]
    rw [hc, Finset.sum_const, nsmul_eq_mul]
  rw [hLHS, ← Equiv.sum_comp (slidingEquivBasis2Mod n)]
  simp_rw [sig2Mod_slidingEquivBasis2Mod]
  rw [Fintype.sum_sigma]
  have hinner : ∀ g : {g : TwoModGraph // g.IsPrimary2Mod ∧ g.size = n},
      (∑ S : {S : Finset ℕ // S ∈ g.1.rightArmColSizes.powerset}, z ^ S.1.card) =
        (1 + z) ^ specialTrueBlockCount (primary2ModEquivSpecial n g).1 := by
    intro g
    rw [Finset.sum_coe_sort g.1.rightArmColSizes.powerset (fun X ↦ z ^ X.card),
      sum_powerset_pow_nat, rightArmColSizes_card_eq_specialTrueBlockCount]
  simp_rw [hinner]
  rw [Equiv.sum_comp (primary2ModEquivSpecial n)
    (fun q : {q : Nat.Partition n // IsSpecialPartition q} ↦
      (1 + z) ^ specialTrueBlockCount q.1)]
  exact (Finset.sum_subtype (p := fun q : Nat.Partition n ↦ IsSpecialPartition q)
    (Finset.univ.filter fun q : Nat.Partition n ↦ IsSpecialPartition q) (fun _ ↦ by simp)
    (fun q ↦ (1 + z) ^ specialTrueBlockCount q)).symm

/-- Repaired count identity for basis partitions in $P_{o,d}$ ($z = 1$ specialization):
$b_{o,d}(n) = \sum_{\tilde\pi \in \Psi(n)} 2^{\ell^*(\tilde\pi)}$. -/
theorem theorem_11_repaired_count (n : ℕ) :
    basis2ModCount n =
      ∑ q ∈ Finset.univ.filter (fun q : Nat.Partition n ↦ IsSpecialPartition q),
        2 ^ specialTrueBlockCount q := by
  have h := theorem_11_repaired_poly (R := ℕ) n 1
  simp only [Nat.cast_id, one_pow, mul_one, show 1 + 1 = 2 from rfl] at h
  rw [← h, basis2ModCount_def]
  let f : Nat.Partition n → ℕ := fun p ↦
    if h : IsOddDistinct p then (twoModOfOddDistinct p h).sig2Mod else 0
  have hmaps' : ∀ p ∈ (↑(Finset.univ.filter fun p : Nat.Partition n ↦
      ∃ hp : IsOddDistinct p, (twoModOfOddDistinct p hp).IsBasis2Mod) : Set (Nat.Partition n)),
      f p ∈ (↑(Finset.range (n + 1)) : Set ℕ) := by
    intro p hp
    rw [Finset.mem_coe, Finset.mem_filter] at hp
    obtain ⟨hp_odd, _⟩ := hp.2
    rw [Finset.mem_coe, Finset.mem_range]
    dsimp only [f]
    simp only [hp_odd, ↓reduceDIte]
    have hle := sig2Mod_le_size (twoModOfOddDistinct p hp_odd)
    rw [size_twoModOfOddDistinct] at hle
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps']
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [basis2ModSigCount_def]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
  constructor
  · rintro ⟨⟨hp_odd, hbas⟩, hfj⟩
    simp only [hp_odd, ↓reduceDIte] at hfj
    exact ⟨hp_odd, hbas, hfj⟩
  · rintro ⟨hp_odd, hbas, hsig⟩
    refine ⟨⟨hp_odd, hbas⟩, ?_⟩
    simp [hp_odd, hsig]

/-! ### Counterexamples to the Literal `specialGapCount` Weight -/

/-- Counterexample at $n = 5$: $b_{o,d}(5) = 4$ (the four basis partitions in $P_{o,d}$ are
$(5)$, $(4, 1)$, $(3, 2)$, and $(2, 2, 1)$), whereas the literal `specialGapCount` sum over
$\Psi(5) = \{(5)\}$ gives $2^1 = 2$. -/
theorem erratum_thm_11_five_counterexample :
    basis2ModCount 5 = 4 ∧
      (∑ q ∈ Finset.univ.filter (fun q : Nat.Partition 5 ↦ IsSpecialPartition q),
        2 ^ specialGapCount q) = 2 ∧
      basis2ModCount 5 ≠
        ∑ q ∈ Finset.univ.filter (fun q : Nat.Partition 5 ↦ IsSpecialPartition q),
          2 ^ specialGapCount q := by
  let p₅ : Nat.Partition 5 := Nat.Partition.indiscrete 5
  have hp₅_parts : p₅.parts = {5} := Nat.Partition.indiscrete_parts (by omega)
  have hp₅_RL : (YoungDiagram.ofPartition p₅).rowLens = [5] := by
    rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts]
    have hsort : (p₅.parts.sort (· ≥ ·) : Multiset ℕ) = {5} := by
      rw [Multiset.sort_eq, hp₅_parts]
    rcases hL : p₅.parts.sort (· ≥ ·) with _ | ⟨a, _ | ⟨b, tl⟩⟩
    · rw [hL] at hsort; simp at hsort
    · rw [hL] at hsort; simpa using hsort
    · rw [hL] at hsort; have hc := congrArg Multiset.card hsort; simp at hc
  have hset : Finset.univ.filter (fun q : Nat.Partition 5 ↦ IsSpecialPartition q) = {p₅} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hsp
      have hlen_eq : (YoungDiagram.ofPartition q).rowLens.length = q.parts.card :=
        rowLens_length_ofPartition q
      have hsum_RL : (YoungDiagram.ofPartition q).rowLens.sum = 5 := by
        rw [YoungDiagram.sum_rowLens_eq_card, YoungDiagram.card_ofPartition]
      have hnot0 : q.parts.card ≠ 0 := by
        intro h0
        have hq0 := Multiset.card_eq_zero.mp h0
        have hs := q.parts_sum; rw [hq0] at hs; simp at hs
      have hle1 : q.parts.card ≤ 1 := by
        by_contra hgt
        have h0 := special_rowLen_ge hsp (i := 0) (by omega)
        have hm1 : (YoungDiagram.ofPartition q).rowLens[1]'(by omega) ∈
            (YoungDiagram.ofPartition q).rowLens := List.getElem_mem _
        have hp1 := YoungDiagram.pos_of_mem_rowLens _ _ hm1
        have htake : ((YoungDiagram.ofPartition q).rowLens.take 2).sum ≤
            (YoungDiagram.ofPartition q).rowLens.sum := by
          have hsp' := List.sum_append
            (l₁ := (YoungDiagram.ofPartition q).rowLens.take 2)
            (l₂ := (YoungDiagram.ofPartition q).rowLens.drop 2)
          rw [List.take_append_drop] at hsp'
          omega
        have ht2 : ((YoungDiagram.ofPartition q).rowLens.take 2).sum =
            (YoungDiagram.ofPartition q).rowLen 0 + (YoungDiagram.ofPartition q).rowLen 1 := by
          rcases h : (YoungDiagram.ofPartition q).rowLens with _ | ⟨a, _ | ⟨b, tl⟩⟩
          · simp [h] at hlen_eq; omega
          · simp [h] at hlen_eq; omega
          · have ha : (YoungDiagram.ofPartition q).rowLen 0 = a := by
              rw [← YoungDiagram.get_rowLens (h := by simp [h])]; simp [h]
            have hb : (YoungDiagram.ofPartition q).rowLen 1 = b := by
              rw [← YoungDiagram.get_rowLens (h := by simp [h])]; simp [h]
            simp [ha, hb]
        rw [YoungDiagram.get_rowLens] at hp1
        omega
      have hc1 : q.parts.card = 1 := by omega
      obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hc1
      have ha5 : a = 5 := by have hs := q.parts_sum; rw [ha] at hs; simpa using hs
      ext1; rw [ha, ha5, hp₅_parts]
    · rintro rfl; rw [isSpecialPartition_iff]; intro i hi; rw [hp₅_RL] at hi; simp at hi
  have htrue_cnt : specialTrueBlockCount p₅ = 2 := by
    rw [specialTrueBlockCount_def]
    have h1 : (Finset.univ.filter fun i : Fin (YoungDiagram.ofPartition p₅).rowLens.length ↦
        (YoungDiagram.ofPartition p₅).rowLens[i.1] % 2 = 1 ∧
          3 ≤ (YoungDiagram.ofPartition p₅).rowLens[i.1]).card = 1 := by simp [hp₅_RL]
    have h2 : (Finset.univ.filter fun i : Fin (YoungDiagram.ofPartition p₅).rowLens.length ↦
        if h : i.1 + 1 < (YoungDiagram.ofPartition p₅).rowLens.length then
          ((YoungDiagram.ofPartition p₅).rowLens[i.1 + 1] + 1) / 2 + 3 ≤
            (YoungDiagram.ofPartition p₅).rowLens[i.1] / 2
        else 4 ≤ (YoungDiagram.ofPartition p₅).rowLens[i.1]).card = 1 := by simp [hp₅_RL]
    omega
  have hgap_cnt : specialGapCount p₅ = 1 := by rw [specialGapCount_def]; simp [hp₅_RL]
  have hb5 : basis2ModCount 5 = 4 := by
    rw [theorem_11_repaired_count, hset, Finset.sum_singleton, htrue_cnt]; decide
  have hpr5 : (∑ q ∈ Finset.univ.filter (fun q : Nat.Partition 5 ↦ IsSpecialPartition q),
      2 ^ specialGapCount q) = 2 := by
    rw [hset, Finset.sum_singleton, hgap_cnt]; rfl
  exact ⟨hb5, hpr5, by omega⟩

/-- Counterexample in the opposite direction at $n = 7$: the special partition $\tilde\pi = (6, 1)$
has literal gap count `specialGapCount = 1` (since $6 - 1 = 5 > 4$), whereas its corresponding
primary partition $(4, 3)$ has empty right arm (`specialTrueBlockCount = 0`). -/
theorem erratum_thm_11_seven_gap_counterexample :
    ∃ q : Nat.Partition 7,
      IsSpecialPartition q ∧ specialGapCount q = 1 ∧ specialTrueBlockCount q = 0 := by
  let q : Nat.Partition 7 :=
    { parts := ([6, 1] : List ℕ)
      parts_pos := by
        intro x hx
        simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> omega
      parts_sum := by simp }
  have hRL : (YoungDiagram.ofPartition q).rowLens = [6, 1] := by
    rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts]
    have hsorted : ([6, 1] : List ℕ).SortedGE := by rw [List.sortedGE_iff_pairwise]; simp
    have hperm : (q.parts.sort (· ≥ ·)).Perm [6, 1] :=
      Multiset.coe_eq_coe.mp (Multiset.sort_eq q.parts (· ≥ ·))
    exact hperm.eq_of_pairwise (fun a _ b _ hab hba ↦ le_antisymm hba hab)
      (Multiset.pairwise_sort _ _) (List.sortedGE_iff_pairwise.mp hsorted)
  refine ⟨q, ?_, ?_, ?_⟩
  · rw [isSpecialPartition_iff]
    intro i hi
    have hi0 : i = 0 := by rw [hRL] at hi; simp at hi; omega
    subst hi0
    have hg0 : (YoungDiagram.ofPartition q).rowLens[0] = 6 := by simp [hRL]
    have hg1 : (YoungDiagram.ofPartition q).rowLens[1] = 1 := by simp [hRL]
    simp only [Nat.zero_add]; omega
  · rw [specialGapCount_def]
    have hlen : (YoungDiagram.ofPartition q).rowLens.length = 2 := by simp [hRL]
    have h0lt : 0 < (YoungDiagram.ofPartition q).rowLens.length := by rw [hlen]; decide
    have h1lt : 1 < (YoungDiagram.ofPartition q).rowLens.length := by rw [hlen]; decide
    rw [Finset.card_eq_one]
    refine ⟨⟨0, h0lt⟩, ?_⟩
    ext idx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases (show idx.1 = 0 ∨ idx.1 = 1 by omega) with h0 | h1
    · have hi : idx = ⟨0, h0lt⟩ := Fin.ext h0
      rw [hi]; dsimp only; simp only [h1lt, ↓reduceDIte]
      have hg0 : (YoungDiagram.ofPartition q).rowLens[0] = 6 := by simp [hRL]
      have hg1 : (YoungDiagram.ofPartition q).rowLens[1] = 1 := by simp [hRL]
      rw [hg0, hg1]; exact ⟨fun _ ↦ True.intro, fun _ ↦ by decide⟩
    · have hi : idx = ⟨1, h1lt⟩ := Fin.ext h1
      have hne : (⟨1, h1lt⟩ : Fin (YoungDiagram.ofPartition q).rowLens.length) ≠ ⟨0, h0lt⟩ := by
        intro he; have := congrArg Fin.val he; simp at this
      rw [hi]; dsimp only
      have hnot : ¬ (1 + 1 < (YoungDiagram.ofPartition q).rowLens.length) := by omega
      simp only [hnot, ↓reduceDIte]
      have hg1 : (YoungDiagram.ofPartition q).rowLens[1] = 1 := by simp [hRL]
      rw [hg1]; exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h hne⟩
  · rw [specialTrueBlockCount_def]
    have hlen : (YoungDiagram.ofPartition q).rowLens.length = 2 := by simp [hRL]
    have hA : (Finset.univ.filter fun i : Fin (YoungDiagram.ofPartition q).rowLens.length ↦
        (YoungDiagram.ofPartition q).rowLens[i.1] % 2 = 1 ∧
          3 ≤ (YoungDiagram.ofPartition q).rowLens[i.1]).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro idx _
      rcases (show idx.1 = 0 ∨ idx.1 = 1 by omega) with h0 | h1
      · have hg0 : (YoungDiagram.ofPartition q).rowLens[idx.1] = 6 := by simp [h0, hRL]
        rw [hg0]; decide
      · have hg1 : (YoungDiagram.ofPartition q).rowLens[idx.1] = 1 := by simp [h1, hRL]
        rw [hg1]; decide
    have hB : (Finset.univ.filter fun i : Fin (YoungDiagram.ofPartition q).rowLens.length ↦
        if h : i.1 + 1 < (YoungDiagram.ofPartition q).rowLens.length then
          ((YoungDiagram.ofPartition q).rowLens[i.1 + 1] + 1) / 2 + 3 ≤
            (YoungDiagram.ofPartition q).rowLens[i.1] / 2
        else 4 ≤ (YoungDiagram.ofPartition q).rowLens[i.1]).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro idx _
      rcases (show idx.1 = 0 ∨ idx.1 = 1 by omega) with h0 | h1
      · have hlt : idx.1 + 1 < (YoungDiagram.ofPartition q).rowLens.length := by omega
        simp only [hlt, ↓reduceDIte]
        have hg0 : (YoungDiagram.ofPartition q).rowLens[idx.1] = 6 := by simp [h0, hRL]
        have hg1 : (YoungDiagram.ofPartition q).rowLens[idx.1 + 1] = 1 := by simp [h0, hRL]
        rw [hg0, hg1]; decide
      · have hlt : ¬ (idx.1 + 1 < (YoungDiagram.ofPartition q).rowLens.length) := by omega
        simp only [hlt, ↓reduceDIte]
        have hg1 : (YoungDiagram.ofPartition q).rowLens[idx.1] = 1 := by simp [h1, hRL]
        rw [hg1]; decide
    omega

end Papers.arxiv_2507_14734
