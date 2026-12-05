module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Illych Álvarez, Antoni López-Martínez,
   "Li-Yorke chaos on fuzzy dynamical systems", arXiv:2510.20240 (v2),
   https://arxiv.org/abs/2510.20240v2, DOI: https://doi.org/10.1016/j.ins.2026.123527. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2510_20240.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Chaos Hierarchy Implications, Orbit-Distance Transfers, and Bounded MLY/DC2 Equivalence

This module proves the implication chains among the seven chaos types of Section 2.1, the exact and
$\min(\cdot, c)$-truncated orbit-distance transfer lemmas, and Lemma 2.1
of *Li-Yorke chaos on fuzzy dynamical systems* by Illych Álvarez and Antoni López-Martínez
(`arXiv:2510.20240v2`).

## Main declarations

- **Hierarchy and distinctness**: implication chains `DC1 → DC1½ → DC2 → DC2½ → DC3`, `DC2½ → LY`,
  `MLY → LY`, and `U-* → *` across pair, scrambled-set, and chaotic levels, and distinctness
  (`x ≠ y`) for all seven pair classes.
- **Orbit-distance transfer**: `image_pairwise_and_uncountable_of_inj`, `isPair_iff_of_dist_eq`,
  `lowerDistFun_of_dist_eq_min`, `upperDistFun_of_dist_eq_min`, and `*_of_dist_eq_min` modulus
  transfer lemmas.
- **Bounded-orbit MLY/DC2 equivalence**: `IsMeanLiYorkeModulusPair.isDC2ModulusPair`,
  `IsDC2ModulusPair.isMeanLiYorkeModulusPair`, `isMeanLiYorkePair_iff_isDC2Pair`,
  `isMeanLiYorkeChaotic_iff_isDC2Chaotic`, `isUniformMeanLiYorkeChaotic_iff_isUniformDC2Chaotic`.

## Source correspondence

Corresponds to `arXiv:2510.20240v2`
(`2026_07_14_arXiv_Li-Yorke_fuzzy.tex`):
- Section 2.1 (`\label{SubSec_2.1:LY.MLY.DC}`, lines 262, 325): hierarchy implications.
- Section 2.1 (`\label{Lem:MLYC<->DC2}`,
  lines 327–358): equivalence between mean Li-Yorke pairs/chaos and type-2 distributional
  pairs/chaos under bounded iterate distances.

## Formalization Notes

- In `\label{Lem:MLYC<->DC2}` (line 328 of `arXiv:2510.20240v2`), the hypothesis states that
  $\{d(f^j(x), f^j(x)) \mid j \in \mathbb{N}\}$ is bounded by $r > 0$. Since
  $d(f^j(x), f^j(x)) = 0$ identically, that literal set is bounded by every $r > 0$ (as witnessed
  on `ExaTwoPoint` by `not_isDC2Pair_exaTwoMap_zero_one` in `EndographCounterexamples.lean`).
  Equation `\label{eq:delta.n.r.M<D}` on line 343 of the proof and the applications in Section 3 use
  the pairwise iterate bound $d(f^j(x), f^j(y)) \le r$ for all $j \ge 1$, which is assumed in
  `IsMeanLiYorkeModulusPair.isDC2ModulusPair`, `IsDC2ModulusPair.isMeanLiYorkeModulusPair`, and
  `isMeanLiYorkePair_iff_isDC2Pair`.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2510_20240

section HierarchyAndDistinctness

variable {X : Type*} [MetricSpace X]

/-- Every MLY $\varepsilon$-pair is a LY $\varepsilon$-pair. -/
theorem IsMeanLiYorkeModulusPair.isLiYorkeModulusPair {f : X → X} {ε : ℝ} {x y : X}
    (h : IsMeanLiYorkeModulusPair f ε x y) : IsLiYorkeModulusPair f ε x y :=
  ⟨h.1, le_antisymm (h.2.1 ▸ proximalLimInf_le_meanLimInf f x y) bot_le,
    h.2.2.trans (meanLimSup_le_asymptoticLimSup f x y)⟩

/-- Every MLY pair is a LY pair. -/
theorem IsMeanLiYorkePair.isLiYorkePair {f : X → X} {x y : X} (h : IsMeanLiYorkePair f x y) :
    IsLiYorkePair f x y :=
  let ⟨ε, hε⟩ := isMeanLiYorkePair_iff_exists_modulus.mp h
  isLiYorkePair_iff_exists_modulus.mpr ⟨ε, hε.isLiYorkeModulusPair⟩

/-- Every D1 $\varepsilon$-pair is a D1½ pair. -/
theorem IsDC1ModulusPair.isDC1HalfPair {f : X → X} {ε : ℝ} {x y : X}
    (h : IsDC1ModulusPair f ε x y) : IsDC1HalfPair f x y := by
  refine ⟨Metric.tendsto_nhdsWithin_nhds.mpr fun η hη ↦ ⟨ε, h.1, fun {δ} hδ hlt ↦ ?_⟩, h.2.2⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hδ] at hlt
  have hle := (lowerDistFun_mono f x y hlt.le).trans h.2.1.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (lowerDistFun_nonneg f x y δ)]
  exact (le_antisymm hle (lowerDistFun_nonneg f x y δ)).symm ▸ hη

/-- Every D1 pair is a D1½ pair. -/
theorem IsDC1Pair.isDC1HalfPair {f : X → X} {x y : X} (h : IsDC1Pair f x y) : IsDC1HalfPair f x y :=
  let ⟨_, hmod⟩ := h; hmod.isDC1HalfPair

/-- Every D1½ pair is a D2 pair. -/
theorem IsDC1HalfPair.isDC2Pair {f : X → X} {x y : X} (h : IsDC1HalfPair f x y) :
    IsDC2Pair f x y := by
  refine isDC2Pair_iff_lt_one_and_eq_one.mpr ⟨?_, h.2⟩
  obtain ⟨δ₀, hδ₀, hlt⟩ := Metric.tendsto_nhdsWithin_nhds.mp h.1 1 zero_lt_one
  refine ⟨δ₀ / 2, half_pos hδ₀, ?_⟩
  have hd := hlt (half_pos hδ₀)
    (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ₀)]; exact half_lt_self hδ₀)
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg (lowerDistFun_nonneg f x y (δ₀ / 2))] at hd

/-- Every D2 $\varepsilon$-pair is a D2½ $(\varepsilon, 1 - \varepsilon / 2)$-pair. -/
theorem IsDC2ModulusPair.isDC2HalfModulusPair {f : X → X} {ε : ℝ} {x y : X}
    (h : IsDC2ModulusPair f ε x y) : IsDC2HalfModulusPair f ε (1 - ε / 2) x y :=
  ⟨h.1, by linarith [h.2.1], fun δ hδ hδε ↦
    ⟨lt_of_le_of_lt ((lowerDistFun_mono f x y hδε).trans h.2.2.1) (by linarith [h.1]),
      by rw [h.2.2.2 δ hδ]; linarith [h.1]⟩⟩

/-- Every D2 pair is a D2½ pair. -/
theorem IsDC2Pair.isDC2HalfPair {f : X → X} {x y : X} (h : IsDC2Pair f x y) : IsDC2HalfPair f x y :=
  let ⟨ε, hmod⟩ := h; ⟨ε, 1 - ε / 2, hmod.isDC2HalfModulusPair⟩

/-- Every D2½ $(\varepsilon, c)$-pair is a D3 $(0, \varepsilon)$-pair. -/
theorem IsDC2HalfModulusPair.isDC3ModulusPair {f : X → X} {ε c : ℝ} {x y : X}
    (h : IsDC2HalfModulusPair f ε c x y) : IsDC3ModulusPair f 0 ε x y :=
  ⟨le_rfl, h.1, fun δ h0 hδ ↦ (h.2.2 δ h0 hδ.le).1.trans (h.2.2 δ h0 hδ.le).2⟩

/-- Every D2½ pair is a D3 pair. -/
theorem IsDC2HalfPair.isDC3Pair {f : X → X} {x y : X} (h : IsDC2HalfPair f x y) : IsDC3Pair f x y :=
  let ⟨ε, _, hmod⟩ := h; ⟨0, ε, hmod.isDC3ModulusPair⟩

/-- Every D2½ $(\varepsilon, c)$-pair is a LY $\varepsilon$-pair. -/
theorem IsDC2HalfModulusPair.isLiYorkeModulusPair {f : X → X} {ε c : ℝ} {x y : X}
    (h : IsDC2HalfModulusPair f ε c x y) : IsLiYorkeModulusPair f ε x y := by
  refine ⟨h.1, proximalLimInf_eq_zero_iff.mpr fun δ hδ ↦ ?_,
    (ofReal_le_asymptoticLimSup_iff h.1.le).mpr fun δ hδε ↦ ?_⟩
  · have hpos : 0 < upperDistFun f x y δ :=
      lt_of_lt_of_le (h.2.1.trans (h.2.2 (min δ ε) (lt_min hδ h.1) (min_le_right _ _)).2)
        (upperDistFun_mono f x y (min_le_left _ _))
    have hinf := Dynamics.infinite_of_upperNaturalDensity_pos hpos
    exact Filter.frequently_atTop.mpr fun N ↦ let ⟨n, hn, hN⟩ := hinf.exists_gt N; ⟨n, hN.le, hn.2⟩
  · rcases lt_or_ge δ 0 with hδ0 | hδ0
    · exact Filter.Frequently.of_forall fun n ↦ hδ0.trans_le dist_nonneg
    · set δ' : ℝ := (δ + ε) / 2
      have hδ'_def : δ' = (δ + ε) / 2 := rfl
      have hδ'_pos : 0 < δ' := by linarith [h.1]
      have hδ'_le : δ' ≤ ε := by linarith [h.1]
      have hδ_lt : δ < δ' := by linarith [h.1]
      have hlower := (h.2.2 δ' hδ'_pos hδ'_le).1
      have hupper := (h.2.2 δ' hδ'_pos hδ'_le).2
      have hc1 : c < 1 := lt_of_lt_of_le hupper (upperDistFun_le_one f x y δ')
      have hdens : 0 < Dynamics.upperNaturalDensity
          {j : ℕ | 1 ≤ j ∧ δ' ≤ dist (f^[j] x) (f^[j] y)} := by
        rw [upperNaturalDensity_ge_dist_eq_one_sub_lowerDistFun]; linarith
      have hinf := Dynamics.infinite_of_upperNaturalDensity_pos hdens
      exact Filter.frequently_atTop.mpr fun N ↦
        let ⟨n, hn, hN⟩ := hinf.exists_gt N; ⟨n, hN.le, lt_of_lt_of_le hδ_lt hn.2⟩

/-- Every D2½ pair is a LY pair. -/
theorem IsDC2HalfPair.isLiYorkePair {f : X → X} {x y : X} (h : IsDC2HalfPair f x y) :
    IsLiYorkePair f x y :=
  let ⟨ε, _, hmod⟩ := h; isLiYorkePair_iff_exists_modulus.mpr ⟨ε, hmod.isLiYorkeModulusPair⟩

/-- Scrambled-set hierarchy implications across all seven chaos types and uniform variants. -/
theorem IsUniformLiYorkeScrambledSet.isLiYorkeScrambledSet {f : X → X} {ε : ℝ} {S : Set X}
    (h : IsUniformLiYorkeScrambledSet f ε S) : IsLiYorkeScrambledSet f S :=
  fun _ hx _ hy hne ↦ isLiYorkePair_iff_exists_modulus.mpr ⟨ε, h.2 hx hy hne⟩
theorem IsUniformMeanLiYorkeScrambledSet.isMeanLiYorkeScrambledSet {f : X → X} {ε : ℝ} {S : Set X}
    (h : IsUniformMeanLiYorkeScrambledSet f ε S) : IsMeanLiYorkeScrambledSet f S :=
  fun _ hx _ hy hne ↦ isMeanLiYorkePair_iff_exists_modulus.mpr ⟨ε, h.2 hx hy hne⟩
theorem IsMeanLiYorkeScrambledSet.isLiYorkeScrambledSet {f : X → X} {S : Set X}
    (h : IsMeanLiYorkeScrambledSet f S) : IsLiYorkeScrambledSet f S :=
  fun _ hx _ hy hne ↦ (h hx hy hne).isLiYorkePair
theorem IsUniformMeanLiYorkeScrambledSet.isUniformLiYorkeScrambledSet {f : X → X} {ε : ℝ}
    {S : Set X} (h : IsUniformMeanLiYorkeScrambledSet f ε S) :
    IsUniformLiYorkeScrambledSet f ε S :=
  ⟨h.1, fun _ hx _ hy hne ↦ (h.2 hx hy hne).isLiYorkeModulusPair⟩
theorem IsUniformDC1ScrambledSet.isDC1ScrambledSet {f : X → X} {ε : ℝ} {S : Set X}
    (h : IsUniformDC1ScrambledSet f ε S) : IsDC1ScrambledSet f S :=
  fun _ hx _ hy hne ↦ ⟨ε, h.2 hx hy hne⟩
theorem IsUniformDC1ScrambledSet.isUniformDC1HalfScrambledSet {f : X → X} {ε : ℝ} {S : Set X}
    (h : IsUniformDC1ScrambledSet f ε S) : IsUniformDC1HalfScrambledSet f S := by
  refine ⟨fun _ hx _ hy hne ↦ (h.2 hx hy hne).isDC1HalfPair, fun η hη ↦ ⟨ε, h.1, ?_⟩⟩
  intro δ _ hδε x hx y hy hne
  have hle := (lowerDistFun_mono f x y hδε.le).trans (h.2 hx hy hne).2.1.le
  exact (le_antisymm hle (lowerDistFun_nonneg f x y δ)).symm ▸ hη
theorem IsDC1ScrambledSet.isDC1HalfScrambledSet {f : X → X} {S : Set X}
    (h : IsDC1ScrambledSet f S) : IsDC1HalfScrambledSet f S :=
  fun _ hx _ hy hne ↦ (h hx hy hne).isDC1HalfPair
theorem IsUniformDC1HalfScrambledSet.isDC1HalfScrambledSet {f : X → X} {S : Set X}
    (h : IsUniformDC1HalfScrambledSet f S) : IsDC1HalfScrambledSet f S := h.1
theorem IsUniformDC1HalfScrambledSet.exists_isUniformDC2ScrambledSet {f : X → X} {S : Set X}
    (h : IsUniformDC1HalfScrambledSet f S) : ∃ ε, IsUniformDC2ScrambledSet f ε S := by
  obtain ⟨δ₀, hδ₀, hlt⟩ := h.2 (1 / 2) (by norm_num)
  let ε := min (δ₀ / 2) (1 / 2); have hε_pos : 0 < ε := lt_min (half_pos hδ₀) (by norm_num)
  refine ⟨ε, hε_pos, le_trans (min_le_right _ _) (by norm_num), fun x hx y hy hne ↦ ?_⟩
  have h1 := hlt ε hε_pos (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀)) hx hy hne
  have h2 : ε ≤ 1 / 2 := min_le_right _ _
  exact ⟨hε_pos, le_trans h2 (by norm_num), by linarith, (h.1 hx hy hne).2⟩
theorem IsDC1HalfScrambledSet.isDC2ScrambledSet {f : X → X} {S : Set X}
    (h : IsDC1HalfScrambledSet f S) : IsDC2ScrambledSet f S :=
  fun _ hx _ hy hne ↦ (h hx hy hne).isDC2Pair
theorem IsUniformDC2ScrambledSet.isDC2ScrambledSet {f : X → X} {ε : ℝ} {S : Set X}
    (h : IsUniformDC2ScrambledSet f ε S) : IsDC2ScrambledSet f S :=
  fun _ hx _ hy hne ↦ ⟨ε, h.2.2 hx hy hne⟩
theorem IsUniformDC2ScrambledSet.isUniformDC2HalfScrambledSet {f : X → X} {ε : ℝ} {S : Set X}
    (h : IsUniformDC2ScrambledSet f ε S) : IsUniformDC2HalfScrambledSet f ε (1 - ε / 2) S :=
  ⟨h.1, by linarith [h.2.1], fun _ hx _ hy hne ↦ (h.2.2 hx hy hne).isDC2HalfModulusPair⟩
theorem IsDC2ScrambledSet.isDC2HalfScrambledSet {f : X → X} {S : Set X}
    (h : IsDC2ScrambledSet f S) : IsDC2HalfScrambledSet f S :=
  fun _ hx _ hy hne ↦ (h hx hy hne).isDC2HalfPair
theorem IsUniformDC2HalfScrambledSet.isDC2HalfScrambledSet {f : X → X} {ε c : ℝ} {S : Set X}
    (h : IsUniformDC2HalfScrambledSet f ε c S) : IsDC2HalfScrambledSet f S :=
  fun _ hx _ hy hne ↦ ⟨ε, c, h.2.2 hx hy hne⟩
theorem IsUniformDC2HalfScrambledSet.isUniformDC3ScrambledSet {f : X → X} {ε c : ℝ} {S : Set X}
    (h : IsUniformDC2HalfScrambledSet f ε c S) : IsUniformDC3ScrambledSet f 0 ε S :=
  ⟨le_rfl, h.1, fun _ hx _ hy hne ↦ (h.2.2 hx hy hne).isDC3ModulusPair⟩
theorem IsDC2HalfScrambledSet.isDC3ScrambledSet {f : X → X} {S : Set X}
    (h : IsDC2HalfScrambledSet f S) : IsDC3ScrambledSet f S :=
  fun _ hx _ hy hne ↦ (h hx hy hne).isDC3Pair
theorem IsUniformDC2HalfScrambledSet.isUniformLiYorkeScrambledSet {f : X → X} {ε c : ℝ}
    {S : Set X} (h : IsUniformDC2HalfScrambledSet f ε c S) :
    IsUniformLiYorkeScrambledSet f ε S :=
  ⟨h.1, fun _ hx _ hy hne ↦ (h.2.2 hx hy hne).isLiYorkeModulusPair⟩
theorem IsDC2HalfScrambledSet.isLiYorkeScrambledSet {f : X → X} {S : Set X}
    (h : IsDC2HalfScrambledSet f S) : IsLiYorkeScrambledSet f S :=
  fun _ hx _ hy hne ↦ (h hx hy hne).isLiYorkePair
theorem IsUniformDC3ScrambledSet.isDC3ScrambledSet {f : X → X} {a b : ℝ} {S : Set X}
    (h : IsUniformDC3ScrambledSet f a b S) : IsDC3ScrambledSet f S :=
  fun _ hx _ hy hne ↦ ⟨a, b, h.2.2 hx hy hne⟩

/-- Chaotic-system hierarchy implications: `DC1 → DC1½ → DC2 → DC2½ → DC3`, `DC2½ → LY`,
`MLY → LY`, and `U-* → *`. -/
theorem IsMeanLiYorkeChaotic.isLiYorkeChaotic {f : X → X} (h : IsMeanLiYorkeChaotic f) :
    IsLiYorkeChaotic f := let ⟨S, hcnt, hscr⟩ := h; ⟨S, hcnt, hscr.isLiYorkeScrambledSet⟩
theorem IsUniformMeanLiYorkeChaotic.isUniformLiYorkeChaotic {f : X → X}
    (h : IsUniformMeanLiYorkeChaotic f) : IsUniformLiYorkeChaotic f :=
  let ⟨ε, S, hcnt, hscr⟩ := h; ⟨ε, S, hcnt, hscr.isUniformLiYorkeScrambledSet⟩
theorem IsDC1Chaotic.isDC1HalfChaotic {f : X → X} (h : IsDC1Chaotic f) : IsDC1HalfChaotic f :=
  let ⟨S, hcnt, hscr⟩ := h; ⟨S, hcnt, hscr.isDC1HalfScrambledSet⟩
theorem IsUniformDC1Chaotic.isUniformDC1HalfChaotic {f : X → X}
    (h : IsUniformDC1Chaotic f) : IsUniformDC1HalfChaotic f :=
  let ⟨_, S, hcnt, hscr⟩ := h; ⟨S, hcnt, hscr.isUniformDC1HalfScrambledSet⟩
theorem IsDC1HalfChaotic.isDC2Chaotic {f : X → X} (h : IsDC1HalfChaotic f) : IsDC2Chaotic f :=
  let ⟨S, hcnt, hscr⟩ := h; ⟨S, hcnt, hscr.isDC2ScrambledSet⟩
theorem IsUniformDC1HalfChaotic.isUniformDC2Chaotic {f : X → X}
    (h : IsUniformDC1HalfChaotic f) : IsUniformDC2Chaotic f :=
  let ⟨S, hcnt, hscr⟩ := h; let ⟨ε, h2⟩ := hscr.exists_isUniformDC2ScrambledSet; ⟨ε, S, hcnt, h2⟩
theorem IsDC2Chaotic.isDC2HalfChaotic {f : X → X} (h : IsDC2Chaotic f) : IsDC2HalfChaotic f :=
  let ⟨S, hcnt, hscr⟩ := h; ⟨S, hcnt, hscr.isDC2HalfScrambledSet⟩
theorem IsUniformDC2Chaotic.isUniformDC2HalfChaotic {f : X → X}
    (h : IsUniformDC2Chaotic f) : IsUniformDC2HalfChaotic f :=
  let ⟨ε, S, hcnt, hscr⟩ := h; ⟨ε, 1 - ε / 2, S, hcnt, hscr.isUniformDC2HalfScrambledSet⟩
theorem IsDC2HalfChaotic.isDC3Chaotic {f : X → X} (h : IsDC2HalfChaotic f) : IsDC3Chaotic f :=
  let ⟨S, hcnt, hscr⟩ := h; ⟨S, hcnt, hscr.isDC3ScrambledSet⟩
theorem IsUniformDC2HalfChaotic.isUniformDC3Chaotic {f : X → X}
    (h : IsUniformDC2HalfChaotic f) : IsUniformDC3Chaotic f :=
  let ⟨_, _, S, hcnt, hscr⟩ := h; ⟨0, _, S, hcnt, hscr.isUniformDC3ScrambledSet⟩
theorem IsDC2HalfChaotic.isLiYorkeChaotic {f : X → X} (h : IsDC2HalfChaotic f) :
    IsLiYorkeChaotic f := let ⟨S, hcnt, hscr⟩ := h; ⟨S, hcnt, hscr.isLiYorkeScrambledSet⟩
theorem IsUniformDC2HalfChaotic.isUniformLiYorkeChaotic {f : X → X}
    (h : IsUniformDC2HalfChaotic f) : IsUniformLiYorkeChaotic f :=
  let ⟨ε, _, S, hcnt, hscr⟩ := h; ⟨ε, S, hcnt, hscr.isUniformLiYorkeScrambledSet⟩
theorem IsUniformLiYorkeChaotic.isLiYorkeChaotic {f : X → X} (h : IsUniformLiYorkeChaotic f) :
    IsLiYorkeChaotic f := let ⟨_, S, hcnt, hscr⟩ := h; ⟨S, hcnt, hscr.isLiYorkeScrambledSet⟩
theorem IsUniformMeanLiYorkeChaotic.isMeanLiYorkeChaotic {f : X → X}
    (h : IsUniformMeanLiYorkeChaotic f) : IsMeanLiYorkeChaotic f :=
  let ⟨_, S, hcnt, hscr⟩ := h; ⟨S, hcnt, hscr.isMeanLiYorkeScrambledSet⟩
theorem IsUniformDC1Chaotic.isDC1Chaotic {f : X → X} (h : IsUniformDC1Chaotic f) : IsDC1Chaotic f :=
  let ⟨_, S, hcnt, hscr⟩ := h; ⟨S, hcnt, hscr.isDC1ScrambledSet⟩
theorem IsUniformDC1HalfChaotic.isDC1HalfChaotic {f : X → X}
    (h : IsUniformDC1HalfChaotic f) : IsDC1HalfChaotic f :=
  let ⟨S, hcnt, hscr⟩ := h; ⟨S, hcnt, hscr.isDC1HalfScrambledSet⟩
theorem IsUniformDC2Chaotic.isDC2Chaotic {f : X → X} (h : IsUniformDC2Chaotic f) : IsDC2Chaotic f :=
  let ⟨_, S, hcnt, hscr⟩ := h; ⟨S, hcnt, hscr.isDC2ScrambledSet⟩
theorem IsUniformDC2HalfChaotic.isDC2HalfChaotic {f : X → X}
    (h : IsUniformDC2HalfChaotic f) : IsDC2HalfChaotic f :=
  let ⟨_, _, S, hcnt, hscr⟩ := h; ⟨S, hcnt, hscr.isDC2HalfScrambledSet⟩
theorem IsUniformDC3Chaotic.isDC3Chaotic {f : X → X} (h : IsUniformDC3Chaotic f) : IsDC3Chaotic f :=
  let ⟨_, _, S, hcnt, hscr⟩ := h; ⟨S, hcnt, hscr.isDC3ScrambledSet⟩

/-- Distinctness of points in any LY, MLY, or D1..D3 pair. -/
theorem IsLiYorkePair.ne {f : X → X} {x y : X} (h : IsLiYorkePair f x y) : x ≠ y := by
  rintro rfl; simp [isLiYorkePair_iff] at h
theorem IsMeanLiYorkePair.ne {f : X → X} {x y : X} (h : IsMeanLiYorkePair f x y) : x ≠ y :=
  h.isLiYorkePair.ne
theorem IsDC3Pair.ne {f : X → X} {x y : X} (h : IsDC3Pair f x y) : x ≠ y := by
  rintro rfl; obtain ⟨a, b, ha, hab, hlt⟩ := h
  have h1 := hlt ((a + b) / 2) (by linarith) (by linarith)
  rw [lowerDistFun_self_of_pos f x (by linarith), upperDistFun_self_of_pos f x (by linarith)] at h1
  exact lt_irrefl 1 h1
theorem IsDC1Pair.ne {f : X → X} {x y : X} (h : IsDC1Pair f x y) : x ≠ y :=
  h.isDC1HalfPair.isDC2Pair.isDC2HalfPair.isDC3Pair.ne
theorem IsDC1HalfPair.ne {f : X → X} {x y : X} (h : IsDC1HalfPair f x y) : x ≠ y :=
  h.isDC2Pair.isDC2HalfPair.isDC3Pair.ne
theorem IsDC2Pair.ne {f : X → X} {x y : X} (h : IsDC2Pair f x y) : x ≠ y :=
  h.isDC2HalfPair.isDC3Pair.ne
theorem IsDC2HalfPair.ne {f : X → X} {x y : X} (h : IsDC2HalfPair f x y) : x ≠ y :=
  h.isDC3Pair.ne

end HierarchyAndDistinctness

section OrbitDistanceTransfer

/-- Helper lifting an injective map preserving pairwise orbit conditions to image scrambled sets
and uncountability. -/
theorem image_pairwise_and_uncountable_of_inj {X Y : Type*} {ι : X → Y} {S : Set X}
    {P : X → X → Prop} {Q : Y → Y → Prop} (hinj : Function.Injective ι)
    (hpq : ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → x ≠ y → P x y → Q (ι x) (ι y)) :
    (S.Pairwise P → (ι '' S).Pairwise Q) ∧ (¬ S.Countable → ¬ (ι '' S).Countable) :=
  ⟨fun hP _ hx' _ hy' hne ↦ by
      rcases hx' with ⟨x, hx, rfl⟩
      rcases hy' with ⟨y, hy, rfl⟩
      exact hpq hx hy (fun heq ↦ hne (congrArg ι heq))
        (hP hx hy (fun heq ↦ hne (congrArg ι heq))),
    fun hcnt himg ↦ hcnt ((himg.preimage hinj).mono (Set.subset_preimage_image ι S))⟩

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Transfer of all asymptotic functionals when two orbits have identical iterate distances. -/
lemma functionals_congr_of_dist_eq {f : X → X} {g : Y → Y} {x y : X} {x' y' : Y}
    (hdist : ∀ n : ℕ, dist (g^[n] x') (g^[n] y') = dist (f^[n] x) (f^[n] y)) :
    proximalLimInf g x' y' = proximalLimInf f x y ∧
      asymptoticLimSup g x' y' = asymptoticLimSup f x y ∧
      meanLimInf g x' y' = meanLimInf f x y ∧
      meanLimSup g x' y' = meanLimSup f x y ∧
      (∀ δ, lowerDistFun g x' y' δ = lowerDistFun f x y δ) ∧
      (∀ δ, upperDistFun g x' y' δ = upperDistFun f x y δ) := by
  have hedist : ∀ n : ℕ, edist (g^[n] x') (g^[n] y') = edist (f^[n] x) (f^[n] y) :=
    fun n ↦ by rw [edist_dist, edist_dist, hdist n]
  have hm : meanCesaroEdist g x' y' = meanCesaroEdist f x y :=
    funext fun n ↦ by simp only [meanCesaroEdist_def, hedist]
  exact ⟨by simp only [proximalLimInf_def, hedist], by simp only [asymptoticLimSup_def, hedist],
    by rw [meanLimInf_def, meanLimInf_def, hm], by rw [meanLimSup_def, meanLimSup_def, hm],
    fun δ ↦ by simp only [lowerDistFun_def, hdist],
    fun δ ↦ by simp only [upperDistFun_def, hdist]⟩

/-- Pairwise transfer of all 13 pair/modulus predicates under identical iterate distances. -/
theorem isPair_iff_of_dist_eq {f : X → X} {g : Y → Y} {x y : X} {x' y' : Y}
    (hdist : ∀ n : ℕ, dist (g^[n] x') (g^[n] y') = dist (f^[n] x) (f^[n] y)) :
    (∀ ε, IsLiYorkeModulusPair g ε x' y' ↔ IsLiYorkeModulusPair f ε x y) ∧
      (IsLiYorkePair g x' y' ↔ IsLiYorkePair f x y) ∧
      (∀ ε, IsMeanLiYorkeModulusPair g ε x' y' ↔ IsMeanLiYorkeModulusPair f ε x y) ∧
      (IsMeanLiYorkePair g x' y' ↔ IsMeanLiYorkePair f x y) ∧
      (∀ ε, IsDC1ModulusPair g ε x' y' ↔ IsDC1ModulusPair f ε x y) ∧
      (IsDC1Pair g x' y' ↔ IsDC1Pair f x y) ∧
      (IsDC1HalfPair g x' y' ↔ IsDC1HalfPair f x y) ∧
      (∀ ε, IsDC2ModulusPair g ε x' y' ↔ IsDC2ModulusPair f ε x y) ∧
      (IsDC2Pair g x' y' ↔ IsDC2Pair f x y) ∧
      (∀ ε c, IsDC2HalfModulusPair g ε c x' y' ↔ IsDC2HalfModulusPair f ε c x y) ∧
      (IsDC2HalfPair g x' y' ↔ IsDC2HalfPair f x y) ∧
      (∀ a b, IsDC3ModulusPair g a b x' y' ↔ IsDC3ModulusPair f a b x y) ∧
      (IsDC3Pair g x' y' ↔ IsDC3Pair f x y) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := functionals_congr_of_dist_eq hdist
  have h5' : lowerDistFun g x' y' = lowerDistFun f x y := funext h5
  simp only [isLiYorkeModulusPair_iff, isLiYorkePair_iff, isMeanLiYorkeModulusPair_iff,
    isMeanLiYorkePair_iff, isDC1ModulusPair_iff, isDC1Pair_iff, isDC1HalfPair_iff,
    isDC2ModulusPair_iff, isDC2Pair_iff, isDC2HalfModulusPair_iff, isDC2HalfPair_iff,
    isDC3ModulusPair_iff, isDC3Pair_iff, h1, h2, h3, h4, h5, h5', h6, implies_true, and_self]

/-- Truncating iterate distances at $c$ preserves `lowerDistFun` below $c$ and yields $1$ above
$c$. -/
theorem lowerDistFun_of_dist_eq_min {f : X → X} {g : Y → Y} {x y : X} {x' y' : Y} {c : ℝ}
    (hdist : ∀ n : ℕ, dist (g^[n] x') (g^[n] y') = min (dist (f^[n] x) (f^[n] y)) c) :
    (∀ {δ : ℝ}, δ ≤ c → lowerDistFun g x' y' δ = lowerDistFun f x y δ) ∧
      (∀ {δ : ℝ}, c < δ → lowerDistFun g x' y' δ = 1) := by
  refine ⟨fun {δ} hδ ↦ ?_, fun {δ} hδ ↦ ?_⟩
  · rw [lowerDistFun_def, lowerDistFun_def,
      show {j : ℕ | 1 ≤ j ∧ dist (g^[j] x') (g^[j] y') < δ} =
        {j : ℕ | 1 ≤ j ∧ dist (f^[j] x) (f^[j] y) < δ} from by
        ext j; simp only [Set.mem_ofPred_eq, hdist j, min_lt_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.elim id fun hlt ↦ (not_lt_of_ge hδ hlt).elim⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inl h2⟩⟩]
  · rw [lowerDistFun_def,
      show {j : ℕ | 1 ≤ j ∧ dist (g^[j] x') (g^[j] y') < δ} = Set.Ici 1 from by
        ext j; simp only [Set.mem_ofPred_eq, Set.mem_Ici, hdist j]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (min_le_right _ _).trans_lt hδ⟩⟩,
      lowerNaturalDensity_Ici_one]

/-- Truncating iterate distances at $c$ preserves `upperDistFun` below $c$ and yields $1$ above
$c$. -/
theorem upperDistFun_of_dist_eq_min {f : X → X} {g : Y → Y} {x y : X} {x' y' : Y} {c : ℝ}
    (hdist : ∀ n : ℕ, dist (g^[n] x') (g^[n] y') = min (dist (f^[n] x) (f^[n] y)) c) :
    (∀ {δ : ℝ}, δ ≤ c → upperDistFun g x' y' δ = upperDistFun f x y δ) ∧
      (∀ {δ : ℝ}, c < δ → upperDistFun g x' y' δ = 1) := by
  refine ⟨fun {δ} hδ ↦ ?_, fun {δ} hδ ↦ ?_⟩
  · rw [upperDistFun_def, upperDistFun_def,
      show {j : ℕ | 1 ≤ j ∧ dist (g^[j] x') (g^[j] y') < δ} =
        {j : ℕ | 1 ≤ j ∧ dist (f^[j] x) (f^[j] y) < δ} from by
        ext j; simp only [Set.mem_ofPred_eq, hdist j, min_lt_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.elim id fun hlt ↦ (not_lt_of_ge hδ hlt).elim⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inl h2⟩⟩]
  · rw [upperDistFun_def,
      show {j : ℕ | 1 ≤ j ∧ dist (g^[j] x') (g^[j] y') < δ} = Set.Ici 1 from by
        ext j; simp only [Set.mem_ofPred_eq, Set.mem_Ici, hdist j]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (min_le_right _ _).trans_lt hδ⟩⟩,
      upperNaturalDensity_Ici_one]

/-- Under $\min$-truncation with $c > 0$, `IsLiYorkeModulusPair f ε x y` transfers to
`IsLiYorkeModulusPair g (min ε c) x' y'`. -/
theorem isLiYorkeModulusPair_of_dist_eq_min {f : X → X} {g : Y → Y} {x y : X} {x' y' : Y}
    {ε c : ℝ} (hc : 0 < c)
    (hdist : ∀ n : ℕ, dist (g^[n] x') (g^[n] y') = min (dist (f^[n] x) (f^[n] y)) c)
    (h : IsLiYorkeModulusPair f ε x y) : IsLiYorkeModulusPair g (min ε c) x' y' := by
  refine ⟨lt_min h.1 hc, proximalLimInf_eq_zero_iff.mpr fun δ hδ ↦ ?_,
    (ofReal_le_asymptoticLimSup_iff (lt_min h.1 hc).le).mpr fun δ hδ ↦ ?_⟩
  · exact (proximalLimInf_eq_zero_iff.mp h.2.1 δ hδ).mono fun n hn ↦
      by rw [hdist n]; exact (min_le_left _ _).trans_lt hn
  · exact ((ofReal_le_asymptoticLimSup_iff h.1.le).mp h.2.2 δ
      (lt_of_lt_of_le hδ (min_le_left _ _))).mono fun n hn ↦
      by rw [hdist n]; exact lt_min hn (lt_of_lt_of_le hδ (min_le_right _ _))

/-- Under $\min$-truncation with $c > 0$, `IsDC1ModulusPair f ε x y` transfers to
`IsDC1ModulusPair g (min ε c) x' y'`. -/
theorem isDC1ModulusPair_of_dist_eq_min {f : X → X} {g : Y → Y} {x y : X} {x' y' : Y}
    {ε c : ℝ} (hc : 0 < c)
    (hdist : ∀ n : ℕ, dist (g^[n] x') (g^[n] y') = min (dist (f^[n] x) (f^[n] y)) c)
    (h : IsDC1ModulusPair f ε x y) : IsDC1ModulusPair g (min ε c) x' y' := by
  have hl := (lowerDistFun_of_dist_eq_min hdist).1 (min_le_right ε c)
  have hu := upperDistFun_of_dist_eq_min hdist
  refine ⟨lt_min h.1 hc, ?_, fun δ hδ ↦
    (le_or_gt δ c).elim (fun hδc ↦ (hu.1 hδc).trans (h.2.2 δ hδ)) hu.2⟩
  rw [hl]
  exact le_antisymm ((lowerDistFun_mono f x y (min_le_left _ _)).trans h.2.1.le)
    (lowerDistFun_nonneg _ _ _ _)

/-- Under $\min$-truncation with $c > 0$, `IsDC1HalfPair f x y` transfers to
`IsDC1HalfPair g x' y'`. -/
theorem isDC1HalfPair_of_dist_eq_min {f : X → X} {g : Y → Y} {x y : X} {x' y' : Y} {c : ℝ}
    (hc : 0 < c)
    (hdist : ∀ n : ℕ, dist (g^[n] x') (g^[n] y') = min (dist (f^[n] x) (f^[n] y)) c)
    (h : IsDC1HalfPair f x y) : IsDC1HalfPair g x' y' := by
  have hl := lowerDistFun_of_dist_eq_min hdist
  have hu := upperDistFun_of_dist_eq_min hdist
  refine ⟨Metric.tendsto_nhdsWithin_nhds.mpr fun η hη ↦ ?_,
    fun δ hδ ↦ (le_or_gt δ c).elim (fun hδc ↦ (hu.1 hδc).trans (h.2 δ hδ)) hu.2⟩
  obtain ⟨δ₀, hδ₀, hdist0⟩ := Metric.tendsto_nhdsWithin_nhds.mp h.1 η hη
  refine ⟨min δ₀ c, lt_min hδ₀ hc, fun {δ} hδ hlt ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hδ] at hlt
  rw [hl.1 (lt_of_lt_of_le hlt (min_le_right _ _)).le]
  exact hdist0 hδ
    (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ]; exact lt_of_lt_of_le hlt (min_le_left _ _))

/-- Under $\min$-truncation with $c > 0$, `IsDC2ModulusPair f ε x y` transfers to
`IsDC2ModulusPair g (min ε c) x' y'`. -/
theorem isDC2ModulusPair_of_dist_eq_min {f : X → X} {g : Y → Y} {x y : X} {x' y' : Y}
    {ε c : ℝ} (hc : 0 < c)
    (hdist : ∀ n : ℕ, dist (g^[n] x') (g^[n] y') = min (dist (f^[n] x) (f^[n] y)) c)
    (h : IsDC2ModulusPair f ε x y) : IsDC2ModulusPair g (min ε c) x' y' := by
  have hl := (lowerDistFun_of_dist_eq_min hdist).1 (min_le_right ε c)
  have hu := upperDistFun_of_dist_eq_min hdist
  refine ⟨lt_min h.1 hc, (min_le_left _ _).trans h.2.1, ?_,
    fun δ hδ ↦ (le_or_gt δ c).elim (fun hδc ↦ (hu.1 hδc).trans (h.2.2.2 δ hδ)) hu.2⟩
  have h1 := lowerDistFun_mono f x y (min_le_left ε c)
  have h2 : min ε c ≤ ε := min_le_left _ _
  linarith [h.2.2.1]

/-- Under $\min$-truncation with $c > 0$, `IsDC2HalfModulusPair f ε m x y` transfers to
`IsDC2HalfModulusPair g (min ε c) m x' y'`. -/
theorem isDC2HalfModulusPair_of_dist_eq_min {f : X → X} {g : Y → Y} {x y : X} {x' y' : Y}
    {ε m c : ℝ} (hc : 0 < c)
    (hdist : ∀ n : ℕ, dist (g^[n] x') (g^[n] y') = min (dist (f^[n] x) (f^[n] y)) c)
    (h : IsDC2HalfModulusPair f ε m x y) : IsDC2HalfModulusPair g (min ε c) m x' y' := by
  have hl := lowerDistFun_of_dist_eq_min hdist
  have hu := upperDistFun_of_dist_eq_min hdist
  refine ⟨lt_min h.1 hc, h.2.1, fun δ hδ hδ_le ↦ ?_⟩
  rw [hl.1 (hδ_le.trans (min_le_right _ _)), hu.1 (hδ_le.trans (min_le_right _ _))]
  exact h.2.2 δ hδ (hδ_le.trans (min_le_left _ _))

/-- Under $\min$-truncation with $c > 0$ and $a < c$, `IsDC3ModulusPair f a b x y` transfers
to `IsDC3ModulusPair g a (min b c) x' y'`. -/
theorem isDC3ModulusPair_of_dist_eq_min {f : X → X} {g : Y → Y} {x y : X} {x' y' : Y}
    {a b c : ℝ} (hac : a < c)
    (hdist : ∀ n : ℕ, dist (g^[n] x') (g^[n] y') = min (dist (f^[n] x) (f^[n] y)) c)
    (h : IsDC3ModulusPair f a b x y) : IsDC3ModulusPair g a (min b c) x' y' := by
  have hl := lowerDistFun_of_dist_eq_min hdist
  have hu := upperDistFun_of_dist_eq_min hdist
  refine ⟨h.1, lt_min h.2.1 hac, fun δ hδa hδb ↦ ?_⟩
  rw [hl.1 (lt_of_lt_of_le hδb (min_le_right _ _)).le,
    hu.1 (lt_of_lt_of_le hδb (min_le_right _ _)).le]
  exact h.2.2 δ hδa (lt_of_lt_of_le hδb (min_le_left _ _))

/-- Transfer of `IsUniformDC1HalfScrambledSet` under $\min(\cdot, c)$ distance truncation with
$c > 0$. -/
theorem isUniformDC1HalfScrambledSet_image_of_dist_eq_min {f : X → X} {g : Y → Y} {S : Set X}
    {ι : X → Y} {c : ℝ} (hc : 0 < c) (hinj : Function.Injective ι)
    (hdist : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      ∀ n : ℕ, dist (g^[n] (ι x)) (g^[n] (ι y)) = min (dist (f^[n] x) (f^[n] y)) c)
    (hS : IsUniformDC1HalfScrambledSet f S) :
    IsUniformDC1HalfScrambledSet g (ι '' S) := by
  refine ⟨(image_pairwise_and_uncountable_of_inj hinj fun x hx y hy hne hp ↦
    isDC1HalfPair_of_dist_eq_min hc (hdist x hx y hy hne) hp).1 hS.1, fun η hη ↦ ?_⟩
  obtain ⟨δ₀, hδ₀, hunif⟩ := hS.2 η hη
  refine ⟨min δ₀ c, lt_min hδ₀ hc, fun δ hδ hlt _ ⟨x, hx, hx_eq⟩ _ ⟨y, hy, hy_eq⟩ hne ↦ ?_⟩
  have hxy : x ≠ y := fun heq ↦ hne (hx_eq ▸ hy_eq ▸ congrArg ι heq)
  rw [← hx_eq, ← hy_eq, (lowerDistFun_of_dist_eq_min (hdist x hx y hy hxy)).1
    (lt_of_lt_of_le hlt (min_le_right _ _)).le]
  exact hunif δ hδ (lt_of_lt_of_le hlt (min_le_left _ _)) hx hy hxy

end OrbitDistanceTransfer

section Lemma21

variable {X : Type*} [MetricSpace X]

private lemma card_filter_ge_dist_mul_le_sum (f : X → X) (x y : X) (δ : ℝ) (n : ℕ) :
    δ * (((Finset.Icc 1 n).filter (fun j ↦ δ ≤ dist (f^[j] x) (f^[j] y))).card : ℝ) ≤
      ∑ j ∈ Finset.Icc 1 n, dist (f^[j] x) (f^[j] y) := by
  let S := (Finset.Icc 1 n).filter (fun j ↦ δ ≤ dist (f^[j] x) (f^[j] y))
  calc δ * (S.card : ℝ)
      = ∑ _j ∈ S, δ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ j ∈ S, dist (f^[j] x) (f^[j] y) :=
        Finset.sum_le_sum fun j hj ↦ (Finset.mem_filter.mp hj).2
    _ ≤ ∑ j ∈ Finset.Icc 1 n, dist (f^[j] x) (f^[j] y) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ dist_nonneg

private lemma sum_le_add_card_filter_ge_dist (f : X → X) (x y : X) {δ r : ℝ} (hδ : 0 < δ)
    (hr : ∀ j ≥ 1, dist (f^[j] x) (f^[j] y) ≤ r) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, dist (f^[j] x) (f^[j] y) ≤
      (n : ℝ) * δ +
        r * (((Finset.Icc 1 n).filter (fun j ↦ δ ≤ dist (f^[j] x) (f^[j] y))).card : ℝ) := by
  let S₁ := (Finset.Icc 1 n).filter (fun j ↦ δ ≤ dist (f^[j] x) (f^[j] y))
  let S₂ := (Finset.Icc 1 n).filter (fun j ↦ ¬ δ ≤ dist (f^[j] x) (f^[j] y))
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n)
    (fun j ↦ δ ≤ dist (f^[j] x) (f^[j] y)) (fun j ↦ dist (f^[j] x) (f^[j] y))).symm
  have hS1 : ∑ j ∈ S₁, dist (f^[j] x) (f^[j] y) ≤ r * (S₁.card : ℝ) := by
    calc ∑ j ∈ S₁, dist (f^[j] x) (f^[j] y)
        ≤ ∑ _j ∈ S₁, r := Finset.sum_le_sum fun j hj ↦
          hr j (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
      _ = r * (S₁.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hS2 : ∑ j ∈ S₂, dist (f^[j] x) (f^[j] y) ≤ (n : ℝ) * δ := by
    calc ∑ j ∈ S₂, dist (f^[j] x) (f^[j] y)
        ≤ ∑ _j ∈ S₂, δ := Finset.sum_le_sum fun j hj ↦ (not_le.mp (Finset.mem_filter.mp hj).2).le
      _ = (S₂.card : ℝ) * δ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * δ := mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans (by simp [Nat.card_Icc]))) hδ.le
  linarith

private lemma prefixCardIcc_ge_dist_eq_card_filter (f : X → X) (x y : X) (δ : ℝ) (n : ℕ) :
    Dynamics.prefixCardIcc {j : ℕ | 1 ≤ j ∧ δ ≤ dist (f^[j] x) (f^[j] y)} n =
      ((Finset.Icc 1 n).filter (fun j ↦ δ ≤ dist (f^[j] x) (f^[j] y))).card := by
  classical
  rw [Dynamics.prefixCardIcc_eq_card_filter]
  congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq]; tauto

/-- Under the pairwise iterate bound
`∀ j ≥ 1, dist (f^[j] x) (f^[j] y) ≤ r` with `0 < r`, every MLY $\varepsilon$-pair `(x, y)` is a
D2 `(\varepsilon / (r + 1))`-pair. -/
theorem IsMeanLiYorkeModulusPair.isDC2ModulusPair (f : C(X, X)) {ε r : ℝ} {x y : X}
    (hr_pos : 0 < r) (hr : ∀ j ≥ 1, dist (f^[j] x) (f^[j] y) ≤ r)
    (h : IsMeanLiYorkeModulusPair f ε x y) :
    IsDC2ModulusPair f (ε / (r + 1)) x y := by
  have hε_pos : 0 < ε := h.1
  have hr1_pos : 0 < r + 1 := by linarith
  have hε_le_r : ε ≤ r := by
    by_contra! hgt
    obtain ⟨n, hn1, hn⟩ := ((ofReal_le_meanLimSup_iff hε_pos.le).mp h.2.2 r hgt).exists
    have hle : (∑ j ∈ Finset.Icc 1 n, dist (f^[j] x) (f^[j] y)) / (n : ℝ) ≤ r := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hn1)]
      calc ∑ j ∈ Finset.Icc 1 n, dist (f^[j] x) (f^[j] y)
          ≤ ∑ _j ∈ Finset.Icc 1 n, r := Finset.sum_le_sum fun j hj ↦ hr j (Finset.mem_Icc.mp hj).1
        _ = r * (n : ℝ) := by simp [Nat.card_Icc, mul_comm]
    linarith
  have hδ_pos : 0 < ε / (r + 1) := div_pos hε_pos hr1_pos
  refine ⟨hδ_pos, (div_le_one hr1_pos).mpr (by linarith), ?_, fun δ hδ ↦ ?_⟩
  · let A := {j : ℕ | 1 ≤ j ∧ ε / (r + 1) ≤ dist (f^[j] x) (f^[j] y)}
    have hupper : ε / (r + 1) ≤ Dynamics.upperNaturalDensity A := by
      have hineq : ∀ n ≥ 1,
          (∑ j ∈ Finset.Icc 1 n, dist (f^[j] x) (f^[j] y)) / (n : ℝ) ≤
            ε / (r + 1) + r * ((Dynamics.prefixCardIcc A n : ℝ) / (n : ℝ)) := fun n hn ↦ by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hsum := sum_le_add_card_filter_ge_dist f x y hδ_pos hr n
        rw [← prefixCardIcc_ge_dist_eq_card_filter] at hsum
        rw [div_le_iff₀ hn_pos]
        calc ∑ j ∈ Finset.Icc 1 n, dist (f^[j] x) (f^[j] y)
            ≤ (n : ℝ) * (ε / (r + 1)) + r * (Dynamics.prefixCardIcc A n : ℝ) := hsum
          _ = (ε / (r + 1) + r * ((Dynamics.prefixCardIcc A n : ℝ) / (n : ℝ))) * (n : ℝ) := by
              rw [add_mul, mul_comm (n : ℝ) (ε / (r + 1)), mul_assoc, div_mul_cancel₀ _ hn_pos.ne']
      have hε_le_sup : ε ≤ ε / (r + 1) + r * Dynamics.upperNaturalDensity A := by
        by_contra! hlt
        set gap := (ε / (r + 1) + r * Dynamics.upperNaturalDensity A + ε) / 2
        have hgap_lt : gap < ε := by
          have := hlt; dsimp only [gap]; linarith
        have hgap_gt : ε / (r + 1) + r * Dynamics.upperNaturalDensity A < gap := by
          have := hlt; dsimp only [gap]; linarith
        have hev_dens : ∀ᶠ n : ℕ in Filter.atTop,
            (Dynamics.prefixCardIcc A n : ℝ) / (n : ℝ) <
              Dynamics.upperNaturalDensity A +
                (gap - (ε / (r + 1) + r * Dynamics.upperNaturalDensity A)) / r :=
          Filter.eventually_lt_of_limsup_lt
            (lt_add_of_pos_right _ (div_pos (by linarith) hr_pos))
            (Dynamics.isBoundedUnder_prefixCardIcc_div A)
        obtain ⟨n, ⟨hn1, hgt_n⟩, hlt_d⟩ :=
          (((ofReal_le_meanLimSup_iff hε_pos.le).mp h.2.2 gap hgap_lt).and_eventually
            hev_dens).exists
        have h1 := hineq n hn1
        have hmul_lt := mul_lt_mul_of_pos_left hlt_d hr_pos
        rw [mul_add, mul_div_cancel₀ _ hr_pos.ne'] at hmul_lt
        linarith
      have hcalc : ε / (r + 1) + r * (ε / (r + 1)) = ε := by
        field_simp [hr1_pos.ne']; ring
      nlinarith
    have hupper' : ε / (r + 1) ≤ 1 - lowerDistFun f x y (ε / (r + 1)) := by
      rw [← upperNaturalDensity_ge_dist_eq_one_sub_lowerDistFun]; exact hupper
    linarith
  · refine le_antisymm (upperDistFun_le_one f x y δ) ?_
    let A := {j : ℕ | 1 ≤ j ∧ δ ≤ dist (f^[j] x) (f^[j] y)}
    have hlower : lowerNaturalDensity A = 0 := by
      refine le_antisymm ?_ (lowerNaturalDensity_nonneg A)
      refine le_of_forall_pos_lt_add fun η hη ↦ ?_
      have hfreq := meanLimInf_eq_zero_iff.mp h.2.1 (δ * (η / 2)) (mul_pos hδ (half_pos hη))
      have hfreq_dens : ∃ᶠ n : ℕ in Filter.atTop,
          (Dynamics.prefixCardIcc A n : ℝ) / (n : ℝ) < η / 2 :=
        hfreq.mono fun n ⟨hn1, hlt⟩ ↦ by
          have hmul := card_filter_ge_dist_mul_le_sum f x y δ n
          rw [← prefixCardIcc_ge_dist_eq_card_filter] at hmul
          have hdiv : δ * ((Dynamics.prefixCardIcc A n : ℝ) / (n : ℝ)) ≤
              (∑ j ∈ Finset.Icc 1 n, dist (f^[j] x) (f^[j] y)) / (n : ℝ) := by
            rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hmul (Nat.cast_pos.mpr hn1).le
          exact lt_of_mul_lt_mul_left (lt_of_le_of_lt hdiv hlt) hδ.le
      have hle : lowerNaturalDensity A ≤ η / 2 :=
        Filter.liminf_le_of_frequently_le (hfreq_dens.mono fun _ hn ↦ hn.le)
          (isBoundedUnder_ge_prefixCardIcc_div A)
      linarith
    have hlower' : 1 - upperDistFun f x y δ = 0 := by
      rw [← lowerNaturalDensity_ge_dist_eq_one_sub_upperDistFun]; exact hlower
    linarith

/-- Under the pairwise iterate bound
`∀ j ≥ 1, dist (f^[j] x) (f^[j] y) ≤ r` with `0 < r`, every D2 $\varepsilon$-pair `(x, y)` is a
MLY $\varepsilon^2$-pair. -/
theorem IsDC2ModulusPair.isMeanLiYorkeModulusPair (f : C(X, X)) {ε r : ℝ} {x y : X}
    (hr_pos : 0 < r) (hr : ∀ j ≥ 1, dist (f^[j] x) (f^[j] y) ≤ r)
    (h : IsDC2ModulusPair f ε x y) : IsMeanLiYorkeModulusPair f (ε ^ 2) x y := by
  have hε_pos : 0 < ε := h.1
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
  refine ⟨hε2_pos, ?_, ?_⟩
  · refine meanLimInf_eq_zero_iff.mpr fun δ hδ ↦ ?_
    let A := {j : ℕ | 1 ≤ j ∧ δ / 2 ≤ dist (f^[j] x) (f^[j] y)}
    have hlower0 : lowerNaturalDensity A = 0 := by
      rw [lowerNaturalDensity_ge_dist_eq_one_sub_upperDistFun, h.2.2.2 (δ / 2) (half_pos hδ),
        sub_self]
    have hfreq := Filter.frequently_lt_of_liminf_lt
      (h := by
        change lowerNaturalDensity A < δ / (2 * r)
        rw [hlower0]
        exact div_pos hδ (by positivity))
      (isCoboundedUnder_ge_prefixCardIcc_div A)
    refine (hfreq.and_eventually (Filter.eventually_ge_atTop 1)).mono fun n ⟨hn_lt, hn1⟩ ↦ ?_
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hsum := sum_le_add_card_filter_ge_dist f x y (half_pos hδ) hr n
    rw [← prefixCardIcc_ge_dist_eq_card_filter] at hsum
    have hdiv : (∑ j ∈ Finset.Icc 1 n, dist (f^[j] x) (f^[j] y)) / (n : ℝ) ≤
        δ / 2 + r * ((Dynamics.prefixCardIcc A n : ℝ) / (n : ℝ)) := by
      rw [div_le_iff₀ hn_pos]
      calc ∑ j ∈ Finset.Icc 1 n, dist (f^[j] x) (f^[j] y)
          ≤ (n : ℝ) * (δ / 2) + r * (Dynamics.prefixCardIcc A n : ℝ) := hsum
        _ = (δ / 2 + r * ((Dynamics.prefixCardIcc A n : ℝ) / (n : ℝ))) * (n : ℝ) := by
            rw [add_mul, mul_comm (n : ℝ) (δ / 2), mul_assoc, div_mul_cancel₀ _ hn_pos.ne']
    have hmul_lt := mul_lt_mul_of_pos_left hn_lt hr_pos
    have hr_cancel : r * (δ / (2 * r)) = δ / 2 := by field_simp [hr_pos.ne']
    exact ⟨hn1, by linarith⟩
  · refine (ofReal_le_meanLimSup_iff hε2_pos.le).mpr fun δ hδε ↦ ?_
    rcases lt_or_ge δ 0 with hδ0 | hδ0
    · exact ((Filter.eventually_ge_atTop 1).mono fun n hn ↦ ⟨hn, lt_of_lt_of_le hδ0
        (div_nonneg (Finset.sum_nonneg fun _ _ ↦ dist_nonneg) (Nat.cast_nonneg n))⟩).frequently
    · let A := {j : ℕ | 1 ≤ j ∧ ε ≤ dist (f^[j] x) (f^[j] y)}
      have hupper_ge : ε ≤ Dynamics.upperNaturalDensity A := by
        rw [upperNaturalDensity_ge_dist_eq_one_sub_lowerDistFun]; linarith [h.2.2.1]
      have hlt_dens : δ / ε < Dynamics.upperNaturalDensity A :=
        lt_of_lt_of_le ((div_lt_iff₀ hε_pos).mpr (by nlinarith)) hupper_ge
      have hfreq := Filter.frequently_lt_of_lt_limsup (h := hlt_dens)
        (Dynamics.isCoboundedUnder_prefixCardIcc_div A)
      refine (hfreq.and_eventually (Filter.eventually_ge_atTop 1)).mono fun n ⟨hn_gt, hn1⟩ ↦ ?_
      have hmul := card_filter_ge_dist_mul_le_sum f x y ε n
      rw [← prefixCardIcc_ge_dist_eq_card_filter] at hmul
      have hdiv : ε * ((Dynamics.prefixCardIcc A n : ℝ) / (n : ℝ)) ≤
          (∑ j ∈ Finset.Icc 1 n, dist (f^[j] x) (f^[j] y)) / (n : ℝ) := by
        rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hmul (Nat.cast_pos.mpr hn1).le
      have hmul_gt := mul_lt_mul_of_pos_left hn_gt hε_pos
      rw [mul_div_cancel₀ _ hε_pos.ne'] at hmul_gt
      exact ⟨hn1, lt_of_lt_of_le hmul_gt hdiv⟩

/-- Equivalence between mean Li-Yorke pairs and type-2 distributional pairs when pairwise iterate
distances are bounded by $r > 0$. -/
theorem isMeanLiYorkePair_iff_isDC2Pair (f : C(X, X)) {r : ℝ} {x y : X}
    (hr_pos : 0 < r) (hr : ∀ j ≥ 1, dist (f^[j] x) (f^[j] y) ≤ r) :
    IsMeanLiYorkePair f x y ↔ IsDC2Pair f x y :=
  ⟨fun h ↦ let ⟨ε, hε⟩ := isMeanLiYorkePair_iff_exists_modulus.mp h
      ⟨ε / (r + 1), hε.isDC2ModulusPair f hr_pos hr⟩,
    fun ⟨ε, hε⟩ ↦ isMeanLiYorkePair_iff_exists_modulus.mpr
      ⟨ε ^ 2, hε.isMeanLiYorkeModulusPair f hr_pos hr⟩⟩

/-- On a bounded metric space, `IsMeanLiYorkeChaotic f` is equivalent to `IsDC2Chaotic f`. -/
theorem isMeanLiYorkeChaotic_iff_isDC2Chaotic (f : C(X, X))
    (hbdd : Bornology.IsBounded (Set.univ : Set X)) :
    IsMeanLiYorkeChaotic f ↔ IsDC2Chaotic f := by
  let r : ℝ := max (Metric.diam (Set.univ : Set X)) 1
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hr : ∀ x y : X, ∀ j ≥ 1, dist (f^[j] x) (f^[j] y) ≤ r := fun x y _ _ ↦
    (Metric.dist_le_diam_of_mem hbdd (Set.mem_univ _) (Set.mem_univ _)).trans (le_max_left _ _)
  exact ⟨fun ⟨S, hc, hs⟩ ↦ ⟨S, hc, fun x hx y hy hne ↦
      (isMeanLiYorkePair_iff_isDC2Pair f hr_pos (hr x y)).mp (hs hx hy hne)⟩,
    fun ⟨S, hc, hs⟩ ↦ ⟨S, hc, fun x hx y hy hne ↦
      (isMeanLiYorkePair_iff_isDC2Pair f hr_pos (hr x y)).mpr (hs hx hy hne)⟩⟩

/-- On a bounded metric space, `IsUniformMeanLiYorkeChaotic f` is equivalent to
`IsUniformDC2Chaotic f`. -/
theorem isUniformMeanLiYorkeChaotic_iff_isUniformDC2Chaotic (f : C(X, X))
    (hbdd : Bornology.IsBounded (Set.univ : Set X)) :
    IsUniformMeanLiYorkeChaotic f ↔ IsUniformDC2Chaotic f := by
  let r : ℝ := max (Metric.diam (Set.univ : Set X)) 1
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hr : ∀ x y : X, ∀ j ≥ 1, dist (f^[j] x) (f^[j] y) ≤ r := fun x y _ _ ↦
    (Metric.dist_le_diam_of_mem hbdd (Set.mem_univ _) (Set.mem_univ _)).trans (le_max_left _ _)
  constructor
  · rintro ⟨ε, S, hcnt, hscr⟩
    have hne_s : S.Nontrivial := by
      by_contra hsub; rw [Set.not_nontrivial_iff] at hsub; exact hcnt hsub.countable
    obtain ⟨x, hx, y, hy, hne⟩ := hne_s
    have hε_le := ((hscr.2 hx hy hne).isDC2ModulusPair f hr_pos (hr x y)).2.1
    exact ⟨ε / (r + 1), S, hcnt, div_pos hscr.1 (by linarith), hε_le, fun a ha b hb hab ↦
      (hscr.2 ha hb hab).isDC2ModulusPair f hr_pos (hr a b)⟩
  · rintro ⟨ε, S, hcnt, hscr⟩
    exact ⟨ε ^ 2, S, hcnt, sq_pos_of_pos hscr.1, fun a ha b hb hab ↦
      (hscr.2.2 ha hb hab).isMeanLiYorkeModulusPair f hr_pos (hr a b)⟩

end Lemma21


end Papers.arxiv_2510_20240
