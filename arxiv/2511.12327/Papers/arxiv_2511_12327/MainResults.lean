module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Szeptycki, Hongwei Wen, "Normality in
   the square of the Sorgenfrey line", arXiv:2511.12327, https://arxiv.org/abs/2511.12327v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12327.EntangledConstructions
public import Papers.arxiv_2511_12327.NoMonotoneNormality
public import Papers.arxiv_2511_12327.PartialConverses

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.MetricSpace.Basic
import Papers.arxiv_2511_12327.MonotoneExtension

/-!
# Przymusiński's Theorem and Combined Main Results on the Sorgenfrey Square

This module proves Przymusiński's theorem on $Q$-sets (and more generally for subsets
$X \subseteq \mathbb{R}$ every subset of which is relatively $G_\delta$) and assembles the combined
headline theorems of Szeptycki and Wen (`arXiv:2511.12327v2`), all proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Przymusiński's theorem** (`normalSpace_sorgenfreySquare_of_hasEverySubsetRelativelyGδ` and
  `normalSpace_sorgenfreySquare_of_isQSet`): if every subset of $X \subseteq \mathbb{R}$ is
  relatively $G_\delta$ in $X$ (`HasEverySubsetRelativelyGδ X`), and in particular if $X$ is a
  $Q$-set (`IsQSet X`), then its Sorgenfrey square $(X[\leq])^2$ (`SorgenfreySquare X`) is normal.
- **Entangled Continuum Hypothesis counterexample**
  (`exists_entangled_concentrated_normalSpace_sorgenfreySquare_of_ch`): under
  `Cardinal.ContinuumHypothesis`, there exist an uncountable entangled subset $E \subseteq
  \mathbb{R}$ and a continuum-indexed enumeration $r : \mathfrak{c}.\mathrm{ord}.\mathrm{ToType}
  \simeq E$ satisfying `HasTodorcevicClosureProp Cardinal.continuum E`, containing $\mathbb{Q}$ and
  concentrated on $\mathbb{Q}$ (so neither a $Q$-set nor a $\lambda$-set), such that
  `HasNoUncountableNonIdMonotone E` holds and $(E[\leq])^2$ is normal, refuting the converse of
  Przymusiński's theorem under the Continuum Hypothesis.
- **Non-$2$-entangled Continuum Hypothesis counterexample**
  (`exists_not_twoEntangled_concentrated_normalSpace_sorgenfreySquare_of_ch`): under
  `Cardinal.ContinuumHypothesis`, there exists an uncountable subset $E \subseteq \mathbb{R}$ that
  is not $2$-entangled, is concentrated on $\mathbb{Q}$ (so neither a $Q$-set nor a $\lambda$-set),
  and has normal Sorgenfrey square $(E[\leq])^2$, showing that subsets of $\mathbb{R}$ with normal
  Sorgenfrey square need be neither $Q$-sets nor $2$-entangled.
- **Baumgartner's Axiom consequence**
  (`not_normalSpace_sorgenfreySquare_of_baumgartnerAxiom_of_no_isQSet`): under
  `Order.BaumgartnerAxiom`, if no uncountable subset of $\mathbb{R}$ is a $Q$-set, then for every
  uncountable subset $X \subseteq \mathbb{R}$ the Sorgenfrey square $(X[\leq])^2$ is not normal.
- **Non-vacuity and separation benchmarks**
  (`exists_infinite_entangled_normalSpace_sorgenfreySquare_and_nonnormal_univ`,
  `exists_isQSet_normalSpace_sorgenfreySquare_of_martinsAxiom_aleph_one`): $\mathbb{Q} \subseteq
  \mathbb{R}$ unconditionally witnesses an infinite dense entangled set with every subset
  relatively $G_\delta$ (though not a $Q$-set, since $\mathbb{Q}$ is countable) and normal
  Sorgenfrey square while $\mathbb{R}$ fails those properties; under
  `Cardinal.MartinsAxiom.{0} (Cardinal.aleph 1)`, there exists a $Q$-set $X \subseteq \mathbb{R}$
  that is also a $\lambda$-set and has normal Sorgenfrey square.

## Main declarations

- `Papers.arxiv_2511_12327.normalSpace_sorgenfreySquare_of_hasEverySubsetRelativelyGδ`
- `Papers.arxiv_2511_12327.normalSpace_sorgenfreySquare_of_isQSet`
- `Papers.arxiv_2511_12327.exists_entangled_concentrated_normalSpace_sorgenfreySquare_of_ch`
- `exists_not_twoEntangled_concentrated_normalSpace_sorgenfreySquare_of_ch`
  (in `Papers.arxiv_2511_12327`)
- `Papers.arxiv_2511_12327.not_normalSpace_sorgenfreySquare_of_baumgartnerAxiom_of_no_isQSet`
- `exists_infinite_entangled_normalSpace_sorgenfreySquare_and_nonnormal_univ`
  (in `Papers.arxiv_2511_12327`)
- `exists_isQSet_normalSpace_sorgenfreySquare_of_martinsAxiom_aleph_one`
  (in `Papers.arxiv_2511_12327`)

## Source correspondence

- `main.tex`:
  - `main.tex:231-232`, `247` (Przymusiński's theorem on $Q$-sets):
    `normalSpace_sorgenfreySquare_of_hasEverySubsetRelativelyGδ`,
    `normalSpace_sorgenfreySquare_of_isQSet`.
  - `main.tex:233`, `251`, `413-422`, `476-481` (`\label{setE}` combined with
    `\label{thm:E^2normal}` for Sorgenfrey-square normality):
    `exists_entangled_concentrated_normalSpace_sorgenfreySquare_of_ch`.
  - `main.tex:234-236`, `567-598` (non-$2$-entangled concentrated normal Sorgenfrey square under
    CH): `exists_not_twoEntangled_concentrated_normalSpace_sorgenfreySquare_of_ch`.
  - `main.tex:366-368`, `685` (closing deduction from Baumgartner's Axiom in the absence of
    uncountable $Q$-sets):
    `not_normalSpace_sorgenfreySquare_of_baumgartnerAxiom_of_no_isQSet`.

## Formalization notes

None. See `Papers/arxiv_2511_12327/README.md`.
-/

public section

namespace Papers.arxiv_2511_12327

open Filter _root_.Set Topology PaperLib

/-! ### Przymusiński's Theorem for Relative $G_\delta$ and $Q$-Sets -/

private lemma exists_pos_radius_avoiding_left {X D' : Set ℝ} (hD'X : D' ⊆ X)
    {g : D' → ℝ} (hg_cont : Continuous g) {F : ℕ → Set X}
    (hF_closed : ∀ n, IsClosed (F n)) (hF_eq : (⋃ n, F n) = {x : X | (x : ℝ) ∈ D'})
    {n : ℕ} {q : ℚ} {nVal : D' → ℕ}
    (hq_lt : ∀ y : D', (q : ℝ) < y.1 + g y + 1 / ((nVal y : ℝ) + 1))
    {B : Set (SorgenfreySquare X)}
    (hdisj_y : ∀ y : D',
      Disjoint (sorgenfreySquareBasicNhds X (y.1, g y) (1 / ((nVal y : ℝ) + 1))) B)
    {p : SorgenfreySquare X} (hpB : p ∈ B) :
    ∃ δ₁ > 0, ∀ (y : D') (u : SorgenfreySquare X),
      (⟨y.1, hD'X y.2⟩ : X) ∈ F n →
      u ∈ sorgenfreySquareBasicNhds X p.valRealPair δ₁ →
      u ∈ sorgenfreySquareBasicNhds X (y.1, g y) ((q : ℝ) - (y.1 + g y)) →
      y.1 < p.1.valReal := by
  by_cases hpF : p.1.toEuclideanSubspace ∈ F n
  · have hpD' : p.1.valReal ∈ D' := by
      have hmem : p.1.toEuclideanSubspace ∈ ⋃ k, F k := Set.mem_iUnion.mpr ⟨n, hpF⟩
      rw [hF_eq] at hmem
      exact hmem
    let ya : D' := ⟨p.1.valReal, hpD'⟩
    have hb_ne : p.2.valReal ≠ g ya := by
      intro hbeq
      have hpU : p ∈ sorgenfreySquareBasicNhds X (ya.1, g ya) (1 / ((nVal ya : ℝ) + 1)) := by
        simp only [mem_sorgenfreySquareBasicNhds_iff, ya, ← hbeq]
        have hpos : (0 : ℝ) < 1 / ((nVal ya : ℝ) + 1) := by positivity
        exact ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩
      exact Set.disjoint_left.mp (hdisj_y ya) hpU hpB
    rcases lt_or_gt_of_ne hb_ne with hblt | hbgt
    · have hgap : 0 < (g ya - p.2.valReal) / 2 := by linarith
      rcases Metric.continuousAt_iff.mp hg_cont.continuousAt ((g ya - p.2.valReal) / 2) hgap with
        ⟨η, hη_pos, hη⟩
      refine ⟨min η ((g ya - p.2.valReal) / 2), lt_min hη_pos hgap,
        fun y u _ hu_p hu_y ↦ ?_⟩
      by_contra! hay
      simp only [mem_sorgenfreySquareBasicNhds_iff, SorgenfreySquare.fst_valRealPair,
        SorgenfreySquare.snd_valRealPair] at hu_p hu_y
      have hmin₁ : min η ((g ya - p.2.valReal) / 2) ≤ η := min_le_left _ _
      have hmin₂ : min η ((g ya - p.2.valReal) / 2) ≤ (g ya - p.2.valReal) / 2 := min_le_right _ _
      have hdist : dist y ya < η := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
        exact ⟨by linarith [ya.property, hu_y.1.1], by linarith [hu_y.1.1, hu_p.1.2]⟩
      have hgy := abs_lt.mp (Real.dist_eq (g y) (g ya) ▸ hη hdist)
      linarith [hu_y.2.1, hu_p.2.2, hgy.1]
    · have hq_le : (q : ℝ) ≤ p.1.valReal + p.2.valReal := by
        by_contra! hsum
        have hpU : p ∈ sorgenfreySquareBasicNhds X (ya.1, g ya) (1 / ((nVal ya : ℝ) + 1)) := by
          simp only [mem_sorgenfreySquareBasicNhds_iff, ya]
          have hpos : (0 : ℝ) < 1 / ((nVal ya : ℝ) + 1) := by positivity
          exact ⟨⟨le_rfl, by linarith⟩, ⟨hbgt.le, by linarith [hq_lt ya]⟩⟩
        exact Set.disjoint_left.mp (hdisj_y ya) hpU hpB
      refine ⟨1, zero_lt_one, fun y u _ hu_p hu_y ↦ ?_⟩
      by_contra! hay
      simp only [mem_sorgenfreySquareBasicNhds_iff, SorgenfreySquare.fst_valRealPair,
        SorgenfreySquare.snd_valRealPair] at hu_p hu_y
      linarith [hu_p.2.1, hu_y.2.2]
  · obtain ⟨O₁, hO₁_open, hO₁_pre⟩ := isOpen_induced_iff.mp (hF_closed n).isOpen_compl
    have hpO₁ : p.1.valReal ∈ O₁ := by
      change p.1.toEuclideanSubspace ∈ Subtype.val ⁻¹' O₁
      rw [hO₁_pre]
      exact hpF
    obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp hO₁_open p.1.valReal hpO₁
    rw [Real.ball_eq_Ioo] at hδ₁_sub
    refine ⟨δ₁, hδ₁_pos, fun y u hyFn hu_p hu_y ↦ ?_⟩
    by_contra! hay
    simp only [mem_sorgenfreySquareBasicNhds_iff, SorgenfreySquare.fst_valRealPair,
      SorgenfreySquare.snd_valRealPair] at hu_p hu_y
    have hyO₁ : y.1 ∈ O₁ := hδ₁_sub ⟨by linarith [hu_y.1.1], by linarith [hu_y.1.1, hu_p.1.2]⟩
    have hyFc : (⟨y.1, hD'X y.2⟩ : X) ∈ (F n)ᶜ := by
      rw [← hO₁_pre]
      exact hyO₁
    exact hyFc hyFn

private lemma exists_pos_radius_avoiding_right {X D' Z : Set ℝ} (hZX : Z ⊆ X)
    (e : D' ≃ₜ Z) {H : ℕ → Set X}
    (hH_closed : ∀ m, IsClosed (H m)) (hH_eq : (⋃ m, H m) = {x : X | (x : ℝ) ∈ Z})
    {m : ℕ} {q : ℚ} {nVal : D' → ℕ}
    (hq_lt : ∀ y : D', (q : ℝ) < y.1 + (e y : ℝ) + 1 / ((nVal y : ℝ) + 1))
    {B : Set (SorgenfreySquare X)}
    (hdisj_y : ∀ y : D',
      Disjoint (sorgenfreySquareBasicNhds X (y.1, (e y : ℝ)) (1 / ((nVal y : ℝ) + 1))) B)
    {p : SorgenfreySquare X} (hpB : p ∈ B) :
    ∃ δ₂ > 0, ∀ (y : D') (u : SorgenfreySquare X),
      (⟨(e y : ℝ), hZX (e y).2⟩ : X) ∈ H m →
      u ∈ sorgenfreySquareBasicNhds X p.valRealPair δ₂ →
      u ∈ sorgenfreySquareBasicNhds X (y.1, (e y : ℝ)) ((q : ℝ) - (y.1 + (e y : ℝ))) →
      (e y : ℝ) < p.2.valReal := by
  by_cases hpH : p.2.toEuclideanSubspace ∈ H m
  · have hpZ : p.2.valReal ∈ Z := by
      have hmem : p.2.toEuclideanSubspace ∈ ⋃ k, H k := Set.mem_iUnion.mpr ⟨m, hpH⟩
      rw [hH_eq] at hmem
      exact hmem
    let zb : Z := ⟨p.2.valReal, hpZ⟩
    let ya : D' := e.symm zb
    have he_ya : (e ya : ℝ) = p.2.valReal := congrArg Subtype.val (e.apply_symm_apply zb)
    have ha_ne : p.1.valReal ≠ ya.1 := by
      intro haeq
      have hpU : p ∈ sorgenfreySquareBasicNhds X (ya.1, (e ya : ℝ)) (1 / ((nVal ya : ℝ) + 1)) := by
        simp only [mem_sorgenfreySquareBasicNhds_iff, ← haeq, he_ya]
        have hpos : (0 : ℝ) < 1 / ((nVal ya : ℝ) + 1) := by positivity
        exact ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩
      exact Set.disjoint_left.mp (hdisj_y ya) hpU hpB
    rcases lt_or_gt_of_ne ha_ne with halt | hagt
    · have hgap : 0 < (ya.1 - p.1.valReal) / 2 := by linarith
      rcases Metric.continuousAt_iff.mp e.symm.continuous.continuousAt
          ((ya.1 - p.1.valReal) / 2) hgap with ⟨η, hη_pos, hη⟩
      refine ⟨min η ((ya.1 - p.1.valReal) / 2), lt_min hη_pos hgap,
        fun y u _ hu_p hu_y ↦ ?_⟩
      by_contra! hby
      simp only [mem_sorgenfreySquareBasicNhds_iff, SorgenfreySquare.fst_valRealPair,
        SorgenfreySquare.snd_valRealPair] at hu_p hu_y
      have hmin₁ : min η ((ya.1 - p.1.valReal) / 2) ≤ η := min_le_left _ _
      have hmin₂ : min η ((ya.1 - p.1.valReal) / 2) ≤ (ya.1 - p.1.valReal) / 2 := min_le_right _ _
      have hdist : dist (e y) zb < η := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
        exact ⟨by linarith [zb.property, hu_y.2.1], by linarith [hu_y.2.1, hu_p.2.2]⟩
      have hsymm : e.symm (e y) = y := e.symm_apply_apply y
      have hy_close := hη hdist
      rw [hsymm, Subtype.dist_eq, Real.dist_eq] at hy_close
      have hy_bounds := abs_lt.mp hy_close
      linarith [hu_y.1.1, hu_p.1.2, hy_bounds.1]
    · have hq_le : (q : ℝ) ≤ p.1.valReal + p.2.valReal := by
        by_contra! hsum
        have hpU :
            p ∈ sorgenfreySquareBasicNhds X (ya.1, (e ya : ℝ)) (1 / ((nVal ya : ℝ) + 1)) := by
          simp only [mem_sorgenfreySquareBasicNhds_iff, he_ya]
          have hpos : (0 : ℝ) < 1 / ((nVal ya : ℝ) + 1) := by positivity
          have hq_ya := hq_lt ya
          rw [he_ya] at hq_ya
          exact ⟨⟨hagt.le, by linarith⟩, ⟨le_rfl, by linarith⟩⟩
        exact Set.disjoint_left.mp (hdisj_y ya) hpU hpB
      refine ⟨1, zero_lt_one, fun y u _ hu_p hu_y ↦ ?_⟩
      by_contra! hby
      simp only [mem_sorgenfreySquareBasicNhds_iff, SorgenfreySquare.fst_valRealPair,
        SorgenfreySquare.snd_valRealPair] at hu_p hu_y
      linarith [hu_p.1.1, hu_y.1.2]
  · obtain ⟨O₂, hO₂_open, hO₂_pre⟩ := isOpen_induced_iff.mp (hH_closed m).isOpen_compl
    have hpO₂ : p.2.valReal ∈ O₂ := by
      change p.2.toEuclideanSubspace ∈ Subtype.val ⁻¹' O₂
      rw [hO₂_pre]
      exact hpH
    obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.isOpen_iff.mp hO₂_open p.2.valReal hpO₂
    rw [Real.ball_eq_Ioo] at hδ₂_sub
    refine ⟨δ₂, hδ₂_pos, fun y u hyHm hu_p hu_y ↦ ?_⟩
    by_contra! hby
    simp only [mem_sorgenfreySquareBasicNhds_iff, SorgenfreySquare.fst_valRealPair,
      SorgenfreySquare.snd_valRealPair] at hu_p hu_y
    have hyO₂ : (e y : ℝ) ∈ O₂ :=
      hδ₂_sub ⟨by linarith [hu_y.2.1], by linarith [hu_y.2.1, hu_p.2.2]⟩
    have hyHc : (⟨(e y : ℝ), hZX (e y).2⟩ : X) ∈ (H m)ᶜ := by
      rw [← hO₂_pre]
      exact hyO₂
    exact hyHc hyHm

private lemma hasCoveringProperty_antidiagSlice_of_hasEverySubsetRelativelyGδ
    {X : Set ℝ} (hX : HasEverySubsetRelativelyGδ X)
    {A₁ B : Set (SorgenfreySquare X)} {nIdx : SorgenfreySquare X → ℕ}
    (hA₁ : A₁ ⊆ euclideanClosureInSquare X B) (hB : IsClosed B)
    (hnIdx : ∀ z ∈ A₁,
      Disjoint (sorgenfreySquareBasicNhds X z.valRealPair (1 / ((nIdx z : ℝ) + 1))) B)
    (q : ℚ) :
    HasCoveringProperty (antidiagSlice X A₁ nIdx q) B := by
  let S : Set (SorgenfreySquare X) := antidiagSlice X A₁ nIdx q
  have hdisj_S : Disjoint S B := by
    refine Set.disjoint_left.mpr fun z hzS hzB ↦ ?_
    have hzU : z ∈ sorgenfreySquareBasicNhds X z.valRealPair (1 / ((nIdx z : ℝ) + 1)) :=
      mem_sorgenfreySquareBasicNhds_self z (by positivity)
    exact Set.disjoint_left.mp (hnIdx z (antidiagSlice_subset hzS)) hzU hzB
  have hS_noninc : ∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁.1.valReal < z₂.1.valReal → z₂.2.valReal ≤ z₁.2.valReal :=
    fun _ hz₁ _ hz₂ hx ↦ antidiagSlice_snd_le_of_fst_lt hA₁ hnIdx hz₁ hz₂ hx
  have hsub_multi : multiFstFiber X S ∪ multiSndFiber X S ⊆ S :=
    Set.union_subset (fun _ hz ↦ (mem_multiFstFiber_iff.mp hz).1)
      (fun _ hz ↦ (mem_multiSndFiber_iff.mp hz).1)
  change HasCoveringProperty S B
  rw [← Set.union_sdiff_cancel hsub_multi]
  refine (hasCoveringProperty_multiFiber_union_of_nonincreasing hS_noninc hB hdisj_S).union ?_
  let K : Set (SorgenfreySquare X) := S \ (multiFstFiber X S ∪ multiSndFiber X S)
  rcases exists_strictAnti_graph_sdiff_multiFiber_of_nonincreasing hS_noninc with
    ⟨D, hDX, g, hgX, hg_anti, hKeq⟩
  obtain ⟨C, Z, e, hCD, hC_cnt, -, he_eq⟩ :=
    exists_countable_diff_homeomorph_apply_real_of_strictAnti hg_anti
  let D' : Set ℝ := D \ C
  have hD'X : D' ⊆ X := Set.sdiff_subset.trans hDX
  have hZX : Z ⊆ X := by
    intro w hw
    let y : D' := e.symm ⟨w, hw⟩
    have hwy : w = (e y : ℝ) := (congrArg Subtype.val (e.apply_symm_apply ⟨w, hw⟩)).symm
    rw [hwy, he_eq y]
    exact hgX ⟨y.1, y.2.1⟩
  let K_cnt : Set (SorgenfreySquare X) := {z ∈ K | z.1.valReal ∈ C}
  let K' : Set (SorgenfreySquare X) := {z ∈ K | z.1.valReal ∉ C}
  have hK_split : K = K_cnt ∪ K' := by
    ext z
    refine ⟨fun hz ↦ ?_, fun h ↦ h.elim (fun hz ↦ hz.1) (fun hz ↦ hz.1)⟩
    by_cases h : z.1.valReal ∈ C
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr ⟨hz, h⟩
  change HasCoveringProperty K B
  rw [hK_split]
  have hK_cnt_cov : HasCoveringProperty K_cnt B := by
    have hK_cnt : K_cnt.Countable := by
      have hmaps : Set.MapsTo (fun z : SorgenfreySquare X ↦ z.1.valReal) K_cnt C :=
        fun _ hz ↦ hz.2
      refine hmaps.countable_of_injOn ?_ hC_cnt
      intro z₁ hz₁ z₂ hz₂ hx
      have hz₁G : z₁ ∈ sorgenfreyGraph hDX g hgX := hKeq ▸ hz₁.1
      have hz₂G : z₂ ∈ sorgenfreyGraph hDX g hgX := hKeq ▸ hz₂.1
      rcases mem_sorgenfreyGraph_iff.mp hz₁G with ⟨x₁, hx₁, hy₁⟩
      rcases mem_sorgenfreyGraph_iff.mp hz₂G with ⟨x₂, hx₂, hy₂⟩
      have hx₁₂ : x₁ = x₂ := Subtype.ext (hx₁.symm.trans (hx.trans hx₂))
      exact Prod.ext (SorgenfreySubspace.valReal_injective hx)
        (SorgenfreySubspace.valReal_injective (hy₁.trans (hx₁₂ ▸ hy₂.symm)))
    exact Set.Countable.hasCoveringProperty_sorgenfreySquare hK_cnt hB
      (hdisj_S.mono_left fun _ hz ↦ hz.1.1)
  refine hK_cnt_cov.union ?_
  let zOf : D' → SorgenfreySquare X := fun y ↦
    (mkOfMem y.1 (hD'X y.2), mkOfMem (e y : ℝ) (hZX (e y).2))
  have hzOf_S : ∀ y : D', zOf y ∈ S := by
    intro y
    have hzG : zOf y ∈ sorgenfreyGraph hDX g hgX := by
      refine mem_sorgenfreyGraph_iff.mpr ⟨⟨y.1, y.2.1⟩, rfl, ?_⟩
      simp [zOf, he_eq y]
    have hzK : zOf y ∈ S \ (multiFstFiber X S ∪ multiSndFiber X S) := by
      rw [hKeq]
      exact hzG
    exact hzK.1
  let nVal : D' → ℕ := fun y ↦ nIdx (zOf y)
  have hsum_lt : ∀ y : D', y.1 + (e y : ℝ) < (q : ℝ) := fun y ↦ by
    have h := (mem_antidiagSlice_iff.mp (hzOf_S y)).2.1
    simpa [zOf] using h
  have hq_lt : ∀ y : D', (q : ℝ) < y.1 + (e y : ℝ) + 1 / ((nVal y : ℝ) + 1) := fun y ↦ by
    have h := (mem_antidiagSlice_iff.mp (hzOf_S y)).2.2
    simpa [zOf, nVal] using h
  have hdisj_y : ∀ y : D',
      Disjoint (sorgenfreySquareBasicNhds X (y.1, (e y : ℝ)) (1 / ((nVal y : ℝ) + 1))) B := by
    intro y
    have h := hnIdx (zOf y) (antidiagSlice_subset (hzOf_S y))
    simpa [zOf, nVal] using h
  let rad : D' → ℝ := fun y ↦ (q : ℝ) - (y.1 + (e y : ℝ))
  have hrad_pos : ∀ y : D', 0 < rad y := fun y ↦ sub_pos.mpr (hsum_lt y)
  have hrad_sub_Bc : ∀ y : D',
      sorgenfreySquareBasicNhds X (y.1, (e y : ℝ)) (rad y) ⊆ Bᶜ := by
    intro y w hwU hwB
    have hle : rad y ≤ 1 / ((nVal y : ℝ) + 1) := by
      dsimp only [rad]
      linarith [hq_lt y]
    exact Set.disjoint_left.mp (hdisj_y y) (sorgenfreySquareBasicNhds_mono hle hwU) hwB
  obtain ⟨F, hF_closed, hF_eq⟩ := isRelativelyFσ_iff.mp
    ((hasEverySubsetRelativelyGδ_iff_forall_isRelativelyFσ.mp hX) D' hD'X)
  obtain ⟨H, hH_closed, hH_eq⟩ := isRelativelyFσ_iff.mp
    ((hasEverySubsetRelativelyGδ_iff_forall_isRelativelyFσ.mp hX) Z hZX)
  let W_nm : ℕ → ℕ → Set (SorgenfreySquare X) := fun n m ↦
    ⋃ (y : D') (_ : (⟨y.1, hD'X y.2⟩ : X) ∈ F n ∧ (⟨(e y : ℝ), hZX (e y).2⟩ : X) ∈ H m),
      sorgenfreySquareBasicNhds X (y.1, (e y : ℝ)) (rad y)
  have hW_open : ∀ n m : ℕ, IsOpen (W_nm n m) := fun n m ↦
    isOpen_iUnion fun y ↦ isOpen_iUnion fun _ ↦
      isOpen_sorgenfreySquareBasicNhds X (y.1, (e y : ℝ)) (rad y)
  have hW_disj : ∀ n m : ℕ, closure (W_nm n m) ∩ B = ∅ := by
    intro n m
    refine Set.eq_empty_iff_forall_notMem.mpr fun p ⟨hp_cl, hpB⟩ ↦ ?_
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_pos_radius_avoiding_left hD'X
      (continuous_subtype_val.comp e.continuous) hF_closed hF_eq.symm hq_lt hdisj_y hpB
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := exists_pos_radius_avoiding_right hZX e hH_closed hH_eq.symm
      hq_lt hdisj_y hpB
    let ε : ℝ := min δ₁ δ₂
    have hε_pos : 0 < ε := lt_min hδ₁_pos hδ₂_pos
    have hε₁ : ε ≤ δ₁ := min_le_left δ₁ δ₂
    have hε₂ : ε ≤ δ₂ := min_le_right δ₁ δ₂
    rcases mem_closure_sorgenfreySquare_iff.mp hp_cl ε hε_pos with ⟨u, hu_p, hu_W⟩
    rcases Set.mem_iUnion.mp hu_W with ⟨y, hu_W'⟩
    rcases Set.mem_iUnion.mp hu_W' with ⟨⟨hyFn, hyHm⟩, hu_y⟩
    have hyx_lt : y.1 < p.1.valReal :=
      hδ₁ y u hyFn (sorgenfreySquareBasicNhds_mono hε₁ hu_p) hu_y
    have hyy_lt : (e y : ℝ) < p.2.valReal :=
      hδ₂ y u hyHm (sorgenfreySquareBasicNhds_mono hε₂ hu_p) hu_y
    simp only [mem_sorgenfreySquareBasicNhds_iff, SorgenfreySquare.fst_valRealPair,
      SorgenfreySquare.snd_valRealPair] at hu_p hu_y
    have hp_in_y : p ∈ sorgenfreySquareBasicNhds X (y.1, (e y : ℝ)) (rad y) := by
      simp only [mem_sorgenfreySquareBasicNhds_iff]
      exact ⟨⟨hyx_lt.le, by linarith [hu_p.1.1, hu_y.1.2]⟩,
        ⟨hyy_lt.le, by linarith [hu_p.2.1, hu_y.2.2]⟩⟩
    exact hrad_sub_Bc y hp_in_y hpB
  rw [hasCoveringProperty_iff]
  refine ⟨fun k ↦ W_nm (Nat.unpair k).1 (Nat.unpair k).2, ?_, fun k ↦
    ⟨hW_open (Nat.unpair k).1 (Nat.unpair k).2, hW_disj (Nat.unpair k).1 (Nat.unpair k).2⟩⟩
  intro w hw
  have hwG : w ∈ sorgenfreyGraph hDX g hgX := hKeq ▸ hw.1
  rcases mem_sorgenfreyGraph_iff.mp hwG with ⟨x, hwx, hwy⟩
  have hxD' : x.1 ∈ D' := ⟨x.2, hwx ▸ hw.2⟩
  let y : D' := ⟨x.1, hxD'⟩
  have hwy' : w.2.valReal = (e y : ℝ) := hwy.trans (he_eq y).symm
  have hw_eq : w = zOf y :=
    Prod.ext (SorgenfreySubspace.valReal_injective hwx)
      (SorgenfreySubspace.valReal_injective hwy')
  have hyF : (⟨y.1, hD'X y.2⟩ : X) ∈ ⋃ n, F n := by
    rw [← hF_eq]
    exact y.2
  have hyH : (⟨(e y : ℝ), hZX (e y).2⟩ : X) ∈ ⋃ m, H m := by
    rw [← hH_eq]
    exact (e y).2
  rcases Set.mem_iUnion.mp hyF with ⟨n, hyn⟩
  rcases Set.mem_iUnion.mp hyH with ⟨m, hym⟩
  refine Set.mem_iUnion.mpr ⟨Nat.pair n m, ?_⟩
  simp only [Nat.unpair_pair]
  refine Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨⟨hyn, hym⟩, ?_⟩⟩
  rw [hw_eq]
  simpa [zOf] using mem_sorgenfreySquareBasicNhds_self (zOf y) (hrad_pos y)

/-- **Przymusiński's theorem** (without requiring $X$ to be uncountable): if every subset of
$X \subseteq \mathbb{R}$ is relatively $G_\delta$ in $X$ (`HasEverySubsetRelativelyGδ X`), then its
Sorgenfrey square $(X[\leq])^2$ (`SorgenfreySquare X`) is a normal topological space. -/
theorem normalSpace_sorgenfreySquare_of_hasEverySubsetRelativelyGδ
    {X : Set ℝ} (hX : HasEverySubsetRelativelyGδ X) :
    NormalSpace (SorgenfreySquare X) where
  normal A B hA hB hdisj := by
    have hcov : ∀ {M N : Set (SorgenfreySquare X)}, IsClosed N → Disjoint M N →
        HasCoveringProperty M N := by
      intro M N hN hMN
      rw [← inter_euclideanClosureInSquare_union_sdiff M N]
      refine HasCoveringProperty.union ?_ hasCoveringProperty_sdiff_euclideanClosureInSquare
      rcases exists_radius_nat_disjoint_of_isClosed hN
        (hMN.mono_left (Set.inter_subset_left : M ∩ euclideanClosureInSquare X N ⊆ M)) with
          ⟨nIdx, hnIdx⟩
      rw [← iUnion_antidiagSlice_eq X (M ∩ euclideanClosureInSquare X N) nIdx]
      exact HasCoveringProperty.iUnion_countable fun q ↦
        hasCoveringProperty_antidiagSlice_of_hasEverySubsetRelativelyGδ hX
          Set.inter_subset_right hN hnIdx q
    exact (separatedNhds_iff_hasCoveringProperty (A := A) (B := B)).mpr
      ⟨hcov hB hdisj, hcov hA hdisj.symm⟩

/-- **Przymusiński's theorem**: for every $Q$-set $X \subseteq \mathbb{R}$ (`IsQSet X`), the
Sorgenfrey square $(X[\leq])^2$ (`SorgenfreySquare X`) is a normal topological space. -/
theorem normalSpace_sorgenfreySquare_of_isQSet {X : Set ℝ} (hX : IsQSet X) :
    NormalSpace (SorgenfreySquare X) :=
  normalSpace_sorgenfreySquare_of_hasEverySubsetRelativelyGδ hX.hasEverySubsetRelativelyGδ

/-! ### Combined Headline Theorems, CH Constructions, and Non-Vacuity Witnesses -/

/-- Under `Cardinal.ContinuumHypothesis`, there exist an uncountable entangled subset
$E \subseteq \mathbb{R}$ and a continuum-indexed enumeration
$r : \mathfrak{c}.\mathrm{ord}.\mathrm{ToType} \simeq E$ satisfying
`HasTodorcevicClosureProp Cardinal.continuum E`, containing $\mathbb{Q}$ and concentrated on
$\mathbb{Q}$ (hence neither a $\lambda$-set nor a $Q$-set, with $\mathbb{Q}$ not relatively
$G_\delta$ in $E$), such that `HasNoUncountableNonIdMonotone E` and
`NormalSpace (SorgenfreySquare E)` hold. -/
theorem exists_entangled_concentrated_normalSpace_sorgenfreySquare_of_ch
    (hCH : Cardinal.ContinuumHypothesis) :
    ∃ (E : Set ℝ) (r : (Cardinal.continuum.{0}).ord.ToType ≃ E),
      HasTodorcevicClosureProp Cardinal.continuum E (fun γ ↦ (r γ : ℝ)) ∧
      IsEntangled E ∧
      Set.range ((↑) : ℚ → ℝ) ⊆ E ∧
      IsConcentratedOnRationals E ∧
      ¬ IsRelativelyGδ E (Set.range ((↑) : ℚ → ℝ)) ∧
      ¬ IsLambdaSet E ∧
      ¬ IsQSet E ∧
      ¬ E.Countable ∧
      HasNoUncountableNonIdMonotone E ∧
      NormalSpace (SorgenfreySquare E) := by
  obtain ⟨E, r, hTod, hEnt, hQE, hConc, hNotGδ, hNotLam, hNotQ, hUnc⟩ :=
    exists_concentrated_entangled_set_of_continuumHypothesis hCH
  exact ⟨E, r, hTod, hEnt, hQE, hConc, hNotGδ, hNotLam, hNotQ, hUnc,
    hasNoUncountableNonIdMonotone_of_isEntangled hEnt,
    normalSpace_sorgenfreySquare_of_isEntangled hEnt⟩

/-- Under `Cardinal.ContinuumHypothesis`, there exists an uncountable subset
$E \subseteq \mathbb{R}$ such that:
1. $E$ is not $2$-entangled (`¬ IsNEntangled 2 E`),
2. $E$ contains $\mathbb{Q}$ and is concentrated on $\mathbb{Q}$ (hence neither a $Q$-set nor a
   $\lambda$-set), and
3. the Sorgenfrey square $(E[\leq])^2$ is normal (`NormalSpace (SorgenfreySquare E)`). -/
theorem exists_not_twoEntangled_concentrated_normalSpace_sorgenfreySquare_of_ch
    (hCH : Cardinal.ContinuumHypothesis) :
    ∃ E : Set ℝ,
      ¬ IsNEntangled 2 E ∧
      Set.range ((↑) : ℚ → ℝ) ⊆ E ∧
      IsConcentratedOnRationals E ∧
      ¬ IsQSet E ∧
      ¬ IsLambdaSet E ∧
      ¬ E.Countable ∧
      NormalSpace (SorgenfreySquare E) := by
  obtain ⟨E, hNot2, hQE, hConc, hNotQ, hNotLam, hUnc, hNoAnti⟩ :=
    exists_not_twoEntangled_concentrated_no_strictAnti_of_continuumHypothesis hCH
  exact ⟨E, hNot2, hQE, hConc, hNotQ, hNotLam, hUnc,
    normalSpace_sorgenfreySquare_of_forall_strictAnti_countable hNoAnti⟩

/-- Under `Order.BaumgartnerAxiom`, if there are no uncountable $Q$-sets of reals, then for every
uncountable subset $X \subseteq \mathbb{R}$ the Sorgenfrey square $(X[\leq])^2$ is not normal. -/
theorem not_normalSpace_sorgenfreySquare_of_baumgartnerAxiom_of_no_isQSet
    (hBA : Order.BaumgartnerAxiom) (hNoQ : ∀ Y : Set ℝ, ¬ Y.Countable → ¬ IsQSet Y)
    {X : Set ℝ} (hX : ¬ X.Countable) :
    ¬ NormalSpace (SorgenfreySquare X) := by
  intro hNorm
  obtain ⟨Y, _, hYUnc, hYQ⟩ :=
    exists_uncountable_isQSet_subset_of_baumgartnerAxiom hBA hX hNorm
  exact hNoQ Y hYUnc hYQ

/-- Unconditional joint non-vacuity and non-triviality benchmark: the infinite dense subset
$\mathbb{Q} \subseteq \mathbb{R}$ satisfies `HasNoUncountableDisjointContInj`, `IsEntangled`,
`HasNoUncountableNonIdMonotone`, `HasEverySubsetRelativelyGδ`, `IsLambdaSet`, and
`NormalSpace (SorgenfreySquare Q)` while failing `IsQSet` (because $\mathbb{Q}$ is countable),
whereas the full real line $\mathbb{R}$ fails `IsEntangled`, `HasNoUncountableNonIdMonotone`,
`IsQSet`, `IsLambdaSet`, and `NormalSpace (SorgenfreySquare Set.univ)`. -/
theorem exists_infinite_entangled_normalSpace_sorgenfreySquare_and_nonnormal_univ :
    (∃ E : Set ℝ, E.Infinite ∧ Dense E ∧
      HasNoUncountableDisjointContInj E ∧ IsEntangled E ∧ HasNoUncountableNonIdMonotone E ∧
      HasEverySubsetRelativelyGδ E ∧ ¬ IsQSet E ∧ IsLambdaSet E ∧
      NormalSpace (SorgenfreySquare E)) ∧
    ¬ IsEntangled Set.univ ∧ ¬ HasNoUncountableNonIdMonotone Set.univ ∧
    ¬ IsQSet Set.univ ∧ ¬ IsLambdaSet Set.univ ∧ ¬ NormalSpace (SorgenfreySquare Set.univ) := by
  let Q : Set ℝ := Set.range ((↑) : ℚ → ℝ)
  have hQ_cnt : Q.Countable := Set.countable_range _
  have hQ_ent : IsEntangled Q := Set.Countable.isEntangled hQ_cnt
  exact ⟨⟨Q, Set.infinite_range_of_injective Rat.cast_injective, Rat.denseRange_cast,
      Set.Countable.hasNoUncountableDisjointContInj hQ_cnt, hQ_ent,
      hasNoUncountableNonIdMonotone_of_isEntangled hQ_ent,
      hasEverySubsetRelativelyGδ_of_countable hQ_cnt, not_isQSet_of_countable hQ_cnt,
      Set.Countable.isLambdaSet hQ_cnt,
      normalSpace_sorgenfreySquare_of_isEntangled hQ_ent⟩,
    not_isEntangled_univ, not_hasNoUncountableNonIdMonotone_univ,
    not_isQSet_univ, not_isLambdaSet_univ, not_normalSpace_sorgenfreySquare_univ⟩

/-- Conditional joint non-vacuity witness for `normalSpace_sorgenfreySquare_of_isQSet`: under
`Cardinal.MartinsAxiom.{0} (Cardinal.aleph 1)`, there exists a subset $X \subseteq \mathbb{R}$
that is simultaneously a $Q$-set (`IsQSet X`), a $\lambda$-set (`IsLambdaSet X`), and has normal
Sorgenfrey square $(X[\leq])^2$ (`NormalSpace (SorgenfreySquare X)`). -/
theorem exists_isQSet_normalSpace_sorgenfreySquare_of_martinsAxiom_aleph_one
    (hma1 : Cardinal.MartinsAxiom.{0} (Cardinal.aleph 1)) :
    ∃ X : Set ℝ, IsQSet X ∧ IsLambdaSet X ∧ NormalSpace (SorgenfreySquare X) := by
  rcases exists_isQSet_of_martinsAxiom_aleph_one hma1 with ⟨X, hXQ⟩
  exact ⟨X, hXQ, hXQ.isLambdaSet, normalSpace_sorgenfreySquare_of_isQSet hXQ⟩

end Papers.arxiv_2511_12327

end
