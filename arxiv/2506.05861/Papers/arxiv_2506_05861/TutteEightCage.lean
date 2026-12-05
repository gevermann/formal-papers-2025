module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystal Guo, Gordon F. Royle, "Cubic graphs
   with no eigenvalues in the interval (-2,0)", arXiv:2506.05861 (v1),
   https://arxiv.org/abs/2506.05861v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.StronglyRegular
public import Papers.arxiv_2506_05861.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Structural Properties and Adjacency Spectrum of Tutte's `8`-Cage (`arXiv:2506.05861v1`)

This module establishes the foundational graph-theoretic and spectral properties of Tutte's
`8`-cage (`tutteEightCage`, realized canonically as the `30`-vertex Levi incidence graph of the
symplectic generalized quadrangle `W(2)`):

1. **Graph structure**: `tutteEightCage` is `3`-regular, connected, bipartite, and has extended
   girth `egirth = 8` (and `ℕ`-valued girth `8`).
2. **Collinearity graph of `W(2)`**:
   `BlockIncidence.collinearityGraph BlockIncidence.symplecticW2Lines` is strongly regular with
   parameters `(15, 6, 1, 3)` (`IsSRGWith 15 6 1 3`), hence has characteristic polynomial
   `(X - 6) * (X - 1) ^ 9 * (X + 3) ^ 5`.
3. **Adjacency spectrum of Tutte's `8`-cage**: relating `A(T)^2` to `diag(3I + A_col, 3I + A_col)`
   and combining with bipartite spectral symmetry yields
   `(tutteEightCage.adjMatrix ℝ).charpoly = (X - 3) * (X + 3) * (X - 2) ^ 9 * (X + 2) ^ 9 * X ^ 10`
   and `NoEigenvaluesInOpenNegTwoZero tutteEightCage`.

## Main declarations

- `Papers.«arxiv-2506.05861».isRegularOfDegree_tutteEightCage`,
  `Papers.«arxiv-2506.05861».connected_tutteEightCage`,
  `Papers.«arxiv-2506.05861».egirth_tutteEightCage`,
  `Papers.«arxiv-2506.05861».girth_tutteEightCage`: `3`-regularity, connectedness, and girth `8`.
- `Papers.«arxiv-2506.05861».charpoly_adjMatrix_tutteEightCage`,
  `Papers.«arxiv-2506.05861».noEigenvaluesInOpenNegTwoZero_tutteEightCage`: exact characteristic
  polynomial of Tutte's `8`-cage and avoidance of `(-2, 0)`.

## Source correspondence

- `easypart.tex` (`11-13`): `\mathrm{sp}(T) = \{3, 2^{(9)}, 0^{(10)}, -2^{(9)}, -3\}` and
  avoidance of `(-2, 0)`.
-/

@[expose] public section

open scoped BigOperators Finset Matrix Polynomial

namespace Papers.arxiv_2506_05861

/-! ### 1. Degree, Connectedness, and Girth of Tutte's `8`-Cage -/

section StructureTutte

private lemma mem_symplecticW2Lines_nonempty (l : Fin 15) :
    (BlockIncidence.symplecticW2Lines l).Nonempty :=
  Finset.card_pos.mp (by
    rw [IsGeneralizedQuadrangle.card_lines (blocks := BlockIncidence.symplecticW2Lines)
      (s := 2) (t := 2) l]
    omega)

/-- Tutte's `8`-cage is `3`-regular. -/
theorem isRegularOfDegree_tutteEightCage : tutteEightCage.IsRegularOfDegree 3 := by
  rintro (p | l)
  · rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
      Configuration.natCard_neighborSet_leviGraph_inl, BlockIncidence.Line.lineCount_eq,
      IsGeneralizedQuadrangle.card_pointPencil (blocks := BlockIncidence.symplecticW2Lines)
        (s := 2) (t := 2) p]
  · rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
      Configuration.natCard_neighborSet_leviGraph_inr, BlockIncidence.Line.pointCount_eq,
      IsGeneralizedQuadrangle.card_lines (blocks := BlockIncidence.symplecticW2Lines)
        (s := 2) (t := 2) l.index]

/-- Tutte's `8`-cage is connected. -/
theorem connected_tutteEightCage : tutteEightCage.Connected := by
  have : Nonempty (Fin 15 ⊕ BlockIncidence.Line BlockIncidence.symplecticW2Lines) :=
    ⟨Sum.inl 0⟩
  let l₀ : BlockIncidence.Line BlockIncidence.symplecticW2Lines := ⟨0⟩
  have reach_pt (p : Fin 15) : tutteEightCage.Reachable (Sum.inl p) (Sum.inr l₀) := by
    by_cases hp : p ∈ BlockIncidence.symplecticW2Lines 0
    · exact (Configuration.leviGraph_adj_inl_inr
        (L := BlockIncidence.Line BlockIncidence.symplecticW2Lines).mpr hp).reachable
    · obtain ⟨q, ⟨hq0, l', hpl', hql'⟩, _⟩ :=
        IsGeneralizedQuadrangle.existsUnique_collinear_on_line
          (blocks := BlockIncidence.symplecticW2Lines) (s := 2) (t := 2) p 0 hp
      have h1 : tutteEightCage.Adj (Sum.inl p) (Sum.inr ⟨l'⟩) :=
        Configuration.leviGraph_adj_inl_inr
          (L := BlockIncidence.Line BlockIncidence.symplecticW2Lines).mpr hpl'
      have h2 : tutteEightCage.Adj (Sum.inr ⟨l'⟩) (Sum.inl q) :=
        Configuration.leviGraph_adj_inr_inl
          (L := BlockIncidence.Line BlockIncidence.symplecticW2Lines).mpr hql'
      have h3 : tutteEightCage.Adj (Sum.inl q) (Sum.inr l₀) :=
        Configuration.leviGraph_adj_inl_inr
          (L := BlockIncidence.Line BlockIncidence.symplecticW2Lines).mpr hq0
      exact h1.reachable.trans (h2.reachable.trans h3.reachable)
  have reach_all (u : Fin 15 ⊕ BlockIncidence.Line BlockIncidence.symplecticW2Lines) :
      tutteEightCage.Reachable u (Sum.inr l₀) := by
    rcases u with p | l
    · exact reach_pt p
    · obtain ⟨p, hp⟩ := mem_symplecticW2Lines_nonempty l.index
      have hadj : tutteEightCage.Adj (Sum.inr l) (Sum.inl p) :=
        Configuration.leviGraph_adj_inr_inl
          (L := BlockIncidence.Line BlockIncidence.symplecticW2Lines).mpr hp
      exact hadj.reachable.trans (reach_pt p)
  exact SimpleGraph.Connected.mk fun u v ↦ (reach_all u).trans (reach_all v).symm

private lemma no_six_cycle_tutteEightCage_inl {p₁ : Fin 15}
    {w : tutteEightCage.Walk (Sum.inl p₁) (Sum.inl p₁)} (hw : w.IsCycle) :
    w.length ≠ 6 := by
  intro hlen
  rcases w with _ | ⟨ha, _ | ⟨hb, _ | ⟨hc, _ | ⟨hd, _ | ⟨he, _ | ⟨hf, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp at hlen
  rename_i v₁ v₂ v₃ v₄ v₅
  rcases v₁ with _ | l₁; · exact ha
  rcases v₂ with p₂ | _; swap; · exact hb
  rcases v₃ with _ | l₂; · exact hc
  rcases v₄ with p₃ | _; swap; · exact hd
  rcases v₅ with _ | l₃; · exact he
  have hnd := hw.support_nodup
  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
    List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨_, ⟨_, hp₂₃, _, hp₂₁⟩, ⟨_, hl₂₃, _⟩, ⟨_, hp₃₁⟩, _⟩ := hnd
  have hp₂p₃ : p₂ ≠ p₃ := fun h ↦ hp₂₃ (congrArg Sum.inl h)
  have hp₃p₁ : p₃ ≠ p₁ := fun h ↦ hp₃₁ (congrArg Sum.inl h)
  have hl₂l₃ : l₂ ≠ l₃ := fun h ↦ hl₂₃ (congrArg Sum.inr h)
  have hp₁_l₂ : p₁ ∈ BlockIncidence.symplecticW2Lines l₂.index :=
    IsGeneralizedQuadrangle.mem_line_of_collinear_of_collinear
      (blocks := BlockIncidence.symplecticW2Lines) (s := 2) (t := 2) hp₂p₃ hc hd
      ⟨l₁.index, ha, hb⟩ ⟨l₃.index, hf, he⟩
  exact hl₂l₃ (BlockIncidence.Line.ext
    (IsGeneralizedQuadrangle.line_eq_of_mem (blocks := BlockIncidence.symplecticW2Lines)
      (s := 2) (t := 2) hp₃p₁ he hf hd hp₁_l₂).symm)

private lemma no_six_cycle_tutteEightCage_inr
    {l₁ : BlockIncidence.Line BlockIncidence.symplecticW2Lines}
    {w : tutteEightCage.Walk (Sum.inr l₁) (Sum.inr l₁)} (hw : w.IsCycle) :
    w.length ≠ 6 := by
  intro hlen
  rcases w with _ | ⟨ha, _ | ⟨hb, _ | ⟨hc, _ | ⟨hd, _ | ⟨he, _ | ⟨hf, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp at hlen
  rename_i v₁ v₂ v₃ v₄ v₅
  rcases v₁ with p₁ | _; swap; · exact ha
  rcases v₂ with _ | l₂; · exact hb
  rcases v₃ with p₂ | _; swap; · exact hc
  rcases v₄ with _ | l₃; · exact hd
  rcases v₅ with p₃ | _; swap; · exact he
  have hnd := hw.support_nodup
  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
    List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨_, hp₁₂, _, hp₁₃, _⟩, ⟨_, hl₂₃, _⟩, ⟨_, hp₂₃, _⟩, _⟩ := hnd
  have hp₁p₂ : p₁ ≠ p₂ := fun h ↦ hp₁₂ (congrArg Sum.inl h)
  have hp₂p₃ : p₂ ≠ p₃ := fun h ↦ hp₂₃ (congrArg Sum.inl h)
  have hl₂l₃ : l₂ ≠ l₃ := fun h ↦ hl₂₃ (congrArg Sum.inr h)
  have hp₃_l₂ : p₃ ∈ BlockIncidence.symplecticW2Lines l₂.index :=
    IsGeneralizedQuadrangle.mem_line_of_collinear_of_collinear
      (blocks := BlockIncidence.symplecticW2Lines) (s := 2) (t := 2) hp₁p₂ hb hc
      ⟨l₁.index, hf, ha⟩ ⟨l₃.index, he, hd⟩
  exact hl₂l₃ (BlockIncidence.Line.ext
    (IsGeneralizedQuadrangle.line_eq_of_mem (blocks := BlockIncidence.symplecticW2Lines)
      (s := 2) (t := 2) hp₂p₃ hc hp₃_l₂ hd he))

private lemma tutte_adj_inl_inr {p l : Fin 15}
    (h : BlockIncidence.symplecticW2Incident p l = true) :
    tutteEightCage.Adj (Sum.inl p) (Sum.inr ⟨l⟩) := by
  rw [Configuration.leviGraph_adj_inl_inr
      (L := BlockIncidence.Line BlockIncidence.symplecticW2Lines),
    BlockIncidence.Line.mem_iff, BlockIncidence.mem_symplecticW2Lines]
  exact h

private lemma tutte_adj_inr_inl {l p : Fin 15}
    (h : BlockIncidence.symplecticW2Incident p l = true) :
    tutteEightCage.Adj (Sum.inr ⟨l⟩) (Sum.inl p) := by
  rw [Configuration.leviGraph_adj_inr_inl
      (L := BlockIncidence.Line BlockIncidence.symplecticW2Lines),
    BlockIncidence.Line.mem_iff, BlockIncidence.mem_symplecticW2Lines]
  exact h

/-- Tutte's `8`-cage has extended girth `egirth = 8`. -/
theorem egirth_tutteEightCage : tutteEightCage.egirth = 8 := by
  refine le_antisymm ?_ (SimpleGraph.le_egirth.mpr fun u w hw ↦ ?_)
  · have h00 : tutteEightCage.Adj (Sum.inl 0) (Sum.inr ⟨0⟩) := tutte_adj_inl_inr (by decide)
    have h30 : tutteEightCage.Adj (Sum.inr ⟨0⟩) (Sum.inl 3) := tutte_adj_inr_inl (by decide)
    have h37 : tutteEightCage.Adj (Sum.inl 3) (Sum.inr ⟨7⟩) := tutte_adj_inl_inr (by decide)
    have h17 : tutteEightCage.Adj (Sum.inr ⟨7⟩) (Sum.inl 1) := tutte_adj_inr_inl (by decide)
    have h11 : tutteEightCage.Adj (Sum.inl 1) (Sum.inr ⟨1⟩) := tutte_adj_inl_inr (by decide)
    have h71 : tutteEightCage.Adj (Sum.inr ⟨1⟩) (Sum.inl 7) := tutte_adj_inr_inl (by decide)
    have h73 : tutteEightCage.Adj (Sum.inl 7) (Sum.inr ⟨3⟩) := tutte_adj_inl_inr (by decide)
    have h03 : tutteEightCage.Adj (Sum.inr ⟨3⟩) (Sum.inl 0) := tutte_adj_inr_inl (by decide)
    let c : tutteEightCage.Walk (Sum.inl 0) (Sum.inl 0) :=
      .cons h00 (.cons h30 (.cons h37 (.cons h17
        (.cons h11 (.cons h71 (.cons h73 (.cons h03 .nil)))))))
    have hc : c.IsCycle := by
      refine SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, by simp [c]⟩
      rw [SimpleGraph.Walk.isPath_def]
      change ([Sum.inr (⟨0⟩ : BlockIncidence.Line BlockIncidence.symplecticW2Lines), Sum.inl 3,
        Sum.inr ⟨7⟩, Sum.inl 1, Sum.inr ⟨1⟩, Sum.inl 7, Sum.inr ⟨3⟩, Sum.inl 0] : List _).Nodup
      decide
    exact hc.egirth_le_length
  · have h4 : 4 ≤ w.length := Configuration.four_le_length_of_isCycle_leviGraph hw
    have heven : Even w.length := Configuration.even_length_walk_leviGraph_self w
    have hpl : Configuration.PartialLinear (Fin 15)
        (BlockIncidence.Line BlockIncidence.symplecticW2Lines) :=
      IsGeneralizedQuadrangle.partialLinear_of_isGeneralizedQuadrangle
        (blocks := BlockIncidence.symplecticW2Lines) (s := 2) (t := 2)
    have hne4 : w.length ≠ 4 :=
      Configuration.forall_isCycle_length_ne_four_leviGraph_iff_partialLinear.mpr hpl u w hw
    have hne6 : w.length ≠ 6 := by
      rcases u with p | l
      · exact no_six_cycle_tutteEightCage_inl hw
      · exact no_six_cycle_tutteEightCage_inr hw
    obtain ⟨m, hm⟩ := heven
    change ((8 : ℕ) : ℕ∞) ≤ (w.length : ℕ∞)
    exact Nat.cast_le.mpr (by omega)

/-- Tutte's `8`-cage has `ℕ`-valued girth `8`. -/
theorem girth_tutteEightCage : tutteEightCage.girth = 8 := by
  rw [SimpleGraph.girth, egirth_tutteEightCage]
  rfl

end StructureTutte

/-! ### 2. `W(2)` Collinearity Graph `SRG(15, 6, 1, 3)` and Characteristic Polynomial -/

section CollinearitySpectrum

private lemma card_commonNeighbors_eq_of_gq {P L : Type*} [Fintype L] [Fintype P]
    {blocks : L → Finset P} {s t : ℕ} [hQ : IsGeneralizedQuadrangle blocks s t]
    [DecidableRel (BlockIncidence.collinearityGraph blocks).Adj]
    {v w : P} (hvw : v ≠ w) (hnadj : ¬ (BlockIncidence.collinearityGraph blocks).Adj v w) :
    Fintype.card ((BlockIncidence.collinearityGraph blocks).commonNeighbors v w) = t + 1 := by
  classical
  have hncol : ¬ BlockIncidence.Collinear blocks v w := fun hcol ↦
    hnadj ((BlockIncidence.collinearityGraph_adj blocks v w).mpr ⟨hvw, hcol⟩)
  have hwin (l : BlockIncidence.pointPencil blocks v) : w ∉ blocks l.1 := fun hwl ↦
    hncol ⟨l.1, (BlockIncidence.mem_pointPencil blocks).mp l.2, hwl⟩
  let f : BlockIncidence.pointPencil blocks v →
      (BlockIncidence.collinearityGraph blocks).commonNeighbors v w := fun l ↦
    let z := Classical.choose (hQ.existsUnique_collinear_on_line w l.1 (hwin l))
    have hz := Classical.choose_spec (hQ.existsUnique_collinear_on_line w l.1 (hwin l))
    ⟨z, by
      have hzl : z ∈ blocks l.1 := hz.1.1
      have hzw : BlockIncidence.Collinear blocks w z := hz.1.2
      have hzv : z ≠ v := fun h ↦ hncol (h ▸ hzw.symm)
      have hzwn : z ≠ w := fun h ↦ hwin l (h ▸ hzl)
      exact ⟨(BlockIncidence.collinearityGraph_adj blocks v z).mpr
        ⟨hzv.symm, l.1, (BlockIncidence.mem_pointPencil blocks).mp l.2, hzl⟩,
        (BlockIncidence.collinearityGraph_adj blocks w z).mpr ⟨hzwn.symm, hzw⟩⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun l₁ l₂ heq ↦ ?_, fun ⟨z, hzv, hzw⟩ ↦ ?_⟩
    · have hz₁ := (Classical.choose_spec (hQ.existsUnique_collinear_on_line w l₁.1 (hwin l₁))).1.1
      have hz₂ := (Classical.choose_spec (hQ.existsUnique_collinear_on_line w l₂.1 (hwin l₂))).1.1
      have hzeq : Classical.choose (hQ.existsUnique_collinear_on_line w l₁.1 (hwin l₁)) =
          Classical.choose (hQ.existsUnique_collinear_on_line w l₂.1 (hwin l₂)) :=
        congrArg Subtype.val heq
      have hzv : Classical.choose (hQ.existsUnique_collinear_on_line w l₁.1 (hwin l₁)) ≠ v := by
        intro h
        have hcol := (Classical.choose_spec
          (hQ.existsUnique_collinear_on_line w l₁.1 (hwin l₁))).1.2
        exact hncol (h ▸ hcol.symm)
      exact Subtype.ext (IsGeneralizedQuadrangle.line_eq_of_mem (blocks := blocks) (s := s) (t := t)
        hzv.symm ((BlockIncidence.mem_pointPencil blocks).mp l₁.2) hz₁
        ((BlockIncidence.mem_pointPencil blocks).mp l₂.2) (hzeq ▸ hz₂))
    · obtain ⟨hvz, l, hvl, hzl⟩ := (BlockIncidence.collinearityGraph_adj blocks v z).mp hzv
      obtain ⟨hwz, hcol_wz⟩ := (BlockIncidence.collinearityGraph_adj blocks w z).mp hzw
      let l' : BlockIncidence.pointPencil blocks v :=
        ⟨l, (BlockIncidence.mem_pointPencil blocks).mpr hvl⟩
      refine ⟨l', Subtype.ext ?_⟩
      have huniq := (Classical.choose_spec
        (hQ.existsUnique_collinear_on_line w l'.1 (hwin l'))).2
      exact (huniq z ⟨hzl, hcol_wz⟩).symm
  rw [← Fintype.card_congr (Equiv.ofBijective f hbij), Fintype.card_coe, hQ.card_pointPencil v]

private lemma isSRGWith_collinearityGraph_symplecticW2
    [DecidableRel (BlockIncidence.collinearityGraph BlockIncidence.symplecticW2Lines).Adj] :
    (BlockIncidence.collinearityGraph BlockIncidence.symplecticW2Lines).IsSRGWith 15 6 1 3 := by
  let Γ := BlockIncidence.collinearityGraph BlockIncidence.symplecticW2Lines
  refine ⟨Fintype.card_fin 15, ?_, ?_, ?_⟩
  · simpa only [Γ] using
      IsGeneralizedQuadrangle.isRegularOfDegree_collinearityGraph
        (blocks := BlockIncidence.symplecticW2Lines) (s := 2) (t := 2)
  · intro v w hvw
    rw [Set.fintypeCard_eq_ncard]
    simpa only [Γ] using
      IsGeneralizedQuadrangle.ncard_commonNeighbors_collinearityGraph_eq
        (blocks := BlockIncidence.symplecticW2Lines) (s := 2) (t := 2) hvw
  · intro v w hvw hnadj
    exact card_commonNeighbors_eq_of_gq (blocks := BlockIncidence.symplecticW2Lines)
      (s := 2) (t := 2) hvw hnadj

private lemma charpoly_adjMatrix_collinearityGraph_symplecticW2
    [DecidableRel (BlockIncidence.collinearityGraph BlockIncidence.symplecticW2Lines).Adj] :
    ((BlockIncidence.collinearityGraph BlockIncidence.symplecticW2Lines).adjMatrix ℝ).charpoly =
      (Polynomial.X - 6) * (Polynomial.X - 1) ^ 9 * (Polynomial.X + 3) ^ 5 := by
  let Γ := BlockIncidence.collinearityGraph BlockIncidence.symplecticW2Lines
  have hsrg : Γ.IsSRGWith 15 6 1 3 := isSRGWith_collinearityGraph_symplecticW2
  have hdisc : SimpleGraph.srgDiscriminant 6 1 3 = 16 := by
    rw [SimpleGraph.srgDiscriminant_def]
    norm_num
  have hsqrt : Real.sqrt (SimpleGraph.srgDiscriminant 6 1 3) = 4 := by
    rw [hdisc, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpos_eig : SimpleGraph.srgEigPos 6 1 3 = 1 := by
    rw [SimpleGraph.srgEigPos_def, hsqrt]
    norm_num
  have hneg_eig : SimpleGraph.srgEigNeg 6 1 3 = -3 := by
    rw [SimpleGraph.srgEigNeg_def, hsqrt]
    norm_num
  have hthree := hsrg.hasThreeEigenvalues (by norm_num) (by norm_num)
  have hm1_real : (Γ.eigenvalueMultiplicity (SimpleGraph.srgEigPos 6 1 3) : ℝ) = 9 := by
    rw [hsrg.eigenvalueMultiplicity_srgEigPos_eq (by norm_num) (by norm_num), hsqrt]
    norm_num
  have hm1 : Γ.eigenvalueMultiplicity 1 = 9 := by
    rw [← hpos_eig]
    exact Nat.cast_injective hm1_real
  have hsum := hsrg.sum_eigenvalueMultiplicity (by norm_num) (by norm_num)
  rw [hpos_eig, hneg_eig, hm1] at hsum
  have hm2 : Γ.eigenvalueMultiplicity (-3) = 5 := by omega
  rw [hthree.charpoly_eq, hpos_eig, hneg_eig, hm1, hm2]
  simp only [Nat.cast_ofNat, Polynomial.C_ofNat, Polynomial.C_1, Polynomial.C_neg, sub_neg_eq_add]

end CollinearitySpectrum

/-! ### 3. Spectrum of Tutte's `8`-Cage and Avoidance of `(-2, 0)` -/

section TutteSpectrum

private lemma multiset_prod_map_const_mul {α : Type*} [CommRing α] (c : α) (s : Multiset α) :
    (s.map (c * ·)).prod = c ^ s.card * s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ', ih]
    ring

/-- Exact real adjacency characteristic polynomial of Tutte's `8`-cage:
`(X - 3) * (X + 3) * (X - 2) ^ 9 * (X + 2) ^ 9 * X ^ 10`. -/
theorem charpoly_adjMatrix_tutteEightCage :
    (tutteEightCage.adjMatrix ℝ).charpoly =
      (Polynomial.X - 3) * (Polynomial.X + 3) * (Polynomial.X - 2) ^ 9 *
        (Polynomial.X + 2) ^ 9 * Polynomial.X ^ 10 := by
  classical
  let Γ := BlockIncidence.collinearityGraph BlockIncidence.symplecticW2Lines
  let eL : BlockIncidence.Line BlockIncidence.symplecticW2Lines ≃ Fin 15 :=
    BlockIncidence.Line.equiv BlockIncidence.symplecticW2Lines
  let e : (Fin 15 ⊕ BlockIncidence.Line BlockIncidence.symplecticW2Lines) ≃ (Fin 15 ⊕ Fin 15) :=
    Equiv.sumCongr (Equiv.refl (Fin 15)) eL
  let A : Matrix (Fin 15 ⊕ Fin 15) (Fin 15 ⊕ Fin 15) ℝ :=
    Matrix.reindex e e (tutteEightCage.adjMatrix ℝ)
  let N : Matrix (Fin 15) (Fin 15) ℝ :=
    Matrix.of fun p l ↦ if p ∈ BlockIncidence.symplecticW2Lines l then 1 else 0
  have hA_char : A.charpoly = (tutteEightCage.adjMatrix ℝ).charpoly :=
    Matrix.charpoly_reindex e (tutteEightCage.adjMatrix ℝ)
  have hN_symm : Nᵀ = N := by
    ext l p
    simp only [Matrix.transpose_apply, Matrix.of_apply, N]
    have heq := BlockIncidence.Duality.mem_blocks_iff BlockIncidence.symplecticW2Duality l p
    simp only [BlockIncidence.symplecticW2Duality_pointToLine_apply,
      BlockIncidence.symplecticW2Duality_lineToPoint_apply] at heq
    simp only [heq]
  have hA_blocks : A = Matrix.fromBlocks 0 N Nᵀ 0 := by
    ext (p | l) (q | m)
    · simp [A, e, SimpleGraph.adjMatrix_apply]
    · simp [A, e, eL, N, SimpleGraph.adjMatrix_apply]
    · simp [A, e, eL, N, SimpleGraph.adjMatrix_apply]
    · simp [A, e, SimpleGraph.adjMatrix_apply]
  have hNNT : N * Nᵀ = (3 : ℝ) • (1 : Matrix (Fin 15) (Fin 15) ℝ) + Γ.adjMatrix ℝ := by
    ext p q
    rw [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      SimpleGraph.adjMatrix_apply]
    have hsum : (∑ l : Fin 15, N p l * Nᵀ l q) =
        ((Finset.univ.filter fun l : Fin 15 ↦
          p ∈ BlockIncidence.symplecticW2Lines l ∧
            q ∈ BlockIncidence.symplecticW2Lines l).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hp : p ∈ BlockIncidence.symplecticW2Lines l <;>
        by_cases hq : q ∈ BlockIncidence.symplecticW2Lines l <;>
        simp only [Matrix.transpose_apply, Matrix.of_apply, N, hp, hq, ↓reduceIte, and_self,
          and_false, false_and, mul_one, mul_zero, Nat.cast_one, Nat.cast_zero]
    rw [hsum]
    by_cases hpq : p = q
    · subst hpq
      have hcard : (Finset.univ.filter fun l : Fin 15 ↦
          p ∈ BlockIncidence.symplecticW2Lines l ∧
            p ∈ BlockIncidence.symplecticW2Lines l).card = 3 := by
        simpa [and_self, BlockIncidence.pointPencil_def] using
          (IsGeneralizedQuadrangle.card_pointPencil
            (blocks := BlockIncidence.symplecticW2Lines) (s := 2) (t := 2) p)
      rw [hcard, Matrix.one_apply_eq]
      simp
    · rw [Matrix.one_apply_ne hpq, mul_zero, zero_add]
      by_cases hadj : Γ.Adj p q
      · obtain ⟨l₀, hl₀, huniq⟩ :=
          IsGeneralizedQuadrangle.existsUnique_line_of_adj
            (blocks := BlockIncidence.symplecticW2Lines) (s := 2) (t := 2) hadj
        have hfilt : (Finset.univ.filter fun l : Fin 15 ↦
            p ∈ BlockIncidence.symplecticW2Lines l ∧
              q ∈ BlockIncidence.symplecticW2Lines l) = {l₀} := by
          ext l
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h ↦ huniq l h, fun h ↦ h ▸ hl₀⟩
        rw [hfilt, Finset.card_singleton]
        simp [hadj]
      · have hfilt : (Finset.univ.filter fun l : Fin 15 ↦
            p ∈ BlockIncidence.symplecticW2Lines l ∧
              q ∈ BlockIncidence.symplecticW2Lines l) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro l _ ⟨hpl, hql⟩
          exact hadj ((BlockIncidence.collinearityGraph_adj
            BlockIncidence.symplecticW2Lines p q).mpr ⟨hpq, l, hpl, hql⟩)
        rw [hfilt, Finset.card_empty]
        simp [hadj]
  have hNTN : Nᵀ * N = (3 : ℝ) • (1 : Matrix (Fin 15) (Fin 15) ℝ) + Γ.adjMatrix ℝ := by
    rw [hN_symm]
    simpa only [hN_symm] using hNNT
  have hAsq : A ^ 2 = Matrix.fromBlocks
      ((3 : ℝ) • (1 : Matrix (Fin 15) (Fin 15) ℝ) + Γ.adjMatrix ℝ) 0 0
      ((3 : ℝ) • (1 : Matrix (Fin 15) (Fin 15) ℝ) + Γ.adjMatrix ℝ) := by
    rw [sq, hA_blocks, Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hNNT, hNTN]
  let B : Matrix (Fin 15) (Fin 15) ℝ :=
    (3 : ℝ) • (1 : Matrix (Fin 15) (Fin 15) ℝ) + Γ.adjMatrix ℝ
  have hB_char : B.charpoly =
      (Polynomial.X - 9) * (Polynomial.X - 4) ^ 9 * Polynomial.X ^ 5 := by
    refine Polynomial.funext fun x ↦ ?_
    have hmat : Matrix.scalar (Fin 15) x - B = Matrix.scalar (Fin 15) (x - 3) - Γ.adjMatrix ℝ := by
      ext i j
      by_cases hij : i = j <;> simp [B, hij, sub_eq_add_neg, add_left_comm, add_comm]
    rw [Matrix.eval_charpoly, hmat, ← Matrix.eval_charpoly,
      charpoly_adjMatrix_collinearityGraph_symplecticW2]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_ofNat]
    ring
  have hAsq_char : (A ^ 2).charpoly =
      ((Polynomial.X - 9) * (Polynomial.X - 4) ^ 9 * Polynomial.X ^ 5) ^ 2 := by
    rw [hAsq, Matrix.charpoly_fromBlocks_zero₁₂, hB_char, sq]
  have hbip : tutteEightCage.Colorable 2 := by
    simpa only [SimpleGraph.IsBipartite] using
      Configuration.isBipartite_leviGraph (Fin 15)
        (BlockIncidence.Line BlockIncidence.symplecticW2Lines)
  have hcomp : A.charpoly.comp (-Polynomial.X) = A.charpoly := by
    have hprod : A.charpoly = (tutteEightCage.spectrumMultiset.map
        fun θ ↦ Polynomial.X - Polynomial.C θ).prod := by
      rw [hA_char, tutteEightCage.spectrumMultiset_eq_map_adjEigenvalues, Multiset.map_map,
        tutteEightCage.charpoly_adjMatrix_real_eq_prod]
      rfl
    have hcard30 : tutteEightCage.spectrumMultiset.card = 30 := by
      rw [tutteEightCage.card_spectrumMultiset, Fintype.card_sum, Fintype.card_fin,
        BlockIncidence.Line.fintypeCard_eq, Fintype.card_fin]
    have h1 : A.charpoly.comp (-Polynomial.X) =
        ((tutteEightCage.spectrumMultiset.map fun θ ↦ -Polynomial.X - Polynomial.C θ).prod) := by
      rw [hprod, ← Polynomial.coe_compRingHom_apply, map_multiset_prod, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun θ _ ↦ ?_
      simp
    have h2 : (tutteEightCage.spectrumMultiset.map fun θ ↦ -Polynomial.X - Polynomial.C θ).prod =
        (-1 : ℝ[X]) ^ tutteEightCage.spectrumMultiset.card *
          ((tutteEightCage.spectrumMultiset.map
            fun θ ↦ Polynomial.X - Polynomial.C (-θ)).prod) := by
      have hmap :
          (tutteEightCage.spectrumMultiset.map fun θ ↦ -Polynomial.X - Polynomial.C θ) =
          ((tutteEightCage.spectrumMultiset.map fun θ ↦ Polynomial.X - Polynomial.C (-θ)).map
            ((-1 : ℝ[X]) * ·)) := by
        rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun θ _ ↦ ?_
        simp only [Function.comp_apply, map_neg]
        ring
      rw [hmap, multiset_prod_map_const_mul, Multiset.card_map]
    have h3 : (tutteEightCage.spectrumMultiset.map fun θ ↦ Polynomial.X - Polynomial.C (-θ)).prod =
        A.charpoly := by
      rw [show (fun θ : ℝ ↦ Polynomial.X - Polynomial.C (-θ)) =
          (fun θ : ℝ ↦ Polynomial.X - Polynomial.C θ) ∘ Neg.neg from rfl,
        ← Multiset.map_map, hbip.spectrumMultiset_map_neg, ← hprod]
    rw [h1, h2, hcard30, show (-1 : ℝ[X]) ^ 30 = 1 by norm_num, one_mul, h3]
  let Q : ℝ[X] :=
    (Polynomial.X - 3) * (Polynomial.X + 3) * (Polynomial.X - 2) ^ 9 *
      (Polynomial.X + 2) ^ 9 * Polynomial.X ^ 10
  have hsq_poly : A.charpoly ^ 2 = Q ^ 2 := by
    refine Polynomial.funext fun x ↦ ?_
    have heval_neg : A.charpoly.eval (-x) = A.charpoly.eval x := by
      simpa [Polynomial.eval_comp] using congrArg (Polynomial.eval x) hcomp
    have hdet_neg : (Matrix.scalar (Fin 15 ⊕ Fin 15) x + A).det = A.charpoly.eval (-x) := by
      have hmat : Matrix.scalar (Fin 15 ⊕ Fin 15) (-x) - A =
          -(Matrix.scalar (Fin 15 ⊕ Fin 15) x + A) := by
        ext i j
        by_cases hij : i = j <;> simp [hij, sub_eq_add_neg, add_comm]
      rw [Matrix.eval_charpoly, hmat, Matrix.det_neg, Fintype.card_sum, Fintype.card_fin,
        show (-1 : ℝ) ^ (15 + 15) = 1 by norm_num, one_mul]
    have hsc (t : ℝ) : Matrix.scalar (Fin 15 ⊕ Fin 15) t =
        t • (1 : Matrix (Fin 15 ⊕ Fin 15) (Fin 15 ⊕ Fin 15) ℝ) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    have hmul_sq : (Matrix.scalar (Fin 15 ⊕ Fin 15) x - A) *
        (Matrix.scalar (Fin 15 ⊕ Fin 15) x + A) =
        Matrix.scalar (Fin 15 ⊕ Fin 15) (x ^ 2) - A ^ 2 := by
      rw [hsc x, hsc (x ^ 2), Matrix.mul_add, Matrix.sub_mul, Matrix.sub_mul]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, ← sq, smul_pow,
        one_pow]
      abel
    have hLHS : (A.charpoly ^ 2).eval x = (A ^ 2).charpoly.eval (x ^ 2) := by
      calc
        (A.charpoly ^ 2).eval x = A.charpoly.eval x * A.charpoly.eval (-x) := by
          rw [Polynomial.eval_pow, sq, heval_neg]
        _ = (Matrix.scalar (Fin 15 ⊕ Fin 15) x - A).det *
            (Matrix.scalar (Fin 15 ⊕ Fin 15) x + A).det := by
          rw [Matrix.eval_charpoly, hdet_neg]
        _ = (A ^ 2).charpoly.eval (x ^ 2) := by
          rw [← Matrix.det_mul, hmul_sq, ← Matrix.eval_charpoly]
    have hRHS : (Q ^ 2).eval x = (A ^ 2).charpoly.eval (x ^ 2) := by
      rw [hAsq_char]
      simp only [Q, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
      ring
    exact hLHS.trans hRHS.symm
  have hQ_monic : Q.Monic := by
    have h1 : (Polynomial.X - (3 : ℝ[X])).Monic := Polynomial.monic_X_sub_C 3
    have h2 : (Polynomial.X + (3 : ℝ[X])).Monic := Polynomial.monic_X_add_C 3
    have h3 : ((Polynomial.X - (2 : ℝ[X])) ^ 9).Monic := (Polynomial.monic_X_sub_C 2).pow 9
    have h4 : ((Polynomial.X + (2 : ℝ[X])) ^ 9).Monic := (Polynomial.monic_X_add_C 2).pow 9
    have h5 : (Polynomial.X ^ 10 : ℝ[X]).Monic := Polynomial.monic_X_pow 10
    exact (((h1.mul h2).mul h3).mul h4).mul h5
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_poly with hEq | hNeg
  · exact hA_char.symm.trans hEq
  · exfalso
    have hlc1 : A.charpoly.leadingCoeff = 1 := (Matrix.charpoly_monic A).leadingCoeff
    have hlc2 : (-Q).leadingCoeff = -1 := by
      rw [Polynomial.leadingCoeff_neg, hQ_monic.leadingCoeff]
    rw [hNeg, hlc2] at hlc1
    norm_num at hlc1

/-- Tutte's `8`-cage has no adjacency eigenvalues in `(-2, 0)`. -/
theorem noEigenvaluesInOpenNegTwoZero_tutteEightCage :
    NoEigenvaluesInOpenNegTwoZero tutteEightCage := by
  rw [noEigenvaluesInOpenNegTwoZero_iff_forall_eval_charpoly_ne_zero]
  intro x ⟨hm2, h0⟩
  rw [charpoly_adjMatrix_tutteEightCage]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_ofNat]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_
  · linarith
  · linarith
  · exact pow_ne_zero 9 (by linarith)
  · exact pow_ne_zero 9 (by linarith)
  · exact pow_ne_zero 10 h0.ne

end TutteSpectrum

end Papers.arxiv_2506_05861
