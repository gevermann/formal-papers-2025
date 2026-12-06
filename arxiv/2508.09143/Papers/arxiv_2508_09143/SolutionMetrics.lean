module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wagner da Rocha, Carlile Lavor, Leo
   Liberti, Leticia de Melo Costa, Leonardo D. Secchin, Therese E. Malliavin, "An Angle-Based
   Algorithmic Framework for the Interval Discretizable Distance Geometry Problem",
   arXiv:2508.09143 (v3), https://arxiv.org/abs/2508.09143. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2508_09143.AlgorithmicFramework
public import Papers.arxiv_2508_09143.ProteinOrder
import Mathlib.Tactic

/-!
# Three-Dimensional Protein Realization Witness and Solution Quality Metrics

Formalization of two components for `arXiv:2508.09143v3` (`2026_jogo.tex`):
1. **Joint Non-Vacuity Witness (Section 4)**: explicit non-coplanar 12-atom (`nRes = 2`)
   realization `twoResidueCoords` in `EuclideanSpace ℝ (Fin 3)` and `twoResidueInstance` jointly
   satisfying `IsProteinIDGPInstance`, `hcOrder_isIDDGPOrder`, `IsRealization`,
   `intervalEdges.Nonempty`, `¬ Coplanar ℝ`, and end-to-end `iabpSearch` soundness/completeness.
2. **Solution Quality Metrics (Section 5 of `2026_jogo.tex`)**:
   `IDGPInstance.edgeDistanceError`, `IDGPInstance.meanDistanceError` (`MDE`),
   `IDGPInstance.largestDistanceError` (`LDE`), and `rmsd` minimizing over `SO(3)`
   (`specialOrthogonalGroup3`, i.e., `3 × 3` orthogonal matrices with determinant `1`), with
   non-negativity, `MDE ≤ LDE`, realization characterizations, `rmsd x x = 0`, symmetry,
   `SO(3)` proper-rotation invariance, simultaneous `O(3)` invariance, and compactness attainment
   `rmsd_attained`.
-/

public section

namespace Papers.arxiv_2508_09143

open scoped RealInnerProductSpace Matrix

/-! ### Part 1: Concrete Non-Degenerate 12-Atom (`nRes = 2`) `ℝ³` Realization Witness -/

private theorem norm_sq_eq3 (p : EuclideanSpace ℝ (Fin 3)) :
    ‖p‖ ^ 2 = p.ofLp 0 ^ 2 + p.ofLp 1 ^ 2 + p.ofLp 2 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]

private theorem inner_eq3 (p q : EuclideanSpace ℝ (Fin 3)) :
    ⟪p, q⟫ = p.ofLp 0 * q.ofLp 0 + p.ofLp 1 * q.ofLp 1 + p.ofLp 2 * q.ofLp 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]

/-- Euclidean distance on unordered vertex pairs `Sym2 V`. -/
noncomputable def sym2Dist {V : Type*} (x : V → EuclideanSpace ℝ (Fin 3)) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v ↦ ‖x u - x v‖, fun u v ↦ by dsimp only; rw [norm_sub_rev]⟩ e

@[simp] theorem sym2Dist_mk {V : Type*} (x : V → EuclideanSpace ℝ (Fin 3)) (u v : V) :
    sym2Dist x s(u, v) = ‖x u - x v‖ := by rfl

/-- Explicit non-coplanar 3D coordinates for the `12` atoms of `ProteinAtom 2`, placing atom `a`
with `hc`-index `k ∈ {0, ..., 11}` on the twisted cubic `(k, k², k³) ∈ ℝ³`. -/
def twoResidueCoords (a : ProteinAtom 2) : EuclideanSpace ℝ (Fin 3) :=
  let t : ℝ := (((hcOrderEquiv (by decide : 1 ≤ 2)).symm a).val : ℝ)
  WithLp.toLp 2 ![t, t ^ 2, t ^ 3]

theorem twoResidueCoords_def (a : ProteinAtom 2) :
    twoResidueCoords a =
      let t : ℝ := (((hcOrderEquiv (by decide : 1 ≤ 2)).symm a).val : ℝ)
      WithLp.toLp 2 ![t, t ^ 2, t ^ 3] := by rfl

private theorem twoResidueCoords_ofLp (a : ProteinAtom 2) :
    (twoResidueCoords a).ofLp 0 = (((hcOrderEquiv (by decide : 1 ≤ 2)).symm a).val : ℝ) ∧
      (twoResidueCoords a).ofLp 1 = (((hcOrderEquiv (by decide : 1 ≤ 2)).symm a).val : ℝ) ^ 2 ∧
      (twoResidueCoords a).ofLp 2 = (((hcOrderEquiv (by decide : 1 ≤ 2)).symm a).val : ℝ) ^ 3 :=
  ⟨rfl, rfl, rfl⟩

private theorem one_le_norm_twoResidueCoords_sub {u v : ProteinAtom 2} (huv : u ≠ v) :
    1 ≤ ‖twoResidueCoords u - twoResidueCoords v‖ := by
  let iu := ((hcOrderEquiv (by decide : 1 ≤ 2)).symm u).val
  let iv := ((hcOrderEquiv (by decide : 1 ≤ 2)).symm v).val
  have hIdxNe : iu ≠ iv := fun hEq ↦
    huv ((hcOrderEquiv (by decide : 1 ≤ 2)).symm.injective (Fin.ext hEq))
  have hDiffSq : (1 : ℝ) ≤ ((iu : ℝ) - (iv : ℝ)) ^ 2 := by
    rcases Nat.lt_or_gt_of_ne hIdxNe with hlt | hgt
    · have hle : (iu : ℝ) + 1 ≤ (iv : ℝ) := by exact_mod_cast hlt
      nlinarith
    · have hle : (iv : ℝ) + 1 ≤ (iu : ℝ) := by exact_mod_cast hgt
      nlinarith
  have hu := twoResidueCoords_ofLp u; have hv := twoResidueCoords_ofLp v
  have hNormSq : ‖twoResidueCoords u - twoResidueCoords v‖ ^ 2 =
      ((iu : ℝ) - (iv : ℝ)) ^ 2 +
        (((iu : ℝ) ^ 2 - (iv : ℝ) ^ 2) ^ 2 + ((iu : ℝ) ^ 3 - (iv : ℝ) ^ 3) ^ 2) := by
    rw [norm_sq_eq3]
    simp only [PiLp.sub_apply, hu.1, hu.2.1, hu.2.2, hv.1, hv.2.1, hv.2.2, iu, iv]; ring
  have hSqGe1 : (1 : ℝ) ≤ ‖twoResidueCoords u - twoResidueCoords v‖ ^ 2 := by
    nlinarith [sq_nonneg ((iu : ℝ) ^ 2 - (iv : ℝ) ^ 2), sq_nonneg ((iu : ℝ) ^ 3 - (iv : ℝ) ^ 3)]
  nlinarith [norm_nonneg (twoResidueCoords u - twoResidueCoords v)]

private theorem law_of_cosines_twoResidueCoords {a b c : ProteinAtom 2}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ∃ θ ∈ Set.Ioo 0 Real.pi,
      ‖twoResidueCoords a - twoResidueCoords c‖ ^ 2 =
        ‖twoResidueCoords a - twoResidueCoords b‖ ^ 2 +
          ‖twoResidueCoords b - twoResidueCoords c‖ ^ 2 -
          2 * ‖twoResidueCoords a - twoResidueCoords b‖ *
            ‖twoResidueCoords b - twoResidueCoords c‖ * Real.cos θ := by
  set u := twoResidueCoords a - twoResidueCoords b
  set w := twoResidueCoords c - twoResidueCoords b
  have huPos : 0 < ‖u‖ := lt_of_lt_of_le zero_lt_one (one_le_norm_twoResidueCoords_sub hab)
  have hwPos : 0 < ‖w‖ := lt_of_lt_of_le zero_lt_one (one_le_norm_twoResidueCoords_sub hbc.symm)
  let ta : ℝ := (((hcOrderEquiv (by decide : 1 ≤ 2)).symm a).val : ℝ)
  let tb : ℝ := (((hcOrderEquiv (by decide : 1 ≤ 2)).symm b).val : ℝ)
  let tc : ℝ := (((hcOrderEquiv (by decide : 1 ≤ 2)).symm c).val : ℝ)
  have hta_tb : ta ≠ tb := fun h ↦
    hab ((hcOrderEquiv (by decide : 1 ≤ 2)).symm.injective (Fin.ext (Nat.cast_injective h)))
  have htc_tb : tc ≠ tb := fun h ↦
    hbc.symm ((hcOrderEquiv (by decide : 1 ≤ 2)).symm.injective (Fin.ext (Nat.cast_injective h)))
  have htc_ta : tc ≠ ta := fun h ↦
    hac.symm ((hcOrderEquiv (by decide : 1 ≤ 2)).symm.injective (Fin.ext (Nat.cast_injective h)))
  have ha := twoResidueCoords_ofLp a; have hb := twoResidueCoords_ofLp b
  have hc := twoResidueCoords_ofLp c
  have hLagrange : ‖u‖ ^ 2 * ‖w‖ ^ 2 - ⟪u, w⟫ ^ 2 =
      ((ta - tb) * (tc - tb) * (tc - ta)) ^ 2 +
        (u.ofLp 0 * w.ofLp 2 - u.ofLp 2 * w.ofLp 0) ^ 2 +
        (u.ofLp 1 * w.ofLp 2 - u.ofLp 2 * w.ofLp 1) ^ 2 := by
    rw [norm_sq_eq3, norm_sq_eq3, inner_eq3]
    simp only [u, w, PiLp.sub_apply, ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2,
      hc.1, hc.2.1, hc.2.2, ta, tb, tc]; ring
  have hCrossPos : 0 < ((ta - tb) * (tc - tb) * (tc - ta)) ^ 2 :=
    sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hta_tb) (sub_ne_zero.mpr htc_tb))
      (sub_ne_zero.mpr htc_ta))
  have hStrictCS : ⟪u, w⟫ ^ 2 < (‖u‖ * ‖w‖) ^ 2 := by
    have : 0 < ‖u‖ ^ 2 * ‖w‖ ^ 2 - ⟪u, w⟫ ^ 2 := by rw [hLagrange]; positivity
    linarith [show (‖u‖ * ‖w‖) ^ 2 = ‖u‖ ^ 2 * ‖w‖ ^ 2 by ring]
  have hAbsInner : |⟪u, w⟫| < ‖u‖ * ‖w‖ := by
    simpa [abs_of_pos (mul_pos huPos hwPos)] using sq_lt_sq.mp hStrictCS
  rw [abs_lt] at hAbsInner
  set cVal := ⟪u, w⟫ / (‖u‖ * ‖w‖)
  have hcLt1 : cVal < 1 := (div_lt_one (mul_pos huPos hwPos)).mpr hAbsInner.2
  have hcGtNeg1 : -1 < cVal := (lt_div_iff₀ (mul_pos huPos hwPos)).mpr (by linarith [hAbsInner.1])
  refine ⟨Real.arccos cVal, ⟨Real.arccos_pos.mpr hcLt1, Real.arccos_lt_pi.mpr hcGtNeg1⟩, ?_⟩
  rw [Real.cos_arccos hcGtNeg1.le hcLt1.le,
    show twoResidueCoords a - twoResidueCoords c = u - w by simp [u, w],
    show ‖u - w‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 - 2 * ⟪u, w⟫ by
      rw [norm_sq_eq3, norm_sq_eq3, norm_sq_eq3, inner_eq3]; simp only [PiLp.sub_apply]; ring,
    norm_sub_rev (twoResidueCoords b) (twoResidueCoords c),
    show 2 * ‖u‖ * ‖w‖ * cVal = 2 * ⟪u, w⟫ by dsimp [cVal]; field_simp [huPos.ne', hwPos.ne']]

/-- Underlying graph of the concrete 2-residue (`12`-atom) protein instance. -/
def twoResidueGraph : SimpleGraph (ProteinAtom 2) :=
  SimpleGraph.fromEdgeSet
    (proteinExactEdgeSet (by decide : 1 ≤ 2) ∪ proteinNOESYEdges (by decide : 1 ≤ 2))

theorem twoResidueGraph_edgeSet :
    twoResidueGraph.edgeSet =
      proteinExactEdgeSet (by decide : 1 ≤ 2) ∪ proteinNOESYEdges (by decide : 1 ≤ 2) := by
  rw [twoResidueGraph, SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
  rintro e (heEx | heNOESY) heDiag
  · exact not_isDiag_of_mem_proteinExactEdgeSet heEx heDiag
  · exact not_isDiag_of_mem_proteinNOESYEdges heNOESY heDiag

/-- Concrete `IDGPInstance (ProteinAtom 2)` induced by `twoResidueCoords`. -/
noncomputable def twoResidueInstance : IDGPInstance (ProteinAtom 2) where
  graph := twoResidueGraph
  dLo e := by
    classical exact if e ∈ proteinExactEdgeSet (by decide : 1 ≤ 2) then sym2Dist twoResidueCoords e
      else sym2Dist twoResidueCoords e - 1 / 10
  dHi e := by
    classical exact if e ∈ proteinExactEdgeSet (by decide : 1 ≤ 2) then sym2Dist twoResidueCoords e
      else sym2Dist twoResidueCoords e + 1 / 10
  dLo_pos := by
    classical
    intro e he; rw [twoResidueGraph_edgeSet] at he
    have hNotDiag : ¬ e.IsDiag :=
      he.elim not_isDiag_of_mem_proteinExactEdgeSet not_isDiag_of_mem_proteinNOESYEdges
    induction e using Sym2.ind with
    | _ u v =>
      have := one_le_norm_twoResidueCoords_sub (Sym2.mk_isDiag_iff.not.mp hNotDiag)
      simp only [sym2Dist_mk]; split_ifs <;> linarith
  dLo_le_dHi := by classical intro e _; split_ifs <;> linarith

theorem twoResidueInstance_exactEdges :
    twoResidueInstance.exactEdges = proteinExactEdgeSet (by decide : 1 ≤ 2) := by
  classical
  ext e; rw [IDGPInstance.mem_exactEdges_iff, twoResidueInstance, twoResidueGraph_edgeSet]
  dsimp only
  refine ⟨fun ⟨_, hEq⟩ ↦ ?_, fun heEx ↦ ⟨Or.inl heEx, by simp only [heEx, ↓reduceIte]⟩⟩
  by_cases heEx : e ∈ proteinExactEdgeSet (by decide : 1 ≤ 2)
  · exact heEx
  · simp only [heEx, ↓reduceIte] at hEq; linarith

theorem twoResidueInstance_intervalEdges :
    twoResidueInstance.intervalEdges = proteinNOESYEdges (by decide : 1 ≤ 2) := by
  classical
  have hDisj := disjoint_proteinExactEdgeSet_proteinNOESYEdges (by decide : 1 ≤ 2)
  ext e; rw [IDGPInstance.mem_intervalEdges_iff, twoResidueInstance, twoResidueGraph_edgeSet]
  dsimp only; constructor
  · rintro ⟨heEx | heN, hLt⟩
    · simp only [heEx, ↓reduceIte] at hLt; exact (lt_irrefl _ hLt).elim
    · exact heN
  · intro heN
    have heNotEx : e ∉ proteinExactEdgeSet (by decide : 1 ≤ 2) := Set.disjoint_right.mp hDisj heN
    exact ⟨Or.inr heN, by simp only [heNotEx, ↓reduceIte]; linarith⟩

theorem twoResidueInstance_intervalEdges_nonempty :
    twoResidueInstance.intervalEdges.Nonempty := by
  rw [twoResidueInstance_intervalEdges]; exact proteinNOESYEdges_nonempty (by decide : 1 ≤ 2)

theorem twoResidueInstance_isRealization :
    twoResidueInstance.IsRealization twoResidueCoords := by
  classical
  rw [IDGPInstance.isRealization_iff]; intro u v _
  dsimp only [twoResidueInstance]; simp only [sym2Dist_mk]
  split_ifs <;> exact ⟨by linarith, by linarith⟩

theorem twoResidueInstance_isProteinIDGPInstance :
    IsProteinIDGPInstance (by decide : 1 ≤ 2) twoResidueInstance := by
  classical
  rw [isProteinIDGPInstance_iff]
  refine ⟨twoResidueInstance_exactEdges, ?_, ?_⟩
  · rw [show twoResidueInstance.graph = twoResidueGraph from rfl, twoResidueGraph_edgeSet]
    exact Set.subset_union_right
  · intro a b c hab hbc hac
    have hDist : ∀ {p q}, s(p, q) ∈ proteinExactEdgeSet (by decide : 1 ≤ 2) →
        twoResidueInstance.exactDist p q = ‖twoResidueCoords p - twoResidueCoords q‖ := by
      intro p q hpq; rw [IDGPInstance.exactDist_def]; dsimp only [twoResidueInstance]
      simp only [hpq, ↓reduceIte, sym2Dist_mk]
    rw [hDist hab, hDist hbc, hDist hac]
    exact law_of_cosines_twoResidueCoords
      (Sym2.mk_isDiag_iff.not.mp (not_isDiag_of_mem_proteinExactEdgeSet hab))
      (Sym2.mk_isDiag_iff.not.mp (not_isDiag_of_mem_proteinExactEdgeSet hbc))
      (Sym2.mk_isDiag_iff.not.mp (not_isDiag_of_mem_proteinExactEdgeSet hac))

theorem twoResidueInstance_s1_and_s2 :
    let hn : 1 ≤ 2 := by decide
    twoResidueInstance.IsExactTriangleClique (hcOrderEquiv hn ⟨0, by omega⟩)
        (hcOrderEquiv hn ⟨1, by omega⟩) (hcOrderEquiv hn ⟨2, by omega⟩) ∧
      ∀ j : Fin (5 * 2 + 2), 3 ≤ j.val →
        ∃ i₁ i₂ i₃ : Fin (5 * 2 + 2),
          i₁ < j ∧ i₂ < j ∧ i₃ < j ∧
          hcOrderEquiv hn i₃ ∈ twoResidueInstance.neighbors (hcOrderEquiv hn j) ∧
          s(hcOrderEquiv hn j, hcOrderEquiv hn i₂) ∈ twoResidueInstance.exactEdges ∧
          s(hcOrderEquiv hn j, hcOrderEquiv hn i₁) ∈ twoResidueInstance.exactEdges ∧
          twoResidueInstance.IsExactTriangleClique (hcOrderEquiv hn i₃) (hcOrderEquiv hn i₂)
            (hcOrderEquiv hn i₁) :=
  hcOrder_s1_and_s2 (by decide : 1 ≤ 2) twoResidueInstance_isProteinIDGPInstance

theorem twoResidueCoords_not_coplanar : ¬ Coplanar ℝ (Set.range twoResidueCoords) := by
  intro hCop; rw [Coplanar] at hCop
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := vectorSpan ℝ (Set.range twoResidueCoords)
  change Module.rank ℝ W ≤ 2 at hCop
  have hp0 : twoResidueCoords .h3 = 0 := by ext i; fin_cases i <;> simp [twoResidueCoords]
  have hMem : ∀ a : ProteinAtom 2, twoResidueCoords a ∈ W := fun a ↦ by
    simpa [W, hp0] using vsub_mem_vectorSpan ℝ
      (Set.mem_range_self (f := twoResidueCoords) a)
      (Set.mem_range_self (f := twoResidueCoords) .h3)
  have hWTop : W = ⊤ := by
    rw [Submodule.eq_top_iff']; intro y
    let c₁ : ℝ := 3 * y.ofLp 0 - (5 / 2 : ℝ) * y.ofLp 1 + (1 / 2 : ℝ) * y.ofLp 2
    let c₂ : ℝ := (-3 / 2 : ℝ) * y.ofLp 0 + 2 * y.ofLp 1 - (1 / 2 : ℝ) * y.ofLp 2
    let c₃ : ℝ := (1 / 3 : ℝ) * y.ofLp 0 - (1 / 2 : ℝ) * y.ofLp 1 + (1 / 6 : ℝ) * y.ofLp 2
    have hyEq : y = c₁ • twoResidueCoords .h2 + c₂ • twoResidueCoords .hN1 +
        c₃ • twoResidueCoords (.nAtom ⟨0, by decide⟩) := by
      ext i; fin_cases i <;> simp [c₁, c₂, c₃, twoResidueCoords] <;> ring
    rw [hyEq]
    exact W.add_mem (W.add_mem (W.smul_mem c₁ (hMem _)) (W.smul_mem c₂ (hMem _)))
      (W.smul_mem c₃ (hMem _))
  have hRank3 : Module.finrank ℝ W = 3 := by
    rw [hWTop, finrank_top, finrank_euclideanSpace_fin]
  rw [← Module.finrank_eq_rank, hRank3] at hCop; norm_num at hCop

/-- Joint non-vacuity theorem for Section 4 on `ProteinAtom 2`. -/
theorem twoResidueWitness_joint :
    IsProteinIDGPInstance (by decide : 1 ≤ 2) twoResidueInstance ∧
      twoResidueInstance.IsRealization twoResidueCoords ∧
      twoResidueInstance.intervalEdges.Nonempty ∧
      ¬ Coplanar ℝ (Set.range twoResidueCoords) :=
  ⟨twoResidueInstance_isProteinIDGPInstance, twoResidueInstance_isRealization,
   twoResidueInstance_intervalEdges_nonempty, twoResidueCoords_not_coplanar⟩

private theorem not_collinear_twoResidueCoords {a b c : ProteinAtom 2}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ¬ Collinear ℝ ({twoResidueCoords a, twoResidueCoords b, twoResidueCoords c} :
      Set (EuclideanSpace ℝ (Fin 3))) := by
  let ta : ℝ := (((hcOrderEquiv (by decide : 1 ≤ 2)).symm a).val : ℝ)
  let tb : ℝ := (((hcOrderEquiv (by decide : 1 ≤ 2)).symm b).val : ℝ)
  let tc : ℝ := (((hcOrderEquiv (by decide : 1 ≤ 2)).symm c).val : ℝ)
  have hta_tb : ta ≠ tb := fun h ↦
    hab ((hcOrderEquiv (by decide : 1 ≤ 2)).symm.injective (Fin.ext (Nat.cast_injective h)))
  have htc_tb : tc ≠ tb := fun h ↦
    hbc.symm ((hcOrderEquiv (by decide : 1 ≤ 2)).symm.injective (Fin.ext (Nat.cast_injective h)))
  have htc_ta : tc ≠ ta := fun h ↦
    hac.symm ((hcOrderEquiv (by decide : 1 ≤ 2)).symm.injective (Fin.ext (Nat.cast_injective h)))
  have ha := twoResidueCoords_ofLp a; have hb := twoResidueCoords_ofLp b
  have hc := twoResidueCoords_ofLp c
  have hz : (eucCross (twoResidueCoords c - twoResidueCoords b)
      (twoResidueCoords a - twoResidueCoords b)).ofLp 2 =
      -((ta - tb) * (tc - tb) * (tc - ta)) := by
    simp [ofLp_eucCross, cross_apply, ha.1, ha.2.1, hb.1, hb.2.1, hc.1, hc.2.1, ta, tb, tc]
    ring
  rw [← eucCross_sub_ne_zero_iff_not_collinear]
  intro hZero
  have hZ0 : (eucCross (twoResidueCoords c - twoResidueCoords b)
      (twoResidueCoords a - twoResidueCoords b)).ofLp 2 = 0 := by simp [hZero]
  rw [hz, neg_eq_zero] at hZ0
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hta_tb) (sub_ne_zero.mpr htc_tb))
    (sub_ne_zero.mpr htc_ta) hZ0

/-- Proposition 10 instantiated on `twoResidueInstance`: `hcOrderEquiv` is an `iDDGP` vertex order
for the concrete 12-atom protein instance. -/
theorem twoResidueInstance_isIDDGPOrder :
    twoResidueInstance.IsIDDGPOrder (hcOrderEquiv (by decide : 1 ≤ 2)) :=
  hcOrder_isIDDGPOrder (by decide : 1 ≤ 2) twoResidueInstance_isProteinIDGPInstance

/-- End-to-end joint witness connecting Section 4 (`hcOrder_isIDDGPOrder`) and Section 3
(`IsIDDGPOrder.exists_validRefTriple`, `iabpSearch_eq_some_of_realization`, `iabpSearch_sound`) on
the concrete non-coplanar 12-atom protein realization `(twoResidueInstance, twoResidueCoords)`. -/
theorem twoResidueInstance_iabpSearch_nonvacuous :
    ∃ refTriple : Fin (5 * 2 + 2) → Fin (5 * 2 + 2) × Fin (5 * 2 + 2) × Fin (5 * 2 + 2),
      twoResidueInstance.IsValidRefTriple (hcOrderEquiv (by decide : 1 ≤ 2)) refTriple ∧
      ∃ sampler : Fin (5 * 2 + 2) → Set ℝ → List ℝ,
        (∀ (i : Fin (5 * 2 + 2)) (T : Set ℝ), ∀ τ ∈ sampler i T, τ ∈ T) ∧
        iabpSearch twoResidueInstance (hcOrderEquiv (by decide : 1 ≤ 2)) (by decide)
          (fun a ↦ twoResidueCoords (hcOrderEquiv (by decide : 1 ≤ 2) ⟨a.val, by omega⟩))
          refTriple sampler = some twoResidueCoords ∧
        twoResidueInstance.IsRealization twoResidueCoords := by
  let v := hcOrderEquiv (by decide : 1 ≤ 2)
  rcases twoResidueInstance_isIDDGPOrder.exists_validRefTriple with ⟨refTriple, hRef⟩
  have hGen : ∀ i : Fin (5 * 2 + 2), 3 ≤ i.val →
      let (i₁, i₂, i₃) := refTriple i
      ¬ Collinear ℝ ({twoResidueCoords (v i₃), twoResidueCoords (v i₂),
          twoResidueCoords (v i₁)} : Set (EuclideanSpace ℝ (Fin 3))) ∧
        ¬ Collinear ℝ ({twoResidueCoords (v i₂), twoResidueCoords (v i₁),
            twoResidueCoords (v i)} : Set (EuclideanSpace ℝ (Fin 3))) ∧
        ∀ j : Fin (5 * 2 + 2), j < i → twoResidueInstance.graph.Adj (v i) (v j) →
          j ≠ i₁ → j ≠ i₂ → j ≠ i₃ →
          ¬ Collinear ℝ ({twoResidueCoords (v j), twoResidueCoords (v i₂),
            twoResidueCoords (v i₁)} : Set (EuclideanSpace ℝ (Fin 3))) := by
    intro i hi
    dsimp only
    have hRefI := (twoResidueInstance.isValidRefTriple_iff v refTriple).mp hRef i hi
    dsimp only at hRefI
    rcases hRefI with ⟨hi₁, hi₂, _, _, _, _, hClique⟩
    have h32 : v (refTriple i).2.2 ≠ v (refTriple i).2.1 := hClique.ne_left_mid
    have h31 : v (refTriple i).2.2 ≠ v (refTriple i).1 := hClique.ne_left_right
    have h21 : v (refTriple i).2.1 ≠ v (refTriple i).1 := hClique.ne_mid_right
    refine ⟨not_collinear_twoResidueCoords h32 h21 h31,
      not_collinear_twoResidueCoords h21 (fun h ↦ hi₁.ne (v.injective h))
        (fun h ↦ hi₂.ne (v.injective h)),
      fun j _ _ hj1 hj2 _ ↦ not_collinear_twoResidueCoords (fun h ↦ hj2 (v.injective h))
        h21 (fun h ↦ hj1 (v.injective h))⟩
  rcases iabpSearch_eq_some_of_realization twoResidueInstance_isRealization hRef hGen with
    ⟨sampler, hSample, hEq⟩
  exact ⟨refTriple, hRef, sampler, hSample, hEq, twoResidueInstance_isRealization⟩

/-! ### Part 2: Section 5 Solution Quality Metrics (`MDE`, `LDE`, and `RMSD`) -/

section Metrics

variable {V : Type*}

/-- Per-edge distance-interval violation
`max(0, dLo e - ‖x_u - x_v‖, ‖x_u - x_v‖ - dHi e)` (Section 5, `2026_jogo.tex:1075-1085`). -/
noncomputable def IDGPInstance.edgeDistanceError (I : IDGPInstance V)
    (x : V → EuclideanSpace ℝ (Fin 3)) (e : Sym2 V) : ℝ :=
  max 0 (max (I.dLo e - sym2Dist x e) (sym2Dist x e - I.dHi e))

theorem IDGPInstance.edgeDistanceError_def (I : IDGPInstance V)
    (x : V → EuclideanSpace ℝ (Fin 3)) (e : Sym2 V) :
    I.edgeDistanceError x e =
      max 0 (max (I.dLo e - sym2Dist x e) (sym2Dist x e - I.dHi e)) := by rfl

@[simp] theorem IDGPInstance.edgeDistanceError_mk (I : IDGPInstance V)
    (x : V → EuclideanSpace ℝ (Fin 3)) (u v : V) :
    I.edgeDistanceError x s(u, v) =
      max 0 (max (I.dLo s(u, v) - ‖x u - x v‖) (‖x u - x v‖ - I.dHi s(u, v))) := by rfl

theorem IDGPInstance.edgeDistanceError_nonneg (I : IDGPInstance V)
    (x : V → EuclideanSpace ℝ (Fin 3)) (e : Sym2 V) : 0 ≤ I.edgeDistanceError x e := by
  rw [I.edgeDistanceError_def]; exact le_max_left 0 _

theorem IDGPInstance.edgeDistanceError_eq_zero_iff (I : IDGPInstance V)
    (x : V → EuclideanSpace ℝ (Fin 3)) (e : Sym2 V) :
    I.edgeDistanceError x e = 0 ↔ sym2Dist x e ∈ I.edgeInterval e := by
  rw [IDGPInstance.edgeDistanceError_def, IDGPInstance.mem_edgeInterval_iff]
  refine ⟨fun hZero ↦ ?_, fun ⟨h1, h2⟩ ↦ max_eq_left (max_le (by linarith) (by linarith))⟩
  have hLe : max (I.dLo e - sym2Dist x e) (sym2Dist x e - I.dHi e) ≤ 0 := by
    linarith [le_max_right 0 (max (I.dLo e - sym2Dist x e) (sym2Dist x e - I.dHi e))]
  rcases max_le_iff.mp hLe with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

/-- Mean Distance Error (`MDE`, Section 5 of `2026_jogo.tex`). -/
noncomputable def IDGPInstance.meanDistanceError [Fintype V] (I : IDGPInstance V)
    (x : V → EuclideanSpace ℝ (Fin 3)) : ℝ := by
  classical exact (1 / (I.graph.edgeFinset.card : ℝ)) *
    ∑ e ∈ I.graph.edgeFinset, I.edgeDistanceError x e

/-- Largest Distance Error (`LDE`, Section 5 of `2026_jogo.tex`). -/
noncomputable def IDGPInstance.largestDistanceError [Fintype V] (I : IDGPInstance V)
    (x : V → EuclideanSpace ℝ (Fin 3)) : ℝ := by
  classical exact if h : I.graph.edgeFinset.Nonempty then
    I.graph.edgeFinset.sup' h (I.edgeDistanceError x)
  else 0

theorem IDGPInstance.meanDistanceError_nonneg [Fintype V] (I : IDGPInstance V)
    (x : V → EuclideanSpace ℝ (Fin 3)) : 0 ≤ I.meanDistanceError x := by
  classical
  unfold IDGPInstance.meanDistanceError
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ ↦ I.edgeDistanceError_nonneg x e)

theorem IDGPInstance.largestDistanceError_nonneg [Fintype V] (I : IDGPInstance V)
    (x : V → EuclideanSpace ℝ (Fin 3)) : 0 ≤ I.largestDistanceError x := by
  classical
  unfold IDGPInstance.largestDistanceError
  split_ifs with h
  · rcases h with ⟨e, he⟩
    exact le_trans (I.edgeDistanceError_nonneg x e) (Finset.le_sup' (I.edgeDistanceError x) he)
  · exact le_rfl

theorem IDGPInstance.edgeDistanceError_le_largestDistanceError [Fintype V] (I : IDGPInstance V)
    (x : V → EuclideanSpace ℝ (Fin 3)) {e : Sym2 V} (he : e ∈ I.graph.edgeSet) :
    I.edgeDistanceError x e ≤ I.largestDistanceError x := by
  classical
  unfold IDGPInstance.largestDistanceError
  have heFin : e ∈ I.graph.edgeFinset := I.graph.mem_edgeFinset.mpr he
  have hNE : I.graph.edgeFinset.Nonempty := ⟨e, heFin⟩
  simp only [hNE, ↓reduceDIte]; exact Finset.le_sup' (I.edgeDistanceError x) heFin

theorem IDGPInstance.meanDistanceError_le_largestDistanceError [Fintype V] (I : IDGPInstance V)
    (x : V → EuclideanSpace ℝ (Fin 3)) :
    I.meanDistanceError x ≤ I.largestDistanceError x := by
  classical
  unfold IDGPInstance.meanDistanceError IDGPInstance.largestDistanceError
  split_ifs with h
  · set M := I.graph.edgeFinset.sup' h (I.edgeDistanceError x)
    have hCardPos : (0 : ℝ) < (I.graph.edgeFinset.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr h
    have hSumLe : ∑ e ∈ I.graph.edgeFinset, I.edgeDistanceError x e ≤
        (I.graph.edgeFinset.card : ℝ) * M := by
      calc ∑ e ∈ I.graph.edgeFinset, I.edgeDistanceError x e
          ≤ ∑ _e ∈ I.graph.edgeFinset, M :=
            Finset.sum_le_sum fun e he ↦ Finset.le_sup' (I.edgeDistanceError x) he
        _ = (I.graph.edgeFinset.card : ℝ) * M := by simp
    calc (1 / (I.graph.edgeFinset.card : ℝ)) * ∑ e ∈ I.graph.edgeFinset, I.edgeDistanceError x e
        ≤ (1 / (I.graph.edgeFinset.card : ℝ)) * ((I.graph.edgeFinset.card : ℝ) * M) :=
          mul_le_mul_of_nonneg_left hSumLe (by positivity)
      _ = M := by field_simp [hCardPos.ne']
  · rw [Finset.not_nonempty_iff_eq_empty] at h; simp [h]

theorem IDGPInstance.largestDistanceError_eq_zero_iff [Fintype V] (I : IDGPInstance V)
    (x : V → EuclideanSpace ℝ (Fin 3)) :
    I.largestDistanceError x = 0 ↔ I.IsRealization x := by
  classical
  rw [I.isRealization_iff]
  constructor
  · intro hZero u v hAdj
    have he : s(u, v) ∈ I.graph.edgeSet := I.graph.mem_edgeSet.mpr hAdj
    have hErrZero : I.edgeDistanceError x s(u, v) = 0 :=
      le_antisymm (hZero ▸ I.edgeDistanceError_le_largestDistanceError x he)
        (I.edgeDistanceError_nonneg x s(u, v))
    simpa [I.mem_edgeInterval_iff] using (I.edgeDistanceError_eq_zero_iff x s(u, v)).mp hErrZero
  · intro hReal
    apply le_antisymm _ (I.largestDistanceError_nonneg x)
    unfold IDGPInstance.largestDistanceError
    split_ifs with h
    · rw [Finset.sup'_le_iff]; intro e heFin
      induction e using Sym2.ind with
      | _ u v =>
        have hMem : sym2Dist x s(u, v) ∈ I.edgeInterval s(u, v) := by
          simpa [I.mem_edgeInterval_iff] using
            hReal (I.graph.mem_edgeSet.mp (I.graph.mem_edgeFinset.mp heFin))
        exact ((I.edgeDistanceError_eq_zero_iff x s(u, v)).mpr hMem).le
    · exact le_rfl

theorem IDGPInstance.meanDistanceError_eq_zero_iff [Fintype V] (I : IDGPInstance V)
    (hE : I.graph.edgeSet.Nonempty) (x : V → EuclideanSpace ℝ (Fin 3)) :
    I.meanDistanceError x = 0 ↔ I.IsRealization x := by
  classical
  unfold IDGPInstance.meanDistanceError; rw [I.isRealization_iff]
  rcases hE with ⟨e₀, he₀⟩
  have hFinNE : I.graph.edgeFinset.Nonempty := ⟨e₀, I.graph.mem_edgeFinset.mpr he₀⟩
  have hCardPos : (0 : ℝ) < (I.graph.edgeFinset.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hFinNE
  rw [mul_eq_zero, or_iff_right (one_div_ne_zero hCardPos.ne'),
    Finset.sum_eq_zero_iff_of_nonneg (fun e _ ↦ I.edgeDistanceError_nonneg x e)]
  constructor
  · intro hZero u v hAdj
    have heFin : s(u, v) ∈ I.graph.edgeFinset :=
      I.graph.mem_edgeFinset.mpr (I.graph.mem_edgeSet.mpr hAdj)
    simpa [I.mem_edgeInterval_iff] using
      (I.edgeDistanceError_eq_zero_iff x s(u, v)).mp (hZero s(u, v) heFin)
  · intro hReal e heFin
    induction e using Sym2.ind with
    | _ u v =>
      have hMem : sym2Dist x s(u, v) ∈ I.edgeInterval s(u, v) := by
        simpa [I.mem_edgeInterval_iff] using
          hReal (I.graph.mem_edgeSet.mp (I.graph.mem_edgeFinset.mp heFin))
      exact (I.edgeDistanceError_eq_zero_iff x s(u, v)).mpr hMem

/-- Action of a `3 × 3` orthogonal matrix `Q ∈ O(3)` on `EuclideanSpace ℝ (Fin 3)`. -/
def orthogonalAct (Q : Matrix.orthogonalGroup (Fin 3) ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ((Q : Matrix (Fin 3) (Fin 3) ℝ).mulVec (WithLp.ofLp p))

theorem orthogonalAct_def (Q : Matrix.orthogonalGroup (Fin 3) ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) :
    orthogonalAct Q p =
      WithLp.toLp 2 ((Q : Matrix (Fin 3) (Fin 3) ℝ).mulVec (WithLp.ofLp p)) := by rfl

@[simp] theorem orthogonalAct_one (p : EuclideanSpace ℝ (Fin 3)) : orthogonalAct 1 p = p := by
  ext i; simp [orthogonalAct]

theorem orthogonalAct_mul (Q₁ Q₂ : Matrix.orthogonalGroup (Fin 3) ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) :
    orthogonalAct (Q₁ * Q₂) p = orthogonalAct Q₁ (orthogonalAct Q₂ p) := by
  ext i; simp [orthogonalAct, Matrix.mulVec_mulVec]

theorem orthogonalAct_sub (Q : Matrix.orthogonalGroup (Fin 3) ℝ)
    (p q : EuclideanSpace ℝ (Fin 3)) :
    orthogonalAct Q (p - q) = orthogonalAct Q p - orthogonalAct Q q := by
  ext i; simp [orthogonalAct, Matrix.mulVec_sub]

theorem norm_orthogonalAct (Q : Matrix.orthogonalGroup (Fin 3) ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : ‖orthogonalAct Q p‖ = ‖p‖ := by
  have hOrth : (Q.1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * Q.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp Q.2)
  have hEntry : ∀ i j : Fin 3, (Q.1ᵀ * Q.1) i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j :=
    fun i j ↦ congr_fun (congr_fun hOrth i) j
  have h00 := hEntry 0 0; have h11 := hEntry 1 1; have h22 := hEntry 2 2
  have h01 := hEntry 0 1; have h02 := hEntry 0 2; have h12 := hEntry 1 2
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
    Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1),
    Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 2),
    Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 2)] at h00 h11 h22 h01 h02 h12
  have hSq : ‖orthogonalAct Q p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [norm_sq_eq3, norm_sq_eq3]
    simp only [orthogonalAct, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    linear_combination
      (p.ofLp 0 ^ 2) * h00 + (p.ofLp 1 ^ 2) * h11 + (p.ofLp 2 ^ 2) * h22 +
      (2 * p.ofLp 0 * p.ofLp 1) * h01 + (2 * p.ofLp 0 * p.ofLp 2) * h02 +
      (2 * p.ofLp 1 * p.ofLp 2) * h12
  nlinarith [norm_nonneg (orthogonalAct Q p), norm_nonneg p]

/-- Subgroup `SO(3) = {Q ∈ O(3) | det Q = 1}` of proper 3D rotations. -/
def specialOrthogonalGroup3 : Subgroup (Matrix.orthogonalGroup (Fin 3) ℝ) where
  carrier := {Q | (Q : Matrix (Fin 3) (Fin 3) ℝ).det = 1}
  mul_mem' {A B} hA hB := by
    change ((A : Matrix (Fin 3) (Fin 3) ℝ) * (B : Matrix (Fin 3) (Fin 3) ℝ)).det = 1
    rw [Matrix.det_mul, hA, hB, one_mul]
  one_mem' := by
    change (1 : Matrix (Fin 3) (Fin 3) ℝ).det = 1
    exact Matrix.det_one
  inv_mem' {A} hA := by
    have hmul : ((A⁻¹ : Matrix.orthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
        (A : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
      congrArg Subtype.val (inv_mul_cancel A)
    have hdet := congrArg Matrix.det hmul
    rw [Matrix.det_mul, hA, mul_one, Matrix.det_one] at hdet
    exact hdet

@[simp] theorem mem_specialOrthogonalGroup3_iff (Q : Matrix.orthogonalGroup (Fin 3) ℝ) :
    Q ∈ specialOrthogonalGroup3 ↔ (Q : Matrix (Fin 3) (Fin 3) ℝ).det = 1 := Iff.rfl

/-- Root Mean Square Deviation (`RMSD`, Section 5 of `2026_jogo.tex`), minimizing over proper
rotations `Q ∈ SO(3)` (`det Q = 1`). -/
noncomputable def rmsd [Fintype V] (x xStar : V → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ⨅ Q : specialOrthogonalGroup3,
    (1 / Real.sqrt (Fintype.card V)) *
      Real.sqrt (∑ v : V,
        ‖xStar v - WithLp.toLp 2 ((Q.1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec (WithLp.ofLp (x v)))‖ ^ 2)

theorem rmsd_def [Fintype V] (x xStar : V → EuclideanSpace ℝ (Fin 3)) :
    rmsd x xStar =
      ⨅ Q : specialOrthogonalGroup3,
        (1 / Real.sqrt (Fintype.card V)) *
          Real.sqrt (∑ v : V, ‖xStar v - orthogonalAct Q.1 (x v)‖ ^ 2) := by rfl

private theorem ciInf_specialOrthogonal_equiv (e : specialOrthogonalGroup3 ≃
      specialOrthogonalGroup3)
    {f g : specialOrthogonalGroup3 → ℝ} (hf : ∀ Q, 0 ≤ f Q) (hg : ∀ Q, 0 ≤ g Q)
    (hfg : ∀ Q, f Q = g (e Q)) : (⨅ Q, f Q) = ⨅ R, g R := by
  apply le_antisymm
  · refine le_ciInf fun R ↦ ?_
    rw [← Equiv.apply_symm_apply e R, ← hfg (e.symm R)]
    exact ciInf_le ⟨0, by rintro _ ⟨Q, rfl⟩; exact hf Q⟩ (e.symm R)
  · refine le_ciInf fun Q ↦ ?_
    rw [hfg Q]
    exact ciInf_le ⟨0, by rintro _ ⟨R, rfl⟩; exact hg R⟩ (e Q)

theorem rmsd_nonneg [Fintype V] (x xStar : V → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ rmsd x xStar := by
  rw [rmsd_def]; exact Real.iInf_nonneg fun _ ↦ by positivity

@[simp] theorem rmsd_self [Fintype V] (x : V → EuclideanSpace ℝ (Fin 3)) : rmsd x x = 0 := by
  apply le_antisymm _ (rmsd_nonneg x x); rw [rmsd_def]
  have hAtOne : (1 / Real.sqrt (Fintype.card V)) *
      Real.sqrt (∑ v : V, ‖x v - orthogonalAct (1 : specialOrthogonalGroup3).1 (x v)‖ ^ 2) = 0 := by
    simp
  exact hAtOne ▸ ciInf_le ⟨0, by rintro _ ⟨Q, rfl⟩; positivity⟩ 1

/-- Proper-rotation invariance of `rmsd` in the first configuration (`x ↦ R(x)` for
`R ∈ SO(3)`). -/
theorem rmsd_orthogonalAct_left [Fintype V] (R : specialOrthogonalGroup3)
    (x xStar : V → EuclideanSpace ℝ (Fin 3)) :
    rmsd (fun v ↦ orthogonalAct R.1 (x v)) xStar = rmsd x xStar := by
  rw [rmsd_def, rmsd_def]
  let eR : specialOrthogonalGroup3 ≃ specialOrthogonalGroup3 :=
    { toFun := (· * R), invFun := (· * R⁻¹)
      left_inv := fun Q ↦ mul_inv_cancel_right Q R
      right_inv := fun Q ↦ inv_mul_cancel_right Q R }
  exact ciInf_specialOrthogonal_equiv eR (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    fun Q ↦ by dsimp [eR]; simp only [orthogonalAct_mul]

/-- Proper-rotation invariance of `rmsd` in the reference configuration
(`xStar ↦ R(xStar)` for `R ∈ SO(3)`). -/
theorem rmsd_orthogonalAct_right [Fintype V] (R : specialOrthogonalGroup3)
    (x xStar : V → EuclideanSpace ℝ (Fin 3)) :
    rmsd x (fun v ↦ orthogonalAct R.1 (xStar v)) = rmsd x xStar := by
  rw [rmsd_def, rmsd_def]
  let eL : specialOrthogonalGroup3 ≃ specialOrthogonalGroup3 :=
    { toFun := (R⁻¹ * ·), invFun := (R * ·)
      left_inv := fun Q ↦ mul_inv_cancel_left R Q
      right_inv := fun Q ↦ inv_mul_cancel_left R Q }
  refine ciInf_specialOrthogonal_equiv eL (fun _ ↦ by positivity) (fun _ ↦ by positivity) fun Q ↦ ?_
  simp only [eL, Equiv.coe_fn_mk, Subgroup.coe_mul, Subgroup.coe_inv]
  congr 2; refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hEq : orthogonalAct R.1 (xStar v - orthogonalAct (R.1⁻¹ * Q.1) (x v)) =
      orthogonalAct R.1 (xStar v) - orthogonalAct Q.1 (x v) := by
    rw [orthogonalAct_sub, ← orthogonalAct_mul, mul_inv_cancel_left]
  rw [← hEq, norm_orthogonalAct]

/-- Simultaneous orthogonal-isometry invariance of `rmsd` under any `R ∈ O(3)` (including
reflections), since conjugation `Q ↦ R⁻¹ Q R` preserves `SO(3)`. -/
theorem rmsd_orthogonalAct_both [Fintype V] (R : Matrix.orthogonalGroup (Fin 3) ℝ)
    (x xStar : V → EuclideanSpace ℝ (Fin 3)) :
    rmsd (fun v ↦ orthogonalAct R (x v)) (fun v ↦ orthogonalAct R (xStar v)) =
      rmsd x xStar := by
  have hConjMem : ∀ (S : Matrix.orthogonalGroup (Fin 3) ℝ) (Q : specialOrthogonalGroup3),
      S⁻¹ * Q.1 * S ∈ specialOrthogonalGroup3 := fun S Q ↦ by
    have hInv : (S⁻¹.1 : Matrix (Fin 3) (Fin 3) ℝ) * S.1 = 1 :=
      congrArg Subtype.val (inv_mul_cancel S)
    have hInvDet : (S⁻¹.1 : Matrix (Fin 3) (Fin 3) ℝ).det * S.1.det = 1 := by
      rw [← Matrix.det_mul, hInv, Matrix.det_one]
    have hQDet : (Q.1.1 : Matrix (Fin 3) (Fin 3) ℝ).det = 1 := Q.2
    change (S⁻¹.1 * Q.1.1 * S.1).det = 1
    rw [Matrix.det_mul, Matrix.det_mul, hQDet, mul_one, hInvDet]
  let eConj : specialOrthogonalGroup3 ≃ specialOrthogonalGroup3 :=
    { toFun := fun Q ↦ ⟨R⁻¹ * Q.1 * R, hConjMem R Q⟩
      invFun := fun Q ↦ ⟨R * Q.1 * R⁻¹, by simpa using hConjMem R⁻¹ Q⟩
      left_inv := fun Q ↦ Subtype.ext (by
        dsimp only
        rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left])
      right_inv := fun Q ↦ Subtype.ext (by
        dsimp only
        rw [mul_assoc, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]) }
  rw [rmsd_def, rmsd_def]
  refine ciInf_specialOrthogonal_equiv eConj (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    fun Q ↦ ?_
  dsimp [eConj]; congr 2; refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hEq : orthogonalAct R (xStar v - orthogonalAct (R⁻¹ * Q.1 * R) (x v)) =
      orthogonalAct R (xStar v) - orthogonalAct Q.1 (orthogonalAct R (x v)) := by
    rw [orthogonalAct_sub, ← orthogonalAct_mul, ← orthogonalAct_mul, ← mul_assoc, ← mul_assoc,
      mul_inv_cancel, one_mul]
  rw [← hEq, norm_orthogonalAct]

/-- `rmsd` is symmetric in `x` and `xStar`. -/
theorem rmsd_symm [Fintype V] (x xStar : V → EuclideanSpace ℝ (Fin 3)) :
    rmsd x xStar = rmsd xStar x := by
  rw [rmsd_def, rmsd_def]
  refine ciInf_specialOrthogonal_equiv (Equiv.inv specialOrthogonalGroup3)
    (fun _ ↦ by positivity) (fun _ ↦ by positivity) fun Q ↦ ?_
  congr 2; refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hEq : orthogonalAct Q.1 (orthogonalAct (Q⁻¹).1 (xStar v) - x v) =
      xStar v - orthogonalAct Q.1 (x v) := by
    rw [orthogonalAct_sub, ← orthogonalAct_mul, Subgroup.coe_inv, mul_inv_cancel, orthogonalAct_one]
  simp only [Equiv.inv_apply, ← hEq, norm_orthogonalAct, norm_sub_rev]

/-- `MDE = 0`, `LDE = 0`, and `RMSD = 0` on the concrete 12-atom witness. -/
theorem twoResidueInstance_metrics_zero :
    twoResidueInstance.meanDistanceError twoResidueCoords = 0 ∧
      twoResidueInstance.largestDistanceError twoResidueCoords = 0 ∧
      rmsd twoResidueCoords twoResidueCoords = 0 := by
  have hNE : twoResidueInstance.graph.edgeSet.Nonempty := by
    rcases twoResidueInstance_intervalEdges_nonempty with ⟨e, he⟩
    exact ⟨e, ((twoResidueInstance.mem_intervalEdges_iff e).mp he).1⟩
  exact ⟨(twoResidueInstance.meanDistanceError_eq_zero_iff hNE twoResidueCoords).mpr
      twoResidueInstance_isRealization,
    (twoResidueInstance.largestDistanceError_eq_zero_iff twoResidueCoords).mpr
      twoResidueInstance_isRealization,
    rmsd_self twoResidueCoords⟩

private lemma continuous_finset_sum_local {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    have hEq : (fun a ↦ ∑ j ∈ insert i s, f j a) =
        fun a ↦ f i a + ∑ j ∈ s, f j a := by
      funext a; exact Finset.sum_insert hi
    rw [hEq]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma isCompact_orthogonalGroup3 :
    IsCompact {Q : Matrix (Fin 3) (Fin 3) ℝ | Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ} := by
  let S : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
    {Q : Matrix (Fin 3) (Fin 3) ℝ | Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ}
  have hBox : IsCompact (Set.pi Set.univ fun _ : Fin 3 ↦ Set.pi Set.univ fun _ : Fin 3 ↦
      Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hSub : S ⊆ Set.pi Set.univ fun _ : Fin 3 ↦ Set.pi Set.univ fun _ : Fin 3 ↦
      Set.Icc (-1 : ℝ) 1 := by
    intro Q hQ i _ j _
    have hOrth : (Qᵀ * Q) j j = 1 := by
      have hU : Qᵀ * Q = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hQ
      have h := congr_fun (congr_fun hU j) j
      simpa using h
    have hSqLe : Q i j ^ 2 ≤ 1 := by
      have hle : Q i j ^ 2 ≤ ∑ k : Fin 3, Q k j ^ 2 :=
        Finset.single_le_sum (fun k _ ↦ sq_nonneg (Q k j)) (Finset.mem_univ i)
      have hsum : ∑ k : Fin 3, Q k j ^ 2 = (Qᵀ * Q) j j := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, sq]
      linarith
    exact abs_le.mp (by nlinarith [abs_nonneg (Q i j), sq_abs (Q i j)])
  have hClosed : IsClosed S := by
    have hEq : S = ⋂ j : Fin 3, ⋂ k : Fin 3,
        {Q : Matrix (Fin 3) (Fin 3) ℝ | (Qᵀ * Q) j k = (1 : Matrix (Fin 3) (Fin 3) ℝ) j k} := by
      ext Q
      simp only [S, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, Set.mem_iInter, Set.mem_ofPred_eq,
        Matrix.ext_iff]
    rw [hEq]
    refine isClosed_iInter fun j ↦ isClosed_iInter fun k ↦ ?_
    have hEntry : ∀ a b : Fin 3, Continuous fun Q : Matrix (Fin 3) (Fin 3) ℝ ↦ Q a b :=
      fun a b ↦ (continuous_apply b).comp (continuous_apply a)
    have hCont : Continuous fun Q : Matrix (Fin 3) (Fin 3) ℝ ↦ (Qᵀ * Q) j k := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact continuous_finset_sum_local Finset.univ fun m _ ↦ (hEntry m j).mul (hEntry m k)
    exact isClosed_eq hCont continuous_const
  exact hBox.of_isClosed_subset hClosed hSub

private lemma continuous_det_fin3 :
    Continuous fun Q : Matrix (Fin 3) (Fin 3) ℝ ↦ Q.det := by
  have hEntry : ∀ a b : Fin 3, Continuous fun Q : Matrix (Fin 3) (Fin 3) ℝ ↦ Q a b :=
    fun a b ↦ (continuous_apply b).comp (continuous_apply a)
  simp_rw [Matrix.det_apply, Fin.prod_univ_three, Units.smul_def, zsmul_eq_mul]
  exact continuous_finset_sum_local _ fun σ _ ↦
    continuous_const.mul (((hEntry (σ 0) 0).mul (hEntry (σ 1) 1)).mul (hEntry (σ 2) 2))

private lemma isCompact_so3Matrix :
    IsCompact {Q : Matrix (Fin 3) (Fin 3) ℝ |
      Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧ Q.det = 1} := by
  have hEq : {Q : Matrix (Fin 3) (Fin 3) ℝ |
        Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧ Q.det = 1} =
      {Q : Matrix (Fin 3) (Fin 3) ℝ | Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ} ∩
        {Q : Matrix (Fin 3) (Fin 3) ℝ | Q.det = 1} := rfl
  rw [hEq]
  exact isCompact_orthogonalGroup3.inter_right (isClosed_eq continuous_det_fin3 continuous_const)

private lemma continuous_rmsdMatObj [Fintype V] (x xStar : V → EuclideanSpace ℝ (Fin 3)) :
    Continuous fun M : Matrix (Fin 3) (Fin 3) ℝ ↦
      (1 / Real.sqrt (Fintype.card V)) *
        Real.sqrt (∑ v : V, ‖xStar v - WithLp.toLp 2 (M.mulVec (WithLp.ofLp (x v)))‖ ^ 2) := by
  have hEntry : ∀ a b : Fin 3, Continuous fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M a b :=
    fun a b ↦ (continuous_apply b).comp (continuous_apply a)
  have hContAct : ∀ p : EuclideanSpace ℝ (Fin 3),
      Continuous fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ WithLp.toLp 2 (M.mulVec (WithLp.ofLp p)) :=
    fun p ↦ by
      change Continuous (WithLp.toLp 2 ∘ fun M : Matrix (Fin 3) (Fin 3) ℝ ↦
        M.mulVec (WithLp.ofLp p))
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finset_sum_local _ fun j _ ↦ (hEntry i j).mul continuous_const
  exact continuous_const.mul <| Continuous.sqrt <| continuous_finset_sum_local _ fun v _ ↦
    (continuous_const.sub (hContAct (x v))).norm.pow 2

/-- Attainment of `rmsd`: since `SO(3)` (`specialOrthogonalGroup3`) is compact and nonempty, the
infimum defining `rmsd x xStar` is attained as a minimum (Section 5 of `2026_jogo.tex`). -/
theorem rmsd_attained [Fintype V] (x xStar : V → EuclideanSpace ℝ (Fin 3)) :
    ∃ Q : specialOrthogonalGroup3,
      rmsd x xStar = (1 / Real.sqrt (Fintype.card V)) *
        Real.sqrt (∑ v : V, ‖xStar v - orthogonalAct Q.1 (x v)‖ ^ 2) := by
  have hOneMem : (1 : Matrix (Fin 3) (Fin 3) ℝ) ∈
      {M : Matrix (Fin 3) (Fin 3) ℝ | M ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧ M.det = 1} :=
    ⟨one_mem _, Matrix.det_one⟩
  rcases isCompact_so3Matrix.exists_isMinOn ⟨1, hOneMem⟩
      (continuous_rmsdMatObj x xStar).continuousOn with
    ⟨M₀, ⟨hM₀Orth, hM₀Det⟩, hMin⟩
  let Q₀ : specialOrthogonalGroup3 := ⟨⟨M₀, hM₀Orth⟩, hM₀Det⟩
  refine ⟨Q₀, ?_⟩
  rw [rmsd_def]
  refine le_antisymm (ciInf_le ⟨0, ?_⟩ Q₀) (le_ciInf fun Q ↦ hMin ⟨Q.1.2, Q.2⟩)
  rintro _ ⟨Q, rfl⟩
  exact mul_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

end Metrics

end Papers.arxiv_2508_09143
