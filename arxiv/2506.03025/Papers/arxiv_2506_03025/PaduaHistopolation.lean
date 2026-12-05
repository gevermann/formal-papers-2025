module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludovico Bruni Bruno, Francesco Dell'Accio,
   Wolfgang Erb, Federico Nudo, "Bivariate polynomial histopolation techniques on Padua, Fekete
   and Leja triangles", arXiv:2506.03025, https://arxiv.org/abs/2506.03025v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03025.Histopolation
public import Papers.arxiv_2506_03025.PaduaLebesgue

import PaperLib.Analysis.MvPolynomial.MarkovBernstein.Multivariate
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Padua Triangle Histopolation and Perturbation Stability

Formalization of Padua triangle attribution, Markov–Lipschitz estimates, Piazzon–Vianello
norming-set perturbation stability, Padua triangle histopolation unisolvence, and the
`O((ln m)²)` Lebesgue constant bound from Section 2 and Section 4 of Ludovico Bruni Bruno,
Francesco Dell'Accio, Wolfgang Erb, and Federico Nudo, *Bivariate polynomial histopolation
techniques on Padua, Fekete and Leja triangles* (`arXiv:2506.03025v1`).

## Main declarations

* `paduaAttributedIndex`, `paduaTriangle`, `paduaTrianglesFin`, `paduaTriangle_injective_of_cond`,
  `paduaTriangle_injective_friedrichsKeller`: Padua triangle attribution and injectivity criteria.
* `abs_evalVec2_sub_le_two_mul_sq_mul_norm`: Markov–Lipschitz estimate on `[-1, 1]²`.
* `piazzonVianello_perturbed_unisolvent`, `piazzonVianello_lebesgue_bound`: Piazzon–Vianello
  perturbation stability of norming sets on `[-1, 1]²` proved under standard Lean axioms.
* `paduaTriangle_unisolvent_of_hmax`, `paduaTriangle_unisolvent_of_hmax_factor`,
  `paduaTriangle_unisolvent_of_hmax_shift`: Padua histopolation unisolvence
  (`\ref{prop:stability}`).
* `paduaHistopolationLebesgueConst_le`, `paduaHistopolationLebesgueConst_le_factor`,
  `paduaHistopolationLebesgueConst_le_shift`: `O((ln m)²)` Padua histopolation Lebesgue bound
  (`\ref{prop:stability2}`).
* `padua_histopolation_m_eq_one_lebesgue_counterexample`: `m = 1` counterexample on an explicit
  Friedrichs–Keller triangulation of `[-1, 1]²`.

## Source correspondence

* `paper.tex` (`arXiv:2506.03025v1`):
  * Proposition `\ref{thmimp}` (`\eqref{gencond}`): `paduaTriangle_injective_of_cond`.
  * Corollary 2.1 (`\eqref{conditionOnm}`): `paduaTriangle_injective_friedrichsKeller`.
  * Proposition `\ref{prop:stability}` (`\eqref{eq:condhmax}`): `paduaTriangle_unisolvent_of_hmax`.
  * Proposition `\ref{prop:stability2}`: `paduaHistopolationLebesgueConst_le`.

## Formalization Notes

* In `\label{prop:stability}` (`paper.tex:358`) and `\label{prop:stability2}` (`paper.tex:765`),
  `ln 1 = 0` makes `K / (1 - α) * (ln m)²` vanish at `m = 1`, whereas every unisolvent
  histopolation operator satisfies
  `ℒ_1 ≥ 1` (`padua_histopolation_m_eq_one_lebesgue_counterexample`).
  Both propositions hold for `m ≥ 2`, and hold for all `m ≥ 1` with `ln (m + 1)`.
-/

public section

namespace Papers.arxiv_2506_03025

open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace Topology

/-! ### 1. Padua Triangle Attribution (Propositions 2.1 and Corollary 2.1) -/

/-- Index in `Fin N` of the first triangle of `𝒯` containing `paduaNode m idx`. -/
@[expose] noncomputable def paduaAttributedIndex {N : ℕ} (𝒯 : PlanarTriangulation paduaSquare N)
    {m : ℕ} (idx : PaduaIndex m) : Fin N :=
  𝒯.attributeIndex (paduaNode m idx) (paduaNode_mem_paduaSquare idx)

theorem paduaAttributedIndex_def {N : ℕ} (𝒯 : PlanarTriangulation paduaSquare N) {m : ℕ}
    (idx : PaduaIndex m) :
    paduaAttributedIndex 𝒯 idx =
      𝒯.attributeIndex (paduaNode m idx) (paduaNode_mem_paduaSquare idx) :=
  rfl

/-- The Padua triangle `φ(x_idx^Pad)` in `𝒯` attributed to `paduaNode m idx`. -/
@[expose] noncomputable def paduaTriangle {N : ℕ} (𝒯 : PlanarTriangulation paduaSquare N) {m : ℕ}
    (idx : PaduaIndex m) : Tri2 :=
  𝒯.attributeCell (paduaNode m idx) (paduaNode_mem_paduaSquare idx)

theorem paduaTriangle_def {N : ℕ} (𝒯 : PlanarTriangulation paduaSquare N) {m : ℕ}
    (idx : PaduaIndex m) :
    paduaTriangle 𝒯 idx =
      𝒯.attributeCell (paduaNode m idx) (paduaNode_mem_paduaSquare idx) :=
  rfl

/-- Fin-indexed enumeration of the Padua triangles of `𝒯` for degree `m`. -/
@[expose] noncomputable def paduaTrianglesFin {N : ℕ} (𝒯 : PlanarTriangulation paduaSquare N)
    (m : ℕ) : Fin (paduaDim m) → Tri2 :=
  fun i ↦ paduaTriangle 𝒯 ((paduaIndexEquivFin m).symm i)

theorem paduaTrianglesFin_def {N : ℕ} (𝒯 : PlanarTriangulation paduaSquare N) (m : ℕ)
    (i : Fin (paduaDim m)) :
    paduaTrianglesFin 𝒯 m i = paduaTriangle 𝒯 ((paduaIndexEquivFin m).symm i) :=
  rfl

theorem paduaNode_mem_paduaTriangle {N : ℕ} (𝒯 : PlanarTriangulation paduaSquare N) {m : ℕ}
    (idx : PaduaIndex m) : paduaNode m idx ∈ (paduaTriangle 𝒯 idx).closedInterior := by
  rw [paduaTriangle_def, PlanarTriangulation.attributeCell_def]
  exact 𝒯.mem_attributed_cell (paduaNode_mem_paduaSquare idx)

theorem paduaTriangle_subset_paduaSquare {N : ℕ} (𝒯 : PlanarTriangulation paduaSquare N) {m : ℕ}
    (idx : PaduaIndex m) : (paduaTriangle 𝒯 idx).closedInterior ⊆ paduaSquare := by
  rw [paduaTriangle_def, PlanarTriangulation.attributeCell_def]
  exact 𝒯.closedInterior_subset _

theorem paduaTrianglesFin_subset_paduaSquare {N : ℕ} (𝒯 : PlanarTriangulation paduaSquare N)
    (m : ℕ) (i : Fin (paduaDim m)) : (paduaTrianglesFin 𝒯 m i).closedInterior ⊆ paduaSquare :=
  paduaTriangle_subset_paduaSquare 𝒯 _

theorem pairwise_disjoint_interior_paduaTrianglesFin {N : ℕ}
    (𝒯 : PlanarTriangulation paduaSquare N) {m : ℕ}
    (hinj : Function.Injective (paduaAttributedIndex (m := m) 𝒯)) :
    Pairwise fun i j : Fin (paduaDim m) ↦
      Disjoint (interior (paduaTrianglesFin 𝒯 m i).closedInterior)
        (interior (paduaTrianglesFin 𝒯 m j).closedInterior) := by
  intro i j hij
  rw [paduaTrianglesFin_def, paduaTrianglesFin_def, paduaTriangle_def, paduaTriangle_def,
    PlanarTriangulation.attributeCell_def, PlanarTriangulation.attributeCell_def]
  exact 𝒯.pairwise_disjoint_interior
    (hinj.ne ((paduaIndexEquivFin m).symm.injective.ne hij))

theorem maxEdgeLength_lt_norm_sub_paduaNode_of_sq_lt {m N : ℕ}
    (𝒯 : PlanarTriangulation paduaSquare N) (hm : 1 ≤ m)
    (hsq : 𝒯.maxEdgeLength ^ 2 < 2 * (1 - Real.cos (Real.pi / (m + 1 : ℝ))) ^ 2)
    {idx₁ idx₂ : PaduaIndex m} (hne : idx₁ ≠ idx₂) :
    𝒯.maxEdgeLength < ‖paduaNode m idx₁ - paduaNode m idx₂‖ := by
  have hsq_lt : 𝒯.maxEdgeLength ^ 2 < ‖paduaNode m idx₁ - paduaNode m idx₂‖ ^ 2 :=
    lt_trans hsq (sq_norm_sub_paduaNode_gt hm hne)
  by_contra hle
  push Not at hle
  have hle_sq : ‖paduaNode m idx₁ - paduaNode m idx₂‖ ^ 2 ≤ 𝒯.maxEdgeLength ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  linarith

/-- Pairwise Euclidean separation of Padua nodes strictly exceeds `𝒯.maxEdgeLength` when
`m < π / arccos (1 - √(h_max² / 2)) - 1`. -/
theorem maxEdgeLength_lt_norm_sub_paduaNode {m N : ℕ} (𝒯 : PlanarTriangulation paduaSquare N)
    (hm : 1 ≤ m)
    (hcond : (m : ℝ) < Real.pi / Real.arccos (1 - Real.sqrt (𝒯.maxEdgeLength ^ 2 / 2)) - 1)
    {idx₁ idx₂ : PaduaIndex m} (hne : idx₁ ≠ idx₂) :
    𝒯.maxEdgeLength < ‖paduaNode m idx₁ - paduaNode m idx₂‖ := by
  have hN : 0 < N := 𝒯.pos_of_nonempty paduaSquare_nonempty
  have hsq := (sq_lt_two_mul_one_sub_cos_iff_lt_pi_div_arccos_sub_one (𝒯.maxEdgeLength_pos hN)
    (𝒯.maxEdgeLength_le_of_subset_square fun _ hx ↦ hx) m).mpr hcond
  exact maxEdgeLength_lt_norm_sub_paduaNode_of_sq_lt 𝒯 hm hsq hne

/-- Under `m < π / arccos (1 - √(h_max² / 2)) - 1`, `paduaAttributedIndex 𝒯` is injective. -/
theorem paduaAttributedIndex_injective_of_cond {m N : ℕ}
    (𝒯 : PlanarTriangulation paduaSquare N) (hm : 1 ≤ m)
    (hcond : (m : ℝ) < Real.pi / Real.arccos (1 - Real.sqrt (𝒯.maxEdgeLength ^ 2 / 2)) - 1) :
    Function.Injective (paduaAttributedIndex (m := m) 𝒯) :=
  𝒯.attributeIndex_injective_of_maxEdgeLength_lt (paduaNode m) paduaNode_mem_paduaSquare
    fun _ _ hne ↦ maxEdgeLength_lt_norm_sub_paduaNode 𝒯 hm hcond hne

/-- Under `m < π / arccos (1 - √(h_max² / 2)) - 1`, the Padua triangle attribution map
`paduaTriangle 𝒯` is injective. -/
theorem paduaTriangle_injective_of_cond {m N : ℕ} (𝒯 : PlanarTriangulation paduaSquare N)
    (hm : 1 ≤ m)
    (hcond : (m : ℝ) < Real.pi / Real.arccos (1 - Real.sqrt (𝒯.maxEdgeLength ^ 2 / 2)) - 1) :
    Function.Injective (paduaTriangle (m := m) 𝒯) :=
  𝒯.attributeCell_injective_of_maxEdgeLength_lt (paduaNode m) paduaNode_mem_paduaSquare
    fun _ _ hne ↦ maxEdgeLength_lt_norm_sub_paduaNode 𝒯 hm hcond hne

/-- Under `m < π / arccos (1 - √(h_max² / 2)) - 1`, every cell of `𝒯` containing a Padua point
contains a unique Padua point. -/
theorem existsUnique_paduaNode_mem_of_cond {m N : ℕ} (𝒯 : PlanarTriangulation paduaSquare N)
    (hm : 1 ≤ m)
    (hcond : (m : ℝ) < Real.pi / Real.arccos (1 - Real.sqrt (𝒯.maxEdgeLength ^ 2 / 2)) - 1)
    {t : Tri2} (ht : t ∈ Set.range 𝒯.cells)
    (hex : ∃ idx : PaduaIndex m, paduaNode m idx ∈ t.closedInterior) :
    ∃! idx : PaduaIndex m, paduaNode m idx ∈ t.closedInterior :=
  𝒯.existsUnique_mem_of_maxEdgeLength_lt (paduaNode m)
    (fun _ _ hne ↦ maxEdgeLength_lt_norm_sub_paduaNode 𝒯 hm hcond hne) ht hex

/-- Under `m < π / arccos (1 - √(h_max² / 2)) - 1`, the extracted set of Padua triangles has
cardinality `paduaDim m`. -/
theorem card_image_paduaTriangle_of_cond {m N : ℕ} (𝒯 : PlanarTriangulation paduaSquare N)
    (hm : 1 ≤ m)
    (hcond : (m : ℝ) < Real.pi / Real.arccos (1 - Real.sqrt (𝒯.maxEdgeLength ^ 2 / 2)) - 1)
    [DecidableEq Tri2] :
    (Finset.univ.image (paduaTriangle (m := m) 𝒯)).card = paduaDim m := by
  rw [← card_paduaIndex m]
  exact 𝒯.card_image_attributeCell_of_maxEdgeLength_lt (paduaNode m) paduaNode_mem_paduaSquare
    fun _ _ hne ↦ maxEdgeLength_lt_norm_sub_paduaNode 𝒯 hm hcond hne

/-- On the regular Friedrichs–Keller triangulation `friedrichsKellerTriangulation n hn`, if
`m < π / arccos ((n - 2) / n) - 1`, then `paduaAttributedIndex` is injective. -/
theorem paduaAttributedIndex_injective_friedrichsKeller {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hcond : (m : ℝ) < Real.pi / Real.arccos (((n : ℝ) - 2) / (n : ℝ)) - 1) :
    Function.Injective (paduaAttributedIndex (m := m) (friedrichsKellerTriangulation n hn)) :=
  (friedrichsKellerTriangulation n hn).attributeIndex_injective_of_maxEdgeLength_lt (paduaNode m)
    paduaNode_mem_paduaSquare fun _ _ hne ↦ maxEdgeLength_lt_norm_sub_paduaNode_of_sq_lt _ hm
      ((friedrichsKellerTriangulation_cond_iff n hn m).mpr hcond) hne

/-- On `friedrichsKellerTriangulation n hn`, if `m < π / arccos ((n - 2) / n) - 1`, then
`paduaTriangle` is injective. -/
theorem paduaTriangle_injective_friedrichsKeller {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hcond : (m : ℝ) < Real.pi / Real.arccos (((n : ℝ) - 2) / (n : ℝ)) - 1) :
    Function.Injective (paduaTriangle (m := m) (friedrichsKellerTriangulation n hn)) :=
  (friedrichsKellerTriangulation n hn).attributeCell_injective_of_maxEdgeLength_lt (paduaNode m)
    paduaNode_mem_paduaSquare fun _ _ hne ↦ maxEdgeLength_lt_norm_sub_paduaNode_of_sq_lt _ hm
      ((friedrichsKellerTriangulation_cond_iff n hn m).mpr hcond) hne

/-- On `friedrichsKellerTriangulation n hn`, if `m < π / arccos ((n - 2) / n) - 1`, every cell
containing a Padua point contains a unique Padua point. -/
theorem existsUnique_paduaNode_mem_friedrichsKeller {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hcond : (m : ℝ) < Real.pi / Real.arccos (((n : ℝ) - 2) / (n : ℝ)) - 1)
    {t : Tri2} (ht : t ∈ Set.range (friedrichsKellerTriangulation n hn).cells)
    (hex : ∃ idx : PaduaIndex m, paduaNode m idx ∈ t.closedInterior) :
    ∃! idx : PaduaIndex m, paduaNode m idx ∈ t.closedInterior :=
  (friedrichsKellerTriangulation n hn).existsUnique_mem_of_maxEdgeLength_lt (paduaNode m)
    (fun _ _ hne ↦ maxEdgeLength_lt_norm_sub_paduaNode_of_sq_lt _ hm
      ((friedrichsKellerTriangulation_cond_iff n hn m).mpr hcond) hne)
    ht hex

/-- On `friedrichsKellerTriangulation n hn`, if `m < π / arccos ((n - 2) / n) - 1`, the extracted
set of Padua triangles has cardinality `paduaDim m`. -/
theorem card_image_paduaTriangle_friedrichsKeller {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hcond : (m : ℝ) < Real.pi / Real.arccos (((n : ℝ) - 2) / (n : ℝ)) - 1) [DecidableEq Tri2] :
    (Finset.univ.image (paduaTriangle (m := m) (friedrichsKellerTriangulation n hn))).card =
      paduaDim m := by
  rw [← card_paduaIndex m]
  exact (friedrichsKellerTriangulation n hn).card_image_attributeCell_of_maxEdgeLength_lt
    (paduaNode m) paduaNode_mem_paduaSquare fun _ _ hne ↦
      maxEdgeLength_lt_norm_sub_paduaNode_of_sq_lt _ hm
        ((friedrichsKellerTriangulation_cond_iff n hn m).mpr hcond) hne

/-! ### 2. Bivariate Polynomial Markov–Lipschitz Bound on `[-1, 1]²` -/

private lemma abs_evalVec2_chord_sub_le {m : ℕ} {p : MvPolynomial (Fin 2) ℝ}
    (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ m) {c w : Vec2}
    (hchord : ∀ s ∈ Set.Icc (-1 : ℝ) 1, c + s • w ∈ paduaSquare)
    {a b : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    |evalVec2 p (c + b • w) - evalVec2 p (c + a • w)| ≤
      (m : ℝ) ^ 2 * |b - a| * supNormOn paduaSquare (evalVec2 p) := by
  set M : ℝ := supNormOn paduaSquare (evalVec2 p)
  have hp_deg : p.totalDegree ≤ m := (MvPolynomial.mem_restrictTotalDegree (Fin 2) m p).mp hp
  have hM : ∀ y ∈ paduaSquare, |MvPolynomial.eval y p| ≤ M := fun y hy ↦
    abs_le_supNormOn isCompact_paduaSquare (continuous_evalVec2 p).continuousOn hy
  let g : ℝ → ℝ := fun t ↦ evalVec2 p (c + t • w)
  let g' : ℝ → ℝ := fun t ↦ ⟪p.euclideanGrad (c + t • w), w⟫
  have hderiv : ∀ t ∈ Set.Icc (-1 : ℝ) 1, HasDerivWithinAt g (g' t) (Set.Icc (-1 : ℝ) 1) t := by
    intro t _
    have hline : HasDerivAt (fun s : ℝ ↦ c + s • w) w t := by
      simpa using ((hasDerivAt_id t).smul_const w).const_add c
    have hdP := ((p.hasFDerivAt_eval (EuclideanSpace.equiv (Fin 2) ℝ (c + t • w))).comp
      (c + t • w) (EuclideanSpace.equiv (Fin 2) ℝ).hasFDerivAt).differentiableAt.hasFDerivAt
    have hd2 : HasDerivAt g (fderiv ℝ (fun y : Vec2 ↦ MvPolynomial.eval y p) (c + t • w) w) t :=
      (HasFDerivAt.comp_hasDerivAt t hdP hline).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    dsimp only [g']
    rw [MvPolynomial.inner_euclideanGrad_eq_fderiv]
    exact hd2.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖g' t‖ ≤ (m : ℝ) ^ 2 * M := fun t ht ↦ by
    rw [Real.norm_eq_abs]
    exact MvPolynomial.abs_inner_euclideanGrad_le_on_chord hp_deg hM hchord ht
  have hmv := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound ha
    hb
  simp only [Real.norm_eq_abs, g] at hmv
  linarith

/-- **Markov–Lipschitz estimate on `[-1, 1]²`**: for any bivariate polynomial `p ∈ ℙ_m(ℝ²)` and
any `x, y ∈ [-1, 1]²`, `|p(x) - p(y)| ≤ 2 m² ‖x - y‖ ‖p‖_{∞, [-1, 1]²}`. -/
theorem abs_evalVec2_sub_le_two_mul_sq_mul_norm {m : ℕ} {p : MvPolynomial (Fin 2) ℝ}
    (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ m) {x y : Vec2}
    (hx : x ∈ paduaSquare) (hy : y ∈ paduaSquare) :
    |evalVec2 p x - evalVec2 p y| ≤
      2 * (m : ℝ) ^ 2 * ‖x - y‖ * supNormOn paduaSquare (evalVec2 p) := by
  rw [mem_paduaSquare_iff] at hx hy
  let z : Vec2 := vec2 (y 0) (x 1)
  have hhoriz := abs_evalVec2_chord_sub_le hp (c := vec2 0 (x 1)) (w := vec2 1 0)
    (fun s hs ↦ by
      rw [mem_paduaSquare_iff]
      simpa [vec2_zero, vec2_one] using ⟨hs, hx.2⟩) hx.1 hy.1
  have hvert := abs_evalVec2_chord_sub_le hp (c := vec2 (y 0) 0) (w := vec2 0 1)
    (fun s hs ↦ by
      rw [mem_paduaSquare_iff]
      simpa [vec2_zero, vec2_one] using ⟨hy.1, hs⟩) hx.2 hy.2
  have hc1 : vec2 0 (x 1) + x 0 • vec2 1 0 = x := vec2_ext (by simp) (by simp)
  have hc2 : vec2 0 (x 1) + y 0 • vec2 1 0 = z := vec2_ext (by simp [z]) (by simp [z])
  have hc3 : vec2 (y 0) 0 + x 1 • vec2 0 1 = z := vec2_ext (by simp [z]) (by simp [z])
  have hc4 : vec2 (y 0) 0 + y 1 • vec2 0 1 = y := vec2_ext (by simp) (by simp)
  rw [hc1, hc2] at hhoriz
  rw [hc3, hc4] at hvert
  have h0_le : |y 0 - x 0| ≤ ‖x - y‖ := by
    rw [abs_sub_comm, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg (x - y)), sq_norm_sub_eq]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have h1_le : |y 1 - x 1| ≤ ‖x - y‖ := by
    rw [abs_sub_comm, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg (x - y)), sq_norm_sub_eq]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have hM_nn : 0 ≤ supNormOn paduaSquare (evalVec2 p) := supNormOn_nonneg _ _
  have htri : |evalVec2 p x - evalVec2 p y| ≤
      |evalVec2 p z - evalVec2 p x| + |evalVec2 p y - evalVec2 p z| := by
    rw [abs_sub_comm (evalVec2 p x) (evalVec2 p y), add_comm]
    simpa [sub_eq_add_neg] using abs_sub_le (evalVec2 p y) (evalVec2 p z) (evalVec2 p x)
  calc
    |evalVec2 p x - evalVec2 p y|
        ≤ (m : ℝ) ^ 2 * |y 0 - x 0| * supNormOn paduaSquare (evalVec2 p) +
            (m : ℝ) ^ 2 * |y 1 - x 1| * supNormOn paduaSquare (evalVec2 p) :=
          htri.trans (add_le_add hhoriz hvert)
    _ ≤ (m : ℝ) ^ 2 * ‖x - y‖ * supNormOn paduaSquare (evalVec2 p) +
          (m : ℝ) ^ 2 * ‖x - y‖ * supNormOn paduaSquare (evalVec2 p) := by
          gcongr
    _ = 2 * (m : ℝ) ^ 2 * ‖x - y‖ * supNormOn paduaSquare (evalVec2 p) := by ring

/-! ### 3. Piazzon–Vianello Perturbation Stability on `[-1, 1]²` -/

/-- Core Piazzon–Vianello norming estimate: if `ξ` perturbs `paduaNode m` inside `[-1, 1]²` by at
most `α / (2 m² Λ_m(X^Pad))`, then `(1 - α) ‖p‖_∞ ≤ Λ_m(X^Pad) · M_ξ` for any `p ∈ ℙ_m(ℝ²)`. -/
theorem one_sub_mul_supNormOn_le_of_perturbed_paduaNode {m : ℕ} (hm : 1 ≤ m) {α : ℝ}
    {ξ : PaduaIndex m → Vec2} (hξ_mem : ∀ idx : PaduaIndex m, ξ idx ∈ paduaSquare)
    (hξ_dist : ∀ idx : PaduaIndex m,
      ‖ξ idx - paduaNode m idx‖ ≤ α / (2 * (m : ℝ) ^ 2 * paduaNodalLebesgueConst m hm))
    {p : MvPolynomial (Fin 2) ℝ} (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ m)
    {Mξ : ℝ} (hMξ : ∀ idx : PaduaIndex m, |evalVec2 p (ξ idx)| ≤ Mξ) :
    (1 - α) * supNormOn paduaSquare (evalVec2 p) ≤ paduaNodalLebesgueConst m hm * Mξ := by
  set Λ : ℝ := paduaNodalLebesgueConst m hm
  set S : ℝ := supNormOn paduaSquare (evalVec2 p)
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le zero_lt_one (one_le_paduaNodalLebesgueConst hm)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hS_nn : 0 ≤ S := supNormOn_nonneg _ _
  have hS_le : S ≤ Λ * ((α / Λ) * S + Mξ) := by
    refine supNormOn_paduaSquare_le_mul_paduaNodalLebesgueConst hm hp fun idx ↦ ?_
    have hdiff := abs_evalVec2_sub_le_two_mul_sq_mul_norm hp (paduaNode_mem_paduaSquare idx)
      (hξ_mem idx)
    rw [norm_sub_rev] at hdiff
    have hstep : 2 * (m : ℝ) ^ 2 * ‖ξ idx - paduaNode m idx‖ * S ≤ (α / Λ) * S := by
      calc
        2 * (m : ℝ) ^ 2 * ‖ξ idx - paduaNode m idx‖ * S
            ≤ 2 * (m : ℝ) ^ 2 * (α / (2 * (m : ℝ) ^ 2 * Λ)) * S := by
              gcongr; exact hξ_dist idx
        _ = (α / Λ) * S := by field_simp [hm_pos.ne', hΛ_pos.ne']
    have htri : |evalVec2 p (paduaNode m idx)| ≤
        |evalVec2 p (paduaNode m idx) - evalVec2 p (ξ idx)| + |evalVec2 p (ξ idx)| := by
      simpa [sub_add_cancel] using abs_add_le
        (evalVec2 p (paduaNode m idx) - evalVec2 p (ξ idx)) (evalVec2 p (ξ idx))
    exact htri.trans (add_le_add (hdiff.trans hstep) (hMξ idx))
  have hΛ_mul : Λ * ((α / Λ) * S + Mξ) = α * S + Λ * Mξ := by
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hΛ_pos.ne']
  rw [hΛ_mul] at hS_le
  linarith

/-- Piazzon–Vianello nodal perturbation unisolvence: any set of nodes `ξ : PaduaIndex m → Vec2` in
`[-1, 1]²` within `α / (2 m² Λ_m(X^Pad))` (`α < 1`) of `paduaNode m` is unisolvent for `ℙ_m(ℝ²)`. -/
theorem piazzonVianello_perturbed_unisolvent {m : ℕ} (hm : 1 ≤ m) {α : ℝ}
    (hα1 : α < 1) {ξ : PaduaIndex m → Vec2} (hξ_mem : ∀ idx : PaduaIndex m, ξ idx ∈ paduaSquare)
    (hξ_dist : ∀ idx : PaduaIndex m,
      ‖ξ idx - paduaNode m idx‖ ≤ α / (2 * (m : ℝ) ^ 2 * paduaNodalLebesgueConst m hm)) :
    (MvPolynomial.restrictTotalDegree (Fin 2) ℝ m).IsUnisolvent
      (fun idx : PaduaIndex m ↦ MvPolynomial.leval (fun k ↦ ξ idx k)) := by
  have hdim : Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ m) =
      Fintype.card (PaduaIndex m) := by
    rw [finrank_restrictTotalDegree_eq_paduaDim, card_paduaIndex]
  rw [Submodule.isUnisolvent_iff_forall_eq_zero _ hdim]
  intro p hp hzero
  have hbound := one_sub_mul_supNormOn_le_of_perturbed_paduaNode hm hξ_mem hξ_dist hp (Mξ := 0)
    fun idx ↦ by rw [evalVec2_eq_leval, hzero idx, abs_zero]
  rw [mul_zero] at hbound
  have hS_zero : supNormOn paduaSquare (evalVec2 p) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hbound (sub_pos.mpr hα1)) (supNormOn_nonneg _ _)
  refine (isUnisolvent_paduaNode hm).eq_of_forall_apply_eq hp (Submodule.zero_mem _) fun idx ↦ ?_
  rw [MvPolynomial.leval_apply, ← evalVec2_def]
  have hle := abs_le_supNormOn isCompact_paduaSquare (continuous_evalVec2 p).continuousOn
    (paduaNode_mem_paduaSquare idx)
  rw [hS_zero] at hle
  simpa using le_antisymm hle (abs_nonneg _)

private lemma evalVec2_sum_nodalBasis_at {ι : Type*} [Fintype ι]
    {P : Submodule ℝ (MvPolynomial (Fin 2) ℝ)} {σ : ι → (MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ)}
    (huni : P.IsUnisolvent σ) (c : ι → ℝ) (i : ι) :
    σ i (∑ j : ι, c j • huni.nodalBasis j : P) = c i := by
  classical
  rw [Submodule.coe_sum, map_sum]
  calc
    ∑ j : ι, σ i (c j • huni.nodalBasis j : P)
        = ∑ j : ι, c j * if j = i then 1 else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Submodule.coe_smul, map_smul, smul_eq_mul]; congr 1
          by_cases hj : j = i
          · subst hj; rw [ite_eq_left_iff.mpr fun h' ↦ (h' rfl).elim]
            exact huni.apply_nodalBasis_self j
          · rw [ite_eq_right_iff.mpr fun h' ↦ (hj h').elim]
            exact huni.apply_nodalBasis_of_ne hj
    _ = c i := by simp

/-- Piazzon–Vianello perturbed Lebesgue bound: under the nodal perturbation bound
`α / (2 m² Λ_m(X^Pad))` (`α < 1`), the perturbed nodal Lebesgue constant satisfies
`ℒ_m(ξ) ≤ (1 - α)⁻¹ Λ_m(X^Pad)`, and every perturbed interpolant satisfies
`‖ℐ_ξ[f]‖_∞ ≤ (1 - α)⁻¹ Λ_m(X^Pad) ‖f‖`. -/
theorem piazzonVianello_lebesgue_bound {m : ℕ} (hm : 1 ≤ m) {α : ℝ}
    (hα1 : α < 1) {ξ : PaduaIndex m → Vec2} (hξ_mem : ∀ idx : PaduaIndex m, ξ idx ∈ paduaSquare)
    (hξ_dist : ∀ idx : PaduaIndex m,
      ‖ξ idx - paduaNode m idx‖ ≤ α / (2 * (m : ℝ) ^ 2 * paduaNodalLebesgueConst m hm)) :
    let huni := piazzonVianello_perturbed_unisolvent hm hα1 hξ_mem hξ_dist
    (∀ f : C(paduaSquare, ℝ),
      supNormOn paduaSquare
          (evalVec2 (∑ idx : PaduaIndex m, f ⟨ξ idx, hξ_mem idx⟩ • huni.nodalBasis idx :
            MvPolynomial.restrictTotalDegree (Fin 2) ℝ m).1) ≤
        (1 - α)⁻¹ * paduaNodalLebesgueConst m hm * ‖f‖) ∧
    sSup (Set.image (fun x : Vec2 ↦ ∑ idx : PaduaIndex m,
        |evalVec2 (huni.nodalBasis idx : MvPolynomial (Fin 2) ℝ) x|) paduaSquare) ≤
      (1 - α)⁻¹ * paduaNodalLebesgueConst m hm := by
  intro huni
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  refine ⟨fun f ↦ ?_, ?_⟩
  · set p : MvPolynomial.restrictTotalDegree (Fin 2) ℝ m :=
      ∑ idx : PaduaIndex m, f ⟨ξ idx, hξ_mem idx⟩ • huni.nodalBasis idx
    have hM : ∀ idx : PaduaIndex m, |evalVec2 p.1 (ξ idx)| ≤ ‖f‖ := fun idx ↦ by
      rw [evalVec2_eq_leval, evalVec2_sum_nodalBasis_at huni _ idx, ← Real.norm_eq_abs]
      exact ContinuousMap.norm_coe_le_norm f ⟨ξ idx, hξ_mem idx⟩
    have hbd := one_sub_mul_supNormOn_le_of_perturbed_paduaNode hm hξ_mem hξ_dist p.2 hM
    rw [← le_div_iff₀' h1α, div_eq_inv_mul] at hbd
    exact hbd.trans_eq (by ring)
  · refine csSup_le (paduaSquare_nonempty.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    let sgn : PaduaIndex m → ℝ := fun idx ↦
      if 0 ≤ evalVec2 (huni.nodalBasis idx : MvPolynomial (Fin 2) ℝ) x then 1 else -1
    let p : MvPolynomial.restrictTotalDegree (Fin 2) ℝ m :=
      ∑ idx : PaduaIndex m, sgn idx • huni.nodalBasis idx
    have hM : ∀ idx : PaduaIndex m, |evalVec2 p.1 (ξ idx)| ≤ 1 := fun idx ↦ by
      rw [evalVec2_eq_leval, evalVec2_sum_nodalBasis_at huni sgn idx]
      dsimp [sgn]; split_ifs <;> norm_num
    have hbd := one_sub_mul_supNormOn_le_of_perturbed_paduaNode hm hξ_mem hξ_dist p.2 hM
    rw [mul_one, ← le_div_iff₀' h1α, div_eq_inv_mul] at hbd
    have hsum_eq : ∑ idx : PaduaIndex m,
          |evalVec2 (huni.nodalBasis idx : MvPolynomial (Fin 2) ℝ) x| = evalVec2 p.1 x := by
      rw [Submodule.coe_sum, evalVec2_eq_leval, map_sum]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [Submodule.coe_smul, map_smul, smul_eq_mul, ← evalVec2_eq_leval]
      dsimp [sgn]; split_ifs with hnn
      · rw [one_mul, abs_of_nonneg hnn]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hnn)]
    have hpt : evalVec2 p.1 x ≤ supNormOn paduaSquare (evalVec2 p.1) :=
      (le_abs_self _).trans
        (abs_le_supNormOn isCompact_paduaSquare (continuous_evalVec2 p.1).continuousOn hx)
    change ∑ idx : PaduaIndex m,
        |evalVec2 (huni.nodalBasis idx : MvPolynomial (Fin 2) ℝ) x| ≤ _
    rw [hsum_eq]
    exact hpt.trans hbd

/-! ### 4. Padua Histopolation Unisolvence, `O((ln m)²)` Bound, and `m = 1` Counterexample -/

private lemma paduaTrianglesFin_pairwise_volume_inter_eq_zero {N : ℕ}
    (𝒯 : PlanarTriangulation paduaSquare N) {m : ℕ}
    (hinj : Function.Injective (paduaAttributedIndex (m := m) 𝒯)) :
    Pairwise fun i j : Fin (paduaDim m) ↦
      volume ((paduaTrianglesFin 𝒯 m i).closedInterior ∩
        (paduaTrianglesFin 𝒯 m j).closedInterior) = 0 :=
  (pairwise_disjoint_interior_iff_volume_inter_eq_zero (paduaTrianglesFin 𝒯 m)).mp
    (pairwise_disjoint_interior_paduaTrianglesFin 𝒯 hinj)

private lemma paduaTriangle_injective_of_sqrt_bound {m N : ℕ}
    (𝒯 : PlanarTriangulation paduaSquare N) (hm : 1 ≤ m)
    (hlt : 𝒯.maxEdgeLength < Real.sqrt 2 * (1 - Real.cos (Real.pi / (m + 1 : ℝ)))) :
    Function.Injective (paduaAttributedIndex (m := m) 𝒯) ∧
      Function.Injective (paduaTriangle (m := m) 𝒯) := by
  have hN : 0 < N := 𝒯.pos_of_nonempty paduaSquare_nonempty
  have hpos : 0 < 𝒯.maxEdgeLength := 𝒯.maxEdgeLength_pos hN
  have hcos_nonneg : 0 ≤ 1 - Real.cos (Real.pi / (m + 1 : ℝ)) :=
    sub_nonneg.mpr (Real.cos_le_one _)
  have hsq : 𝒯.maxEdgeLength ^ 2 < 2 * (1 - Real.cos (Real.pi / (m + 1 : ℝ))) ^ 2 := by
    have h1 := pow_lt_pow_left₀ hlt hpos.le (by norm_num : 2 ≠ 0)
    rwa [mul_pow, Real.sq_sqrt (by norm_num)] at h1
  refine ⟨𝒯.attributeIndex_injective_of_maxEdgeLength_lt (paduaNode m) paduaNode_mem_paduaSquare
      fun _ _ hne ↦ maxEdgeLength_lt_norm_sub_paduaNode_of_sq_lt 𝒯 hm hsq hne,
    𝒯.attributeCell_injective_of_maxEdgeLength_lt (paduaNode m) paduaNode_mem_paduaSquare
      fun _ _ hne ↦ maxEdgeLength_lt_norm_sub_paduaNode_of_sq_lt 𝒯 hm hsq hne⟩

/-- Exact-norming-constant unisolvence of the Padua triangles `paduaTrianglesFin 𝒯 m`: if
`𝒯.maxEdgeLength ≤ α / (2 m² Λ_m(X^Pad))` for some `α < 1`, then `paduaTrianglesFin 𝒯 m` is
histopolation-unisolvent in `ℙ_m(ℝ²)`. -/
theorem paduaTriangle_unisolvent_of_norming {m N : ℕ} (𝒯 : PlanarTriangulation paduaSquare N)
    (hm : 1 ≤ m) {α : ℝ} (hα1 : α < 1)
    (hhmax : 𝒯.maxEdgeLength ≤ α / (2 * (m : ℝ) ^ 2 * paduaNodalLebesgueConst m hm)) :
    IsHistopolationUnisolvent m (paduaTrianglesFin 𝒯 m) := by
  rw [isHistopolationUnisolvent_iff_forall_eq_zero]
  intro p hp hzero
  have hex : ∀ idx : PaduaIndex m, ∃ ξ ∈ (paduaTriangle 𝒯 idx).closedInterior,
      evalVec2 p ξ = triangleAvg (paduaTriangle 𝒯 idx) (evalVec2 p) := fun idx ↦
    exists_mem_closedInterior_triangleAvg_eq (paduaTriangle 𝒯 idx)
      (continuous_evalVec2 p).continuousOn
  choose ξ hξ_tri hξ_avg using hex
  have hξ_mem : ∀ idx : PaduaIndex m, ξ idx ∈ paduaSquare := fun idx ↦
    paduaTriangle_subset_paduaSquare 𝒯 idx (hξ_tri idx)
  have hξ_dist : ∀ idx : PaduaIndex m,
      ‖ξ idx - paduaNode m idx‖ ≤ α / (2 * (m : ℝ) ^ 2 * paduaNodalLebesgueConst m hm) :=
    fun idx ↦ by
      have h1 : ‖ξ idx - paduaNode m idx‖ ≤ 𝒯.maxEdgeLength :=
        𝒯.norm_sub_le_maxEdgeLength (paduaAttributedIndex 𝒯 idx) (hξ_tri idx)
          (paduaNode_mem_paduaTriangle 𝒯 idx)
      exact h1.trans hhmax
  refine (piazzonVianello_perturbed_unisolvent hm hα1 hξ_mem hξ_dist).eq_of_forall_apply_eq
    hp (Submodule.zero_mem _) fun idx ↦ ?_
  rw [map_zero, ← evalVec2_eq_leval, hξ_avg idx]
  simpa [paduaTrianglesFin_def] using hzero (paduaIndexEquivFin m idx)

private lemma hmax_norming_of_log_bound {m N : ℕ} (𝒯 : PlanarTriangulation paduaSquare N)
    (hm : 1 ≤ m) {α K L : ℝ} (hα0 : 0 < α)
    (hK : paduaNodalLebesgueConst m hm ≤ K * L ^ 2)
    (hhmax : 𝒯.maxEdgeLength < α / (2 * K * ((m : ℝ) * L) ^ 2)) :
    𝒯.maxEdgeLength ≤ α / (2 * (m : ℝ) ^ 2 * paduaNodalLebesgueConst m hm) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hΛ_pos : 0 < paduaNodalLebesgueConst m hm :=
    lt_of_lt_of_le zero_lt_one (one_le_paduaNodalLebesgueConst hm)
  have hden_le : 2 * (m : ℝ) ^ 2 * paduaNodalLebesgueConst m hm ≤ 2 * K * ((m : ℝ) * L) ^ 2 := by
    calc
      2 * (m : ℝ) ^ 2 * paduaNodalLebesgueConst m hm
          ≤ 2 * (m : ℝ) ^ 2 * (K * L ^ 2) := mul_le_mul_of_nonneg_left hK (by positivity)
      _ = 2 * K * ((m : ℝ) * L) ^ 2 := by ring
  have hfrac : α / (2 * K * ((m : ℝ) * L) ^ 2) ≤
      α / (2 * (m : ℝ) ^ 2 * paduaNodalLebesgueConst m hm) :=
    div_le_div_of_nonneg_left hα0.le (by positivity) hden_le
  exact hhmax.le.trans hfrac

/-- For `m ≥ 2`, if `h_max < min (α / (2 K (m ln m)²)) (√2 (1 - cos (π / (m + 1))))` for some
`0 < α < 1` and `K` with `Λ_m(X^Pad) ≤ K (ln m)²`, then the Padua triangles `paduaTrianglesFin 𝒯 m`
are distinct (`paduaTriangle` and `paduaAttributedIndex` are injective) and
histopolation-unisolvent in `ℙ_m(ℝ²)`. -/
theorem paduaTriangle_unisolvent_of_hmax {m N : ℕ} (𝒯 : PlanarTriangulation paduaSquare N)
    (hm2 : 2 ≤ m) {α K : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hK : paduaNodalLebesgueConst m (by omega) ≤ K * (Real.log m) ^ 2)
    (hhmax : 𝒯.maxEdgeLength < min (α / (2 * K * ((m : ℝ) * Real.log m) ^ 2))
      (Real.sqrt 2 * (1 - Real.cos (Real.pi / (m + 1 : ℝ))))) :
    Function.Injective (paduaAttributedIndex (m := m) 𝒯) ∧
      Function.Injective (paduaTriangle (m := m) 𝒯) ∧
      IsHistopolationUnisolvent m (paduaTrianglesFin 𝒯 m) := by
  have hm : 1 ≤ m := by omega
  have hinj := paduaTriangle_injective_of_sqrt_bound 𝒯 hm (hhmax.trans_le (min_le_right _ _))
  have hnorming := hmax_norming_of_log_bound 𝒯 hm hα0 hK (hhmax.trans_le (min_le_left _ _))
  exact ⟨hinj.1, hinj.2, paduaTriangle_unisolvent_of_norming 𝒯 hm hα1 hnorming⟩

/-- Padua triangle unisolvence instantiated with the explicit verified factor `K = 20000`
(`paduaLebesgueConstFactor`) for all `m ≥ 2`. -/
theorem paduaTriangle_unisolvent_of_hmax_factor {m N : ℕ}
    (𝒯 : PlanarTriangulation paduaSquare N) (hm2 : 2 ≤ m) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hhmax : 𝒯.maxEdgeLength <
      min (α / (2 * paduaLebesgueConstFactor * ((m : ℝ) * Real.log m) ^ 2))
        (Real.sqrt 2 * (1 - Real.cos (Real.pi / (m + 1 : ℝ))))) :
    Function.Injective (paduaAttributedIndex (m := m) 𝒯) ∧
      Function.Injective (paduaTriangle (m := m) 𝒯) ∧
      IsHistopolationUnisolvent m (paduaTrianglesFin 𝒯 m) :=
  paduaTriangle_unisolvent_of_hmax 𝒯 hm2 hα0 hα1 (paduaNodalLebesgueConst_le hm2) hhmax

/-- Shifted-logarithm Padua triangle unisolvence valid for all `m ≥ 1` using `ln (m + 1)` in place
of `ln m`. -/
theorem paduaTriangle_unisolvent_of_hmax_shift {m N : ℕ}
    (𝒯 : PlanarTriangulation paduaSquare N) (hm : 1 ≤ m) {α K : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hK : paduaNodalLebesgueConst m hm ≤ K * (Real.log ((m : ℝ) + 1)) ^ 2)
    (hhmax : 𝒯.maxEdgeLength <
      min (α / (2 * K * ((m : ℝ) * Real.log ((m : ℝ) + 1)) ^ 2))
        (Real.sqrt 2 * (1 - Real.cos (Real.pi / (m + 1 : ℝ))))) :
    Function.Injective (paduaAttributedIndex (m := m) 𝒯) ∧
      Function.Injective (paduaTriangle (m := m) 𝒯) ∧
      IsHistopolationUnisolvent m (paduaTrianglesFin 𝒯 m) := by
  have hinj := paduaTriangle_injective_of_sqrt_bound 𝒯 hm (hhmax.trans_le (min_le_right _ _))
  have hnorming := hmax_norming_of_log_bound 𝒯 hm hα0 hK (hhmax.trans_le (min_le_left _ _))
  exact ⟨hinj.1, hinj.2, paduaTriangle_unisolvent_of_norming 𝒯 hm hα1 hnorming⟩

/-- Operator and Lebesgue constant bound for Padua triangle histopolation in terms of
`paduaNodalLebesgueConst m hm`: under `𝒯.maxEdgeLength ≤ α / (2 m² Λ_m(X^Pad))` and injectivity
of `paduaAttributedIndex`, we have `ℒ_m(𝒯_M^Pad) ≤ (1 - α)⁻¹ Λ_m(X^Pad)`. -/
theorem paduaHistopolationLebesgueConst_le_of_norming {m N : ℕ}
    (𝒯 : PlanarTriangulation paduaSquare N) (hm : 1 ≤ m) {α : ℝ} (hα1 : α < 1)
    (hinj : Function.Injective (paduaAttributedIndex (m := m) 𝒯))
    (hhmax : 𝒯.maxEdgeLength ≤ α / (2 * (m : ℝ) ^ 2 * paduaNodalLebesgueConst m hm)) :
    let t := paduaTrianglesFin 𝒯 m
    let huni := paduaTriangle_unisolvent_of_norming 𝒯 hm hα1 hhmax
    (∀ f : C(paduaSquare, ℝ),
      supNormOn paduaSquare (evalVec2 (histopolationPolyOp huni
          (paduaTrianglesFin_subset_paduaSquare 𝒯 m) f).1) ≤
        (1 - α)⁻¹ * paduaNodalLebesgueConst m hm * ‖f‖) ∧
    histopolationLebesgueConst paduaSquare m t huni ≤
      (1 - α)⁻¹ * paduaNodalLebesgueConst m hm := by
  intro t huni
  have ht_sub := paduaTrianglesFin_subset_paduaSquare 𝒯 m
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hpoly : ∀ f : C(paduaSquare, ℝ),
      supNormOn paduaSquare (evalVec2 (histopolationPolyOp huni ht_sub f).1) ≤
        (1 - α)⁻¹ * paduaNodalLebesgueConst m hm * ‖f‖ := fun f ↦ by
    set p := histopolationPolyOp huni ht_sub f
    have hex : ∀ idx : PaduaIndex m, ∃ η ∈ (paduaTriangle 𝒯 idx).closedInterior,
        evalVec2 p.1 η = triangleAvg (paduaTriangle 𝒯 idx) (evalVec2 p.1) := fun idx ↦
      exists_mem_closedInterior_triangleAvg_eq (paduaTriangle 𝒯 idx)
        (continuous_evalVec2 p.1).continuousOn
    choose η hη_tri hη_avg using hex
    have hη_mem : ∀ idx : PaduaIndex m, η idx ∈ paduaSquare := fun idx ↦
      paduaTriangle_subset_paduaSquare 𝒯 idx (hη_tri idx)
    have hη_dist : ∀ idx : PaduaIndex m,
        ‖η idx - paduaNode m idx‖ ≤ α / (2 * (m : ℝ) ^ 2 * paduaNodalLebesgueConst m hm) :=
      fun idx ↦ (𝒯.norm_sub_le_maxEdgeLength (paduaAttributedIndex 𝒯 idx) (hη_tri idx)
        (paduaNode_mem_paduaTriangle 𝒯 idx)).trans hhmax
    have hM : ∀ idx : PaduaIndex m, |evalVec2 p.1 (η idx)| ≤ ‖f‖ := fun idx ↦ by
      rw [hη_avg idx]
      have havg := triangleAvg_histopolationPolyOp huni ht_sub f (paduaIndexEquivFin m idx)
      have htri : paduaTriangle 𝒯 idx = t (paduaIndexEquivFin m idx) := by
        simp [t, paduaTrianglesFin_def]
      rw [htri, havg]
      exact abs_triangleAvgLinearMap_le_norm (t (paduaIndexEquivFin m idx))
        (ht_sub (paduaIndexEquivFin m idx)) f
    have hbd := one_sub_mul_supNormOn_le_of_perturbed_paduaNode hm hη_mem hη_dist p.2 hM
    rw [← le_div_iff₀' h1α, div_eq_inv_mul] at hbd
    exact hbd.trans_eq (by ring)
  refine ⟨hpoly, ?_⟩
  have hclm_eq := norm_histopolationCLM_eq_lebesgueConst huni ht_sub
    (paduaTrianglesFin_pairwise_volume_inter_eq_zero 𝒯 hinj)
  rw [← hclm_eq]
  have hΛ_nn : 0 ≤ (1 - α)⁻¹ * paduaNodalLebesgueConst m hm :=
    mul_nonneg (inv_nonneg.mpr h1α.le) (zero_le_one.trans (one_le_paduaNodalLebesgueConst hm))
  refine ContinuousLinearMap.opNorm_le_bound _ hΛ_nn fun f ↦ ?_
  change ‖polyToContinuousMap paduaSquare (histopolationPolyOp huni ht_sub f)‖ ≤ _
  rw [norm_polyToContinuousMap_eq_supNormOn paduaSquare_nonempty]
  exact hpoly f

/-- For `m ≥ 2`, under `h_max < min (α / (2 K (m ln m)²)) (√2 (1 - cos (π / (m + 1))))`, the Padua
histopolation Lebesgue constant satisfies `ℒ_m(𝒯_M^Pad) ≤ (K / (1 - α)) (ln m)²`. -/
theorem paduaHistopolationLebesgueConst_le {m N : ℕ} (𝒯 : PlanarTriangulation paduaSquare N)
    (hm2 : 2 ≤ m) {α K : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hK : paduaNodalLebesgueConst m (by omega) ≤ K * (Real.log m) ^ 2)
    (hhmax : 𝒯.maxEdgeLength < min (α / (2 * K * ((m : ℝ) * Real.log m) ^ 2))
      (Real.sqrt 2 * (1 - Real.cos (Real.pi / (m + 1 : ℝ))))) :
    histopolationLebesgueConst paduaSquare m (paduaTrianglesFin 𝒯 m)
        (paduaTriangle_unisolvent_of_hmax 𝒯 hm2 hα0 hα1 hK hhmax).2.2 ≤
      (K / (1 - α)) * (Real.log m) ^ 2 := by
  have hm : 1 ≤ m := by omega
  have hinj := (paduaTriangle_unisolvent_of_hmax 𝒯 hm2 hα0 hα1 hK hhmax).1
  have hnorming := hmax_norming_of_log_bound 𝒯 hm hα0 hK (hhmax.trans_le (min_le_left _ _))
  have hle := (paduaHistopolationLebesgueConst_le_of_norming 𝒯 hm hα1 hinj hnorming).2
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  calc
    histopolationLebesgueConst paduaSquare m (paduaTrianglesFin 𝒯 m) _
        ≤ (1 - α)⁻¹ * paduaNodalLebesgueConst m hm := hle
    _ ≤ (1 - α)⁻¹ * (K * (Real.log m) ^ 2) :=
        mul_le_mul_of_nonneg_left hK (inv_nonneg.mpr h1α.le)
    _ = (K / (1 - α)) * (Real.log m) ^ 2 := by rw [div_eq_mul_inv]; ring

/-- Logarithmic Padua histopolation Lebesgue bound instantiated with `K = 20000`
(`paduaLebesgueConstFactor`) for all `m ≥ 2`. -/
theorem paduaHistopolationLebesgueConst_le_factor {m N : ℕ}
    (𝒯 : PlanarTriangulation paduaSquare N) (hm2 : 2 ≤ m) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hhmax : 𝒯.maxEdgeLength <
      min (α / (2 * paduaLebesgueConstFactor * ((m : ℝ) * Real.log m) ^ 2))
        (Real.sqrt 2 * (1 - Real.cos (Real.pi / (m + 1 : ℝ))))) :
    histopolationLebesgueConst paduaSquare m (paduaTrianglesFin 𝒯 m)
        (paduaTriangle_unisolvent_of_hmax_factor 𝒯 hm2 hα0 hα1 hhmax).2.2 ≤
      (paduaLebesgueConstFactor / (1 - α)) * (Real.log m) ^ 2 :=
  paduaHistopolationLebesgueConst_le 𝒯 hm2 hα0 hα1 (paduaNodalLebesgueConst_le hm2) hhmax

/-- Shifted-logarithm Padua histopolation Lebesgue bound valid for all `m ≥ 1` using `ln (m + 1)`
in place of `ln m`. -/
theorem paduaHistopolationLebesgueConst_le_shift {m N : ℕ}
    (𝒯 : PlanarTriangulation paduaSquare N) (hm : 1 ≤ m) {α K : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hK : paduaNodalLebesgueConst m hm ≤ K * (Real.log ((m : ℝ) + 1)) ^ 2)
    (hhmax : 𝒯.maxEdgeLength <
      min (α / (2 * K * ((m : ℝ) * Real.log ((m : ℝ) + 1)) ^ 2))
        (Real.sqrt 2 * (1 - Real.cos (Real.pi / (m + 1 : ℝ))))) :
    histopolationLebesgueConst paduaSquare m (paduaTrianglesFin 𝒯 m)
        (paduaTriangle_unisolvent_of_hmax_shift 𝒯 hm hα0 hα1 hK hhmax).2.2 ≤
      (K / (1 - α)) * (Real.log ((m : ℝ) + 1)) ^ 2 := by
  have hinj := (paduaTriangle_unisolvent_of_hmax_shift 𝒯 hm hα0 hα1 hK hhmax).1
  have hnorming := hmax_norming_of_log_bound 𝒯 hm hα0 hK (hhmax.trans_le (min_le_left _ _))
  have hle := (paduaHistopolationLebesgueConst_le_of_norming 𝒯 hm hα1 hinj hnorming).2
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  calc
    histopolationLebesgueConst paduaSquare m (paduaTrianglesFin 𝒯 m) _
        ≤ (1 - α)⁻¹ * paduaNodalLebesgueConst m hm := hle
    _ ≤ (1 - α)⁻¹ * (K * (Real.log ((m : ℝ) + 1)) ^ 2) :=
        mul_le_mul_of_nonneg_left hK (inv_nonneg.mpr h1α.le)
    _ = (K / (1 - α)) * (Real.log ((m : ℝ) + 1)) ^ 2 := by rw [div_eq_mul_inv]; ring

/-- At `m = 1`, every unisolvent triangle histopolation operator on `[-1, 1]²` has Lebesgue
constant `≥ 1`, whereas `(K / (1 - α)) (ln 1)² = 0`. -/
theorem padua_histopolation_m_eq_one_lebesgue_pos {t : Fin (paduaDim 1) → Tri2}
    (huni : IsHistopolationUnisolvent 1 t) (α K : ℝ) :
    (K / (1 - α)) * (Real.log (1 : ℕ)) ^ 2 = 0 ∧
      1 ≤ histopolationLebesgueConst paduaSquare 1 t huni :=
  ⟨by simp, one_le_histopolationLebesgueConst isCompact_paduaSquare paduaSquare_nonempty huni⟩

/-- Explicit `m = 1` counterexample to the unshifted `(ln m)²` bound: on the regular
Friedrichs–Keller triangulation of `[-1, 1]²` with `n = 24` axis subdivisions (`N = 1152`
triangles), the attributed Padua triangles are distinct (`paduaTriangle` injective) and
histopolation-unisolvent at `m = 1`, yet their Lebesgue constant is at least `1 > 0`, refuting
`ℒ_1 ≤ (K / (1 - α)) (ln 1)²` for every `0 < α < 1` and `K : ℝ`. -/
theorem padua_histopolation_m_eq_one_lebesgue_counterexample :
    ∃ (n : ℕ) (hn : 1 ≤ n),
      let 𝒯 := friedrichsKellerTriangulation n hn
      Function.Injective (paduaAttributedIndex (m := 1) 𝒯) ∧
      Function.Injective (paduaTriangle (m := 1) 𝒯) ∧
      ∃ huni : IsHistopolationUnisolvent 1 (paduaTrianglesFin 𝒯 1),
        1 ≤ histopolationLebesgueConst paduaSquare 1 (paduaTrianglesFin 𝒯 1) huni ∧
        ∀ (α : ℝ) (_ : 0 < α) (_ : α < 1) (K : ℝ),
          ¬ (histopolationLebesgueConst paduaSquare 1 (paduaTrianglesFin 𝒯 1) huni ≤
            (K / (1 - α)) * (Real.log (1 : ℕ)) ^ 2) := by
  refine ⟨24, by omega, ?_⟩
  dsimp only
  set 𝒯 := friedrichsKellerTriangulation 24 (by omega)
  have hmax_eq : 𝒯.maxEdgeLength = 2 * Real.sqrt 2 / 24 :=
    friedrichsKellerTriangulation_maxEdgeLength 24 (by omega)
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hlt_sep : 𝒯.maxEdgeLength <
      Real.sqrt 2 * (1 - Real.cos (Real.pi / ((1 : ℕ) + 1 : ℝ))) := by
    rw [hmax_eq, show ((1 : ℕ) + 1 : ℝ) = 2 by norm_num, Real.cos_pi_div_two, sub_zero, mul_one]
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hinj := paduaTriangle_injective_of_sqrt_bound 𝒯 (le_refl 1) hlt_sep
  have hhmax : 𝒯.maxEdgeLength ≤
      (1 / 2 : ℝ) / (2 * ((1 : ℕ) : ℝ) ^ 2 * paduaNodalLebesgueConst 1 (le_refl 1)) := by
    rw [hmax_eq, paduaNodalLebesgueConst_one]
    norm_num
    linarith
  have huni := paduaTriangle_unisolvent_of_norming 𝒯 (le_refl 1) (by norm_num : (1 / 2 : ℝ) < 1)
    hhmax
  have h1le := one_le_histopolationLebesgueConst isCompact_paduaSquare paduaSquare_nonempty huni
  refine ⟨hinj.1, hinj.2, huni, h1le, fun α _ _ K hle ↦ ?_⟩
  simp only [Nat.cast_one, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero] at hle
  linarith

end Papers.arxiv_2506_03025
end
